import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Letter

/-!
# The relations of the letters of a word

The relations that the letters of a braid word impose on the variables of the levels form a regular
sequence at every vertex of the cube.

## Main definitions

* `StatementNotions.WebsterWilliamson.tail`: the vertex of the word without its first letter.
* `StatementNotions.WebsterWilliamson.Edge.letterIndices`: the indices of the relations of letters.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.isRegularFamily_relation`: the relations of the letters
  form a regular sequence.
-/

open MvPolynomial Soergel

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Transport

variable {ι ι' A P : Type*} [CommRing A] [CommRing P] {f : ι → A} {E : Finset ι}

theorem IsRegularFamily.of_ringEquiv (e : A ≃+* P) (h : IsRegularFamily (fun i => e (f i)) E) :
    IsRegularFamily f E := by
  have hspan (E : Finset ι) (a : A) :
      e a ∈ Ideal.span ((fun i => e (f i)) '' E) ↔ a ∈ Ideal.span (f '' E) := by
    have h1 : Ideal.span ((fun i => e (f i)) '' E) = (Ideal.span (f '' E)).map e := by
      rw [Ideal.map_span, ← Set.image_comp]
      rfl
    rw [h1, Ideal.mem_map_of_equiv]
    simp
  induction h with
  | empty => exact .empty
  | cons hE hi h ih =>
    refine ih.cons hi fun a ha => (hspan _ _).1 (h _ ?_)
    rw [← map_mul]
    exact (hspan _ _).2 ha

theorem IsRegularFamily.map_C {σ : Type*} (h : IsRegularFamily f E) (φ : ι ↪ ι')
    {g : ι' → MvPolynomial σ A} (hg : ∀ i ∈ E, g (φ i) = C (f i)) :
    IsRegularFamily g (E.map φ) ∧ Ideal.span (g '' (E.map φ)) = (Ideal.span (f '' E)).map C := by
  have hspan (E : Finset ι) (hg : ∀ i ∈ E, g (φ i) = C (f i)) :
      Ideal.span (g '' (E.map φ)) = (Ideal.span (f '' E)).map C := by
    rw [Ideal.map_span, Finset.coe_map, ← Set.image_comp, ← Set.image_comp]
    congr 1
    exact Set.image_congr fun i hi => hg i hi
  refine ⟨?_, hspan E hg⟩
  induction h with
  | empty => exact .empty
  | @cons E i hE hi h ih =>
    have hg' : ∀ i ∈ E, g (φ i) = C (f i) := fun j hj => hg j (Finset.mem_cons_of_mem hj)
    rw [Finset.map_cons]
    refine (ih hg').cons (by simpa using hi) fun a ha => ?_
    rw [hspan E hg', mem_map_C_iff] at ha ⊢
    intro m
    refine h _ ?_
    have := ha m
    rwa [hg i (Finset.mem_cons_self i E), coeff_C_mul] at this

end Transport

/-- The vertex of the other letters. -/
def tail {m : ℕ} (T : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun a => a.succ ∈ T

@[simp]
theorem mem_tail {m : ℕ} {T : Finset (Fin (m + 1))} {a : Fin m} : a ∈ tail T ↔ a.succ ∈ T := by
  simp [tail]

namespace Edge

variable (K : Type) [CommRing K] {n : ℕ}

/-- The polynomials in the variables of all levels as polynomials in those of the first one. -/
def levelEquiv (m n : ℕ) : MvPolynomial (Fin (m + 1) × Fin n) K ≃ₐ[K]
    MvPolynomial (Fin n) (MvPolynomial (Fin m × Fin n) K) :=
  (renameEquiv K
    { toFun x := Fin.cases (.inl x.2) (fun a => .inr (a, x.2)) x.1
      invFun := Sum.elim (fun q => (0, q)) fun x => (x.1.succ, x.2)
      left_inv := fun ⟨a, q⟩ => by cases a using Fin.cases <;> rfl
      right_inv := by rintro (q | x) <;> rfl }).trans (sumAlgEquiv K (Fin n) (Fin m × Fin n))

variable {K}

@[simp]
theorem levelEquiv_X_zero {m : ℕ} (q : Fin n) : levelEquiv K m n (X (0, q)) = X q := by
  simp [levelEquiv]

@[simp]
theorem levelEquiv_X_succ {m : ℕ} (a : Fin m) (q : Fin n) :
    levelEquiv K m n (X (a.succ, q)) = C (X (a, q)) := by
  simp [levelEquiv]

variable {w : List (Fin (n - 1) × Bool)} (T : Finset (Fin w.length))

variable (K) in
theorem relation_zero (q : Fin n) :
    relation K w T (finProdFinEquiv (0, q)) = X (0, q) - X (Fin.last _, q) := by
  simp [relation]

variable (K) in
theorem relation_succ (a : Fin w.length) (q : Fin n) :
    relation K w T (finProdFinEquiv (a.succ, q)) =
      if q = fst a then (X (a.castSucc, q) - X (a.succ, q)) *
        (if IsTriangular T a then 1 else character K a)
      else if q = snd a then X (a.castSucc, fst a) + X (a.castSucc, snd a) -
        X (a.succ, fst a) - X (a.succ, snd a)
      else X (a.castSucc, q) - X (a.succ, q) := by
  simp [relation]

section Cons

variable (l : Fin (n - 1) × Bool) (T : Finset (Fin (l :: w).length))

theorem isTriangular_succ (a : Fin w.length) :
    IsTriangular (w := l :: w) T a.succ ↔ IsTriangular (tail T) a := by
  simp only [IsTriangular, mem_tail]
  rfl

variable (K) in
theorem levelEquiv_relation_succ (a : Fin w.length) (q : Fin n) :
    levelEquiv K (w.length + 1) n (relation K (l :: w) T (finProdFinEquiv (a.succ.succ, q))) =
      C (relation K w (tail T) (finProdFinEquiv (a.succ, q))) := by
  have h1 : (a.succ : Fin (l :: w).length).castSucc = a.castSucc.succ := rfl
  rw [relation_succ, relation_succ]
  have h2 : IsTriangular T a.succ ↔ IsTriangular (tail T) a := isTriangular_succ l T a
  have h3 : fst (w := l :: w) a.succ = fst a := rfl
  have h4 : snd (w := l :: w) a.succ = snd a := rfl
  simp only [h1, h2, h3, h4, character]
  split_ifs <;> simp

variable (K) in
theorem levelEquiv_relation_zero (q : Fin n) :
    levelEquiv K (w.length + 1) n
        (relation K (l :: w) T (finProdFinEquiv ((0 : Fin (l :: w).length).succ, q))) =
      letterRelation (fun q => X (0, q)) (lo n l.1) (hi n l.1)
        (if IsTriangular (w := l :: w) T 0 then 1 else X (hi n l.1) - C (X (0, lo n l.1))) q := by
  have h1 : ((0 : Fin (l :: w).length).castSucc : Fin ((l :: w).length + 1)) = 0 := rfl
  have h2 : ((0 : Fin (l :: w).length).succ : Fin ((l :: w).length + 1)) =
    (0 : Fin (w.length + 1)).succ := rfl
  have h3 : fst (w := l :: w) 0 = lo n l.1 := rfl
  have h4 : snd (w := l :: w) 0 = hi n l.1 := rfl
  have h5 (q : Fin n) : levelEquiv K (w.length + 1) n (X (1, q)) = C (X (0, q)) :=
    levelEquiv_X_succ 0 q
  rw [relation_succ]
  simp only [h1, h2, h3, h4, character, letterRelation]
  split_ifs <;> simp_all

/-- The index of a relation of a word, as the index of a relation of a longer word. -/
def tailIndex : Index w ↪ Index (l :: w) :=
  (finProdFinEquiv.symm.toEmbedding.trans ((Fin.succEmb _).prodMap (.refl _))).trans
    (finProdFinEquiv (m := w.length + 2)).toEmbedding

theorem tailIndex_apply (a : Fin (w.length + 1)) (q : Fin n) :
    tailIndex l (w := w) (finProdFinEquiv (a, q)) = finProdFinEquiv (a.succ, q) := by
  simp [tailIndex]

variable (w) in
/-- The indices of the relations of the letters. -/
def letterIndices : Finset (Index w) := Finset.univ.filter fun b => (finProdFinEquiv.symm b).1 ≠ 0

theorem mem_letterIndices {w : List (Fin (n - 1) × Bool)} {a : Fin (w.length + 1)} {q : Fin n} :
    finProdFinEquiv (a, q) ∈ letterIndices w ↔ a ≠ 0 := by
  rw [letterIndices, Finset.mem_filter, Equiv.symm_apply_apply, and_iff_right (Finset.mem_univ _)]

theorem lo_ne_hi (i : Fin (n - 1)) : lo n i ≠ hi n i := fun h => by
  simpa [lo, hi] using congrArg Fin.val h

end Cons

/-- The relations of the letters form a regular sequence. -/
theorem isRegularFamily_relation : IsRegularFamily (relation K w T) (letterIndices w) := by
  induction w with
  | nil =>
    convert IsRegularFamily.empty
    refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
    obtain ⟨⟨a, q⟩, rfl⟩ := finProdFinEquiv.surjective b
    exact mem_letterIndices.1 hb (Subsingleton.elim (α := Fin 1) a 0)
  | cons l w ih =>
    refine .of_ringEquiv (levelEquiv K (w.length + 1) n).toRingEquiv ?_
    obtain ⟨h1, h2⟩ := (ih (tail T)).map_C (tailIndex l)
      (g := fun b => levelEquiv K (w.length + 1) n (relation K (l :: w) T b)) fun b hb => by
        obtain ⟨⟨a, q⟩, rfl⟩ := finProdFinEquiv.surjective b
        obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (mem_letterIndices.1 hb)
        rw [tailIndex_apply]
        exact levelEquiv_relation_succ K l T a q
    let b : Fin n ↪ Index (l :: w) := ⟨fun q => finProdFinEquiv ((0 : Fin (l :: w).length).succ, q),
      fun q q' h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
    have hmem (a : Fin (w.length + 1 + 1)) (q : Fin n) :
        finProdFinEquiv (a, q) ∈ (letterIndices w).map (tailIndex l) ↔
          ∃ a' : Fin (w.length + 1), a' ≠ 0 ∧ a'.succ = a := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨c, hc, h⟩
        obtain ⟨⟨a', q'⟩, rfl⟩ := finProdFinEquiv.surjective c
        rw [tailIndex_apply] at h
        exact ⟨a', mem_letterIndices.1 hc, congrArg Prod.fst (finProdFinEquiv.injective h)⟩
      · rintro ⟨a', ha', rfl⟩
        exact ⟨_, mem_letterIndices.2 ha', tailIndex_apply l a' q⟩
    have h3 : letterIndices (l :: w) =
        (letterIndices w).map (tailIndex l) ∪ Finset.univ.map b := by
      ext c
      obtain ⟨⟨a, q⟩, rfl⟩ := (finProdFinEquiv (m := w.length + 1 + 1)).surjective c
      rw [Finset.mem_union, hmem]
      refine mem_letterIndices.trans ⟨fun ha => ?_, ?_⟩
      · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ha
        by_cases h : a = 0
        · subst h
          exact .inr (Finset.mem_map.2 ⟨q, Finset.mem_univ q, rfl⟩)
        · exact .inl ⟨a, h, rfl⟩
      · rintro (⟨a, -, rfl⟩ | h)
        · exact Fin.succ_ne_zero a
        · obtain ⟨q', -, h⟩ := Finset.mem_map.1 h
          have h' : (0 : Fin (w.length + 1)).succ = a :=
            congrArg Prod.fst (finProdFinEquiv.injective h)
          exact h' ▸ Fin.succ_ne_zero 0
    rw [h3]
    refine h1.union_letter h2 (fun q => ?_) (levelEquiv_relation_zero K l T) (lo_ne_hi l.1)
      (by split_ifs <;> simp)
    change finProdFinEquiv _ ∉ _
    rw [hmem]
    rintro ⟨a, ha, h⟩
    exact ha (Fin.succ_injective _ h)

end Edge

end StatementNotions.WebsterWilliamson
