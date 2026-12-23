import Canon.Lemmas.LanglandsTheory.Rigidity.Proofs.DiscreteValues
import Canon.Lemmas.SatakeTheory.Unique.Cobar.SplitCone
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Squares

/-!
# Comparison of the powers of a pointed endofunctor at two objects

Let `u` be a transformation from the identity of a quasicategory to an endofunctor `T`, and `x`,
`y` objects such that the positive powers of `T` at them have discrete mapping spaces.  Then an
isomorphism `T x ≅ T y` that commutes with `T u` gives an equivalence of the diagrams of powers.

## Main result

* `SatakeTheory.areNaturallyEquivalent_positivePowers`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

open Words

variable {Z : SSet.{u}} {u : Z ⊗ Δ[1] ⟶ Z}

/-- A vertex of the non-empty words without its last letter. -/
def Words.pop (x : (nonempty.{u} : SSet.{u}) _⦋0⦌) : Words.{u} _⦋0⦌ :=
  ⟨x.1.1.dropLast, fun h => x.1.2 (List.mem_of_mem_dropLast h)⟩

/-- The letters of the interval at a vertex, other than `0`, are `1`. -/
theorem Words.eq_one {t : (Δ[1] : SSet.{u}) _⦋0⦌} (h : t ≠ endSimplex (op ⦋0⦌) 0) :
    t = endSimplex (op ⦋0⦌) 1 := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact absurd (SSet.stdSimplex.ext _ _ fun _ => rfl) h
  · exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- A vertex of the non-empty words ends with the letter `1`. -/
theorem Words.push_pop (x : (nonempty.{u} : SSet.{u}) _⦋0⦌) : push.app _ (pop x) = x := by
  have hne : x.1.1 ≠ [] := List.ne_nil_of_mem x.2
  refine Subtype.ext (Subtype.ext ?_)
  change dropZeros (x.1.1.dropLast ++ [endSimplex (op ⦋0⦌) 1]) = x.1.1
  have hl : x.1.1.getLast hne = endSimplex (op ⦋0⦌) 1 :=
    eq_one fun h => x.1.2 (by
      have hm := List.getLast_mem hne
      rwa [h] at hm)
  rw [← hl, List.dropLast_append_getLast hne, dropZeros_eq_self x.1.2]

/-- The letters added at the end are not zero. -/
theorem Words.push_val {d : SimplexCategoryᵒᵖ} (w : Words.{u}.obj d) :
    (push.app d w).1.1 = w.1 ++ [endSimplex d 1] := by
  change dropZeros (w.1 ++ [endSimplex d 1]) = _
  rw [dropZeros_append, dropZeros_eq_self w.2]
  simp [dropZeros, (endSimplex_zero_ne_one d).symm]

theorem Words.pop_push (w : Words.{u} _⦋0⦌) : pop (push.app _ w) = w := by
  refine Subtype.ext ?_
  change (push.app _ w).1.1.dropLast = w.1
  rw [push_val, List.dropLast_concat]

/-- The edge of the interval. -/
def Words.letter : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])

theorem Words.δ_letter (i : Fin 2) :
    (Δ[1] : SSet.{u}).δ i letter = endSimplex (op ⦋0⦌) (i.succAbove 0) :=
  SSet.stdSimplex.ext _ _ fun a => by fin_cases a; fin_cases i <;> rfl

theorem Words.letter_ne (i : Fin 2) : letter.{u} ≠ endSimplex (op ⦋1⦌) i := fun h => by
  have h₀ := congrArg (fun t => stdSimplex.asOrderHom t 0) h
  have h₁ := congrArg (fun t => stdSimplex.asOrderHom t 1) h
  exact absurd (h₀.trans h₁.symm) (by decide)

/-- The letters of an edge of the interval other than `0` are `1` and the edge itself. -/
theorem Words.eq_one_or {t : (Δ[1] : SSet.{u}) _⦋1⦌} (h : t ≠ endSimplex (op ⦋1⦌) 0) :
    t = endSimplex (op ⦋1⦌) 1 ∨ t = letter := by
  have h01 : stdSimplex.asOrderHom t 0 ≤ stdSimplex.asOrderHom t 1 :=
    (stdSimplex.asOrderHom t).monotone (Fin.zero_le 1)
  have key : ∀ a b : Fin 2, a ≤ b → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by
    decide
  rcases key _ _ h01 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · refine absurd (SSet.stdSimplex.ext _ _ fun i => ?_) h
    fin_cases i
    exacts [h₀, h₁]
  · refine Or.inl (SSet.stdSimplex.ext _ _ fun i => ?_)
    fin_cases i
    exacts [h₀, h₁]
  · refine Or.inr (SSet.stdSimplex.ext _ _ fun i => ?_)
    fin_cases i
    exacts [h₀, h₁]

variable (u) in
/-- The powers of the endofunctor at an object, over the non-empty words. -/
abbrev positivePowers (hu : ι₀ ≫ u = 𝟙 Z) (y : Z _⦋0⦌) : (nonempty.{u} : SSet.{u}) ⟶ Z :=
  nonempty.ι ≫ powers u hu y

variable (hu : ι₀ ≫ u = 𝟙 Z)

/-- The value of the powers at a word with the letter `1` at its end. -/
theorem positivePowers_push (y : Z _⦋0⦌) (b : Words.{u} _⦋1⦌) :
    (positivePowers u hu y).app _ (push.app _ b) =
      (act u hu).app _ (b, Z.σ 0 (u.app _ (y, endSimplex (op ⦋0⦌) 1))) := by
  change fold u (push.app _ b).1.1 _ = fold u b.1 _
  rw [push_val, fold, List.foldr_append]
  refine congrArg (fold u b.1) (Eq.trans ?_ (SSet.σ_naturality_apply u 0 _))
  exact congrArg₂ (fun z t => u.app _ (z, t))
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Z.map φ.op y) (Subsingleton.elim _ _))
    (map_endSimplex _ 1).symm

/-- The value of the powers at a vertex with the letter `1` at its end. -/
theorem positivePowers_push_vertex (y : Z _⦋0⦌) (w : Words.{u} _⦋0⦌) :
    (positivePowers u hu y).app _ (push.app _ w) =
      (act u hu).app _ (w, u.app _ (y, endSimplex (op ⦋0⦌) 1)) := by
  change fold u (push.app _ w).1.1 _ = fold u w.1 _
  rw [push_val, fold, List.foldr_append]
  exact congrArg (fun v => fold u w.1 (u.app _ (v, endSimplex (op ⦋0⦌) 1)))
    (SSet.const_app_vertex y (push.app _ w).1)

/-- A class of objects with the first value of the endofunctor at an object, that is stable under
the endofunctor, contains its positive powers. -/
theorem positivePowers_mem {P : Set (Z _⦋0⦌)} (hP : ∀ z ∈ P, u.app _ (z, endSimplex _ 1) ∈ P)
    {y : Z _⦋0⦌} (hy : u.app _ (y, endSimplex _ 1) ∈ P) (w : (nonempty.{u} : SSet.{u}) _⦋0⦌) :
    (positivePowers u hu y).app _ w ∈ P := by
  obtain ⟨v, rfl⟩ : ∃ v, push.app _ v = w := ⟨_, push_pop w⟩
  rw [positivePowers_push_vertex]
  obtain ⟨l, hl⟩ := v
  change fold u l _ ∈ P
  induction l with
  | nil => exact hy
  | cons t l ih =>
    obtain rfl := eq_one fun h => hl (h ▸ List.mem_cons_self)
    exact hP _ (ih fun h => hl (List.mem_cons_of_mem _ h))

/-- The edge between powers of the endofunctor given by an edge between its values. -/
def powerEdge (e : Z _⦋1⦌) (x : (nonempty.{u} : SSet.{u}) _⦋0⦌) : Z _⦋1⦌ :=
  (act u hu).app _ (Words.σ 0 (pop x), e)

variable {x y : Z _⦋0⦌} {e : Z _⦋1⦌}

/-- The edges between powers are natural along words with the letter `1` at their end. -/
theorem isSquare_push (he₁ : Z.δ 1 e = u.app _ (x, endSimplex (op ⦋0⦌) 1))
    (he₀ : Z.δ 0 e = u.app _ (y, endSimplex (op ⦋0⦌) 1)) (b : Words.{u} _⦋1⦌) :
    IsSquare (powerEdge hu e ((nonempty.{u} : SSet.{u}).δ 1 (push.app _ b)))
      ((positivePowers u hu y).app _ (push.app _ b)) ((positivePowers u hu x).app _ (push.app _ b))
      (powerEdge hu e ((nonempty.{u} : SSet.{u}).δ 0 (push.app _ b))) := by
  have h := (isSquare_product b e).map (act u hu)
  rw [he₁, he₀, ← positivePowers_push, ← positivePowers_push] at h
  rw [powerEdge, powerEdge, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, pop_push,
    pop_push]
  exact h

/-- The value of the powers at the insertion of a letter at the end. -/
theorem positivePowers_extend (y : Z _⦋0⦌) (w : Words.{u} _⦋0⦌) :
    (positivePowers u hu y).app _ (extend.app _
        ((nonempty.{u} : SSet.{u}).σ 0 (push.app _ w), letter)) =
      (act u hu).app _ (Words.σ 0 w, u.app _ (u.app _ (Z.σ 0 y, letter), endSimplex _ 1)) := by
  rw [← SSet.σ_naturality_apply]
  change fold u (dropZeros ((push.app _ (Words.σ 0 w)).1.1 ++ [letter])) _ = fold u _ _
  rw [fold_dropZeros hu, push_val, fold, List.foldr_append, List.foldr_append]
  refine congrArg (fold u (Words.σ 0 w).1) ?_
  exact congrArg (fun z => u.app _ (u.app _ (z, letter), endSimplex _ 1))
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Z.map φ.op y) (Subsingleton.elim _ _))

/-- The edges between powers are natural along the insertion of a letter at the end of a word. -/
theorem isSquare_extend (he : IsSquare e (u.app _ (u.app _ (Z.σ 0 y, letter), endSimplex _ 1))
      (u.app _ (u.app _ (Z.σ 0 x, letter), endSimplex _ 1)) (u.app _ (e, endSimplex _ 1)))
    (w : (nonempty.{u} : SSet.{u}) _⦋0⦌) :
    IsSquare (powerEdge hu e w)
      ((positivePowers u hu y).app _ (extend.app _ ((nonempty.{u} : SSet.{u}).σ 0 w, letter)))
      ((positivePowers u hu x).app _ (extend.app _ ((nonempty.{u} : SSet.{u}).σ 0 w, letter)))
      (powerEdge hu e (push.app _ w.1)) := by
  obtain ⟨w, rfl⟩ : ∃ v, push.app _ v = w := ⟨_, push_pop w⟩
  have hz : ∀ z : Z _⦋1⦌, (lift (SSet.const w) (𝟙 Z) ≫ act u hu).app _ z =
      (act u hu).app _ (Words.σ 0 w, z) := fun z =>
    congrArg (fun v => (act u hu).app _ (v, z))
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Words.map φ.op w) (Subsingleton.elim _ _))
  have h := he.map (lift (SSet.const w) (𝟙 Z) ≫ act u hu)
  rw [hz, hz, hz, hz] at h
  have hp : (act u hu).app _ (Words.σ 0 (push.app _ w).1, e) =
      (act u hu).app _ (Words.σ 0 w, u.app _ (e, endSimplex _ 1)) := by
    rw [show Words.σ 0 (push.app _ w).1 = (push.app _ (Words.σ 0 w)).1 from
      congrArg Subtype.val (SSet.σ_naturality_apply push 0 w).symm]
    change fold u (push.app _ (Words.σ 0 w)).1.1 e = fold u _ _
    rw [push_val, fold, List.foldr_append]
    rfl
  rw [positivePowers_extend, positivePowers_extend, powerEdge, powerEdge, pop_push, pop_push, hp]
  exact h

/-- **The edges between powers are natural.** -/
theorem isSquare_powerEdge [Quasicategory Z]
    (he₁ : Z.δ 1 e = u.app _ (x, endSimplex (op ⦋0⦌) 1))
    (he₀ : Z.δ 0 e = u.app _ (y, endSimplex (op ⦋0⦌) 1))
    (he : IsSquare e (u.app _ (u.app _ (Z.σ 0 y, letter), endSimplex _ 1))
      (u.app _ (u.app _ (Z.σ 0 x, letter), endSimplex _ 1)) (u.app _ (e, endSimplex _ 1)))
    (a : (nonempty.{u} : SSet.{u}) _⦋1⦌) :
    IsSquare (powerEdge hu e ((nonempty.{u} : SSet.{u}).δ 1 a)) ((positivePowers u hu y).app _ a)
      ((positivePowers u hu x).app _ a) (powerEdge hu e ((nonempty.{u} : SSet.{u}).δ 0 a)) := by
  have hne : a.1.1 ≠ [] := List.ne_nil_of_mem a.2
  let b : Words.{u} _⦋1⦌ := ⟨a.1.1.dropLast, fun h => a.1.2 (List.mem_of_mem_dropLast h)⟩
  have hl := List.dropLast_append_getLast hne
  have h0 : a.1.1.getLast hne ≠ endSimplex (op ⦋1⦌) 0 := fun h => a.1.2 (by
    have hm := List.getLast_mem hne
    rwa [h] at hm)
  rcases eq_one_or h0 with h | h
  · have ha : push.app _ b = a := Subtype.ext (Subtype.ext (by rw [push_val, ← h, hl]))
    have := isSquare_push hu he₁ he₀ b
    rwa [ha] at this
  · have hb : b ∈ nonempty.obj (op ⦋1⦌) := by
      have hm : endSimplex (op ⦋1⦌) 1 ∈ a.1.1.dropLast ++ [a.1.1.getLast hne] := hl.symm ▸ a.2
      refine (List.mem_append.1 hm).resolve_right fun h' => ?_
      rw [List.mem_singleton, h] at h'
      exact letter_ne 1 h'.symm
    let c : (nonempty.{u} : SSet.{u}) _⦋1⦌ := ⟨b, hb⟩
    have ha : extend.app _ (c, letter) = a := by
      refine Subtype.ext (Subtype.ext ?_)
      change dropZeros (b.1 ++ [letter]) = a.1.1
      rw [← h, hl, dropZeros_eq_self a.1.2]
    obtain ⟨σ, h₂, h₀, h₁⟩ := exists_triangle_product c letter
    have hs : ∀ (z : Z _⦋0⦌) (i : Fin 3), Z.δ i ((positivePowers u hu z).app _ (extend.app _ σ)) =
        (positivePowers u hu z).app _ (extend.app _ (((nonempty.{u} : SSet.{u}) ⊗ Δ[1]).δ i σ)) :=
      fun z i => by rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply]
    have hN : ∀ d (w : (nonempty.{u} : SSet.{u}).obj d),
        extend.app d (w, endSimplex d 1) = push.app d w.1 := fun d w =>
      ConcreteCategory.congr_hom (NatTrans.congr_app ι₁_extend d) w
    have hM : ∀ d (w : (nonempty.{u} : SSet.{u}).obj d), extend.app d (w, endSimplex d 0) = w :=
      fun d w => ConcreteCategory.congr_hom (NatTrans.congr_app ι₀_extend d) w
    have k := (isSquare_extend hu he ((nonempty.{u} : SSet.{u}).δ 1 c))
    have k' := isSquare_push hu he₁ he₀ b
    rw [← SSet.δ_naturality_apply push 1] at k'
    have h1 : (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 letter) = endSimplex (op ⦋1⦌) 1 := by
      rw [δ_letter]
      exact map_endSimplex _ 1
    have key := IsSquare.comp (σ := (positivePowers u hu x).app _ (extend.app _ σ))
      (τ := (positivePowers u hu y).app _ (extend.app _ σ))
      (e₂ := powerEdge hu e ((nonempty.{u} : SSet.{u}).δ 0 (push.app _ b)))
      (by rw [hs, hs, h₂]; exact k) (by rw [hs, hs, h₀, h1, hN]; exact k')
    rw [hs, hs, h₁, ha] at key
    have e₁ : (nonempty.{u} : SSet.{u}).δ 1 a = (nonempty.{u} : SSet.{u}).δ 1 c := by
      refine (congrArg _ ha.symm).trans ((SSet.δ_naturality_apply extend 1 (c, letter)).symm.trans
        (Eq.trans ?_ (hM _ _)))
      exact congrArg (fun t => extend.app _ (_, t)) (δ_letter 1)
    have e₀ : (nonempty.{u} : SSet.{u}).δ 0 a = (nonempty.{u} : SSet.{u}).δ 0 (push.app _ b) := by
      refine (congrArg _ ha.symm).trans ((SSet.δ_naturality_apply extend 0 (c, letter)).symm.trans
        (Eq.trans ?_ ((hN _ ((nonempty.{u} : SSet.{u}).δ 0 c)).trans
          (SSet.δ_naturality_apply push 0 b))))
      exact congrArg (fun t => extend.app _ (_, t)) (δ_letter 0)
    rw [e₁, e₀]
    exact key

/-- **The powers of the endofunctor at two objects are equivalent diagrams**, if they have discrete
mapping spaces and the first powers are isomorphic, compatibly with the transformation. -/
theorem areNaturallyEquivalent_positivePowers [Quasicategory Z] (Q : Set (Z _⦋0⦌))
    (hfill : ∀ (a b : (InfinityCat.fullSubcomplex Z Q : SSet.{u}) _⦋0⦌) (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex Z Q : SSet.{u}).mapSpace a b),
      ∃ σ : Δ[n + 2] ⟶ (InfinityCat.fullSubcomplex Z Q : SSet.{u}).mapSpace a b,
        ∂Δ[n + 2].ι ≫ σ = β)
    (hx : ∀ w, (positivePowers u hu x).app _ w ∈ Q) (hy : ∀ w, (positivePowers u hu y).app _ w ∈ Q)
    (he₁ : Z.δ 1 e = u.app _ (x, endSimplex (op ⦋0⦌) 1))
    (he₀ : Z.δ 0 e = u.app _ (y, endSimplex (op ⦋0⦌) 1)) (hinv : Z.IsInvertibleEdge e)
    (he : IsSquare e (u.app _ (u.app _ (Z.σ 0 y, letter), endSimplex _ 1))
      (u.app _ (u.app _ (Z.σ 0 x, letter), endSimplex _ 1)) (u.app _ (e, endSimplex _ 1))) :
    AreNaturallyEquivalent (positivePowers u hu x) (positivePowers u hu y) := by
  let pt : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌ := nerveEquiv.symm ⟨PUnit.unit⟩
  have hP := positivePowers_push_vertex hu
  have hends : ∀ (w : (nonempty.{u} : SSet.{u}) _⦋0⦌),
      Z.δ 1 (powerEdge hu e w) = (positivePowers u hu x).app _ w ∧
        Z.δ 0 (powerEdge hu e w) = (positivePowers u hu y).app _ w := fun w => by
    obtain ⟨w, rfl⟩ : ∃ v, push.app _ v = w := ⟨_, push_pop w⟩
    rw [powerEdge, pop_push, hP, hP, ← he₁, ← he₀]
    exact ⟨(SSet.δ_naturality_apply (act u hu) 1 (Words.σ 0 w, e)).symm.trans
        (congrArg (fun v => (act u hu).app _ (v, _)) (SSet.δ_comp_σ_succ_apply (i := 0) w)),
      (SSet.δ_naturality_apply (act u hu) 0 (Words.σ 0 w, e)).symm.trans
        (congrArg (fun v => (act u hu).app _ (v, _)) (SSet.δ_comp_σ_self_apply (i := 0) w))⟩
  let E (w : (nonempty.{u} : SSet.{u}) _⦋0⦌) :
      Edge ((positivePowers u hu x).app _ w) ((positivePowers u hu y).app _ w) :=
    Edge.mk (powerEdge hu e w) (hends w).1 (hends w).2
  have key : AreNaturallyEquivalentOver (SSet.const pt) (positivePowers u hu x)
      (positivePowers u hu y) := by
    refine LanglandsTheory.areNaturallyEquivalentOver_of_discrete (SSet.const pt) Q hfill _ _ hx hy
      (by rw [comp_const, comp_const]) E (fun w => ?_) (fun w => ?_) fun {v w} a => ?_
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve (Discrete PUnit.{u + 1})).map φ.op pt)
        (Subsingleton.elim _ _)
    · refine (isInvertibleEdge_iff_isIso_homMk (E w)).1 ?_
      obtain ⟨I⟩ := hinv
      exact ⟨(I.map (lift (SSet.const (pop w)) (𝟙 Z) ≫ act u hu)).ofEq
        (congrArg (fun v => (act u hu).app _ (v, e))
          (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Words.map φ.op (pop w)) (Subsingleton.elim _ _)))⟩
    · refine (isSquare_iff (E v) (a.map _) (a.map _) (E w)).1 ?_
      have h := isSquare_powerEdge hu he₁ he₀ he a.edge
      rw [a.src_eq, a.tgt_eq] at h
      exact h
  obtain ⟨H, H₀, H₁, -, hH⟩ := key.exists_invertibleTransformation
  exact ⟨H, H₀, H₁, hH⟩

end SatakeTheory

end
