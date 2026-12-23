import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeIdeal
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeSandwich
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.DividedIdempotent
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Powers

/-!
# Dots and crossings on parallel strands of one label

The nilHecke facts about the longest word and dot monomials, read as congruences of diagrams on
`m` parallel strands with one signed index.

## Main statements

* `Canon.CategorifiedQuantumGroup.strandLongest_mul_mem`,
  `Canon.CategorifiedQuantumGroup.mul_strandLongest_mem`: normal forms next to the longest word.
* `Canon.CategorifiedQuantumGroup.one_mem_span_strandLongest`: the longest word generates the
  unit ideal among the words.
-/

noncomputable section

namespace Canon

namespace TwoPresentation

open GradedTwoQuiver

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation k L X Γ} {lam : X} {w : List L}

/-- What maps into the image of a span of endomorphisms lies in the span modulo the relations. -/
lemma mem_span_sup_relations_of_toEndRing {G : Set (S.endDiagrams w)} {a : S.endDiagrams w}
    (h : S.toEndRing lam w a ∈ Submodule.span ℤ (S.toEndRing lam w '' G)) :
    (a : S.quiver.DiagramAlgebra k) ∈
      Submodule.span k (Subtype.val '' G) ⊔ S.relations lam w w := by
  have key : ∀ y ∈ Submodule.span ℤ (S.toEndRing lam w '' G), ∃ b : S.endDiagrams w,
      S.toEndRing lam w b = y ∧
        (b : S.quiver.DiagramAlgebra k) ∈ Submodule.span k (Subtype.val '' G) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      exact ⟨b, rfl, Submodule.subset_span ⟨b, hb, rfl⟩⟩
    | zero => exact ⟨0, map_zero _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨b, rfl, hb⟩ := hy
      obtain ⟨c, rfl, hc⟩ := hz
      exact ⟨b + c, map_add _ _ _, add_mem hb hc⟩
    | smul r y _ hy =>
      obtain ⟨b, rfl, hb⟩ := hy
      refine ⟨r • b, map_zsmul _ r b, ?_⟩
      rw [SetLike.val_smul_of_tower]
      exact zsmul_mem hb r
  obtain ⟨b, hb, hbm⟩ := key _ h
  have h' := (toEndRing_eq_iff (S := S)).1 hb.symm
  rw [← sub_add_cancel (a : S.quiver.DiagramAlgebra k) b, add_comm]
  exact Submodule.add_mem_sup hbm h'

end TwoPresentation

/-- A homomorphism carries a monomial in the dots to the monomial in the images. -/
lemma map_dotMonomial {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : ℕ → A) (e : ℕ → ℕ) :
    ∀ m, f (dotMonomial x m e) = dotMonomial (fun i => f (x i)) m e
  | 0 => map_one f
  | m + 1 => by rw [dotMonomial, dotMonomial, map_mul, map_pow, map_dotMonomial f x e m]

/-- A monomial depends on its own dots and exponents only. -/
lemma dotMonomial_ext {A : Type*} [Ring A] {x x' : ℕ → A} {e e' : ℕ → ℕ} :
    ∀ {m : ℕ}, (∀ i < m, x i = x' i) → (∀ i < m, e i = e' i) →
      dotMonomial x m e = dotMonomial x' m e'
  | 0, _, _ => rfl
  | m + 1, hx, he => by
    rw [dotMonomial, dotMonomial, dotMonomial_ext (fun i hi => hx i (by omega))
      (fun i hi => he i (by omega)), hx m (by omega), he m (by omega)]

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam : X} {s : SignedIndex I} {m : ℕ}

variable (R P) in
/-- The crossing at the position `a` of `m` parallel strands as an endomorphism. -/
def strandTau (s : SignedIndex I) (m a : ℕ) : (presentation R P).endDiagrams (List.replicate m s) :=
  ⟨_, strandCrossing_mem s m a⟩

variable (R P) in
/-- The dot at the position `a` of `m` parallel strands as an endomorphism. -/
def strandY (s : SignedIndex I) (m a : ℕ) : (presentation R P).endDiagrams (List.replicate m s) :=
  ⟨_, strandDot_mem s m a⟩

variable (R P) in
/-- The combinations of words in crossings and dots on `m` parallel strands. -/
def strandWords (s : SignedIndex I) (m : ℕ) :
    Subalgebra ℤ ((presentation R P).endDiagrams (List.replicate m s)) :=
  Algebra.adjoin ℤ ({y | ∃ i, i + 1 < m ∧ y = strandTau R P s m i} ∪
    {y | ∃ i < m, y = strandY R P s m i})

variable (R P) in
/-- The longest word on the first `j` of `m` parallel strands. -/
def strandLongest (s : SignedIndex I) (m j : ℕ) :
    (presentation R P).endDiagrams (List.replicate m s) :=
  longestWord (strandTau R P s m) j

variable (R P) in
/-- The staircase monomial on `m` parallel strands. -/
def strandStair (s : SignedIndex I) (m : ℕ) :
    (presentation R P).endDiagrams (List.replicate m s) :=
  staircase (strandY R P s m) m

variable (R P) in
/-- The monomial of exponents `e` in the dots on `m` parallel strands. -/
def strandMonomial (s : SignedIndex I) (m : ℕ) (e : ℕ → ℕ) :
    (presentation R P).endDiagrams (List.replicate m s) :=
  dotMonomial (strandY R P s m) m e

lemma strandTau_mem_strandWords {i : ℕ} (hi : i + 1 < m) :
    strandTau R P s m i ∈ strandWords R P s m :=
  Algebra.subset_adjoin (Or.inl ⟨i, hi, rfl⟩)

lemma strandY_mem_strandWords {i : ℕ} (hi : i < m) :
    strandY R P s m i ∈ strandWords R P s m :=
  Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)

lemma strandLongest_mem_strandWords : ∀ {j : ℕ}, j ≤ m →
    strandLongest R P s m j ∈ strandWords R P s m := by
  intro j hj
  induction j with
  | zero => exact one_mem _
  | succ j ih =>
    refine mul_mem (ih (by omega)) ?_
    have : ∀ l ≤ j, descendingWord (strandTau R P s m) l ∈ strandWords R P s m := fun l hl => by
      induction l with
      | zero => exact one_mem _
      | succ l ihl => exact mul_mem (strandTau_mem_strandWords (by omega)) (ihl (by omega))
    exact this j le_rfl

lemma strandStair_mem_strandWords : strandStair R P s m ∈ strandWords R P s m := by
  have hp : ∀ l ≤ m, initialProduct (strandY R P s m) l ∈ strandWords R P s m := fun l hl => by
    induction l with
    | zero => exact one_mem _
    | succ l ih => exact mul_mem (ih (by omega)) (strandY_mem_strandWords (by omega))
  have : ∀ j ≤ m, staircase (strandY R P s m) j ∈ strandWords R P s m := fun j hj => by
    induction j with
    | zero => exact one_mem _
    | succ j ih => exact mul_mem (hp j (by omega)) (ih (by omega))
  exact this m le_rfl

/-- The idempotent of the divided power is the longest word followed by the staircase. -/
lemma coe_strandLongest_mul_strandStair :
    ((strandLongest R P s m m * strandStair R P s m :
      (presentation R P).endDiagrams (List.replicate m s)) : (quiver R).DiagramAlgebra k) =
      dividedIdempotentDiagram k R s m := by
  show ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
    (strandLongest R P s m m * strandStair R P s m) = _
  simp only [strandLongest, strandStair, map_mul, map_longestWord, map_staircase]
  rfl

variable (R P) in
/-- The images of crossings and dots satisfy the nilHecke relations. -/
lemma nilHeckeRelations_strand (lam : X) (s : SignedIndex I) (m : ℕ) :
    NilHeckeRelations (A := (presentation R P).EndRing lam (List.replicate m s)) m
      (fun a => (presentation R P).toEndRing lam _ (strandTau R P s m a))
      (fun a => (presentation R P).toEndRing lam _ (strandY R P s m a)) :=
  nilHeckeRelations R P lam s m

lemma toEndRing_strandLongest (j : ℕ) :
    (presentation R P).toEndRing lam (List.replicate m s) (strandLongest R P s m j) =
      longestWord (fun a => (presentation R P).toEndRing lam (List.replicate m s) (strandTau R P s
        m a)) j :=
  map_longestWord _ _ _

lemma toEndRing_strandMonomial (e : ℕ → ℕ) :
    (presentation R P).toEndRing lam (List.replicate m s) (strandMonomial R P s m e) =
      dotMonomial (fun a => (presentation R P).toEndRing lam (List.replicate m s) (strandY R P s m
        a)) m e :=
  map_dotMonomial _ _ _ _

lemma toEndRing_mem_adjoin {p : (presentation R P).endDiagrams (List.replicate m s)}
    (hp : p ∈ strandWords R P s m) :
    (presentation R P).toEndRing lam (List.replicate m s) p ∈ Algebra.adjoin ℤ
      ({y | ∃ i, i + 1 < m ∧ y = (presentation R P).toEndRing lam (List.replicate m s) (strandTau
        R P s m i)} ∪
        {y | ∃ i < m, y = (presentation R P).toEndRing lam (List.replicate m s) (strandY R P s m
          i)}) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    refine Algebra.subset_adjoin ?_
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  | algebraMap r => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

variable (R P) in
/-- The longest word times a word is a combination of longest words times monomials. -/
lemma strandLongest_mul_mem (lam : X) {p : (presentation R P).endDiagrams (List.replicate m s)}
    (hp : p ∈ strandWords R P s m) :
    ((strandLongest R P s m m * p : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) ∈
      Submodule.span k (Subtype.val ''
          Set.range fun e => strandLongest R P s m m * strandMonomial R P s m e) ⊔
        (presentation R P).relations lam (List.replicate m s) (List.replicate m s) := by
  refine mem_span_sup_relations_of_toEndRing ?_
  rw [map_mul, toEndRing_strandLongest, ← Set.range_comp]
  simp only [Function.comp_def, map_mul, strandLongest, strandMonomial, map_longestWord,
    map_dotMonomial]
  exact (nilHeckeRelations_strand R P lam s m).longestWord_mul_mem_dotSpan
    (toEndRing_mem_adjoin hp)

variable (R P) in
/-- A word times the longest word is a combination of monomials times longest words. -/
lemma mul_strandLongest_mem (lam : X) {p : (presentation R P).endDiagrams (List.replicate m s)}
    (hp : p ∈ strandWords R P s m) :
    ((p * strandLongest R P s m m : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) ∈
      Submodule.span k (Subtype.val ''
          Set.range fun e => strandMonomial R P s m e * strandLongest R P s m m) ⊔
        (presentation R P).relations lam (List.replicate m s) (List.replicate m s) := by
  refine mem_span_sup_relations_of_toEndRing ?_
  rw [map_mul, toEndRing_strandLongest, ← Set.range_comp]
  simp only [Function.comp_def, map_mul, strandLongest, strandMonomial, map_longestWord,
    map_dotMonomial]
  exact (nilHeckeRelations_strand R P lam s m).mul_longestWord_mem_dotSpan
    (toEndRing_mem_adjoin hp)

variable (R P) in
/-- The longest word generates the unit ideal among the words, through its idempotent. -/
lemma one_mem_span_strandLongest (lam : X) (s : SignedIndex I) (m : ℕ) :
    (1 : (quiver R).DiagramAlgebra k) ∈
      Submodule.span k (Subtype.val ''
          {z | ∃ u ∈ strandWords R P s m, ∃ v ∈ strandWords R P s m,
            z = u * (strandLongest R P s m m * strandStair R P s m) * v}) ⊔
        (presentation R P).relations lam (List.replicate m s) (List.replicate m s) := by
  classical
  set W := strandWords R P s m
  set φ := (presentation R P).toEndRing lam (List.replicate m s) with hφ
  set G : Set ((presentation R P).endDiagrams (List.replicate m s)) :=
    {z | ∃ u ∈ W, ∃ v ∈ W, z = u * (strandLongest R P s m m * strandStair R P s m) * v} with hG
  refine mem_span_sup_relations_of_toEndRing (a := 1) ?_
  -- The images of words form a ring in which the longest word generates the unit ideal.
  let A := W.toSubring.map φ
  let t : ℕ → A := fun i => if hi : i + 1 < m then
    ⟨φ (strandTau R P s m i), strandTau R P s m i, strandTau_mem_strandWords hi, rfl⟩ else 0
  let y : ℕ → A := fun i => if hi : i < m then
    ⟨φ (strandY R P s m i), strandY R P s m i, strandY_mem_strandWords hi, rfl⟩ else 0
  have h := nilHeckeRelations_strand R P lam s m
  have ht : ∀ i, i + 1 < m → (t i : (presentation R P).EndRing lam _) =
      φ (strandTau R P s m i) := fun i hi => by simp [t, hi]
  have hy : ∀ i, i < m → (y i : (presentation R P).EndRing lam _) =
      φ (strandY R P s m i) := fun i hi => by simp [y, hi]
  have hA : NilHeckeRelations m t y := by
    constructor <;> intros <;> refine Subtype.ext ?_
    case sq i hi => simpa [ht i hi] using h.sq i hi
    case braid i hi => simpa [ht i (by omega), ht (i + 1) hi] using h.braid i hi
    case far i j hij hj => simpa [ht i (by omega), ht j hj] using (h.far i j hij hj).eq
    case dots i j hi hj => simpa [hy i hi, hy j hj] using (h.dots i j hi hj).eq
    case dot_far i j hi hj hne hne' =>
      simpa [ht i hi, hy j hj] using (h.dot_far i j hi hj hne hne').eq
    case dot_cross i hi =>
      simpa [ht i hi, hy i (by omega), hy (i + 1) hi] using h.dot_cross i hi
    case cross_dot i hi =>
      simpa [ht i hi, hy i (by omega), hy (i + 1) hi] using h.cross_dot i hi
  let S : AddSubgroup A :=
    ((Submodule.span ℤ (φ '' G)).toAddSubgroup).comap A.subtype.toAddMonoidHom
  have hmul : ∀ c : A, ∀ z ∈ Submodule.span ℤ (φ '' G),
      (c : (presentation R P).EndRing lam _) * z ∈ Submodule.span ℤ (φ '' G) ∧
        z * c ∈ Submodule.span ℤ (φ '' G) := by
    rintro ⟨c, q, hq, rfl⟩ z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩ := hz
      refine ⟨Submodule.subset_span ⟨_, ⟨q * u, mul_mem hq hu, v, hv, rfl⟩, ?_⟩,
        Submodule.subset_span ⟨_, ⟨u, hu, v * q, mul_mem hv hq, rfl⟩, ?_⟩⟩ <;>
      simp only [map_mul, mul_assoc]
    | zero => simp
    | add a b _ _ ha hb => simp only [mul_add, add_mul]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2
      hb.2⟩
    | smul r a _ ha =>
      rw [mul_smul_comm, smul_mul_assoc]
      exact ⟨Submodule.smul_mem _ r ha.1, Submodule.smul_mem _ r ha.2⟩
  have hL : longestWord t m ∈ S := by
    show A.subtype (longestWord t m) ∈ Submodule.span ℤ (φ '' G)
    rw [map_longestWord, longestWord_congr (g := fun i => φ (strandTau R P s m i)) fun i hi => by
      simp [ht i hi]]
    refine Submodule.subset_span ⟨_, ⟨1, one_mem _, _, strandLongest_mem_strandWords le_rfl, rfl⟩,
      ?_⟩
    simp only [one_mul, map_mul, strandStair, map_staircase]
    rw [toEndRing_strandLongest]
    exact h.longestWord_staircase_longestWord
  have h1 := hA.one_mem_of_longestWord_mem S (fun a b hb => (hmul a _ hb).1)
    (fun b hb a => (hmul a _ hb).2) hL
  simpa [S] using h1

variable (R P) in
/-- Monomials of degree at most that of the staircase between two longest words. -/
lemma exists_strandSandwich (lam : X) (s : SignedIndex I) (m : ℕ) (e : ℕ → ℕ)
    (he : ∑ j ∈ Finset.range m, e j ≤ m.choose 2) :
    ∃ c : ℤ, (presentation R P).Congr lam (List.replicate m s) (List.replicate m s)
        ((strandLongest R P s m m * strandMonomial R P s m e * strandLongest R P s m m :
            (presentation R P).endDiagrams (List.replicate m s)) : (quiver R).DiagramAlgebra k)
        ((c • strandLongest R P s m m : (presentation R P).endDiagrams (List.replicate m s)) :
            (quiver R).DiagramAlgebra k) ∧
      (∑ j ∈ Finset.range m, e j < m.choose 2 → c = 0) := by
  obtain ⟨c, hc, hc0⟩ :=
    (nilHeckeRelations_strand R P lam s m).longestWord_dotMonomial_longestWord e he
  refine ⟨c, (toEndRing_eq_iff (S := presentation R P)).1 ?_, hc0⟩
  rw [map_mul, map_mul, map_zsmul, toEndRing_strandLongest, toEndRing_strandMonomial]
  exact hc

variable (R P) in
/-- Monomials of low degree vanish between longest words on `m + 1` strands and on `m` of them,
the first or the last `m`, in either order. -/
lemma strandSandwich_succ (lam : X) (s : SignedIndex I) (m : ℕ) (e : ℕ → ℕ) :
    let L := strandLongest R P s (m + 1) (m + 1)
    let M := strandMonomial R P s (m + 1) e
    let first := strandLongest R P s (m + 1) m
    let last := longestWord (fun p => strandTau R P s (m + 1) (p + 1)) m
    let Z := fun a : (presentation R P).endDiagrams (List.replicate (m + 1) s) =>
      (presentation R P).Congr lam (List.replicate (m + 1) s) (List.replicate (m + 1) s)
        (a : (quiver R).DiagramAlgebra k) 0
    (∑ j ∈ Finset.range m, e j < m.choose 2 → Z (L * M * first) ∧ Z (first * M * L)) ∧
      (∑ j ∈ Finset.range m, e (j + 1) < m.choose 2 → Z (L * M * last) ∧ Z (last * M * L)) := by
  intro L M first last Z
  have h := nilHeckeRelations_strand R P lam s (m + 1)
  have hZ : ∀ a, (presentation R P).toEndRing lam (List.replicate (m + 1) s) a = 0 → Z a := fun a
    ha =>
    (toEndRing_eq_iff (S := presentation R P) (b := 0)).1 (ha.trans (map_zero _).symm)
  refine ⟨fun he => ⟨hZ _ ?_, hZ _ ?_⟩, fun he => ⟨hZ _ ?_, hZ _ ?_⟩⟩ <;>
    simp only [L, M, first, last, map_mul, strandLongest, strandMonomial, map_dotMonomial,
      map_longestWord]
  · exact h.longestWord_succ_dotMonomial_longestWord e he
  · exact h.longestWord_dotMonomial_longestWord_succ e he
  · exact h.longestWord_succ_dotMonomial_longestWord_shift e he
  · exact h.longestWord_shift_dotMonomial_longestWord_succ e he

/-- The longest word is homogeneous. -/
lemma strandLongest_mem_homogeneous (j : ℕ) :
    ((strandLongest R P s m j : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
      (List.replicate m s) (-D.dot s.index s.index * j.choose 2) := by
  have := longestWord_mem_homogeneousDiagrams (R := R) (lam := lam) (t := strandCrossing k R s m)
    (δ := D.dot s.index s.index)
    (fun a => strandCrossing_mem_homogeneousDiagrams (k := k) lam s m a) j
  show ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
    (longestWord (strandTau R P s m) j) ∈ _
  rw [map_longestWord]
  exact this

/-- The staircase is homogeneous. -/
lemma strandStair_mem_homogeneous :
    ((strandStair R P s m : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
      (List.replicate m s) (D.dot s.index s.index * m.choose 2) := by
  have := staircase_mem_homogeneousDiagrams (R := R) (lam := lam) (x := strandDot k R s m)
    (δ := D.dot s.index s.index)
    (fun a => strandDot_mem_homogeneousDiagrams (k := k) lam s m a) m
  show ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
    (staircase (strandY R P s m) m) ∈ _
  rw [map_staircase]
  exact this

/-- A monomial in the dots is homogeneous. -/
lemma strandMonomial_mem_homogeneous (e : ℕ → ℕ) :
    ((strandMonomial R P s m e : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
      (List.replicate m s) (D.dot s.index s.index * ∑ j ∈ Finset.range m, e j) := by
  show ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
    (dotMonomial (strandY R P s m) m e) ∈ _
  rw [map_dotMonomial]
  have : ∀ j ≤ m, dotMonomial (fun i => strandDot k R s m i) j e ∈
      (quiver R).homogeneousDiagrams k lam (List.replicate m s) (List.replicate m s)
        (D.dot s.index s.index * ∑ i ∈ Finset.range j, e i) := fun j hj => by
    induction j with
    | zero => simpa [dotMonomial] using one_mem_homogeneousDiagrams (Q := quiver R) lam _
    | succ j ih =>
      refine mul_mem_homogeneousDiagrams (ih (by omega))
        (pow_mem_homogeneousDiagrams
          (strandDot_mem_homogeneousDiagrams (k := k) lam s m j) (e j)) ?_
      rw [Finset.sum_range_succ]
      push_cast
      ring
  exact this m le_rfl

end CategorifiedQuantumGroup

end Canon

end
