import Canon.Lemmas.StateSum.Functional
import Canon.Lemmas.StateSum.TwoThree
import Mathlib.LinearAlgebra.Trace

/-!
# The identity of the move from one tetrahedron to four

For the label model of a linear monoidal category with a family `tr` of linear forms on
endomorphisms (`StateSum.categoryLabelModel`), this file derives the identity
`StateSum.IsOneFour` of the scalar weights from the identity of the two-to-three move, when the
labelling objects have only scalar endomorphisms with non-zero trace of the identity.

* `StateSum.sum_oneFour_eq_at`: at the level of scalar weights, the identity of the move
  from two tetrahedra to three sums the left side of `IsOneFour` over the new edge `(13)` and
  the three triangles through it.
* `TensorNetwork.IsDualPair.sum_pairing_eq_finrank`: the pairings of the members of a dual pair
  add up to the dimension.
* `StateSum.sum_posWeight_mul_negWeight`: the orthogonality relation for the weights of the
  positive and the negative tetrahedron `(0124)`, from the completeness relation and the bubble
  identity.
* `StateSum.categoryLabelModel_oneFour_at`: the identity at one position, with the new labels
  running over finite sets.
* `StateSum.categoryLabelModel_isOneFour`: the identity `IsOneFour`.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u v w u₁ v₁

namespace TensorNetwork

/-- The sum of the pairings of the members of a dual pair of families is the dimension of the
space of vectors. -/
theorem IsDualPair.sum_pairing_eq_finrank {k : Type*} [Field k] {X Y : Type*} [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] {ι : Type*} [Fintype ι] {p : X →ₗ[k] Y →ₗ[k] k}
    {b : ι → X} {b' : ι → Y} (h : IsDualPair p b b') :
    ∑ i, p (b i) (b' i) = (Module.finrank k X : k) := by
  have hfin : Module.Finite k X := by
    refine Module.Finite.of_surjective (Fintype.linearCombination k b) fun x => ?_
    refine ⟨fun i => p x (b' i), ?_⟩
    rw [Fintype.linearCombination_apply]
    exact h.1 x
  have hid : (LinearMap.id : X →ₗ[k] X) = ∑ i, (p.flip (b' i)).smulRight (b i) := by
    ext x
    rw [LinearMap.id_apply, LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, LinearMap.flip_apply]
    exact (h.1 x).symm
  rw [← LinearMap.trace_id k X, hid, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_smulRight, LinearMap.flip_apply]

end TensorNetwork

namespace StateSum

section Scalar

variable {k : Type*} [Field k] {J I₀ : Type*} [Fintype I₀]

/-- A sum over one label and six states, rearranged: the second, fourth and sixth variables are
summed first, then the first, fifth, third and seventh. -/
theorem sum_comm_seven (A : Finset J) (f : J → I₀ → I₀ → I₀ → I₀ → I₀ → I₀ → k) :
    ∑ a ∈ A, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, f a b c d e g h =
      ∑ b, ∑ d, ∑ g, ∑ a ∈ A, ∑ e, ∑ c, ∑ h, f a b c d e g h := by
  simp only [← Finset.sum_coe_sort A]
  have h1 : ∑ a : A, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, f a b c d e g h =
      ∑ p : A × I₀ × I₀ × I₀ × I₀ × I₀ × I₀,
        f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ d, ∑ g, ∑ a : A, ∑ e, ∑ c, ∑ h, f a b c d e g h =
      ∑ q : I₀ × I₀ × I₀ × A × I₀ × I₀ × I₀,
        f q.2.2.2.1 q.1 q.2.2.2.2.2.1 q.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.1, p.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2),
      fun q => (q.2.2.2.1, q.1, q.2.2.2.2.2.1, q.2.1, q.2.2.2.2.1, q.2.2.1, q.2.2.2.2.2.2),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

/-- The left side of the identity of the move from one tetrahedron to four, with the new labels
running over finite sets, summed over the label of the edge `(13)` and the states of the triangles
`(013)`, `(123)`, `(134)`, by the identity of the move from two tetrahedra to three at these
labels. -/
theorem sum_oneFour_eq_at {d : J → k} {gp : TetWeights k J I₀} (gn : TetWeights k J I₀)
    (A01 A12 A13 A14 : Finset J) {e02 e03 e04 e23 e24 e34 : J} {s023 s024 s034 s234 : I₀}
    (h : ∀ e01 ∈ A01, ∀ e12 ∈ A12, ∀ e14 ∈ A14, ∀ s012 s014 s124 : I₀,
      ∑ m, gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 *
          gp e01 e02 e12 e24 e14 e04 s124 m s014 s012 =
        ∑ e13 ∈ A13, d e13 * ∑ p, ∑ q, ∑ r, gp e01 e02 e12 e23 e13 e03 p s023 q s012 *
          gp e01 e03 e13 e34 e14 e04 r s034 s014 q * gp e12 e13 e23 e34 e24 e14 s234 r s124 p) :
    ∑ e01 ∈ A01, ∑ e12 ∈ A12, ∑ e13 ∈ A13, ∑ e14 ∈ A14, d e01 * d e12 * d e13 * d e14 *
        ∑ s012, ∑ s013, ∑ s014, ∑ s123, ∑ s124, ∑ s134,
          gp e01 e02 e12 e23 e13 e03 s123 s023 s013 s012 *
          gp e01 e03 e13 e34 e14 e04 s134 s034 s014 s013 *
          gp e12 e13 e23 e34 e24 e14 s234 s134 s124 s123 *
          gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      ∑ e01 ∈ A01, ∑ e12 ∈ A12, ∑ e14 ∈ A14, d e01 * d e12 * d e14 * ∑ s012, ∑ s014, ∑ s124,
        (∑ m, gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 *
          gp e01 e02 e12 e24 e14 e04 s124 m s014 s012) *
        gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 := by
  refine Finset.sum_congr rfl fun e01 h01 => Finset.sum_congr rfl fun e12 h12 => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e14 h14 => ?_
  simp only [h e01 h01 e12 h12 e14 h14]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm_seven]
  refine Finset.sum_congr rfl fun s012 _ => Finset.sum_congr rfl fun s014 _ =>
    Finset.sum_congr rfl fun s124 _ => Finset.sum_congr rfl fun e13 _ =>
    Finset.sum_congr rfl fun s123 _ => Finset.sum_congr rfl fun s013 _ =>
    Finset.sum_congr rfl fun s134 _ => ?_
  ring

end Scalar


variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An endomorphism of an object whose endomorphisms are scalars is its trace divided by the
trace of the identity, times the identity. -/
theorem tr_id_smul_eq_tr_smul_id {X : C} (hX : ∀ g : X ⟶ X, ∃ a : k, a • 𝟙 X = g) (g : X ⟶ X) :
    tr X (𝟙 X) • g = tr X g • 𝟙 X := by
  obtain ⟨a, rfl⟩ := hX g
  rw [map_smul, smul_eq_mul, smul_smul, mul_comm]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- For a dual pair of families of the trace pairing between an object `X` whose endomorphisms
are scalars and an object `Y`, the sum of the composites `X ⟶ Y ⟶ X` of its members is the
dimension of the space of morphisms divided by the trace of the identity of `X`, times the
identity. -/
theorem tr_id_smul_sum_comp {X Y : C} (hX : ∀ g : X ⟶ X, ∃ a : k, a • 𝟙 X = g) {ι : Type*}
    [Fintype ι] {b : ι → (X ⟶ Y)} {b' : ι → (Y ⟶ X)}
    (h : IsDualPair (tracePairing tr X Y) b b') :
    tr X (𝟙 X) • ∑ i, b i ≫ b' i = (Module.finrank k (X ⟶ Y) : k) • 𝟙 X := by
  rw [tr_id_smul_eq_tr_smul_id tr hX, map_sum, ← h.sum_pairing_eq_finrank]
  rfl

variable {J : Type v} [Fintype J] {I₀ : Type w} [Fintype I₀] (S : J → C)
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype J] in
/-- Summing over the state of the triangle `(014)`: the product of the weights of the positive
and of the negative tetrahedron `(0124)` becomes one trace. -/
theorem sum_posWeight_mul_negWeight_face
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (e01 e02 e04 e12 e14 e24 : J) (x : S e04 ⟶ S e24 ⊗ S e02) (y : S e24 ⊗ S e02 ⟶ S e04)
    (δ : S e02 ⟶ S e12 ⊗ S e01) (δ' : S e12 ⊗ S e01 ⟶ S e02) (φ : S e24 ⊗ S e12 ⟶ S e14)
    (φ' : S e14 ⟶ S e24 ⊗ S e12) :
    ∑ s014, posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) x δ φ
        (B' e14 e04 e01 s014) *
      negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) φ' (B e14 e04 e01 s014) y δ' =
    tr (S e04) (x ≫ S e24 ◁ δ ≫ (α_ (S e24) (S e12) (S e01)).inv ≫ (φ ≫ φ') ▷ S e01 ≫
      (α_ (S e24) (S e12) (S e01)).hom ≫ S e24 ◁ δ' ≫ y) := by
  have h := sum_tr_comp_mul_tr_comp tr (hB e14 e04 e01)
    (x ≫ S e24 ◁ δ ≫ (α_ (S e24) (S e12) (S e01)).inv ≫ φ ▷ S e01)
    (φ' ▷ S e01 ≫ (α_ (S e24) (S e12) (S e01)).hom ≫ S e24 ◁ δ' ≫ y)
  simp only [Category.assoc] at h
  simp only [posWeight, negWeight, MonoidalCategory.comp_whiskerRight, Category.assoc]
  exact h

omit [Fintype J] in
/-- Summing over the label of the edge `(14)` and the state of the triangle `(124)`: by the
completeness relation the two morphisms of that triangle cancel. -/
theorem sum_tr_whiskerRight_of_complete
    (A : Finset J) (e01 e02 e04 e12 e24 : J)
    (hcompl : ∑ q ∈ A, tr (S q) (𝟙 (S q)) • ∑ i, B' e24 q e12 i ≫ B e24 q e12 i =
      𝟙 (S e24 ⊗ S e12)) (x : S e04 ⟶ S e24 ⊗ S e02) (y : S e24 ⊗ S e02 ⟶ S e04)
    (δ : S e02 ⟶ S e12 ⊗ S e01) (δ' : S e12 ⊗ S e01 ⟶ S e02) :
    ∑ e14 ∈ A, tr (S e14) (𝟙 (S e14)) * ∑ s124, tr (S e04) (x ≫ S e24 ◁ δ ≫
        (α_ (S e24) (S e12) (S e01)).inv ≫ (B' e24 e14 e12 s124 ≫ B e24 e14 e12 s124) ▷ S e01 ≫
        (α_ (S e24) (S e12) (S e01)).hom ≫ S e24 ◁ δ' ≫ y) =
      tr (S e04) (x ≫ S e24 ◁ (δ ≫ δ') ≫ y) := by
  have key : x ≫ S e24 ◁ (δ ≫ δ') ≫ y = x ≫ S e24 ◁ δ ≫ (α_ (S e24) (S e12) (S e01)).inv ≫
      (𝟙 (S e24 ⊗ S e12)) ▷ S e01 ≫ (α_ (S e24) (S e12) (S e01)).hom ≫ S e24 ◁ δ' ≫ y := by
    simp
  rw [key, ← hcompl]
  simp only [CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum,
    map_smul, smul_eq_mul, Finset.smul_sum, Finset.mul_sum]

omit [Fintype J] in
/-- Summing over the state of the triangle `(012)`: the two morphisms of that triangle compose
to a multiple of the identity of the object on the edge `(02)`. -/
theorem tr_id_mul_sum_tr_whiskerLeft (hS : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (e01 e02 e04 e12 e24 : J) (x : S e04 ⟶ S e24 ⊗ S e02) (y : S e24 ⊗ S e02 ⟶ S e04) :
    tr (S e02) (𝟙 (S e02)) * ∑ s012, tr (S e04)
        (x ≫ S e24 ◁ (B e12 e02 e01 s012 ≫ B' e12 e02 e01 s012) ≫ y) =
      (Module.finrank k (S e02 ⟶ S e12 ⊗ S e01) : k) * tr (S e04) (x ≫ y) := by
  have h := tr_id_smul_sum_comp tr (hS e02) (hB e12 e02 e01)
  have h' : (Module.finrank k (S e02 ⟶ S e12 ⊗ S e01) : k) * tr (S e04) (x ≫ y) =
      tr (S e04) (x ≫ S e24 ◁ ((Module.finrank k (S e02 ⟶ S e12 ⊗ S e01) : k) • 𝟙 (S e02)) ≫
        y) := by
    simp
  rw [h', ← h]
  simp only [MonoidalLinear.whiskerLeft_smul, CategoryTheory.whiskerLeft_sum,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum,
    map_smul, smul_eq_mul, Finset.mul_sum]

omit [Fintype J] in
/-- The orthogonality relation, with the labels running over finite sets, behind the move that
replaces one tetrahedron by four: the sum over the labels of the edges `(01)`, `(12)`, `(14)` and
the states of the triangles `(012)`, `(014)`, `(124)` of the product of the weights of the
positive and of the negative tetrahedron `(0124)`, with a vector and a covector inserted at the
triangle `(024)`, is the trace pairing of the vector and the covector times the sum of the
squares of the weights of the labels of the edge `(12)`. -/
theorem sum_posWeight_mul_negWeight_at (hS : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (A01 A12 A14 : Finset J) {e02 e04 e24 : J} (hd : tr (S e02) (𝟙 (S e02)) ≠ 0)
    (hbub : ∀ c ∈ A12, ∑ a ∈ A01,
      tr (S a) (𝟙 (S a)) * (Module.finrank k (S e02 ⟶ S c ⊗ S a) : k) =
        tr (S c) (𝟙 (S c)) * tr (S e02) (𝟙 (S e02)))
    (hcompl : ∀ c ∈ A12, ∑ q ∈ A14, tr (S q) (𝟙 (S q)) • ∑ i, B' e24 q c i ≫ B e24 q c i =
      𝟙 (S e24 ⊗ S c))
    (x : S e04 ⟶ S e24 ⊗ S e02) (y : S e24 ⊗ S e02 ⟶ S e04) :
    ∑ e01 ∈ A01, ∑ e12 ∈ A12, ∑ e14 ∈ A14, tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) *
        tr (S e14) (𝟙 (S e14)) * ∑ s012, ∑ s014, ∑ s124,
          posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) x (B e12 e02 e01 s012)
            (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) *
          negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e14 e12 s124)
            (B e14 e04 e01 s014) y (B' e12 e02 e01 s012) =
      (∑ j ∈ A12, tr (S j) (𝟙 (S j)) ^ 2) * tr (S e04) (x ≫ y) := by
  have step : ∀ e01 : J, ∀ e12 ∈ A12, ∑ e14 ∈ A14, tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) *
        tr (S e14) (𝟙 (S e14)) * ∑ s012, ∑ s014, ∑ s124,
          posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) x (B e12 e02 e01 s012)
            (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) *
          negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e14 e12 s124)
            (B e14 e04 e01 s014) y (B' e12 e02 e01 s012) =
      tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) * ∑ s012, tr (S e04)
        (x ≫ S e24 ◁ (B e12 e02 e01 s012 ≫ B' e12 e02 e01 s012) ≫ y) := by
    intro e01 e12 h12
    have h1 : ∀ (e14 : J) (s012 : I₀), ∑ s014, ∑ s124,
          posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) x (B e12 e02 e01 s012)
            (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) *
          negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e14 e12 s124)
            (B e14 e04 e01 s014) y (B' e12 e02 e01 s012) =
        ∑ s124, tr (S e04) (x ≫ S e24 ◁ B e12 e02 e01 s012 ≫
          (α_ (S e24) (S e12) (S e01)).inv ≫
          (B' e24 e14 e12 s124 ≫ B e24 e14 e12 s124) ▷ S e01 ≫
          (α_ (S e24) (S e12) (S e01)).hom ≫ S e24 ◁ B' e12 e02 e01 s012 ≫ y) := by
      intro e14 s012
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s124 _ =>
        sum_posWeight_mul_negWeight_face tr S B B' hB e01 e02 e04 e12 e14 e24 x y _ _ _ _
    calc _ = ∑ e14 ∈ A14, tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) * ∑ s012,
          tr (S e14) (𝟙 (S e14)) * ∑ s124, tr (S e04) (x ≫ S e24 ◁ B e12 e02 e01 s012 ≫
          (α_ (S e24) (S e12) (S e01)).inv ≫
          (B' e24 e14 e12 s124 ≫ B e24 e14 e12 s124) ▷ S e01 ≫
          (α_ (S e24) (S e12) (S e01)).hom ≫ S e24 ◁ B' e12 e02 e01 s012 ≫ y) := by
          refine Finset.sum_congr rfl fun e14 _ => ?_
          rw [mul_assoc, Finset.mul_sum]
          simp only [h1]
      _ = tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) * ∑ s012, ∑ e14 ∈ A14,
          tr (S e14) (𝟙 (S e14)) * ∑ s124, tr (S e04) (x ≫ S e24 ◁ B e12 e02 e01 s012 ≫
          (α_ (S e24) (S e12) (S e01)).inv ≫
          (B' e24 e14 e12 s124 ≫ B e24 e14 e12 s124) ▷ S e01 ≫
          (α_ (S e24) (S e12) (S e01)).hom ≫ S e24 ◁ B' e12 e02 e01 s012 ≫ y) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun s012 _ =>
            sum_tr_whiskerRight_of_complete tr S B B' A14 e01 e02 e04 e12 e24 (hcompl e12 h12) x y
              _ _
  have h3 : ∀ e01 e12 : J, tr (S e02) (𝟙 (S e02)) * (tr (S e01) (𝟙 (S e01)) *
      tr (S e12) (𝟙 (S e12)) * ∑ s012, tr (S e04)
        (x ≫ S e24 ◁ (B e12 e02 e01 s012 ≫ B' e12 e02 e01 s012) ≫ y)) =
      tr (S e12) (𝟙 (S e12)) * (tr (S e01) (𝟙 (S e01)) *
        (Module.finrank k (S e02 ⟶ S e12 ⊗ S e01) : k)) * tr (S e04) (x ≫ y) := by
    intro e01 e12
    have h := tr_id_mul_sum_tr_whiskerLeft tr S B B' hS hB e01 e02 e04 e12 e24 x y
    calc _ = tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) *
          (tr (S e02) (𝟙 (S e02)) * ∑ s012, tr (S e04)
            (x ≫ S e24 ◁ (B e12 e02 e01 s012 ≫ B' e12 e02 e01 s012) ≫ y)) := by ring
      _ = _ := by rw [h]; ring
  have h2 : tr (S e02) (𝟙 (S e02)) * ∑ e01 ∈ A01, ∑ e12 ∈ A12, tr (S e01) (𝟙 (S e01)) *
      tr (S e12) (𝟙 (S e12)) * ∑ s012, tr (S e04)
        (x ≫ S e24 ◁ (B e12 e02 e01 s012 ≫ B' e12 e02 e01 s012) ≫ y) =
      tr (S e02) (𝟙 (S e02)) * ((∑ j ∈ A12, tr (S j) (𝟙 (S j)) ^ 2) * tr (S e04) (x ≫ y)) := by
    calc _ = ∑ e01 ∈ A01, ∑ e12 ∈ A12, tr (S e12) (𝟙 (S e12)) * (tr (S e01) (𝟙 (S e01)) *
          (Module.finrank k (S e02 ⟶ S e12 ⊗ S e01) : k)) * tr (S e04) (x ≫ y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e01 _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e12 _ => h3 e01 e12
      _ = ∑ e12 ∈ A12, ∑ e01 ∈ A01, tr (S e12) (𝟙 (S e12)) * (tr (S e01) (𝟙 (S e01)) *
          (Module.finrank k (S e02 ⟶ S e12 ⊗ S e01) : k)) * tr (S e04) (x ≫ y) :=
          Finset.sum_comm
      _ = ∑ e12 ∈ A12, tr (S e12) (𝟙 (S e12)) * (tr (S e12) (𝟙 (S e12)) * tr (S e02) (𝟙 (S e02))) *
          tr (S e04) (x ≫ y) := by
          refine Finset.sum_congr rfl fun e12 h12 => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hbub e12 h12]
      _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h4 := mul_left_cancel₀ hd h2
  rw [← h4]
  exact Finset.sum_congr rfl fun e01 _ => Finset.sum_congr rfl fun e12 h12 => step e01 e12 h12

/-- The orthogonality relation behind the move that replaces one tetrahedron by four: the sum
over the labels of the edges `(01)`, `(12)`, `(14)` and the states of the triangles `(012)`,
`(014)`, `(124)` of the product of the weights of the positive and of the negative tetrahedron
`(0124)`, with a vector and a covector inserted at the triangle `(024)`, is the trace pairing of
the vector and the covector times the sum of the squares of the weights of the labels. -/
theorem sum_posWeight_mul_negWeight (hS : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (hd : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
    (hbub : ∀ b c, ∑ a, tr (S a) (𝟙 (S a)) * (Module.finrank k (S b ⟶ S c ⊗ S a) : k) =
      tr (S c) (𝟙 (S c)) * tr (S b) (𝟙 (S b)))
    (hcompl : ∀ p r : J, ∑ q, tr (S q) (𝟙 (S q)) • ∑ i, B' p q r i ≫ B p q r i = 𝟙 (S p ⊗ S r))
    (e02 e04 e24 : J) (x : S e04 ⟶ S e24 ⊗ S e02) (y : S e24 ⊗ S e02 ⟶ S e04) :
    ∑ e01, ∑ e12, ∑ e14, tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) *
        tr (S e14) (𝟙 (S e14)) * ∑ s012, ∑ s014, ∑ s124,
          posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) x (B e12 e02 e01 s012)
            (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) *
          negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e14 e12 s124)
            (B e14 e04 e01 s014) y (B' e12 e02 e01 s012) =
      (∑ j, tr (S j) (𝟙 (S j)) ^ 2) * tr (S e04) (x ≫ y) :=
  sum_posWeight_mul_negWeight_at tr S B B' hS hB Finset.univ Finset.univ Finset.univ (hd e02)
    (fun c _ => hbub e02 c) (fun c _ => hcompl e24 c) x y

omit [Fintype J] in
/-- The identity of the move that replaces one tetrahedron by four at one position: the labels
of the six old edges are given and those of the four new edges run over finite sets, for which
the bubble identity at `e02` and the completeness relations on `S e23 ⊗ S c` and `S e24 ⊗ S c`
hold.  The factor is the sum of the squared traces of identities over the labels of the edge
`(12)`. -/
theorem categoryLabelModel_oneFour_at (hS : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (A01 A12 A13 A14 : Finset J) {e02 e03 e04 e23 e24 e34 : J}
    (hd : tr (S e02) (𝟙 (S e02)) ≠ 0)
    (hbub : ∀ c ∈ A12, ∑ a ∈ A01,
      tr (S a) (𝟙 (S a)) * (Module.finrank k (S e02 ⟶ S c ⊗ S a) : k) =
        tr (S c) (𝟙 (S c)) * tr (S e02) (𝟙 (S e02)))
    (hcompl13 : ∀ c ∈ A12, ∑ q ∈ A13, tr (S q) (𝟙 (S q)) • ∑ i, B' e23 q c i ≫ B e23 q c i =
      𝟙 (S e23 ⊗ S c))
    (hcompl14 : ∀ c ∈ A12, ∑ q ∈ A14, tr (S q) (𝟙 (S q)) • ∑ i, B' e24 q c i ≫ B e24 q c i =
      𝟙 (S e24 ⊗ S c))
    (s023 s024 s034 s234 : I₀) :
    let M := categoryLabelModel tr S B B' hB
    ∑ e01 ∈ A01, ∑ e12 ∈ A12, ∑ e13 ∈ A13, ∑ e14 ∈ A14, M.d e01 * M.d e12 * M.d e13 * M.d e14 *
        ∑ s012, ∑ s013, ∑ s014, ∑ s123, ∑ s124, ∑ s134,
          M.gp e01 e02 e12 e23 e13 e03 s123 s023 s013 s012 *
          M.gp e01 e03 e13 e34 e14 e04 s134 s034 s014 s013 *
          M.gp e12 e13 e23 e34 e24 e14 s234 s134 s124 s123 *
          M.gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      (∑ j ∈ A12, M.d j ^ 2) * M.gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 := by
  dsimp only
  rw [sum_oneFour_eq_at _ A01 A12 A13 A14 fun e01 _ e12 h12 e14 _ s012 s014 s124 =>
    categoryLabelModel_twoThree_at tr B B' hB A13 (hcompl13 e12 h12) s012 s014 s023 s034 s124 s234]
  have hx : ∀ (e01 e12 e14 : J) (s012 s014 s124 : I₀),
      (∑ m, (categoryLabelModel tr S B B' hB).gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 *
          (categoryLabelModel tr S B B' hB).gp e01 e02 e12 e24 e14 e04 s124 m s014 s012) *
        (categoryLabelModel tr S B B' hB).gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04)
          (∑ m, (categoryLabelModel tr S B B' hB).gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 •
            B e24 e04 e02 m)
          (B e12 e02 e01 s012) (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) *
        negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e14 e12 s124)
          (B e14 e04 e01 s014) (B' e24 e04 e02 s024) (B' e12 e02 e01 s012) := by
    intro e01 e12 e14 s012 s014 s124
    rw [← posWeightₗ_apply, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  simp only [hx]
  have h := sum_posWeight_mul_negWeight_at tr S B B' hS hB A01 A12 A14 hd hbub hcompl14
    (∑ m, (categoryLabelModel tr S B B' hB).gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 •
      B e24 e04 e02 m) (B' e24 e04 e02 s024)
  refine h.trans ?_
  congr 1
  have hy := (hB e24 e04 e02).2 (B' e24 e04 e02 s024)
  simp only [tracePairing_apply] at hy
  rw [Preadditive.sum_comp, map_sum]
  simp only [Linear.smul_comp, map_smul, smul_eq_mul]
  change _ = posWeightₗ tr (S e02) (S e03) (S e23) (S e34) (S e24) (S e04) (B e34 e04 e03 s034)
    (B e23 e03 e02 s023) (B' e34 e24 e23 s234) (B' e24 e04 e02 s024)
  conv_rhs => rw [← hy, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The weights of the label model of a linear monoidal category satisfy the identity of the
move that replaces one tetrahedron by four, provided that the endomorphisms of the labelling
objects are scalars, their traces do not vanish, the bubble identity and the completeness
relation hold. -/
theorem categoryLabelModel_isOneFour (hS : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (hd : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
    (hbub : ∀ b c, ∑ a, tr (S a) (𝟙 (S a)) * (Module.finrank k (S b ⟶ S c ⊗ S a) : k) =
      tr (S c) (𝟙 (S c)) * tr (S b) (𝟙 (S b)))
    (hcompl : ∀ p r : J,
      ∑ q, tr (S q) (𝟙 (S q)) • ∑ i, B' p q r i ≫ B p q r i = 𝟙 (S p ⊗ S r)) :
    IsOneFour (categoryLabelModel tr S B B' hB).d (categoryLabelModel tr S B B' hB).gp
      (categoryLabelModel tr S B B' hB).gn := by
  intro e02 e03 e04 e23 e24 e34 s023 s024 s034 s234
  exact categoryLabelModel_oneFour_at tr S B B' hS hB Finset.univ Finset.univ Finset.univ
    Finset.univ (hd e02) (fun c _ => hbub e02 c) (fun c _ => hcompl e23 c)
    (fun c _ => hcompl e24 c) s023 s024 s034 s234

end StateSum
