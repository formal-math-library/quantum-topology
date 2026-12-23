/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.StateSum.FamilyInvariance

/-!
# The state sum of the boundary of the 4-simplex

For a finite semisimple spherical category of non-zero dimension `K` the state sum of the
boundary of the 4-simplex, a triangulation of the 3-sphere with five vertices and five
tetrahedra, is `K⁻¹`, whatever the dimensions of the simple objects.

* `StateSum.combSum_sphere_of_isOneFour`: for scalar weights that satisfy the identity of the
  move from one tetrahedron to four, the sum over the labels of the four edges and the states of
  the six triangles at the vertex `1` replaces the four tetrahedra at that vertex by the
  tetrahedron `(0234)`, with a factor `∑ j, d j ^ 2`; what remains is the sum over all labels and
  states of the product of the weights of the positive and of the negative tetrahedron `(0234)`.
* `StateSum.categoryLabelModel_sum_gp_mul_gn`: for the label model of a linear monoidal
  category that sum is `(∑ j, d j ^ 2) ^ 3`, by the orthogonality relation
  `StateSum.sum_posWeight_mul_negWeight` and the bubble identity.
* `StateSum.familyInvariant_sphere`: the value `K⁻¹` of the state sum of a complete family of
  simple objects.
-/

open CategoryTheory MonoidalCategory TensorNetwork PreAbstractSimplicialComplex

universe u v w u₁ v₁

namespace StateSum

/-- The ordered triangle `(x, y, z)` of the boundary of the 4-simplex. -/
def sphereTriangle (x y z : Fin 5) (h : x < y) (h' : y < z) :
    (skeleton (Fin 5) 3).OrdTriangle :=
  ⟨(x, y, z), h, h', Finset.insert_nonempty _ _, Finset.card_le_three.trans (by norm_num)⟩

/-- The six edges of the tetrahedron `(0234)` of the boundary of the 4-simplex, in the order
`(03)`, `(04)`, `(34)`, `(02)`, `(23)`, `(24)`. -/
def sphereOuterEdge : Fin 6 → (skeleton (Fin 5) 3).OrdEdge :=
  ![sphereEdge 0 3 (by decide), sphereEdge 0 4 (by decide), sphereEdge 3 4 (by decide),
    sphereEdge 0 2 (by decide), sphereEdge 2 3 (by decide), sphereEdge 2 4 (by decide)]

/-- The four edges of the boundary of the 4-simplex at the vertex `1`, in the order `(01)`,
`(12)`, `(13)`, `(14)`. -/
def sphereInnerEdge : Fin 4 → (skeleton (Fin 5) 3).OrdEdge :=
  ![sphereEdge 0 1 (by decide), sphereEdge 1 2 (by decide), sphereEdge 1 3 (by decide),
    sphereEdge 1 4 (by decide)]

/-- The four triangles of the tetrahedron `(0234)` of the boundary of the 4-simplex, in the
order `(034)`, `(023)`, `(024)`, `(234)`. -/
def sphereOuterTriangle : Fin 4 → (skeleton (Fin 5) 3).OrdTriangle :=
  ![sphereTriangle 0 3 4 (by decide) (by decide), sphereTriangle 0 2 3 (by decide) (by decide),
    sphereTriangle 0 2 4 (by decide) (by decide), sphereTriangle 2 3 4 (by decide) (by decide)]

/-- The six triangles of the boundary of the 4-simplex at the vertex `1`, in the order `(012)`,
`(013)`, `(014)`, `(123)`, `(124)`, `(134)`. -/
def sphereInnerTriangle : Fin 6 → (skeleton (Fin 5) 3).OrdTriangle :=
  ![sphereTriangle 0 1 2 (by decide) (by decide), sphereTriangle 0 1 3 (by decide) (by decide),
    sphereTriangle 0 1 4 (by decide) (by decide), sphereTriangle 1 2 3 (by decide) (by decide),
    sphereTriangle 1 2 4 (by decide) (by decide), sphereTriangle 1 3 4 (by decide) (by decide)]

/-- The two lists of edges contain every ordered edge of the boundary of the 4-simplex once. -/
theorem bijective_sphereEdge :
    Function.Bijective (Sum.elim sphereOuterEdge sphereInnerEdge) := by
  constructor
  · intro a b hab
    have key : ∀ a b : Fin 6 ⊕ Fin 4, (Sum.elim sphereOuterEdge sphereInnerEdge a).1 =
        (Sum.elim sphereOuterEdge sphereInnerEdge b).1 → a = b := by
      decide
    exact key a b (congrArg Subtype.val hab)
  · intro e
    obtain ⟨⟨x, y⟩, hxy, -⟩ := e
    have key : ∀ x y : Fin 5, x < y →
        ∃ a : Fin 6 ⊕ Fin 4, (Sum.elim sphereOuterEdge sphereInnerEdge a).1 = (x, y) := by
      decide
    obtain ⟨a, ha⟩ := key x y hxy
    exact ⟨a, Subtype.ext ha⟩

/-- The two lists of triangles contain every ordered triangle of the boundary of the 4-simplex
once. -/
theorem bijective_sphereTriangle :
    Function.Bijective (Sum.elim sphereOuterTriangle sphereInnerTriangle) := by
  constructor
  · intro a b hab
    have key : ∀ a b : Fin 4 ⊕ Fin 6, (Sum.elim sphereOuterTriangle sphereInnerTriangle a).1 =
        (Sum.elim sphereOuterTriangle sphereInnerTriangle b).1 → a = b := by
      decide
    exact key a b (congrArg Subtype.val hab)
  · intro t
    obtain ⟨⟨x, y, z⟩, hxy, hyz, -⟩ := t
    have key : ∀ x y z : Fin 5, x < y → y < z → ∃ a : Fin 4 ⊕ Fin 6,
        (Sum.elim sphereOuterTriangle sphereInnerTriangle a).1 = (x, y, z) := by
      decide
    obtain ⟨a, ha⟩ := key x y z hxy hyz
    exact ⟨a, Subtype.ext ha⟩

/-- The tetrahedron `(0234)` and the four tetrahedra at the vertex `1` are the five ordered
tetrahedra of the boundary of the 4-simplex. -/
theorem bijective_sphereTet_elim :
    Function.Bijective (Sum.elim (![sphereTet 1] : Fin 1 → (skeleton (Fin 5) 3).OrdTetrahedron)
      ![sphereTet 4, sphereTet 2, sphereTet 0, sphereTet 3]) := by
  have h : Sum.elim (![sphereTet 1] : Fin 1 → (skeleton (Fin 5) 3).OrdTetrahedron)
      ![sphereTet 4, sphereTet 2, sphereTet 0, sphereTet 3] =
      sphereTet ∘ Sum.elim (![1] : Fin 1 → Fin 5) ![4, 2, 0, 3] := by
    funext a
    rcases a with a | a <;> fin_cases a <;> rfl
  rw [h]
  exact sphereTet_bijective.comp (by decide)

section Scalar

variable {k : Type*} [Field k] {J I₀ : Type*} [Fintype J] [Fintype I₀]

/-- The state sum of the boundary of the 4-simplex with its standard orientation, for scalar
weights that satisfy the identity of the move from one tetrahedron to four and the
orthogonality relation of the weights of a positive and a negative tetrahedron with the same
labels and states: it is the fourth power of the sum of the squares of the weights of the
labels.  The four tetrahedra at the vertex `1` are first replaced by the tetrahedron `(0234)`,
which then meets its mirror image. -/
theorem combSum_sphere_of_isOneFour {d : J → k} {gp gn : TetWeights k J I₀}
    (h14 : IsOneFour d gp gn)
    (horth : ∑ e02, ∑ e04, ∑ e24, ∑ e01, ∑ e12, ∑ e14,
      d e02 * d e04 * d e24 * d e01 * d e12 * d e14 * ∑ s024, ∑ s012, ∑ s014, ∑ s124,
        gp e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 *
          gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 = (∑ j, d j ^ 2) ^ 3) :
    combSum d gp gn (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      (∑ j, d j ^ 2) ^ 4 := by
  classical
  have hfin : (skeleton (Fin 5) 3).faces.Finite := Set.toFinite _
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  have := finite_ordTetrahedron hfin
  let := Fintype.ofFinite (skeleton (Fin 5) 3).OrdEdge
  let := Fintype.ofFinite (skeleton (Fin 5) 3).OrdTriangle
  let := Fintype.ofFinite (skeleton (Fin 5) 3).OrdTetrahedron
  -- the weights of the five tetrahedra
  have w0234 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 1) =
      gn (ℓ (sphereOuterEdge 3)) (ℓ (sphereOuterEdge 0)) (ℓ (sphereOuterEdge 4))
        (ℓ (sphereOuterEdge 2)) (ℓ (sphereOuterEdge 5)) (ℓ (sphereOuterEdge 1))
        (s (sphereOuterTriangle 3)) (s (sphereOuterTriangle 0)) (s (sphereOuterTriangle 2))
        (s (sphereOuterTriangle 1)) :=
    fun ℓ s => tetScalar_of_notMem ℓ s
      (fun h => absurd ((sphereTet_toFun_mem 1).1 h) (by decide))
  have w0123 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 4) =
      gp (ℓ (sphereInnerEdge 0)) (ℓ (sphereOuterEdge 3)) (ℓ (sphereInnerEdge 1))
        (ℓ (sphereOuterEdge 4)) (ℓ (sphereInnerEdge 2)) (ℓ (sphereOuterEdge 0))
        (s (sphereInnerTriangle 3)) (s (sphereOuterTriangle 1)) (s (sphereInnerTriangle 1))
        (s (sphereInnerTriangle 0)) :=
    fun ℓ s => tetScalar_of_mem ℓ s ((sphereTet_toFun_mem 4).2 (by decide))
  have w0134 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 2) =
      gp (ℓ (sphereInnerEdge 0)) (ℓ (sphereOuterEdge 0)) (ℓ (sphereInnerEdge 2))
        (ℓ (sphereOuterEdge 2)) (ℓ (sphereInnerEdge 3)) (ℓ (sphereOuterEdge 1))
        (s (sphereInnerTriangle 5)) (s (sphereOuterTriangle 0)) (s (sphereInnerTriangle 2))
        (s (sphereInnerTriangle 1)) :=
    fun ℓ s => tetScalar_of_mem ℓ s ((sphereTet_toFun_mem 2).2 (by decide))
  have w1234 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 0) =
      gp (ℓ (sphereInnerEdge 1)) (ℓ (sphereInnerEdge 2)) (ℓ (sphereOuterEdge 4))
        (ℓ (sphereOuterEdge 2)) (ℓ (sphereOuterEdge 5)) (ℓ (sphereInnerEdge 3))
        (s (sphereOuterTriangle 3)) (s (sphereInnerTriangle 5)) (s (sphereInnerTriangle 4))
        (s (sphereInnerTriangle 3)) :=
    fun ℓ s => tetScalar_of_mem ℓ s ((sphereTet_toFun_mem 0).2 (by decide))
  have w0124 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 3) =
      gn (ℓ (sphereInnerEdge 0)) (ℓ (sphereOuterEdge 3)) (ℓ (sphereInnerEdge 1))
        (ℓ (sphereOuterEdge 5)) (ℓ (sphereInnerEdge 3)) (ℓ (sphereOuterEdge 1))
        (s (sphereInnerTriangle 4)) (s (sphereOuterTriangle 2)) (s (sphereInnerTriangle 2))
        (s (sphereInnerTriangle 0)) :=
    fun ℓ s => tetScalar_of_notMem ℓ s
      (fun h => absurd ((sphereTet_toFun_mem 3).1 h) (by decide))
  -- the four tetrahedra at the vertex `1` are replaced by the tetrahedron `(0234)`
  have hinner : ∀ (ℓc : Fin 6 → J) (sc : Fin 4 → I₀),
      (∑ ℓo : Fin 4 → J, (∏ e, d (ℓo e)) * ∑ so : Fin 6 → I₀,
        ∏ θ : Fin 4, tetScalar gp gn (simplexBoundaryOrientation 4)
          (glue sphereOuterEdge sphereInnerEdge bijective_sphereEdge ℓc ℓo)
          (glue sphereOuterTriangle sphereInnerTriangle bijective_sphereTriangle sc so)
          ((![sphereTet 4, sphereTet 2, sphereTet 0, sphereTet 3] :
            Fin 4 → (skeleton (Fin 5) 3).OrdTetrahedron) θ)) =
        (∑ j, d j ^ 2) * gp (ℓc 3) (ℓc 0) (ℓc 4) (ℓc 2) (ℓc 5) (ℓc 1) (sc 3) (sc 0) (sc 2)
          (sc 1) := by
    intro ℓc sc
    simp only [Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w0123, w0134, w1234,
      w0124, glue_apply_left, glue_apply_right]
    rw [sum_fin_four_arrow]
    simp only [sum_fin_six_arrow]
    exact h14 (ℓc 3) (ℓc 0) (ℓc 1) (ℓc 4) (ℓc 5) (ℓc 2) (sc 1) (sc 2) (sc 0) (sc 3)
  rw [← faceSum_const]
  simp only [faceSum, faceScalar, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  rw [sum_split (fun _ => d) (fun θ ℓ s => tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s θ)
    (fun _ _ _ => 1) (fun (_ : Fin 1) (ℓc : Fin 6 → J) (sc : Fin 4 → I₀) =>
      gn (ℓc 3) (ℓc 0) (ℓc 4) (ℓc 2) (ℓc 5) (ℓc 1) (sc 3) (sc 0) (sc 2) (sc 1))
    (fun _ _ _ => 1) bijective_sphereEdge bijective_sphereTriangle bijective_sphereTet_elim
    (fun θ ℓ s => by fin_cases θ; exact w0234 ℓ s) (fun _ _ _ => rfl)]
  simp only [Finset.prod_const_one, mul_one, hinner, Fin.prod_univ_one, Fin.prod_univ_six]
  rw [sum_fin_six_arrow]
  simp only [sum_fin_four_arrow]
  -- the tetrahedron `(0234)` meets its mirror image
  have key : ∀ e03 e04 e34 e02 e23 e24 : J,
      ∑ s034, ∑ s023, ∑ s024, ∑ s234, gn e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 *
          (d e03 * d e04 * d e34 * d e02 * d e23 * d e24) *
          ((∑ j, d j ^ 2) * gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023) =
        (∑ j, d j ^ 2) * (d e03 * d e04 * d e34 * d e02 * d e23 * d e24 *
          ∑ s034, ∑ s023, ∑ s024, ∑ s234, gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 *
            gn e02 e03 e23 e34 e24 e04 s234 s034 s024 s023) := by
    intro e03 e04 e34 e02 e23 e24
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  refine (Finset.sum_congr rfl fun e03 _ => Finset.sum_congr rfl fun e04 _ =>
    Finset.sum_congr rfl fun e34 _ => Finset.sum_congr rfl fun e02 _ =>
    Finset.sum_congr rfl fun e23 _ => Finset.sum_congr rfl fun e24 _ =>
    key e03 e04 e34 e02 e23 e24).trans ?_
  rw [pow_succ' _ 3, ← horth]
  simp only [Finset.mul_sum]

end Scalar

section Orthogonality

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {J : Type v} [Fintype J] {I₀ : Type w} [Fintype I₀] (S : J → C)
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The weights of the positive and of the negative tetrahedron of the label model of a linear
monoidal category, with the same labels and states, summed over all labels and states with
the weights of the six labels: the third power of the sum of the squares of the weights of the
labels.  The orthogonality relation sums over the three edges at one vertex, the dual pair of
the opposite triangle gives the dimension of its space of morphisms, and the bubble identity
sums the dimensions. -/
theorem categoryLabelModel_sum_gp_mul_gn
    (hS : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (hd : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
    (hbub : ∀ b c, ∑ a, tr (S a) (𝟙 (S a)) * (Module.finrank k (S b ⟶ S c ⊗ S a) : k) =
      tr (S c) (𝟙 (S c)) * tr (S b) (𝟙 (S b)))
    (hcompl : ∀ p r : J,
      ∑ q, tr (S q) (𝟙 (S q)) • ∑ i, B' p q r i ≫ B p q r i = 𝟙 (S p ⊗ S r)) :
    ∑ e02, ∑ e04, ∑ e24, ∑ e01, ∑ e12, ∑ e14,
      (categoryLabelModel tr S B B' hB).d e02 * (categoryLabelModel tr S B B' hB).d e04 *
        (categoryLabelModel tr S B B' hB).d e24 * (categoryLabelModel tr S B B' hB).d e01 *
        (categoryLabelModel tr S B B' hB).d e12 * (categoryLabelModel tr S B B' hB).d e14 *
        ∑ s024, ∑ s012, ∑ s014, ∑ s124,
          (categoryLabelModel tr S B B' hB).gp e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 *
            (categoryLabelModel tr S B B' hB).gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      (∑ j, (categoryLabelModel tr S B B' hB).d j ^ 2) ^ 3 := by
  change ∑ e02, ∑ e04, ∑ e24, ∑ e01, ∑ e12, ∑ e14,
      tr (S e02) (𝟙 (S e02)) * tr (S e04) (𝟙 (S e04)) * tr (S e24) (𝟙 (S e24)) *
        tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) * tr (S e14) (𝟙 (S e14)) *
        ∑ s024, ∑ s012, ∑ s014, ∑ s124,
          posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e04 e02 s024)
              (B e12 e02 e01 s012) (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) *
            negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e14 e12 s124)
              (B e14 e04 e01 s014) (B' e24 e04 e02 s024) (B' e12 e02 e01 s012) =
      (∑ j, tr (S j) (𝟙 (S j)) ^ 2) ^ 3
  have step : ∀ e02 e04 e24 : J, ∑ e01, ∑ e12, ∑ e14,
      tr (S e02) (𝟙 (S e02)) * tr (S e04) (𝟙 (S e04)) * tr (S e24) (𝟙 (S e24)) *
        tr (S e01) (𝟙 (S e01)) * tr (S e12) (𝟙 (S e12)) * tr (S e14) (𝟙 (S e14)) *
        ∑ s024, ∑ s012, ∑ s014, ∑ s124,
          posWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e04 e02 s024)
              (B e12 e02 e01 s012) (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) *
            negWeight tr (S e01) (S e02) (S e12) (S e24) (S e14) (S e04) (B e24 e14 e12 s124)
              (B e14 e04 e01 s014) (B' e24 e04 e02 s024) (B' e12 e02 e01 s012) =
      tr (S e02) (𝟙 (S e02)) * tr (S e04) (𝟙 (S e04)) * tr (S e24) (𝟙 (S e24)) *
        ((∑ j, tr (S j) (𝟙 (S j)) ^ 2) * (Module.finrank k (S e04 ⟶ S e24 ⊗ S e02) : k)) := by
    intro e02 e04 e24
    have h := fun s024 => sum_posWeight_mul_negWeight tr S B B' hS hB hd hbub hcompl e02 e04 e24
      (B e24 e04 e02 s024) (B' e24 e04 e02 s024)
    have hfr : ∑ s024, tr (S e04) (B e24 e04 e02 s024 ≫ B' e24 e04 e02 s024) =
        (Module.finrank k (S e04 ⟶ S e24 ⊗ S e02) : k) :=
      (hB e24 e04 e02).sum_pairing_eq_finrank
    rw [← hfr, Finset.mul_sum (a := ∑ j, tr (S j) (𝟙 (S j)) ^ 2)]
    simp only [← h]
    simp only [Finset.sum_comm (γ := I₀) (α := J), Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [step]
  have hK2 : (∑ j, tr (S j) (𝟙 (S j)) ^ 2) * (∑ j, tr (S j) (𝟙 (S j)) ^ 2) =
      ∑ e04, ∑ e24, tr (S e04) (𝟙 (S e04)) ^ 2 * tr (S e24) (𝟙 (S e24)) ^ 2 :=
    Finset.sum_mul_sum _ _ _ _
  rw [pow_succ' _ 2, pow_two, hK2, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e04 _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e24 _ => ?_
  calc ∑ e02, tr (S e02) (𝟙 (S e02)) * tr (S e04) (𝟙 (S e04)) * tr (S e24) (𝟙 (S e24)) *
        ((∑ j, tr (S j) (𝟙 (S j)) ^ 2) * (Module.finrank k (S e04 ⟶ S e24 ⊗ S e02) : k))
      = tr (S e04) (𝟙 (S e04)) * tr (S e24) (𝟙 (S e24)) * (∑ j, tr (S j) (𝟙 (S j)) ^ 2) *
          ∑ e02, tr (S e02) (𝟙 (S e02)) * (Module.finrank k (S e04 ⟶ S e24 ⊗ S e02) : k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [hbub e04 e24]
        ring

end Orthogonality

/-- For a finite semisimple spherical category of non-zero dimension and a complete family of
pairwise non-isomorphic simple objects, the state sum of the boundary of the 4-simplex with its
standard orientation is the inverse of the dimension of the category. -/
theorem familyInvariant_sphere {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (hC : IsFiniteSemisimpleSpherical k C)
    {J : Type v} (S : J → C)
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j))
    (hK : PivotalCategoryB.categoryDim k S ≠ 0) :
    familyInvariant k S (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      (PivotalCategoryB.categoryDim k S)⁻¹ := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.1.1.algebraMap_bijective
  have : IsSpherical C := hC.1.1.toIsSpherical
  have hnd : IsNonDegenerate C := hC.1.2.1
  have : Finite J := hC.finite hS hSinj
  let _ : Fintype J := Fintype.ofFinite J
  have hSplit : IsSplittingFamily k S := hC.1.isSplittingFamily hS hSinj hSall
  obtain ⟨n, B, B', hB⟩ := exists_isDualPair_scalarTraceForm k hunit hnd S
  set 𝓜 := categoryLabelModel (scalarTraceForm k) S B B' hB with h𝓜
  have hdim : PivotalCategoryB.categoryDim k S = ∑ j, 𝓜.d j ^ 2 := by
    unfold PivotalCategoryB.categoryDim
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h𝓜]
      exact congrArg (· ^ 2) (scalarTraceForm_id k hunit (S j)).symm
  have hd : ∀ j, scalarTraceForm k (S j) (𝟙 (S j)) ≠ 0 := fun j => by
    rw [scalarTraceForm_id k hunit]
    exact scalarDim_ne_zero_of_isSimpleObject k hunit hnd (hS j)
  have hbub := sum_scalarTraceForm_id_mul_finrank k hunit hSplit
  have hcompl := fun p r : J => sum_tr_id_smul_sum_comp _ hSplit (S p ⊗ S r)
    (fun q => B p q r) (fun q => B' p q r) (fun q => hB p q r)
  have h14 : IsOneFour 𝓜.d 𝓜.gp 𝓜.gn :=
    categoryLabelModel_isOneFour _ S B B' hSplit.exists_smul_id_eq hB hd hbub hcompl
  have horth := categoryLabelModel_sum_gp_mul_gn _ S B B' hSplit.exists_smul_id_eq hB hd hbub
    hcompl
  rw [familyInvariant_eq_combSum k S B B' hB hunit (isSingularManifold_skeleton (by simp))
    isOrientation_skeleton, ncard_vertices_skeleton_fin]
  change _ * combSum 𝓜.d 𝓜.gp 𝓜.gn _ _ = _
  rw [combSum_sphere_of_isOneFour h14 horth, ← hdim]
  field_simp

end StateSum
