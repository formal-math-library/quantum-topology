/-
The Weyl group acts freely on the regular points of the simply connected torus.
-/
import Canon.Lemmas.RootSystem.JacobianDenominator
import Mathlib.Analysis.Complex.Basic

/-!
# The stabiliser of a regular point of the torus

For a Cartan datum of finite type, a point `y` of the torus with weight lattice `I → ℤ` is a
character of that lattice.  It is regular when no root has the value `1` at `y`.  An element of the
Weyl group that fixes a regular point is the identity
(`CartanDatum.IsFiniteType.eq_one_of_regular`).

Let `f i` be the sum of the `e^μ` over the orbit of the `i`-th fundamental weight.  The derivatives
`e^μ ↦ μ j e^μ` of the `f i` have the Weyl denominator as their determinant, so at a regular point
the matrix of their values is invertible.  An element of the Weyl group that fixes the point fixes
every row of this matrix.
-/

namespace QuantumGroup

namespace CartanDatum

open AddMonoidAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The value of the alternant of `ρ` at a regular point of the torus is not zero. -/
theorem IsFiniteType.lift_weylAlternant_rho_ne_zero (hC : C.IsFiniteType)
    (y : Multiplicative (I → ℤ) →* ℂ)
    (hreg : ∀ β ∈ C.roots, y (.ofAdd (C.toWeight β)) ≠ 1) :
    AddMonoidAlgebra.lift ℤ ℂ (I → ℤ) y (C.weylAlternant C.rho) ≠ 0 := by
  have hunit : ∀ x, y (.ofAdd x) ≠ 0 := fun x h => by
    have h1 : y (.ofAdd x) * y (.ofAdd (-x)) = 1 := by
      rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  rw [hC.weylAlternant_rho_eq_prod, map_mul, map_prod]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun β hβ => ?_)
  · rw [AddMonoidAlgebra.lift_single, one_smul]
    exact hunit _
  · rw [map_sub, map_one, AddMonoidAlgebra.lift_single, one_smul, sub_ne_zero]
    intro h
    refine hreg β (hC.finite_positiveRoots.mem_toFinset.mp hβ).1 ?_
    have h1 : y (.ofAdd (C.toWeight β)) * y (.ofAdd (-C.toWeight β)) = 1 := by
      rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
    rwa [← h, mul_one] at h1

/-- **The Weyl group acts freely on the regular points of the torus** of the simply connected
group: an element that fixes a point at which no root has the value `1` is the identity. -/
theorem IsFiniteType.eq_one_of_regular (hC : C.IsFiniteType) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) {y : Multiplicative (I → ℤ) →* ℂˣ}
    (hy : ∀ μ, y (.ofAdd (w μ)) = y (.ofAdd μ))
    (hreg : ∀ β ∈ C.roots, y (.ofAdd (C.toWeight β)) ≠ 1) : w = 1 := by
  classical
  have := hC.finite_weylGroup
  -- the orbit sums of the fundamental weights
  set O : I → Finset (I → ℤ) := fun i =>
    (Set.finite_range fun u : C.weylGroup =>
      (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (Pi.single i 1)).toFinset with hO
  have hmem : ∀ i μ, μ ∈ O i ↔ ∃ u ∈ C.weylGroup, u (Pi.single i 1) = μ := fun i μ => by
    rw [hO, Set.Finite.mem_toFinset]
    simp
  have hOinv : ∀ i, ∀ u ∈ C.weylGroup, ∀ μ, u μ ∈ O i ↔ μ ∈ O i := fun i u hu μ => by
    rw [hmem, hmem]
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨u⁻¹ * v, mul_mem (inv_mem hu) hv, by
        rw [LinearEquiv.mul_apply, h]
        exact u.symm_apply_apply μ⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨u * v, mul_mem hu hv, rfl⟩
  set f : I → AddMonoidAlgebra ℤ (I → ℤ) := fun i => ∑ μ ∈ O i, single μ 1 with hf
  have hcoeff : ∀ i μ, (f i).coeff μ = if μ ∈ O i then 1 else 0 := fun i μ => by
    rw [hf, coeff_sum, Finsupp.finsetSum_apply]
    simp only [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  have hdom : ∀ i l, (0 : ℤ) ≤ (Pi.single i 1 : I → ℤ) l := fun i l => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  choose p hp using fun i => C.exists_rootPolynomial (x := Pi.single i 1) (f := f i) fun μ hμ => by
    rw [hcoeff, ite_ne_right_iff, hmem] at hμ
    obtain ⟨⟨u, hu, rfl⟩, -⟩ := hμ
    obtain ⟨ν, hν, h⟩ := hC.weylLowers _ (hdom i) u hu
    refine ⟨Finsupp.equivFunOnFinite.symm fun l => (ν l).toNat, ?_⟩
    rw [h, natWeight]
    congr 2
    funext l
    exact (Int.toNat_of_nonneg (hν l)).symm
  obtain ⟨-, -, -, hdet⟩ := hC.weylAlternant_rho_eq_det p (fun i => by
      rw [← (hC.coeff_single_mul_rootPolynomialHom (Pi.single i 1) (p i)).1, ← hp, natWeight_zero,
        sub_zero, hcoeff]
      exact if_pos ((hmem i _).2 ⟨1, one_mem _, rfl⟩))
    fun i l μ => by
      rw [← hp, hcoeff, hcoeff, ← simpleReflectionEquiv_apply]
      exact if_congr (hOinv i _ (C.simpleReflectionEquiv_mem l) μ) rfl rfl
  -- the matrix of the values of their derivatives at the point
  set e := AddMonoidAlgebra.lift ℤ ℂ (I → ℤ) ((Units.coeHom ℂ).comp y) with he
  set V : Matrix I I ℂ := Matrix.of fun i j => ∑ μ ∈ O i, (μ j : ℂ) * (y (.ofAdd μ) : ℂˣ) with hV
  have hVdet : V.det ≠ 0 := by
    have h := hC.lift_weylAlternant_rho_ne_zero ((Units.coeHom ℂ).comp y) fun β hβ h =>
      hreg β hβ (Units.ext h)
    rw [← he, hdet] at h
    refine fun h0 => h ?_
    rw [← h0, AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← hp]
    have h1 : scaleByCoordinate j (f i) = ∑ μ ∈ O i, single μ (μ j) := by
      apply coeff_injective
      refine Finsupp.ext fun μ => ?_
      rw [coeff_scaleByCoordinate, hcoeff, coeff_sum, Finsupp.finsetSum_apply]
      simp only [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq', mul_ite, mul_one, mul_zero]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [he, AddMonoidAlgebra.lift_single, zsmul_eq_mul]
    rfl
  -- the rows of the matrix are fixed by the element
  have hfix : ∀ i j, ∑ l, V i l * (w (Pi.single l 1) j : ℂ) = V i j := fun i j => by
    simp only [hV, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_equiv w.toEquiv (fun μ => (hOinv i w hw μ).symm) fun μ _ => ?_
    show ∑ l, (μ l : ℂ) * (y (.ofAdd μ) : ℂˣ) * (w (Pi.single l 1) j : ℂ) =
      (w μ j : ℂ) * (y (.ofAdd (w μ)) : ℂˣ)
    rw [hy]
    have h1 : w μ j = ∑ l, μ l * w (Pi.single l 1) j := by
      conv_lhs => rw [pi_eq_sum_univ' μ]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      rfl
    rw [h1, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  have hmat : V * (Matrix.of fun l j => (w (Pi.single l 1) j : ℂ)) = V * 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_one, Matrix.mul_apply]
    exact hfix i j
  have hone := ((Matrix.isUnit_iff_isUnit_det V).2 hVdet.isUnit).mul_left_cancel hmat
  refine LinearEquiv.toLinearMap_injective (LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_)
  funext j
  have h1 := congrFun (congrFun hone l) j
  rw [Matrix.of_apply, Matrix.one_apply] at h1
  show w (Pi.single l 1) j = (Pi.single l 1 : I → ℤ) j
  have h2 : ((w (Pi.single l 1) j : ℤ) : ℂ) = (((Pi.single l 1 : I → ℤ) j : ℤ) : ℂ) := by
    rw [h1, Pi.single_apply]
    split_ifs with h3 h4 h4
    · simp
    · exact absurd h3.symm h4
    · exact absurd h4.symm h3
    · simp
  exact_mod_cast h2

end CartanDatum

end QuantumGroup
