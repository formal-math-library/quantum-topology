/-
The Weyl character of the highest root of a simply laced Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.HighestExists

/-!
# The character of the highest root in the simply laced case

For an indecomposable Cartan datum of finite type with all symmetrizers `1` the Weyl character
of the highest root `θ` is the sum of the `e^β` over the roots `β` plus the rank times `e^0`:
the formal character of the adjoint representation.

The proof is a computation in the group ring of the weight lattice with Weyl's formula
`A_ρ χ_θ = A_(θ + ρ)`.  The set of roots is stable under the Weyl group, so
`A_ρ * ∑ β, e^β = ∑ β, A_(ρ + β)`.  All roots have square length `2`; hence for a root `β` and
an index `i` the pairing `⟨β, α_i^∨⟩` is at least `-1` unless `β = -α_i`, and a root with
dominant weight is `θ`.  If `⟨β, α_i^∨⟩ = -1` the weight `ρ + β` is fixed by `s_i` and its
alternant is zero; the remaining roots are `θ` and the `-α_i`, with `ρ - α_i = s_i ρ` and
`A_(s_i ρ) = -A_ρ`.

## Main results

* `CartanDatum.IsFiniteType.weylAlternant_mul_sum_single`: the product of an alternant `A_x`
  with the sum of the `e^y` over a finite set of weights stable under the simple reflections is
  the sum of the `A_(x + y)`.
* `CartanDatum.rootNorm_eq_two_of_isSymmetric`: in a datum with all symmetrizers `1` every root
  has square length `2`.
* `CartanDatum.IsFiniteType.eq_highestRoot_of_isSymmetric`: in the simply laced case a root
  with dominant weight is the highest root.
* `CartanDatum.weylCharacter_toWeight_highestRoot_of_isSymmetric`: the character of the highest
  root.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
variable {C} in
/-- The product of the Weyl alternant of `x` with the sum of the `e^y` over a finite set of
weights that is stable under the simple reflections is the sum of the alternants of the weights
`x + y`. -/
theorem IsFiniteType.weylAlternant_mul_sum_single (hC : C.IsFiniteType) {S : Finset (I → ℤ)}
    (hS : ∀ i, ∀ y ∈ S, C.simpleReflection i y ∈ S) (x : I → ℤ) :
    C.weylAlternant x * ∑ y ∈ S, AddMonoidAlgebra.single y (1 : ℤ) =
      ∑ y ∈ S, C.weylAlternant (x + y) := by
  have := hC.finite_weylGroup
  have : Fintype C.weylGroup := Fintype.ofFinite _
  simp only [weylAlternant, finsum_eq_sum_of_fintype]
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := C.weylGroup_apply_mem_and (S := ↑S) hS w.2
  rw [Finset.mul_sum]
  refine (Finset.sum_nbij' (fun y => (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y)
    (fun y => (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))⁻¹ y) hw.1 hw.2 (fun y _ => ?_) (fun y _ => ?_)
    fun y _ => ?_).symm
  · exact (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).symm_apply_apply y
  · exact (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).apply_symm_apply y
  · rw [map_add, AddMonoidAlgebra.single_mul_single, mul_one]

omit [DecidableEq I] in
/-- In a Cartan datum with all symmetrizers `1` every root has square length `2`. -/
theorem rootNorm_eq_two_of_isSymmetric (hd : C.IsSymmetric) {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.rootNorm β = 2 := by
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  rw [hi, hd i]
  rfl

variable {C} in
/-- In a datum of finite type with all symmetrizers `1` the pairing of a root `β` with a simple
coroot `α_i^∨` is at least `-1`, unless `β = -α_i`. -/
theorem IsFiniteType.eq_neg_single_of_toWeight_apply_le (hC : C.IsFiniteType)
    (hd : C.IsSymmetric) {β : I → ℤ} (hβ : β ∈ C.roots) {i : I} (h : C.toWeight β i ≤ -2) :
    β = -Pi.single i 1 := by
  have h1 : C.rootNorm (Pi.single i 1 + β) = 0 := by
    have h2 := hC.rootNorm_nonneg (Pi.single i 1 + β)
    rw [rootNorm_add, rootNorm_single, form_single_left, C.rootNorm_eq_two_of_isSymmetric hd hβ,
      hd i] at h2 ⊢
    push_cast at h2 ⊢
    omega
  exact eq_neg_of_add_eq_zero_right (hC.eq_zero_of_rootNorm_eq_zero h1)

omit [DecidableEq I] in
variable {C} in
/-- In an indecomposable datum of finite type with all symmetrizers `1` the highest root is the
only root whose weight is dominant. -/
theorem IsFiniteType.eq_highestRoot_of_isSymmetric (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (hd : C.IsSymmetric) {β : I → ℤ} (hβ : β ∈ C.roots)
    (hdom : ∀ i, 0 ≤ C.toWeight β i) : β = C.highestRoot := by
  have hθ := hC.isGreatest_highestRoot hI
  have hle : 0 ≤ C.highestRoot - β := sub_nonneg.mpr (hθ.2 hβ)
  have h1 : C.rootNorm (C.highestRoot - β) = 0 := by
    have h2 := hC.rootNorm_nonneg (C.highestRoot - β)
    have h3 := C.rootNorm_add (C.highestRoot - β) β
    have h4 := C.form_nonneg hle hdom
    rw [sub_add_cancel, C.rootNorm_eq_two_of_isSymmetric hd hθ.1,
      C.rootNorm_eq_two_of_isSymmetric hd hβ] at h3
    omega
  exact (sub_eq_zero.mp (hC.eq_zero_of_rootNorm_eq_zero h1)).symm

/-- In an indecomposable datum of finite type with all symmetrizers `1` the Weyl character of
the highest root is the sum of the `e^β` over the roots `β` plus the rank times `e^0`.  By
Weyl's formula `A_ρ χ = A_(θ + ρ)` this is a computation with alternants: `A_ρ e^β` summed over
the roots is the sum of the `A_(ρ + β)`; `ρ + β` is fixed by `s_i` when `⟨β, α_i^∨⟩ = -1`; the
roots with no such `i` are `θ` and the `-α_i`, and `ρ - α_i = s_i ρ`. -/
theorem weylCharacter_toWeight_highestRoot_of_isSymmetric (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (hd : C.IsSymmetric) :
    C.weylCharacter (C.toWeight C.highestRoot) =
      (∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)) +
        AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) := by
  have hθ := hC.isGreatest_highestRoot hI
  have hfin := hC.finite_roots
  have hinj := hC.toWeight_injective
  refine C.weylCharacter_eq_of_weylAlternant_mul_eq hC.weylAlternant_rho_ne_zero ?_
  -- the roots as a finite set, and their weights
  have hS : ∀ i, ∀ y ∈ hfin.toFinset.image C.toWeight,
      C.simpleReflection i y ∈ hfin.toFinset.image C.toWeight := by
    intro i y hy
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨C.rootReflection i β,
      hfin.mem_toFinset.mpr (C.rootReflection_mem_roots i (hfin.mem_toFinset.mp hβ)),
      C.toWeight_rootReflection i β⟩
  have hsum : ∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ) =
      ∑ y ∈ hfin.toFinset.image C.toWeight, AddMonoidAlgebra.single y (1 : ℤ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_image fun _ _ _ _ h => hinj h]
  rw [hsum, mul_add, hC.weylAlternant_mul_sum_single hS, Finset.sum_image fun _ _ _ _ h => hinj h]
  -- the roots that contribute: the highest root and the negatives of the simple roots
  have hsub : insert C.highestRoot (Finset.univ.image fun i : I => -(Pi.single i 1 : I → ℤ)) ⊆
      hfin.toFinset := by
    intro β hβ
    rw [Finset.mem_insert, Finset.mem_image] at hβ
    rw [hfin.mem_toFinset]
    rcases hβ with rfl | ⟨i, -, rfl⟩
    · exact hθ.1
    · exact neg_mem_roots (C.single_mem_roots i)
  have hnot : C.highestRoot ∉ Finset.univ.image fun i : I => -(Pi.single i 1 : I → ℤ) := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    have h1 := hθ.2 (C.single_mem_roots i) i
    rw [← hi] at h1
    simp at h1
  have hinj' : Function.Injective fun i : I => -(Pi.single i 1 : I → ℤ) := by
    intro i j h
    by_contra hij
    have h1 := congrFun (neg_injective h) i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
    exact one_ne_zero h1
  rw [← Finset.sum_subset hsub, Finset.sum_insert hnot, Finset.sum_image fun _ _ _ _ h => hinj' h]
  · have h1 : ∀ i : I, C.weylAlternant (C.rho + C.toWeight (-Pi.single i 1)) =
        -C.weylAlternant C.rho := fun i => by
      rw [toWeight_neg, toWeight_single, ← sub_eq_add_neg, ← simpleReflection_rho,
        weylAlternant_simpleReflection_apply]
    have h2 : AddMonoidAlgebra.single (0 : I → ℤ) (Fintype.card I : ℤ) =
        Fintype.card I • (1 : AddMonoidAlgebra ℤ (I → ℤ)) := by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single]
      simp
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, add_comm C.rho,
      h2, mul_smul_comm, mul_one, smul_neg, neg_add_cancel_right]
  · intro β hβ hβ'
    rw [hfin.mem_toFinset] at hβ
    rw [Finset.mem_insert, Finset.mem_image, not_or] at hβ'
    by_cases hdom : ∀ i, 0 ≤ C.toWeight β i
    · exact absurd (hC.eq_highestRoot_of_isSymmetric hI hd hβ hdom) hβ'.1
    · obtain ⟨i, hi⟩ := not_forall.mp hdom
      have h2 : ¬ C.toWeight β i ≤ -2 := fun h =>
        hβ'.2 ⟨i, Finset.mem_univ i, (hC.eq_neg_single_of_toWeight_apply_le hd hβ h).symm⟩
      refine C.weylAlternant_eq_zero_of_apply_eq_zero (i := i) ?_
      have h3 : C.rho i = 1 := rfl
      rw [Pi.add_apply, h3]
      omega

end CartanDatum

end QuantumGroup
