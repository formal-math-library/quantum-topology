/-
The highest root and the highest short root of a Cartan datum through dominance.
-/
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# Highest roots are the dominant ones

For an indecomposable Cartan datum of finite type the highest root is the only long root with a
dominant weight, and the highest short root is the only short root with a dominant weight.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.eq_highestRoot_iff`
* `QuantumGroup.CartanDatum.IsFiniteType.eq_highestShortRoot_iff`
-/

namespace QuantumGroup.CartanDatum.IsFiniteType

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- A root `β` with a dominant weight below a root `θ` that is not longer is `θ`. -/
theorem eq_of_le_of_rootNorm_le (hC : C.IsFiniteType) {β θ : I → ℤ} (hle : β ≤ θ)
    (hn : C.rootNorm θ ≤ C.rootNorm β) (hdom : ∀ i, 0 ≤ C.toWeight β i) : β = θ := by
  have h1 := C.form_nonneg (sub_nonneg.2 hle) hdom
  have h2 := C.rootNorm_add (θ - β) β
  rw [sub_add_cancel] at h2
  have h3 := hC.rootNorm_nonneg (θ - β)
  exact (sub_eq_zero.1 (hC.eq_zero_of_rootNorm_eq_zero (by omega))).symm

/-- **The highest root** of an indecomposable datum of finite type is the unique long root whose
weight is dominant. -/
theorem eq_highestRoot_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {β : I → ℤ} :
    β = C.highestRoot ↔ (β ∈ C.roots ∧ ∀ γ ∈ C.roots, C.rootNorm γ ≤ C.rootNorm β) ∧
      ∀ i, 0 ≤ C.toWeight β i := by
  classical
  have hθ := hC.isGreatest_highestRoot hI
  constructor
  · rintro rfl
    exact ⟨⟨hθ.1, fun γ hγ => hC.rootNorm_le_rootNorm_highestRoot C hI hγ⟩,
      hC.toWeight_highestRoot_nonneg C hI⟩
  · rintro ⟨⟨hβ, hlong⟩, hdom⟩
    exact hC.eq_of_le_of_rootNorm_le (hθ.2 hβ) (hlong _ hθ.1) hdom

/-- **The highest short root** of an indecomposable datum of finite type is the unique short root
whose weight is dominant. -/
theorem eq_highestShortRoot_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {β : I → ℤ} :
    β = C.highestShortRoot ↔ β ∈ C.shortRoots ∧ ∀ i, 0 ≤ C.toWeight β i := by
  classical
  have hφ := hC.isGreatest_highestShortRoot hI
  constructor
  · rintro rfl
    exact ⟨hφ.1, hC.toWeight_highestShortRoot_nonneg C hI⟩
  · rintro ⟨hβ, hdom⟩
    exact hC.eq_of_le_of_rootNorm_le (hφ.2 hβ) (hφ.1.2 _ hβ.1) hdom

end QuantumGroup.CartanDatum.IsFiniteType
