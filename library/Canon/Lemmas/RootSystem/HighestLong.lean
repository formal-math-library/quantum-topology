/-
The highest root of an indecomposable Cartan datum of finite type is a long root.
-/
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.RootNorm
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The highest root is long

Let `C` be an indecomposable Cartan datum of finite type with highest root `θ`.

* `QuantumGroup.CartanDatum.IsFiniteType.rootNorm_le_rootNorm_highestRoot`: no root is longer
  than `θ`.  The roots of the length of a root `β` are stable under the simple reflections, so
  they have a greatest element `β'`, with a dominant weight; as `β' ≤ θ` and both weights are
  dominant, `(θ, θ) ≥ (β', θ) ≥ (β', β')`.
* `QuantumGroup.CartanDatum.IsFiniteType.rootNorm_highestRoot_ne_of_cartan_eq_F₄`,
  `QuantumGroup.CartanDatum.IsFiniteType.rootNorm_highestRoot_ne_of_cartan_eq_G₂`: in a datum
  with the Cartan matrix `F₄` or `G₂` of Mathlib the highest root does not have the length of
  the first simple root, which is short.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The highest root of an indecomposable datum of finite type is a long root: no root has a
greater square length. -/
theorem IsFiniteType.rootNorm_le_rootNorm_highestRoot (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.rootNorm β ≤ C.rootNorm C.highestRoot := by
  have hθ := hC.isGreatest_highestRoot hI
  have hstable : ∀ i, ∀ γ ∈ {γ | γ ∈ C.roots ∧ C.rootNorm γ = C.rootNorm β},
      C.rootReflection i γ ∈ {γ | γ ∈ C.roots ∧ C.rootNorm γ = C.rootNorm β} :=
    fun i γ hγ => And.intro (C.rootReflection_mem_roots i hγ.1)
      (by rw [rootNorm_rootReflection, hγ.2])
  obtain ⟨b, hb⟩ := hC.exists_isGreatest_of_stable hI
    (S := {γ | γ ∈ C.roots ∧ C.rootNorm γ = C.rootNorm β}) ⟨β, hβ, rfl⟩ (fun _ h => h.1) hstable
  have hbdom : 0 ≤ C.toWeight b := fun i =>
    IsFiniteType.toWeight_nonneg_of_maximal hstable ⟨hb.1, fun _ hγ _ => hb.2 hγ⟩ i
  have hθdom : 0 ≤ C.toWeight C.highestRoot := fun i =>
    IsFiniteType.toWeight_nonneg_of_maximal (S := C.roots)
      (fun i _ hγ => C.rootReflection_mem_roots i hγ) ⟨hθ.1, fun _ hγ _ => hθ.2 hγ⟩ i
  have hle : 0 ≤ C.highestRoot - b := sub_nonneg.2 (hθ.2 hb.1.1)
  have h1 := C.form_nonneg hle hθdom
  have h2 := C.form_nonneg hle hbdom
  rw [form_sub_left] at h1 h2
  rw [← hb.1.2]
  unfold rootNorm
  rw [C.form_toWeight_comm C.highestRoot b] at h2
  linarith

/-- In a datum with the Cartan matrix `F₄` the highest root does not have the length of the
first simple root. -/
theorem IsFiniteType.rootNorm_highestRoot_ne_of_cartan_eq_F₄ (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (e : I ≃ Fin 4) {j : I} (hej : e j = 0)
    (he : ∀ i l, C.cartan i l = CartanMatrix.F₄ (e i) (e l)) :
    C.rootNorm C.highestRoot ≠ 2 * C.d j := by
  obtain rfl : j = e.symm 0 := by rw [← hej, e.symm_apply_apply]
  have h01 := C.symm (e.symm 0) (e.symm 1)
  have h12 := C.symm (e.symm 1) (e.symm 2)
  simp only [he, e.apply_symm_apply] at h01 h12
  have e01 : CartanMatrix.F₄ 0 1 = -1 := by decide
  have e10 : CartanMatrix.F₄ 1 0 = -1 := by decide
  have e12 : CartanMatrix.F₄ 1 2 = -2 := by decide
  have e21 : CartanMatrix.F₄ 2 1 = -1 := by decide
  rw [e01, e10] at h01
  rw [e12, e21] at h12
  have h := hC.rootNorm_le_rootNorm_highestRoot C hI (C.single_mem_roots (e.symm 2))
  rw [rootNorm_single] at h
  have hd : (0 : ℤ) < C.d (e.symm 0) := by exact_mod_cast C.d_pos _
  intro heq
  linarith

/-- In a datum with the Cartan matrix `G₂` the highest root does not have the length of the
first simple root. -/
theorem IsFiniteType.rootNorm_highestRoot_ne_of_cartan_eq_G₂ (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (e : I ≃ Fin 2) {j : I} (hej : e j = 0)
    (he : ∀ i l, C.cartan i l = CartanMatrix.G₂ (e i) (e l)) :
    C.rootNorm C.highestRoot ≠ 2 * C.d j := by
  obtain rfl : j = e.symm 0 := by rw [← hej, e.symm_apply_apply]
  have h01 := C.symm (e.symm 0) (e.symm 1)
  simp only [he, e.apply_symm_apply] at h01
  have e01 : CartanMatrix.G₂ 0 1 = -3 := by decide
  have e10 : CartanMatrix.G₂ 1 0 = -1 := by decide
  rw [e01, e10] at h01
  have h := hC.rootNorm_le_rootNorm_highestRoot C hI (C.single_mem_roots (e.symm 1))
  rw [rootNorm_single] at h
  have hd : (0 : ℤ) < C.d (e.symm 0) := by exact_mod_cast C.d_pos _
  intro heq
  linarith

end CartanDatum

end QuantumGroup
