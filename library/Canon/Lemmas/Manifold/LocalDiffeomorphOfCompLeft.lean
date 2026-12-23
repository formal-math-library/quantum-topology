/-
Left cancellation of local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Left cancellation of local diffeomorphisms

## Main results

* `IsLocalDiffeomorphAt.of_comp_left`: a continuous map whose composite with a local
  diffeomorphism is one is itself one.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Manifold

noncomputable section

/-- A map whose composite with a local diffeomorphism is one is itself one. -/
theorem IsLocalDiffeomorphAt.of_comp_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂]
    [NormedSpace 𝕜 E₂] [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] {H₁ H₂ H₃ : Type*}
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂}
    {I₃ : ModelWithCorners 𝕜 E₃ H₃} {M₁ M₂ M₃ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    {n : WithTop ℕ∞} {q : M₂ → M₃} {f : M₁ → M₂} {x : M₁} (hf : ContinuousAt f x)
    (hq : IsLocalDiffeomorphAt I₂ I₃ n q (f x)) (hqf : IsLocalDiffeomorphAt I₁ I₃ n (q ∘ f) x) :
    IsLocalDiffeomorphAt I₁ I₂ n f x := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := hq
  have hsymm : IsLocalDiffeomorphAt I₃ I₂ n Φ.symm ((q ∘ f) x) :=
    ⟨Φ.symm, by show q (f x) ∈ Φ.target; rw [hΦ hxΦ]; exact Φ.map_source' hxΦ, fun _ _ => rfl⟩
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp I₂ M₂ hqf hsymm) ?_
  filter_upwards [hf.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)] with y hy
  show Φ.symm (q (f y)) = f y
  rw [hΦ hy]
  exact Φ.left_inv' hy
