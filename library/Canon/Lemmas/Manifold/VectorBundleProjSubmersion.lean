import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The projection of a smooth vector bundle is a submersion

The differential of the projection of a smooth real vector bundle to its base is onto at every
point of the total space: through every point there is a local section, with constant coordinate
in a trivialization.
-/

namespace Bundle

open Set
open scoped Manifold ContDiff Topology

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)]
  [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]

/-- The projection of a smooth vector bundle is a submersion: its differential is onto at every
point of the total space. -/
theorem surjective_mfderiv_totalSpaceProj (z : TotalSpace F E) :
    Function.Surjective (mfderiv (IB.prod 𝓘(ℝ, F)) IB (π F E) z) := by
  set e := trivializationAt F E z.proj with he
  have hz : z ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hb : z.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E z.proj
  -- the local section through `z` with constant coordinate in the trivialization
  let s : B → TotalSpace F E := fun y => e.toOpenPartialHomeomorph.symm (y, (e z).2)
  have hsz : s z.proj = z := by
    have h1 : (z.proj, (e z).2) = e z := by
      rw [← e.coe_fst hz]
    change e.toOpenPartialHomeomorph.symm (z.proj, (e z).2) = z
    rw [h1]
    exact e.toOpenPartialHomeomorph.left_inv hz
  have hmem : (z.proj, (e z).2) ∈ e.target := by
    rw [e.target_eq]
    exact ⟨hb, mem_univ _⟩
  have hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) s z.proj := by
    have h1 : ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ e.toOpenPartialHomeomorph.symm
        (z.proj, (e z).2) :=
      (e.contMDiffOn_symm (IB := IB) (n := ∞)).contMDiffAt (e.open_target.mem_nhds hmem)
    have h2 : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) ∞ (fun y : B => (y, (e z).2)) z.proj :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (h1.comp z.proj h2).mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) IB (π F E) (s z.proj) :=
    (contMDiff_proj E (n := ∞)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z.proj hπ hs
  have hid : (π F E ∘ s) =ᶠ[𝓝 z.proj] id := by
    filter_upwards [e.open_baseSet.mem_nhds hb] with y hy
    exact e.proj_symm_apply' hy
  rw [hid.mfderiv_eq, mfderiv_id, hsz] at hcomp
  intro v
  exact ⟨mfderiv IB (IB.prod 𝓘(ℝ, F)) s z.proj v,
    (congrArg (fun A : EB →L[ℝ] EB => A v) hcomp).symm⟩

end Bundle
