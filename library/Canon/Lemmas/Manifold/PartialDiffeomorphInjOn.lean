/-
Partial diffeomorphisms from maps injective on an open set.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Maps that are injective local diffeomorphisms on an open set

## Main results

* `Manifold.exists_partialDiffeomorph_of_injOn`: such a map is a partial diffeomorphism of the set
  onto its image.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A map that is injective on an open set and a local diffeomorphism at its points is a partial
diffeomorphism of the set onto its image. -/
theorem exists_partialDiffeomorph_of_injOn {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [Nonempty M]
    {n : WithTop ℕ∞} {f : M → M'} {U : Set M}
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I J n f x) (hi : InjOn f U) (hU : IsOpen U) :
    ∃ Φ : PartialDiffeomorph I J M M' n,
      Φ.source = U ∧ Φ.target = f '' U ∧ (Φ : M → M') = f := by
  have hopen : IsOpen (f '' U) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, he⟩ := hf x hx
    have h1 := (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hU)
      inter_subset_left).mem_nhds (mem_image_of_mem Φ ⟨hxΦ, hx⟩)
    rw [he hxΦ]
    refine mem_of_superset h1 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, he hy.1⟩
  refine ⟨{ toFun := f
            invFun := invFunOn f U
            source := U
            target := f '' U
            map_source' := fun x hx => mem_image_of_mem f hx
            map_target' := fun _ hy => invFunOn_mem hy
            left_inv' := fun x hx => hi.leftInvOn_invFunOn hx
            right_inv' := fun _ hy => invFunOn_eq hy
            open_source := hU
            open_target := hopen
            contMDiffOn_toFun := fun x hx => (hf x hx).contMDiffAt.contMDiffWithinAt
            contMDiffOn_invFun := ?_ }, rfl, rfl, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hd := hf x hx
  refine (hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h0 : hd.localInverse (f x) = x := hd.localInverse_left_inv hd.localInverse_mem_target
  filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source,
    hd.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (hd.localInverse (f x)) by rw [h0]; exact hU.mem_nhds hx)] with y hy1 hy2
  conv_lhs => rw [← hd.localInverse_right_inv hy1]
  exact hi.leftInvOn_invFunOn hy2

end Manifold

end
