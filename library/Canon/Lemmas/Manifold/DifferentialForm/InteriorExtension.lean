/-
Forms with compact support in the interior of a manifold with boundary, on a larger manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.EmbeddedExtension

/-!
# Forms with compact support in the interior

Let `f` be an injective smooth map with invertible differentials between manifolds of the same
dimension, such as the inclusion of a manifold with boundary into an open manifold.  A smooth form
on the source with compact support in the interior extends by zero to the target.

## Main result

* `Manifold.exists_isSmoothForm_pullback_eq_of_isCompact`: the extension exists.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : S → N} {k : ℕ}

/-- The inverse of an injective smooth map with invertible differentials is smooth at the images of
interior points, and these images are inner points of the range. -/
theorem contMDiffAt_invFun_of_bijective [Nonempty S] (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (hd : ∀ x, Bijective (mfderiv I J f x)) {x : S} (hx : I.IsInteriorPoint x) :
    ContMDiffAt J I ∞ (invFun f) (f x) ∧ f '' I.interior S ∈ 𝓝 (f x) := by
  have hloc := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hx
    (Eventually.of_forall fun y => hf.contMDiffAt) (hd x)
  have hsrc : hloc.localInverse.source ∈ 𝓝 (f x) :=
    hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
  have hg : ContMDiffAt J I ∞ (invFun f) (f x) := by
    refine (hloc.localInverse_contMDiffOn.contMDiffAt hsrc).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with y hy
    refine hinj ?_
    rw [hloc.localInverse_right_inv hy]
    exact invFun_eq ⟨_, hloc.localInverse_right_inv hy⟩
  refine ⟨hg, ?_⟩
  have h1 : invFun f ⁻¹' I.interior S ∈ 𝓝 (f x) := hg.continuousAt.preimage_mem_nhds <| by
    rw [leftInverse_invFun hinj x]
    exact (I.isOpen_interior (n := ∞) (by simp)).mem_nhds hx
  filter_upwards [hsrc, h1] with y hy hy'
  exact ⟨_, hy', invFun_eq ⟨_, hloc.localInverse_right_inv hy⟩⟩

/-- **Extension by zero.**  A smooth form with compact support in the interior is the pull-back of
a smooth form which vanishes off the image of the support. -/
theorem exists_isSmoothForm_pullback_eq_of_isCompact [T2Space N] (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (hd : ∀ x, Bijective (mfderiv I J f x)) {K : Set S} (hK : IsCompact K)
    (hKi : K ⊆ I.interior S) {ζ : (x : S) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hζ : IsSmoothForm I ζ) (h₀ : ∀ x ∉ K, ζ x = 0) :
    ∃ η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm J η ∧ (∀ y ∉ f '' K, η y = 0) ∧ pullback I J f η = ζ := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, isSmoothForm_zero, fun _ _ => rfl, funext fun x => isEmptyElim x⟩
  have hg {x : S} (hx : x ∈ I.interior S) := contMDiffAt_invFun_of_bijective hf hinj hd hx
  have hgf : invFun f ∘ f = id := funext fun x => leftInverse_invFun hinj x
  set U := f '' I.interior S
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hg hx).2)
  set η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ :=
    fun y => if y ∈ U then pullback J I (invFun f) ζ y else 0
  have hη0 : ∀ y ∉ f '' K, η y = 0 := fun y hy => by
    by_cases hyU : y ∈ U
    · obtain ⟨x, hx, rfl⟩ := hyU
      refine (if_pos (mem_image_of_mem f hx)).trans ?_
      ext v
      rw [pullback_apply, leftInverse_invFun hinj x, h₀ x fun h => hy (mem_image_of_mem f h)]
      rfl
    · exact if_neg hyU
  refine ⟨η, isSmoothForm_of_pullback_on_open hU (hK.image hf.continuous).isClosed
    (image_mono hKi) ?_ hζ (fun y hy => if_pos hy) hη0, hη0, funext fun x => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg hx).1.contMDiffWithinAt
  · by_cases hx : x ∈ K
    · have h1 : η (f x) = pullback J I (invFun f) ζ (f x) := if_pos (mem_image_of_mem f (hKi hx))
      have h2 : pullback I J f η x = pullback I J f (pullback J I (invFun f) ζ) x := by
        ext v
        rw [pullback_apply, h1]
        rfl
      rw [h2, ← BoundaryKernel.pullback_comp_apply ((hg (hKi hx)).1.mdifferentiableAt (by simp))
        (hf.contMDiffAt.mdifferentiableAt (by simp)), hgf]
      ext v
      rw [pullback_apply, mfderiv_id]
      rfl
    · ext v
      rw [pullback_apply, hη0 _ fun h => hx ((hinj.mem_set_image).1 h), h₀ x hx]
      rfl

end Manifold
