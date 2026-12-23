/-
Inverses of coordinates on pieces of a manifold with boundary.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Inverses of coordinates on pieces of a manifold with boundary

A map of a manifold, possibly with boundary, into a vector space which is smooth and injective on
an open compact piece and has bijective differentials there has a smooth inverse on the image of
the piece, as soon as the image has unique derivatives.

## Main results

* `Manifold.contMDiffOn_invFunOn_of_bijective_mfderiv`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [Nonempty M']

/-- The inverse of a coordinate on an open compact piece of a manifold with boundary is smooth on
the image of the piece. -/
theorem contMDiffOn_invFunOn_of_bijective_mfderiv {π : M' → E} {N : Set M'} (hN : IsOpen N)
    (hNc : IsCompact N) (hπ : ∀ x ∈ N, ContMDiffAt I' 𝓘(ℝ, E) ∞ π x) (hinj : InjOn π N)
    (hd : ∀ x ∈ N, Bijective (mfderiv I' 𝓘(ℝ, E) π x)) (hs : UniqueDiffOn ℝ (π '' N)) :
    ContMDiffOn 𝓘(ℝ, E) I' ∞ (invFunOn π N) (π '' N) := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hmem : ∀ u ∈ π '' N, invFunOn π N u ∈ N ∧ π (invFunOn π N u) = u := fun u hu =>
    ⟨invFunOn_mem hu, invFunOn_eq hu⟩
  have hπc : ContinuousOn π N := fun x hx => (hπ x hx).continuousAt.continuousWithinAt
  -- continuity
  have hc : ContinuousOn (invFunOn π N) (π '' N) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨π '' (N ∩ t),
      ((hNc.inter_right ht).image_of_continuousOn (hπc.mono inter_subset_left)).isClosed, ?_⟩
    ext u
    constructor
    · rintro ⟨hut, hu⟩
      exact ⟨⟨_, ⟨(hmem u hu).1, hut⟩, (hmem u hu).2⟩, hu⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hu⟩
      refine ⟨?_, hu⟩
      rw [mem_preimage, hinj.leftInvOn_invFunOn hx]
      exact hxt
  intro u hu
  set x₀ := invFunOn π N u
  obtain ⟨hx₀, hπx₀⟩ := hmem u hu
  set ψ := extChartAt I' x₀
  obtain ⟨U, hUo, hU⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I') x₀) N hN
  obtain ⟨O, hOo, hO⟩ := continuousOn_iff'.1 hc ψ.source (isOpen_extChartAt_source x₀)
  -- the coordinate in the chart
  have hsub : MapsTo ψ.symm (ψ.target ∩ U) N := fun y hy => by
    have : y ∈ U ∩ ψ.target := ⟨hy.2, hy.1⟩
    rw [← hU] at this
    exact this.1
  have hG : ContDiffOn ℝ ∞ (π ∘ ψ.symm) (ψ.target ∩ U) := contMDiffOn_iff_contDiffOn.1
    (ContMDiffOn.comp (fun x hx => (hπ x hx).contMDiffWithinAt)
      ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) hsub)
  have hu' : UniqueDiffOn ℝ (ψ.target ∩ U) := (uniqueDiffOn_extChartAt_target x₀).inter hUo
  have hinv : ∀ y ∈ ψ.target ∩ U,
      (fderivWithin ℝ (π ∘ ψ.symm) (ψ.target ∩ U) y).IsInvertible := by
    intro y hy
    let D : E' →L[ℝ] E := mfderiv I' 𝓘(ℝ, E) π (ψ.symm y)
    let B' : E' →L[ℝ] E' := mfderivWithin 𝓘(ℝ, E') I' ψ.symm (range I') y
    obtain ⟨B, hB⟩ : B'.IsInvertible := isInvertible_mfderivWithin_extChartAt_symm hy.1
    have hD : Bijective D := hd _ (hsub hy)
    let A : E' ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap hD).toContinuousLinearEquiv
    have h1 := ((hπ _ (hsub hy)).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt y
      (mdifferentiableWithinAt_extChartAt_symm hy.1).hasMFDerivWithinAt
    have h2 : HasFDerivWithinAt (π ∘ ψ.symm) (D.comp B') (ψ.target ∩ U) y :=
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1).mono
        (inter_subset_left.trans (extChartAt_target_subset_range x₀))
    rw [h2.fderivWithin (hu' y hy)]
    refine ⟨B.trans A, ?_⟩
    ext v
    show A (B v) = D (B' v)
    rw [← hB]
    rfl
  -- the inverse in the chart
  have hmaps : MapsTo (ψ ∘ invFunOn π N) (π '' N ∩ O) (ψ.target ∩ U) := fun v hv => by
    have hvs : invFunOn π N v ∈ ψ.source := by
      have : v ∈ O ∩ π '' N := ⟨hv.2, hv.1⟩
      rw [← hO] at this
      exact this.1
    have : ψ (invFunOn π N v) ∈ ψ.symm ⁻¹' N ∩ ψ.target :=
      ⟨by rw [mem_preimage, ψ.left_inv hvs]; exact (hmem v hv.1).1, ψ.map_source hvs⟩
    rw [hU] at this
    exact ⟨this.2, this.1⟩
  have hsrc : ∀ v ∈ π '' N ∩ O, invFunOn π N v ∈ ψ.source := fun v hv => by
    have : v ∈ O ∩ π '' N := ⟨hv.2, hv.1⟩
    rw [← hO] at this
    exact this.1
  have hh : ContDiffOn ℝ ∞ (ψ ∘ invFunOn π N) (π '' N ∩ O) := by
    refine contDiffOn_of_comp_left (hs.inter hOo) hu' hG hinv hmaps
      ((continuousOn_extChartAt x₀).comp (hc.mono inter_subset_left) hsrc)
      (contDiffOn_id.congr fun v hv => ?_)
    show π (ψ.symm (ψ (invFunOn π N v))) = id v
    rw [ψ.left_inv (hsrc v hv)]
    exact (hmem v hv.1).2
  have huO : u ∈ O := by
    have : u ∈ invFunOn π N ⁻¹' ψ.source ∩ π '' N := ⟨mem_extChartAt_source x₀, hu⟩
    rw [hO] at this
    exact this.1
  refine contMDiffWithinAt_iff_target.2 ⟨hc u hu, ?_⟩
  exact ((hh u ⟨hu, huO⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (hOo.mem_nhds huO))).contMDiffWithinAt

end Manifold

end
