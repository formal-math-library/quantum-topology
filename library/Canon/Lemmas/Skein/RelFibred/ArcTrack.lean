/-
The track of an arc of a surface under an isotopy, straightened near its two ends.
-/
import Canon.Lemmas.Skein.RelFibred.EndCurve

/-!
# The track of an arc, straightened near its ends

Let `c : [0, 1] → F` be an arc of a surface which starts along the axis of a half-plane chart
`χ₀` and ends along the axis of a half-plane chart `χ₁`, up to the depth `σ₀`, and let `Ψ u` be
a family of maps of the surface whose tracks of the two axes are transverse up to this depth
(`Skein.RelFibred.IsEndTrack`).  This file glues the straightened tracks of the two axes
(`Skein.RelFibred.endPoint`) to the track `σ ↦ Ψ u (c σ)` of the middle of the arc.  The curves
obtained do not depend on the time `u` near the two ends, so that they can be followed by an
ambient isotopy which fixes a neighbourhood of the boundary.

## Main definitions

* `Skein.RelFibred.arcTrack χ₀ χ₁ Ψ τ σ₀ ε c`: the straightened track of the arc `c`.
* `Skein.RelFibred.IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c`: the hypotheses on the data.

## Main results

* `Skein.RelFibred.IsArcTrack.continuousOn_arcTrack`,
  `Skein.RelFibred.IsArcTrack.contMDiffOn_arcTrack`: the straightened track is continuous in the
  time and the parameter, and smooth at the parameters in `(0, 1)`.
* `Skein.RelFibred.IsArcTrack.arcTrack_eq_of_notMem`: it does not move near the ends.
* `Skein.RelFibred.IsArcTrack.injective_mfderiv_arcTrack`: it is immersed where the track of
  the middle of the arc is.
* `Skein.RelFibred.IsArcTrack.image_arcTrack_eq`: at a time at which the tracks of the two axes
  lie on the axes, the straightened track has the image of the track of the arc.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {χ₀ χ₁ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {Ψ : ℝ → F → F} {τ : ℝ → ℝ}
  {σ₀ ρ ε : ℝ} {c : ℝ → F}

/-- The **straightened track** of the arc `c` under the maps `Ψ u`: at the parameters
`σ < σ₀` the straightened track of the axis of the chart `χ₀`, at the parameters `σ > 1 - σ₀`
the straightened track of the axis of the chart `χ₁`, run through backwards, and in between the
point `Ψ (τ u) (c σ)`. -/
def arcTrack (χ₀ χ₁ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (τ : ℝ → ℝ) (σ₀ ε : ℝ) (c : ℝ → F) (u σ : ℝ) : F :=
  if σ < σ₀ then endPoint χ₀ Ψ τ σ₀ ε u σ
  else if 1 - σ₀ < σ then endPoint χ₁ Ψ τ σ₀ ε u (1 - σ) else Ψ (τ u) (c σ)

/-- The data of a **straightened track of an arc**: the tracks of the axes of the charts `χ₀`
and `χ₁` under the maps `Ψ u` are transverse up to the depth `σ₀ < 1 / 2`, within the square of
half-width `ρ`; the time function `τ` is smooth with values in `(-1, 2)` and is the identity on
`[0, 1]`; the speed `ε > 0` of the straightened ends is so small that they stay in the square
and behind the tracks where the switch changes; and the arc `c` runs along the axis of `χ₀`
from its start and along the axis of `χ₁` to its end, up to the depth `σ₀`. -/
structure IsArcTrack (χ₀ χ₁ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (τ : ℝ → ℝ) (σ₀ ρ ε : ℝ) (c : ℝ → F) : Prop where
  /-- The track of the axis of the first chart is transverse. -/
  track₀ : IsEndTrack χ₀ Ψ σ₀ ρ
  /-- The track of the axis of the second chart is transverse. -/
  track₁ : IsEndTrack χ₁ Ψ σ₀ ρ
  /-- The two ends do not overlap. -/
  lt_half : σ₀ < 1 / 2
  /-- The time function is smooth. -/
  contDiff_time : ContDiff ℝ ∞ τ
  /-- The time function takes its values in `(-1, 2)`. -/
  time_mem : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2
  /-- The time function is the identity on `[0, 1]`. -/
  time_eq : ∀ u ∈ Icc (0 : ℝ) 1, τ u = u
  /-- The speed of the straightened ends is positive. -/
  eps_pos : 0 < ε
  /-- The straightened ends stay in the square. -/
  eps_lt : ε * σ₀ < ρ
  /-- The straightened start stays behind the track where the switch changes. -/
  low₀ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
    ε * σ ≤ (collarTrack χ₀ Ψ (u, σ, 0)).1
  /-- The straightened end stays behind the track where the switch changes. -/
  low₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
    ε * σ ≤ (collarTrack χ₁ Ψ (u, σ, 0)).1
  /-- The arc starts along the axis of the first chart. -/
  apply_start : ∀ σ ∈ Icc 0 σ₀, c σ = χ₀.symm (halfPoint σ 0)
  /-- The arc ends along the axis of the second chart. -/
  apply_end : ∀ σ ∈ Icc 0 σ₀, c (1 - σ) = χ₁.symm (halfPoint σ 0)

namespace IsArcTrack

/-- Up to the parameter `σ₀` the straightened track of an arc is the straightened track of the
axis of the first chart. -/
theorem arcTrack_of_le (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c) (u : ℝ) {σ : ℝ} (hσ : σ ≤ σ₀) :
    arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u σ = endPoint χ₀ Ψ τ σ₀ ε u σ := by
  have hpos := h.track₀.pos
  rcases hσ.lt_or_eq with hlt | heq
  · exact if_pos hlt
  · rw [heq, arcTrack, if_neg (lt_irrefl _), if_neg (by linarith [h.lt_half]),
      h.track₀.endPoint_of_ge h.time_mem ε u ⟨by linarith, le_rfl⟩,
      h.apply_start σ₀ ⟨hpos.le, le_rfl⟩]

/-- From the parameter `1 - σ₀` on the straightened track of an arc is the straightened track
of the axis of the second chart, run through backwards. -/
theorem arcTrack_of_ge (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c) (u : ℝ) {σ : ℝ}
    (hσ : 1 - σ₀ ≤ σ) :
    arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u σ = endPoint χ₁ Ψ τ σ₀ ε u (1 - σ) := by
  have hpos := h.track₁.pos
  have h1 : ¬ σ < σ₀ := by linarith [h.lt_half]
  rcases hσ.lt_or_eq with hlt | heq
  · rw [arcTrack, if_neg h1, if_pos hlt]
  · have e : c σ = c (1 - (1 - σ)) := by
      congr 1
      ring
    rw [arcTrack, if_neg h1, if_neg (by linarith),
      h.track₁.endPoint_of_ge h.time_mem ε u ⟨by linarith, by linarith⟩, e,
      h.apply_end (1 - σ) ⟨by linarith, by linarith⟩]

/-- Between the parameters `2 σ₀ / 3` and `1 - 2 σ₀ / 3` the straightened track of an arc is
its track. -/
theorem arcTrack_of_mem (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c) (u : ℝ) {σ : ℝ}
    (hσ : σ ∈ Icc (2 * σ₀ / 3) (1 - 2 * σ₀ / 3)) :
    arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u σ = Ψ (τ u) (c σ) := by
  have hpos := h.track₀.pos
  unfold arcTrack
  split_ifs with h1 h2
  · rw [h.track₀.endPoint_of_ge h.time_mem ε u ⟨hσ.1, h1.le⟩,
      h.apply_start σ ⟨by linarith [hσ.1], h1.le⟩]
  · have e : c σ = c (1 - (1 - σ)) := by
      congr 1
      ring
    rw [h.track₁.endPoint_of_ge h.time_mem ε u ⟨by linarith [hσ.2], by linarith⟩, e,
      h.apply_end (1 - σ) ⟨by linarith [hσ.2], by linarith⟩]
  · rfl

/-- **The ends do not move.**  At the parameters outside `[σ₀ / 3, 1 - σ₀ / 3]` the straightened
track of an arc does not depend on the time. -/
theorem arcTrack_eq_of_notMem (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c) (u u' : ℝ) {σ : ℝ}
    (hσ : σ ∉ Icc (σ₀ / 3) (1 - σ₀ / 3)) :
    arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u σ = arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u' σ := by
  have hpos := h.track₀.pos
  rcases lt_or_ge σ (σ₀ / 3) with h1 | h1
  · rw [h.arcTrack_of_le u (by linarith), h.arcTrack_of_le u' (by linarith),
      endPoint_of_le χ₀ Ψ τ ε hpos u h1.le, endPoint_of_le χ₀ Ψ τ ε hpos u' h1.le]
  · have h2 : 1 - σ₀ / 3 < σ := by
      by_contra hcon
      exact hσ ⟨h1, not_lt.1 hcon⟩
    rw [h.arcTrack_of_ge u (by linarith), h.arcTrack_of_ge u' (by linarith),
      endPoint_of_le χ₁ Ψ τ ε hpos u (by linarith), endPoint_of_le χ₁ Ψ τ ε hpos u' (by linarith)]

/-- The straightened track of a continuous arc is continuous in the time and the parameter. -/
theorem continuousOn_arcTrack (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c)
    (hΨ : Continuous fun q : ℝ × F => Ψ q.1 q.2) (hc : ContinuousOn c (Icc 0 1)) :
    ContinuousOn (fun q : ℝ × ℝ => arcTrack χ₀ χ₁ Ψ τ σ₀ ε c q.1 q.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hpos := h.track₀.pos
  have hlt := h.lt_half
  refine continuousOn_of_locally_continuousOn fun q hq => ?_
  rcases lt_or_ge q.2 σ₀ with h1 | h1
  · refine ⟨univ ×ˢ Iio σ₀, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, h1⟩, ?_⟩
    refine ((h.track₀.contMDiffOn_endPoint h.contDiff_time h.time_mem h.eps_pos.le
      h.eps_lt).continuousOn.mono ?_).congr ?_
    · rintro r ⟨hr, hr'⟩
      exact ⟨mem_univ _, hr.2.1, hr'.2.le⟩
    · rintro r ⟨-, hr'⟩
      exact h.arcTrack_of_le r.1 hr'.2.le
  · rcases lt_or_ge (1 - σ₀) q.2 with h2 | h2
    · refine ⟨univ ×ˢ Ioi (1 - σ₀), isOpen_univ.prod isOpen_Ioi, ⟨mem_univ _, h2⟩, ?_⟩
      have hcomp : ContinuousOn (fun r : ℝ × ℝ => endPoint χ₁ Ψ τ σ₀ ε r.1 (1 - r.2))
          (univ ×ˢ Icc (1 - σ₀) 1) :=
        ContinuousOn.comp (g := fun r : ℝ × ℝ => endPoint χ₁ Ψ τ σ₀ ε r.1 r.2)
          (f := fun r : ℝ × ℝ => (r.1, 1 - r.2))
          (h.track₁.contMDiffOn_endPoint h.contDiff_time h.time_mem h.eps_pos.le
            h.eps_lt).continuousOn (by fun_prop)
          fun r hr => ⟨mem_univ _, by linarith [hr.2.2], by linarith [hr.2.1]⟩
      refine (hcomp.mono ?_).congr ?_
      · rintro r ⟨hr, hr'⟩
        exact ⟨mem_univ _, hr'.2.le, hr.2.2⟩
      · rintro r ⟨-, hr'⟩
        exact h.arcTrack_of_ge r.1 hr'.2.le
    · refine ⟨univ ×ˢ Ioo (2 * σ₀ / 3) (1 - 2 * σ₀ / 3), isOpen_univ.prod isOpen_Ioo,
        ⟨mem_univ _, by linarith, by linarith⟩, ?_⟩
      have hmid : ContinuousOn (fun r : ℝ × ℝ => Ψ (τ r.1) (c r.2)) (univ ×ˢ Icc (0 : ℝ) 1) :=
        hΨ.comp_continuousOn
          ((h.contDiff_time.continuous.comp continuous_fst).continuousOn.prodMk
            (hc.comp continuousOn_snd fun r hr => hr.2))
      refine (hmid.mono inter_subset_left).congr ?_
      rintro r ⟨-, hr'⟩
      exact h.arcTrack_of_mem r.1 ⟨hr'.2.1.le, hr'.2.2.le⟩

/-- The straightened track of an arc which is smooth on `(0, 1)` is smooth in the time and the
parameter there. -/
theorem contMDiffOn_arcTrack (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψ q.1 q.2)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Ioo 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => arcTrack χ₀ χ₁ Ψ τ σ₀ ε c q.1 q.2)
      (univ ×ˢ Ioo (0 : ℝ) 1) := by
  have hpos := h.track₀.pos
  have hlt := h.lt_half
  refine contMDiffOn_of_locally_contMDiffOn fun q hq => ?_
  rcases lt_or_ge q.2 σ₀ with h1 | h1
  · refine ⟨univ ×ˢ Iio σ₀, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, h1⟩, ?_⟩
    refine ((h.track₀.contMDiffOn_endPoint h.contDiff_time h.time_mem h.eps_pos.le
      h.eps_lt).mono ?_).congr ?_
    · rintro r ⟨hr, hr'⟩
      exact ⟨mem_univ _, hr.2.1.le, hr'.2.le⟩
    · rintro r ⟨-, hr'⟩
      exact h.arcTrack_of_le r.1 hr'.2.le
  · rcases lt_or_ge (1 - σ₀) q.2 with h2 | h2
    · refine ⟨univ ×ˢ Ioi (1 - σ₀), isOpen_univ.prod isOpen_Ioi, ⟨mem_univ _, h2⟩, ?_⟩
      have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r : ℝ × ℝ => (r.1, 1 - r.2)) :=
        (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff
      have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
          (fun r : ℝ × ℝ => endPoint χ₁ Ψ τ σ₀ ε r.1 (1 - r.2)) (univ ×ˢ Icc (1 - σ₀) 1) :=
        ContMDiffOn.comp (g := fun r : ℝ × ℝ => endPoint χ₁ Ψ τ σ₀ ε r.1 r.2)
          (f := fun r : ℝ × ℝ => (r.1, 1 - r.2))
          (h.track₁.contMDiffOn_endPoint h.contDiff_time h.time_mem h.eps_pos.le h.eps_lt)
          hf.contMDiffOn fun r hr => ⟨mem_univ _, by linarith [hr.2.2], by linarith [hr.2.1]⟩
      refine (hcomp.mono ?_).congr ?_
      · rintro r ⟨hr, hr'⟩
        exact ⟨mem_univ _, hr'.2.le, hr.2.2.le⟩
      · rintro r ⟨-, hr'⟩
        exact h.arcTrack_of_ge r.1 hr'.2.le
    · refine ⟨univ ×ˢ Ioo (2 * σ₀ / 3) (1 - 2 * σ₀ / 3), isOpen_univ.prod isOpen_Ioo,
        ⟨mem_univ _, by linarith, by linarith⟩, ?_⟩
      have hτ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ × ℝ => τ r.1)
          (univ ×ˢ Ioo (0 : ℝ) 1) :=
        (h.contDiff_time.comp contDiff_fst).contMDiff.contMDiffOn
      have hc' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun r : ℝ × ℝ => c r.2)
          (univ ×ˢ Ioo (0 : ℝ) 1) :=
        hc.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.contMDiffOn fun r hr => hr.2
      have hmid : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun r : ℝ × ℝ => Ψ (τ r.1) (c r.2))
          (univ ×ˢ Ioo (0 : ℝ) 1) := hΨ.comp_contMDiffOn (hτ'.prodMk hc')
      refine (hmid.mono inter_subset_left).congr ?_
      rintro r ⟨-, hr'⟩
      exact h.arcTrack_of_mem r.1 ⟨hr'.2.1.le, hr'.2.2.le⟩

/-- **The straightened track of an arc is immersed**, at the times `u` in `[0, 1]` and the
parameters of `[σ₀ / 3, 1 - σ₀ / 3]`, if the track of the middle of the arc is. -/
theorem injective_mfderiv_arcTrack [IsManifold (𝓡∂ 2) ∞ F] (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {σ : ℝ} (hσ : σ ∈ Icc (σ₀ / 3) (1 - σ₀ / 3))
    (hmid : σ ∈ Icc σ₀ (1 - σ₀) →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => Ψ (τ u) (c t)) σ)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u) σ) := by
  have hpos := h.track₀.pos
  have hlt := h.lt_half
  rcases lt_or_ge σ σ₀ with h1 | h1
  · have he : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u =ᶠ[𝓝 σ] endPoint χ₀ Ψ τ σ₀ ε u := by
      filter_upwards [Iio_mem_nhds h1] with t ht
      exact h.arcTrack_of_le u (le_of_lt ht)
    rw [he.mfderiv_eq]
    exact h.track₀.injective_mfderiv_endPoint h.contDiff_time h.time_mem h.time_eq h.eps_pos
      h.eps_lt h.low₀ hu ⟨by linarith [hσ.1], h1⟩
  · rcases lt_or_ge (1 - σ₀) σ with h2 | h2
    · have he : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u =ᶠ[𝓝 σ]
          fun t => endPoint χ₁ Ψ τ σ₀ ε u (1 - t) := by
        filter_upwards [Ioi_mem_nhds h2] with t ht
        exact h.arcTrack_of_ge u (le_of_lt ht)
      have hmem : 1 - σ ∈ Ioo 0 σ₀ := ⟨by linarith [hσ.2], by linarith⟩
      have hD : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (endPoint χ₁ Ψ τ σ₀ ε u) (1 - σ) :=
        (h.track₁.contMDiffAt_endPoint h.contDiff_time h.time_mem h.eps_pos.le h.eps_lt u
          hmem).mdifferentiableAt (by simp)
      have hsub : HasFDerivAt (fun t : ℝ => 1 - t) (-ContinuousLinearMap.id ℝ ℝ) σ :=
        (hasFDerivAt_id σ).const_sub 1
      have hchain : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => endPoint χ₁ Ψ τ σ₀ ε u (1 - t)) σ =
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (endPoint χ₁ Ψ τ σ₀ ε u) (1 - σ)).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 1 - t) σ) :=
        mfderiv_comp σ hD hsub.differentiableAt.mdifferentiableAt
      rw [he.mfderiv_eq, hchain, mfderiv_eq_fderiv, hsub.fderiv]
      exact (h.track₁.injective_mfderiv_endPoint h.contDiff_time h.time_mem h.time_eq h.eps_pos
        h.eps_lt h.low₁ hu hmem).comp neg_injective
    · have he : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u =ᶠ[𝓝 σ] fun t => Ψ (τ u) (c t) := by
        filter_upwards [Ioo_mem_nhds (show 2 * σ₀ / 3 < σ by linarith)
          (show σ < 1 - 2 * σ₀ / 3 by linarith)] with t ht
        exact h.arcTrack_of_mem u ⟨ht.1.le, ht.2.le⟩
      rw [he.mfderiv_eq]
      exact hmid ⟨h1, h2⟩

/-- **The straightened track has the image of the track**, at a time `u` in `[0, 1]` at which
the tracks of the two axes lie on the axes up to the depth `σ₀`. -/
theorem image_arcTrack_eq (h : IsArcTrack χ₀ χ₁ Ψ τ σ₀ ρ ε c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hflat₀ : ∀ σ ∈ Icc 0 σ₀, (collarTrack χ₀ Ψ (u, σ, 0)).2 = 0)
    (hflat₁ : ∀ σ ∈ Icc 0 σ₀, (collarTrack χ₁ Ψ (u, σ, 0)).2 = 0) :
    arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u '' Icc 0 1 = (fun σ => Ψ u (c σ)) '' Icc 0 1 := by
  have hpos := h.track₀.pos
  have hlt := h.lt_half
  have hsplit : Icc (0 : ℝ) 1 = Icc 0 σ₀ ∪ Icc σ₀ (1 - σ₀) ∪ Icc (1 - σ₀) 1 := by
    rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith),
      Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  have hrefl : Icc (1 - σ₀) 1 = (fun t : ℝ => 1 - t) '' Icc 0 σ₀ := by
    rw [image_const_sub_Icc, sub_zero]
  have e0 : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u '' Icc 0 σ₀ = (fun σ => Ψ u (c σ)) '' Icc 0 σ₀ := by
    have e1 : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u '' Icc 0 σ₀ = endPoint χ₀ Ψ τ σ₀ ε u '' Icc 0 σ₀ :=
      image_congr fun t ht => h.arcTrack_of_le u ht.2
    have e2 : (fun σ => Ψ u (c σ)) '' Icc 0 σ₀ =
        (fun σ => Ψ u (χ₀.symm (halfPoint σ 0))) '' Icc 0 σ₀ :=
      image_congr fun t ht => by rw [h.apply_start t ht]
    rw [e1, e2, h.track₀.image_endPoint_eq h.contDiff_time h.time_mem h.time_eq h.eps_pos h.low₀
      hu hflat₀]
  have em : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u '' Icc σ₀ (1 - σ₀) =
      (fun σ => Ψ u (c σ)) '' Icc σ₀ (1 - σ₀) :=
    image_congr fun t ht => by
      rw [h.arcTrack_of_mem u ⟨by linarith [ht.1], by linarith [ht.2]⟩, h.time_eq u hu]
  have e1 : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u '' Icc (1 - σ₀) 1 =
      (fun σ => Ψ u (c σ)) '' Icc (1 - σ₀) 1 := by
    have e1 : arcTrack χ₀ χ₁ Ψ τ σ₀ ε c u '' Icc (1 - σ₀) 1 =
        endPoint χ₁ Ψ τ σ₀ ε u '' Icc 0 σ₀ := by
      rw [hrefl, image_image]
      exact image_congr fun t ht => by
        rw [h.arcTrack_of_ge u (by linarith [ht.2]), sub_sub_cancel]
    have e2 : (fun σ => Ψ u (c σ)) '' Icc (1 - σ₀) 1 =
        (fun σ => Ψ u (χ₁.symm (halfPoint σ 0))) '' Icc 0 σ₀ := by
      rw [hrefl, image_image]
      exact image_congr fun t ht => by rw [h.apply_end t ht]
    rw [e1, e2, h.track₁.image_endPoint_eq h.contDiff_time h.time_mem h.time_eq h.eps_pos h.low₁
      hu hflat₁]
  rw [hsplit, image_union, image_union, image_union, image_union, e0, em, e1]

end IsArcTrack

end Skein.RelFibred
