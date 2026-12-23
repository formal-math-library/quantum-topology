/-
Coordinates next to the two ends of an arc over one boundary point.
-/
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TangleStack
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Coordinates next to the ends of an arc

Let a band start and end over the boundary point `x₀` of a surface, at the heights `h₀ ≠ h₁`.
Over a neighbourhood of `x₀` there are coordinates `(z, c) ∈ ℂ × ℝ`, `0 ≤ re z`, of the thickened
surface in which the point `(x₀, h₁ + (h₀ - h₁) u)` is `(0, u)` and `c` increases along the core
of the band both at its first and at its last parameters: `c` is a height corrected by linear
functions of `z` which grow away from the ends, blended linearly in the height.

## Main definitions and statements

* `Skein.IsArcChart`: such coordinates.
* `Skein.IsArcChart.exists_of_band`: the coordinates exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The domain of the coordinates: the half-disc of radius `R` times the line. -/
def arcBox (R : ℝ) : Set (ℂ × ℝ) :=
  {p | 0 ≤ p.1.re ∧ ‖p.1‖ < R}

/-- `κ` and `χ` are inverse smooth coordinates of the thickened surface on the open set `O`, with
values in `Skein.arcBox R`, in which the segment over `x₀` between the heights `h₁` and `h₀` is
`{0} × [0, 1]` and the boundary is `re = 0`. -/
structure IsArcChart (x₀ : S) (h₀ h₁ R : ℝ) (O : Set (S × ℝ)) (κ : S × ℝ → ℂ × ℝ)
    (χ : ℂ × ℝ → S × ℝ) : Prop where
  pos : 0 < R
  isOpen : IsOpen O
  contMDiffOn_toCoord : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ κ O
  contMDiffOn_ofCoord : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ χ (arcBox R)
  ofCoord_mem : ∀ p ∈ arcBox R, χ p ∈ O ∧ κ (χ p) = p
  toCoord_mem : ∀ y ∈ O, κ y ∈ arcBox R ∧ χ (κ y) = y
  boundary_iff : ∀ p ∈ arcBox R,
    χ p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1.re = 0
  segment : ∀ u, χ (0, u) = (x₀, h₁ + (h₀ - h₁) * u)

namespace IsArcChart

variable {x₀ : S} {h₀ h₁ R : ℝ} {O : Set (S × ℝ)} {κ : S × ℝ → ℂ × ℝ} {χ : ℂ × ℝ → S × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinates of a point of the segment. -/
theorem toCoord_segment (h : IsArcChart x₀ h₀ h₁ R O κ χ) (u : ℝ) :
    (x₀, h₁ + (h₀ - h₁) * u) ∈ O ∧ κ (x₀, h₁ + (h₀ - h₁) * u) = (0, u) := by
  rw [← h.segment u]
  exact h.ofCoord_mem _ ⟨le_of_eq (by simp), by simpa using h.pos⟩

/-- **Coordinates adapted to a band.**  Let `b` be a smooth rectangle of the thickened surface
with injective differential, which meets the boundary at its ends only, and whose ends lie over
`x₀` at middles of the different heights `h₀`, `h₁`.  Then coordinates over a given
neighbourhood `W` of `x₀` exist in which the second coordinate increases along the core near
both ends. -/
theorem exists_of_band {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (hvert : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (b (t, s)).1 = x₀)
    {h₀ h₁ : ℝ} (h0 : (b (0, 0)).2 = h₀) (h1 : (b (1, 0)).2 = h₁) (hne : h₀ ≠ h₁)
    {W : Set S} (hW : IsOpen W) (hxW : x₀ ∈ W) :
    ∃ (R : ℝ) (O : Set (S × ℝ)) (κ : S × ℝ → ℂ × ℝ) (χ : ℂ × ℝ → S × ℝ) (t₀ : ℝ),
      IsArcChart x₀ h₀ h₁ R O κ χ ∧ (∀ y ∈ O, y.1 ∈ W) ∧ 0 < t₀ ∧ t₀ < 1 / 4 ∧
      (∀ t ∈ Icc 0 t₀, b (t, 0) ∈ O ∧
        0 < derivWithin (fun t => (κ (b (t, 0))).2) (Icc 0 t₀) t) ∧
      ∀ t ∈ Icc (1 - t₀) 1, b (t, 0) ∈ O ∧
        0 < derivWithin (fun t => (κ (b (t, 0))).2) (Icc (1 - t₀) 1) t := by
  classical
  set φ := extChartAt (𝓡∂ 2) x₀ with hφdef
  set θ₀ : ℝ := φ x₀ 1
  have hφ0 : φ x₀ 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff (I := 𝓡∂ 2)).1 hx₀
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    have h' : φ x₀ ∈ frontier {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} := h
    rw [frontier_halfSpace] at h'
    exact h'.symm
  let toC : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => ⟨v 0, v 1 - θ₀⟩
  let ofC : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => !₂[z.re, z.im + θ₀]
  have htoC : ContDiff ℝ ∞ toC := by
    have e : toC = fun v => ((v 0 : ℝ) : ℂ) + (((v 1 - θ₀ : ℝ)) : ℂ) * Complex.I := by
      funext v; exact Complex.ext (by simp [toC]) (by simp [toC])
    rw [e]
    have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (Complex.ofRealCLM.contDiff.comp (hp 0)).add
      ((Complex.ofRealCLM.contDiff.comp ((hp 1).sub contDiff_const)).mul contDiff_const)
  have hofC : ContDiff ℝ ∞ ofC := contDiff_piLp' 2 fun i => by
    fin_cases i
    · show ContDiff ℝ ∞ fun z : ℂ => z.re
      exact Complex.reCLM.contDiff
    · show ContDiff ℝ ∞ fun z : ℂ => z.im + θ₀
      exact Complex.imCLM.contDiff.add contDiff_const
  have htc : ∀ z, toC (ofC z) = z := fun z => Complex.ext (by simp [toC, ofC]) (by simp [toC, ofC])
  have hct : ∀ v, ofC (toC v) = v := fun v => by
    ext i
    fin_cases i <;> simp [toC, ofC]
  have hofC0 : ofC 0 = φ x₀ := by
    ext i
    fin_cases i
    · simp [ofC, hφ0]
    · simp [ofC, θ₀]
  -- the target of the chart contains a half-disc about the point
  have htarget : ∃ R₁ > 0, ∀ z : ℂ, 0 ≤ z.re → ‖z‖ < R₁ →
      ofC z ∈ φ.target ∧ φ.symm (ofC z) ∈ W := by
    have hnhds : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝[range (𝓡∂ 2)] φ x₀ := by
      refine inter_mem (extChartAt_target_mem_nhdsWithin x₀) ?_
      refine ((continuousAt_extChartAt_symm x₀).continuousWithinAt.preimage_mem_nhdsWithin ?_)
      rw [extChartAt_to_inv x₀]
      exact hW.mem_nhds hxW
    rw [mem_nhdsWithin] at hnhds
    obtain ⟨U, hU, hxU, hUs⟩ := hnhds
    obtain ⟨R₁, hR₁, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hofC.continuous) 0
      (by rw [mem_preimage, hofC0]; exact hxU)
    refine ⟨R₁, hR₁, fun z hz hn => hUs ⟨hball (by simpa using hn), ?_⟩⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [ofC] using hz
  obtain ⟨R₁, hR₁, hR₁t⟩ := htarget
  -- the band in the chart, and its differential at the middles of its ends
  let F : ℝ × ℝ → ℂ × ℝ := fun p => (toC (φ (b p).1), ((b p).2 - h₁) / (h₀ - h₁))
  let χ₀ : ℂ × ℝ → S × ℝ := fun q => (φ.symm (ofC q.1), h₁ + (h₀ - h₁) * q.2)
  have hd : (h₀ - h₁) ≠ 0 := sub_ne_zero.2 hne
  set N : Set (ℝ × ℝ) := bandRect ∩ (fun p => (b p).1) ⁻¹' φ.source
  have hmemN : ∀ t ∈ ({0, 1} : Set ℝ), (t, (0 : ℝ)) ∈ N := by
    intro t ht
    refine ⟨⟨?_, by norm_num, by norm_num⟩, ?_⟩
    · rcases ht with rfl | rfl <;> simp
    · show (b (t, 0)).1 ∈ φ.source
      rw [hvert t ht 0 ⟨by norm_num, by norm_num⟩]
      exact mem_extChartAt_source x₀
  have hNnhds : ∀ p ∈ N, N ∈ 𝓝[bandRect] p := fun p hp =>
    inter_mem self_mem_nhdsWithin
        ((continuous_fst.comp_continuousOn hb.continuousOn).continuousWithinAt
      hp.1 |>.preimage_mem_nhdsWithin ((isOpen_extChartAt_source x₀).mem_nhds hp.2))
  have hFsm : ContDiffOn ℝ ∞ F N := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p => φ (b p).1) N :=
      (contMDiffOn_extChartAt (x := x₀) (n := ∞)).comp
        ((contMDiff_fst.comp_contMDiffOn hb).mono inter_subset_left)
        (fun p hp => by simpa [hφdef, extChartAt_source] using hp.2)
    have h2 : ContDiffOn ℝ ∞ (fun p => (b p).2) N :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiff_snd.comp_contMDiffOn hb).mono inter_subset_left)
    exact (htoC.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h1)).prodMk
      ((h2.sub contDiffOn_const).div_const _)
  have hFlin : ∀ t ∈ ({0, 1} : Set ℝ), ∃ (D : ℝ × ℝ →L[ℝ] ℂ × ℝ),
      HasFDerivWithinAt F D bandRect (t, 0) ∧ (D (0, 1)).1 = 0 ∧ (D (1, 0)).1 ≠ 0 := by
    intro t ht
    have hp := hmemN t ht
    have hFd : DifferentiableWithinAt ℝ F bandRect (t, 0) :=
      ((hFsm.differentiableOn (by simp)) _ hp).mono_of_mem_nhdsWithin (hNnhds _ hp)
    set D := fderivWithin ℝ F bandRect (t, 0)
    have hu : UniqueDiffWithinAt ℝ bandRect (t, 0) :=
      HalfPlaneBand.uniqueDiffOn_bandRect _ hp.1
    have hDinj : Function.Injective D := by
      have heq : ∀ p ∈ N, χ₀ (F p) = b p := by
        intro p hp'
        refine Prod.ext ?_ ?_
        · show φ.symm (ofC (toC (φ (b p).1))) = (b p).1
          rw [hct]
          exact φ.left_inv hp'.2
        · show h₁ + (h₀ - h₁) * (((b p).2 - h₁) / (h₀ - h₁)) = (b p).2
          field_simp
          ring
      let Z : Set (ℂ × ℝ) := {q | 0 ≤ q.1.re ∧ ofC q.1 ∈ φ.target}
      have hχd : MDifferentiableWithinAt 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) χ₀ Z (F (t, 0)) := by
        have hsm : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ χ₀ Z :=
          ((contMDiffOn_extChartAt_symm x₀).comp
            (hofC.comp contDiff_fst).contMDiff.contMDiffOn fun q hq => hq.2).prodMk
            (contDiff_const.add (contDiff_const.mul contDiff_snd)).contMDiff.contMDiffOn
        refine (hsm _ ⟨?_, ?_⟩).mdifferentiableWithinAt (by simp)
        · have : φ (b (t, 0)).1 ∈ range (𝓡∂ 2) :=
            extChartAt_target_subset_range x₀ (φ.map_source hp.2)
          rw [range_modelWithCornersEuclideanHalfSpace] at this
          simpa [F, toC] using this
        · show ofC (toC (φ (b (t, 0)).1)) ∈ φ.target
          rw [hct]
          exact φ.map_source hp.2
      have hFm : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) F bandRect (t, 0) D :=
        hFd.hasFDerivWithinAt.hasMFDerivWithinAt
      have hcomp := hχd.hasMFDerivWithinAt.comp (t, (0 : ℝ))
        (hFm.mono (inter_subset_left : N ⊆ bandRect)) fun p hp' => by
          refine ⟨?_, ?_⟩
          · have : φ (b p).1 ∈ range (𝓡∂ 2) :=
              extChartAt_target_subset_range x₀ (φ.map_source hp'.2)
            rw [range_modelWithCornersEuclideanHalfSpace] at this
            simpa [F, toC] using this
          · show ofC (toC (φ (b p).1)) ∈ φ.target
            rw [hct]
            exact φ.map_source hp'.2
      have hcomp' := (hcomp.congr_of_eventuallyEq (f₁ := b)
        (eventually_of_mem self_mem_nhdsWithin fun p hp' => (heq p hp').symm)
        (heq _ hp).symm).mono_of_mem_nhdsWithin (hNnhds _ hp)
      have hb' := hcomp'.mfderivWithin hu.uniqueMDiffWithinAt
      intro v w hvw
      refine hinj (t, 0) hp.1 ?_
      rw [hb']
      show (mfderivWithin 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) χ₀ Z (F (t, 0))) (D v) =
        (mfderivWithin 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) χ₀ Z (F (t, 0))) (D w)
      rw [hvw]
    have hvD : (D (0, 1)).1 = 0 := by
      have hd1 : HasDerivWithinAt (fun s : ℝ => (F (t, s)).1) (D (0, 1)).1 (Icc (-1) 1) 0 := by
        have h := hFd.hasFDerivWithinAt.comp_hasDerivWithinAt (x := (0 : ℝ))
          (f := fun s : ℝ => ((t, s) : ℝ × ℝ)) ((hasDerivWithinAt_const _ _ t).prodMk
            (hasDerivWithinAt_id _ _)) (fun s hs => ⟨hp.1.1, hs⟩)
        exact (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h
      have hd2 : HasDerivWithinAt (fun s : ℝ => (F (t, s)).1) 0 (Icc (-1) 1) 0 :=
        (hasDerivWithinAt_const _ _ (toC (φ x₀))).congr (fun s hs => by
          show toC (φ (b (t, s)).1) = toC (φ x₀)
          rw [hvert t ht s hs]) (by
          show toC (φ (b (t, 0)).1) = toC (φ x₀)
          rw [hvert t ht 0 ⟨by norm_num, by norm_num⟩])
      exact (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 0 ⟨by norm_num, by norm_num⟩).eq_deriv
        _ hd1 hd2
    refine ⟨D, hFd.hasFDerivWithinAt, hvD, fun h => ?_⟩
    have hv := hDinj.ne (show ((0 : ℝ), (1 : ℝ)) ≠ 0 by simp)
    rw [map_zero] at hv
    have hv2 : (D (0, 1)).2 ≠ 0 := fun h2 => hv (Prod.ext hvD h2)
    have hw : D ((D (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) - (D (1, 0)).2 • ((0 : ℝ), (1 : ℝ))) = D 0 := by
      rw [map_sub, map_smul, map_smul, map_zero]
      exact Prod.ext (by simp [h, hvD]) (by simp [mul_comm])
    have := congrArg Prod.fst (hDinj hw)
    simp at this
    exact hv2 this
  obtain ⟨D₀, hD₀, hD₀v, hD₀z⟩ := hFlin 0 (Or.inl rfl)
  obtain ⟨D₁, hD₁, hD₁v, hD₁z⟩ := hFlin 1 (Or.inr rfl)
  -- the middle of the band at the ends
  have hbd : ∀ p ∈ N, 0 ≤ (F p).1.re := by
    intro p hp
    have : φ (b p).1 ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x₀ (φ.map_source hp.2)
    rw [range_modelWithCornersEuclideanHalfSpace] at this
    simpa [F, toC] using this
  have hF0 : F (0, 0) = (0, 1) := by
    refine Prod.ext ?_ (by simp only [F]; rw [h0, div_self hd])
    simp only [F, hvert 0 (Or.inl rfl) 0 ⟨by norm_num, by norm_num⟩]
    exact Complex.ext (by simp [toC, hφ0]) (by simp [toC, θ₀])
  have hF1 : F (1, 0) = (0, 0) := by
    refine Prod.ext ?_ (by simp [F, h1])
    simp only [F, hvert 1 (Or.inr rfl) 0 ⟨by norm_num, by norm_num⟩]
    exact Complex.ext (by simp [toC, hφ0]) (by simp [toC, θ₀])
  -- the slopes
  set d₀ : ℂ × ℝ := D₀ (1, 0)
  set d₁ : ℂ × ℝ := D₁ (1, 0)
  obtain ⟨l₀, hl₀, hl₀0⟩ : ∃ l : ℂ →L[ℝ] ℝ, 0 < l d₀.1 ∧ l 0 = 0 := by
    refine ⟨d₀.1.re • Complex.reCLM + d₀.1.im • Complex.imCLM, ?_, map_zero _⟩
    simp
    have h := Complex.normSq_pos.2 hD₀z
    rwa [Complex.normSq_apply] at h
  obtain ⟨l₁, hl₁⟩ : ∃ l : ℂ →L[ℝ] ℝ, l d₁.1 < 0 := by
    refine ⟨-(d₁.1.re • Complex.reCLM + d₁.1.im • Complex.imCLM), ?_⟩
    simp
    have h := Complex.normSq_pos.2 hD₁z
    rw [Complex.normSq_apply] at h
    linarith
  obtain ⟨M, hM0, hM₀, hM₁⟩ : ∃ M : ℝ, 0 < M ∧ 0 < d₀.2 + M * l₀ d₀.1 ∧
      0 < d₁.2 - M * l₁ d₁.1 := by
    refine ⟨|d₀.2| / l₀ d₀.1 + |d₁.2| / -l₁ d₁.1 + 1, ?_, ?_, ?_⟩
    · have := div_nonneg (abs_nonneg d₀.2) hl₀.le
      have := div_nonneg (abs_nonneg d₁.2) (neg_nonneg.2 hl₁.le)
      linarith
    · have h2 := div_nonneg (abs_nonneg d₁.2) (neg_nonneg.2 hl₁.le)
      have e : |d₀.2| / l₀ d₀.1 * l₀ d₀.1 = |d₀.2| := div_mul_cancel₀ _ hl₀.ne'
      nlinarith [neg_abs_le d₀.2, mul_nonneg h2 hl₀.le]
    · have h2 := div_nonneg (abs_nonneg d₀.2) hl₀.le
      have e : |d₁.2| / -l₁ d₁.1 * -l₁ d₁.1 = |d₁.2| := div_mul_cancel₀ _ (neg_ne_zero.2 hl₁.ne)
      nlinarith [neg_abs_le d₁.2, mul_nonneg h2 (neg_nonneg.2 hl₁.le)]
  -- the radius
  set L : ℂ →L[ℝ] ℝ := M • (l₀ + l₁)
  obtain ⟨R, hR, hRR₁, hRL⟩ : ∃ R > 0, R ≤ R₁ ∧ ∀ z : ℂ, ‖z‖ < R → |L z| < 1 / 2 := by
    refine ⟨min R₁ (1 / (2 * (‖L‖ + 1))), lt_min hR₁ (by positivity), min_le_left _ _,
      fun z hz => ?_⟩
    have h1 := hz.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 := L.le_opNorm z
    rw [Real.norm_eq_abs] at h2
    nlinarith [norm_nonneg z, norm_nonneg L]
  have hden : ∀ z : ℂ, ‖z‖ < R → 0 < 1 + L z := fun z hz => by
    linarith [(abs_lt.1 (hRL z hz)).1]
  let shear : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, q.2 * (1 + L q.1) - M * l₁ q.1)
  let unshear : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, (q.2 + M * l₁ q.1) / (1 + L q.1))
  let κ : S × ℝ → ℂ × ℝ := fun y => shear (toC (φ y.1), (y.2 - h₁) / (h₀ - h₁))
  let χ : ℂ × ℝ → S × ℝ := fun q => χ₀ (unshear q)
  let O : Set (S × ℝ) := {y | y.1 ∈ φ.source ∧ ‖toC (φ y.1)‖ < R}
  have hφc : ContinuousOn φ φ.source := continuousOn_extChartAt x₀
  have hO : IsOpen O := by
    have h : IsOpen (φ.source ∩ φ ⁻¹' (toC ⁻¹' Metric.ball 0 R)) :=
      hφc.isOpen_inter_preimage (isOpen_extChartAt_source x₀)
        (Metric.isOpen_ball.preimage htoC.continuous)
    have e : O = Prod.fst ⁻¹' (φ.source ∩ φ ⁻¹' (toC ⁻¹' Metric.ball 0 R)) := by
      ext y
      simp [O]
    rw [e]
    exact h.preimage continuous_fst
  have hkey : ∀ q ∈ arcBox R, χ q ∈ O ∧ κ (χ q) = q := by
    rintro ⟨z, c⟩ ⟨hz, hn⟩
    have ht := (hR₁t z hz (hn.trans_le hRR₁)).1
    have hzz : toC (φ (φ.symm (ofC z))) = z := by rw [φ.right_inv ht, htc]
    refine ⟨⟨φ.map_target ht, by rw [show (χ (z, c)).1 = φ.symm (ofC z) from rfl, hzz]; exact hn⟩,
      ?_⟩
    simp only [κ, χ, χ₀, unshear, shear, hzz]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd, div_mul_cancel₀ _ (hden z hn).ne']
    simp
  have hkey' : ∀ y ∈ O, κ y ∈ arcBox R ∧ χ (κ y) = y := by
    rintro ⟨x, h⟩ ⟨hx, hn⟩
    refine ⟨⟨?_, hn⟩, ?_⟩
    · have : φ x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x₀ (φ.map_source hx)
      rw [range_modelWithCornersEuclideanHalfSpace] at this
      simpa [κ, shear, toC] using this
    · simp only [κ, χ, χ₀, unshear, shear, hct]
      refine Prod.ext (φ.left_inv hx) ?_
      simp only
      rw [sub_add_cancel, mul_div_cancel_right₀ _ (hden _ hn).ne']
      field_simp
      ring
  have hchart : IsArcChart x₀ h₀ h₁ R O κ χ := by
    refine ⟨hR, hO, ?_, ?_, hkey, hkey', ?_, fun u => ?_⟩
    · have h1 : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun y : S × ℝ => φ y.1) O :=
        (contMDiffOn_extChartAt (x := x₀) (n := ∞)).comp contMDiff_fst.contMDiffOn
          fun y hy => by simpa [hφdef, extChartAt_source] using hy.1
      have h2 : ContDiff ℝ ∞ fun h : ℝ => (h - h₁) / (h₀ - h₁) :=
        (contDiff_id.sub contDiff_const).div_const _
      have h3 : ContDiff ℝ ∞ shear := by
        refine contDiff_fst.prodMk ?_
        exact (contDiff_snd.mul (contDiff_const.add (L.contDiff.comp contDiff_fst))).sub
          (contDiff_const.mul (l₁.contDiff.comp contDiff_fst))
      exact h3.contMDiff.comp_contMDiffOn ((htoC.contMDiff.comp_contMDiffOn h1).prodMk_space
        (h2.contMDiff.comp contMDiff_snd).contMDiffOn)
    · have h3 : ContDiffOn ℝ ∞ unshear (arcBox R) := by
        refine contDiff_fst.contDiffOn.prodMk (ContDiffOn.div ?_ ?_ fun q hq => (hden _ hq.2).ne')
        · exact (contDiff_snd.add (contDiff_const.mul (l₁.contDiff.comp contDiff_fst))).contDiffOn
        · exact (contDiff_const.add (L.contDiff.comp contDiff_fst)).contDiffOn
      have h4 := contMDiffOn_iff_contDiffOn.2 h3
      refine ((contMDiffOn_extChartAt_symm x₀).comp
        ((hofC.comp contDiff_fst).contMDiff.comp_contMDiffOn h4) fun q hq =>
          (hR₁t _ hq.1 (hq.2.trans_le hRR₁)).1).prodMk ?_
      exact (contDiff_const.add (contDiff_const.mul contDiff_snd)).contMDiff.comp_contMDiffOn h4
    · rintro ⟨z, c⟩ ⟨hz, hn⟩
      rw [TangleStack.mem_boundary_prod_real_iff]
      have ht := (hR₁t z hz (hn.trans_le hRR₁)).1
      have hs : φ.symm (ofC z) ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
        simpa [hφdef, extChartAt_source] using φ.map_target ht
      show (φ.symm (ofC z)) ∈ (𝓡∂ 2).boundary S ↔ _
      rw [show φ.symm (ofC z) ∈ (𝓡∂ 2).boundary S ↔ ¬(𝓡∂ 2).IsInteriorPoint (φ.symm (ofC z)) from
        ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _]
      rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := (∞ : WithTop ℕ∞)) (by simp)
        (chart_mem_atlas _ x₀) hs]
      have e : ((chartAt (EuclideanHalfSpace 2) x₀).extend (𝓡∂ 2)) (φ.symm (ofC z)) = ofC z :=
        φ.right_inv ht
      have ht' : ofC z ∈ (𝓡∂ 2).symm ⁻¹' (chartAt (EuclideanHalfSpace 2) x₀).target ∩
          range (𝓡∂ 2) := by
        rw [← OpenPartialHomeomorph.extend_target]
        exact ht
      rw [e, OpenPartialHomeomorph.extend_target, interior_inter,
        ((chartAt (EuclideanHalfSpace 2) x₀).open_target.preimage
          (𝓡∂ 2).continuous_symm).interior_eq, range_modelWithCornersEuclideanHalfSpace,
        interior_halfSpace, mem_inter_iff, and_iff_right ht'.1]
      simp [ofC, le_antisymm_iff, hz]
    · show χ₀ (unshear (0, u)) = _
      simp only [χ₀, unshear, map_zero, mul_zero, add_zero, div_one, hofC0]
      rw [extChartAt_to_inv x₀]
  -- the second coordinate increases along the core near the ends
  have hrate : ∀ t ∈ ({0, 1} : Set ℝ), ∀ D : ℝ × ℝ →L[ℝ] ℂ × ℝ,
      HasFDerivWithinAt F D bandRect (t, 0) → HasDerivWithinAt
        (fun τ => (κ (b (τ, 0))).2) ((D (1, 0)).2 * (1 + L (F (t, 0)).1) +
          (F (t, 0)).2 * L (D (1, 0)).1 - M * l₁ (D (1, 0)).1) (Icc 0 1) t := by
    intro t ht D hD
    have h1 : HasDerivWithinAt (fun τ : ℝ => F (τ, 0)) (D (1, 0)) (Icc 0 1) t :=
      hD.comp_hasDerivWithinAt (x := t) (f := fun τ : ℝ => ((τ, 0) : ℝ × ℝ))
        ((hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ (0 : ℝ)))
        fun τ hτ => ⟨hτ, by norm_num, by norm_num⟩
    have hz := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hu := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1
    exact (hu.mul ((L.hasFDerivAt.comp_hasDerivWithinAt t hz).const_add 1)).sub
      ((l₁.hasFDerivAt.comp_hasDerivWithinAt t hz).const_mul M)
  have hgood : ∀ t ∈ ({0, 1} : Set ℝ), 0 < derivWithin (fun τ => (κ (b (τ, 0))).2) (Icc 0 1) t := by
    rintro t ht
    rcases ht with rfl | rfl
    · rw [(hrate 0 (Or.inl rfl) D₀ hD₀).derivWithin (uniqueDiffOn_Icc one_pos 0 (by simp)), hF0]
      simp [L]
      linarith
    · rw [(hrate 1 (Or.inr rfl) D₁ hD₁).derivWithin (uniqueDiffOn_Icc one_pos 1 (by simp)), hF1]
      simp only [map_zero, zero_mul]
      linarith
  -- a short interval at each end
  have hcore : ∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ τ in 𝓝[Icc 0 1] t, b (τ, 0) ∈ O ∧
      0 < derivWithin (fun τ => (κ (b (τ, 0))).2) (Icc 0 1) τ := by
    intro t ht
    have hin : MapsTo (fun τ : ℝ => ((τ, 0) : ℝ × ℝ)) (Icc 0 1) bandRect :=
      fun τ hτ => ⟨hτ, by norm_num, by norm_num⟩
    have hline : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun τ => b (τ, 0)) (Icc 0 1) :=
      hb.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn hin
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hbt : b (t, 0) ∈ O := by
      have h := hvert t ht 0 ⟨by norm_num, by norm_num⟩
      refine ⟨by rw [h]; exact mem_extChartAt_source x₀, ?_⟩
      rw [h, show toC (φ x₀) = 0 from Complex.ext (by simp [toC, hφ0]) (by simp [toC, θ₀])]
      simpa using hR
    set U : Set ℝ := Icc 0 1 ∩ (fun τ => b (τ, 0)) ⁻¹' O
    have hUo : U ∈ 𝓝[Icc 0 1] t := inter_mem self_mem_nhdsWithin
      ((hline.continuousOn.continuousWithinAt htI).preimage_mem_nhdsWithin (hO.mem_nhds hbt))
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hUo
    have hcd : ContDiffOn ℝ ∞ (fun τ => (κ (b (τ, 0))).2) (Icc 0 1 ∩ Metric.ball t ε) := by
      have h := hchart.contMDiffOn_toCoord.comp (hline.mono inter_subset_left)
        (fun τ hτ => (hεU ⟨hτ.2, hτ.1⟩).2)
      exact contDiff_snd.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h)
    have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ∩ Metric.ball t ε) :=
      (uniqueDiffOn_Icc one_pos).inter Metric.isOpen_ball
    have hcont : ContinuousWithinAt (derivWithin (fun τ => (κ (b (τ, 0))).2)
        (Icc 0 1 ∩ Metric.ball t ε)) (Icc 0 1 ∩ Metric.ball t ε) t :=
      (hcd.continuousOn_derivWithin hud (by simp)) t ⟨htI, Metric.mem_ball_self hε⟩
    have hball : ∀ τ ∈ Metric.ball t ε, derivWithin (fun τ => (κ (b (τ, 0))).2)
        (Icc 0 1 ∩ Metric.ball t ε) τ = derivWithin (fun τ => (κ (b (τ, 0))).2) (Icc 0 1) τ :=
      fun τ hτ => derivWithin_inter (Metric.isOpen_ball.mem_nhds hτ)
    have hpos : ∀ᶠ τ in 𝓝[Icc 0 1 ∩ Metric.ball t ε] t,
        0 < derivWithin (fun τ => (κ (b (τ, 0))).2) (Icc 0 1 ∩ Metric.ball t ε) τ :=
      hcont.eventually_const_lt (by rw [hball t (Metric.mem_ball_self hε)]; exact hgood t ht)
    rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε))] at hpos
    filter_upwards [hpos, hUo, nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε)] with τ h1 h2 h3
    exact ⟨h2.2, by rwa [← hball τ h3]⟩
  obtain ⟨ε₀, hε₀, he₀⟩ := Metric.mem_nhdsWithin_iff.1 (hcore 0 (Or.inl rfl))
  obtain ⟨ε₁, hε₁, he₁⟩ := Metric.mem_nhdsWithin_iff.1 (hcore 1 (Or.inr rfl))
  set t₀ := min (1 / 8) (min (ε₀ / 2) (ε₁ / 2))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have ht₁ : t₀ ≤ 1 / 8 := min_le_left _ _
  have ht₂ : t₀ ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₃ : t₀ ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, O, κ, χ, t₀, hchart, fun y hy => ?_, ht₀, by linarith, fun t ht => ?_, fun t ht => ?_⟩
  · have hk := (hkey' y hy).1
    have := (hR₁t (toC (φ y.1)) hk.1 (hy.2.trans_le hRR₁)).2
    rwa [hct, φ.left_inv hy.1] at this
  · have hsub : Icc 0 t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
    obtain ⟨h1, h2⟩ := he₀ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2], hsub ht⟩
    refine ⟨h1, ?_⟩
    rwa [derivWithin_subset hsub (uniqueDiffOn_Icc ht₀ t ht)
      (differentiableWithinAt_of_derivWithin_ne_zero h2.ne')]
  · have hsub : Icc (1 - t₀) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
    obtain ⟨h1, h2⟩ := he₁ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1], hsub ht⟩
    refine ⟨h1, ?_⟩
    rwa [derivWithin_subset hsub (uniqueDiffOn_Icc (by linarith) t ht)
      (differentiableWithinAt_of_derivWithin_ne_zero h2.ne')]

end IsArcChart

end Skein

end
