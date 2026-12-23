/-
The two orders of the ends of a loop which leaves a marked point along two straight segments.
-/
import Canon.Lemmas.Skein.Cut.CrossSlide
import Canon.Lemmas.Skein.MullerExchange.ReturnArc
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Lemmas.Skein.VerticalArcHeight
import Canon.Lemmas.Skein.VerticalArcOrder
import Canon.Lemmas.Skein.VerticalArcParam

/-!
# Muller's boundary skein relation for a loop at a marked point

Let a loop of an oriented surface leave a marked point, in an oriented half-disc chart, along two
straight segments, the start along the clockwise one, and not come back near the marked point.
Slide the higher end over the lower one: the loop gets one crossing in the chart.  One smoothing
has a trivial arc, the other is the loop with the other order of its ends.  So the loop whose
clockwise end is the lower is `q⁻¹` times the loop whose clockwise end is the higher, and at
`q = v ^ 2` Muller's two products `v • rising` and `v⁻¹ • falling` agree.

## Main results

* `Skein.LoopExchange.IsStandardLoop`: such a loop;
* `Skein.LoopExchange.mk_band_eq_of_lt`: the exchange of the two ends;
* `Skein.LoopExchange.smul_mk_band_eq`: the boundary skein relation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.LoopExchange

open HalfPlaneBand MullerExchange

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S} {γ : ℝ → S} {P : Set S}

/-- The curve `γ` is a loop at a marked point of `P` which leaves it in the chart `ψ` along the
segments `x₁ = ∓ x₀` and stays off a cone of the chart around them in between. -/
structure IsStandardLoop (ψ : EuclideanHalfSpace 2 → S) (γ : ℝ → S) (P : Set S) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)
  immersed : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0
  injOn : InjOn γ (Ioo 0 1)
  boundary_iff : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1)
  start : ∀ t ∈ Icc (0 : ℝ) (3 / 16), γ t = ψ (pt (8 * t) (-(8 * t)))
  stop : ∀ t ∈ Icc (0 : ℝ) (3 / 16), γ (1 - t) = ψ (pt (8 * t) (8 * t))
  avoid : ∀ t ∈ Ioo (3 / 16 : ℝ) (13 / 16),
    γ t ∉ ψ '' {x | x.1 0 ≤ 3 / 2 ∧ |x.1 1| ≤ 2 * x.1 0}
  mem : γ 0 ∈ P

/-- The bend of an end of the loop at the parameter distance `t` from it: it is `-2` at the
marked point and `0` from `t = 3 / 32` on. -/
def bend (t : ℝ) : ℝ :=
  crossUpperY (16 * t) - 1

/-- The heights of the loop with its second end raised. -/
def raisedHeight (t : ℝ) : ℝ :=
  4 * smoothTransition (5 / 2 - 16 * (1 - t))

/-- The heights of the crossed loop. -/
def crossHeight (t : ℝ) : ℝ :=
  4 * crossLowerZ (16 * t) + 4 * crossUpperZ (16 * (1 - t))

/-- The heights of the loop with its first end above. -/
def fallingHeight (t : ℝ) : ℝ :=
  4 * smoothTransition (1 - 16 * t)

/-- The loop with its two ends slid past each other by `u`: for `u = 1` they cross once. -/
def slideCurve (ψ : EuclideanHalfSpace 2 → S) (γ : ℝ → S) (u t : ℝ) : S :=
  if t ≤ 3 / 16 then ψ (pt (8 * t) (8 * t * -(1 + u * bend t)))
  else if t < 13 / 16 then γ t
  else ψ (pt (8 * (1 - t)) (8 * (1 - t) * (1 + u * bend (1 - t))))

/-- The part of the loop away from the chart, with the heights of absolute value at most `1`. -/
def farPart (γ : ℝ → S) : Set (S × ℝ) :=
  verticalBand γ (fun _ => 0) 1 '' (Icc (3 / 16 : ℝ) (13 / 16) ×ˢ Icc (-1 : ℝ) 1)

/-- Two ribbons over the graphs `x₁ = ∓ G x₀`, up to `x₀ = 3`, at the heights `Z` and `Z'`. -/
def ribbons (G Z Z' : ℝ → ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 ≤ 3 ∧ ((p.1.1 1 = -G (p.1.1 0) ∧ |p.2 - Z (p.1.1 0)| ≤ 1 / 4) ∨
    (p.1.1 1 = G (p.1.1 0) ∧ |p.2 - Z' (p.1.1 0)| ≤ 1 / 4))}

/-- The bend vanishes from `3 / 32` on. -/
theorem bend_eq_zero {t : ℝ} (h : 3 / 32 ≤ t) : bend t = 0 := by
  rw [bend, crossUpperY, twistCoord_self_of_le (by linarith), sub_self]

/-- The bend lies between `-2` and `0`. -/
theorem bend_mem (t : ℝ) : bend t ∈ Icc (-2 : ℝ) 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_crossUpperY_le_one (16 * t))
  exact ⟨by rw [bend]; linarith, by rw [bend]; linarith⟩

/-- The heights of the crossing vanish away from the ends. -/
theorem crossZ_eq_zero {x : ℝ} (hx : 3 / 2 ≤ x) : crossUpperZ x = 0 ∧ crossLowerZ x = 0 := by
  have h : hill (16 * x - 22) = 0 :=
    hill_of_one_le (le_abs.2 (Or.inl (by linarith)))
  exact ⟨by rw [crossUpperZ, h, smoothTransition.zero_of_nonpos (by linarith), add_zero],
    by rw [crossLowerZ, h, neg_zero]⟩

/-- The heights of the crossed loop near the first end. -/
theorem crossHeight_of_le {t : ℝ} (ht : t ≤ 3 / 16) :
    crossHeight t = 4 * crossLowerZ (16 * t) ∧
      crossHeight (1 - t) = 4 * crossUpperZ (16 * t) := by
  constructor
  · rw [crossHeight, (crossZ_eq_zero (x := 16 * (1 - t)) (by linarith)).1]
    ring
  · rw [crossHeight, (crossZ_eq_zero (x := 16 * (1 - t)) (by linarith)).2, sub_sub_cancel]
    ring

/-- The gap of the raised loop near the marked point. -/
theorem raisedHeight_sub {τ : ℝ} (hτ : τ < 3 / 32) :
    raisedHeight τ - raisedHeight (1 - τ) = -4 := by
  rw [raisedHeight, raisedHeight, sub_sub_cancel,
    smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The gap of the crossed loop at the marked point and at the crossing is at most `-4`. -/
theorem crossHeight_sub_le {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ < 3 / 32)
    (h : τ = 0 ∨ 1 + bend τ = 0) : crossHeight τ - crossHeight (1 - τ) ≤ -4 := by
  obtain ⟨e1, e2⟩ := crossHeight_of_le (t := τ) (by linarith)
  rw [e1, e2]
  rcases h with rfl | h
  · have hh : hill (16 * (16 * (0 : ℝ)) - 22) = 0 := hill_of_one_le (by norm_num)
    simp only [crossLowerZ, crossUpperZ, hh]
    norm_num
  · have hx : 16 * τ = 11 / 8 := crossUpperY_eq_zero_iff.1 (by rw [bend] at h; linarith)
    have hh : hill (16 * (11 / 8 : ℝ) - 22) = 1 := by norm_num [hill]
    rw [hx]
    simp only [crossLowerZ, crossUpperZ, hh]
    norm_num [smoothTransition.zero_of_nonpos]

/-- The crossing heights are smooth. -/
theorem contDiff_crossHeight : ContDiff ℝ ∞ crossHeight := by
  have hh : ContDiff ℝ ∞ fun x : ℝ => hill (16 * x - 22) :=
    contDiff_hill.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl : ContDiff ℝ ∞ crossLowerZ := hh.neg
  have hu : ContDiff ℝ ∞ crossUpperZ :=
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).add hh
  exact (contDiff_const.mul (hl.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (hu.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))

/-- The crossed ribbons are the crossed strands up to `x₀ = 3`. -/
theorem ribbons_cross :
    ribbons crossUpperY crossLowerZ crossUpperZ = crossStrands ∩ {p | p.1.1 0 ≤ 3} := by
  ext p
  simp only [ribbons, crossStrands, crossLowerY, crossUpperY, mem_ofPred_eq, mem_inter_iff,
    mem_union]
  tauto

/-- The straight ribbons with the first end above are the standard strands up to `x₀ = 3`. -/
theorem ribbons_end :
    ribbons (fun _ => 1) (fun x => smoothTransition (1 - x)) (fun _ => 0) =
      endStrands ∩ {p | p.1.1 0 ≤ 3} := by
  ext p
  simp only [ribbons, endStrands, mem_ofPred_eq, mem_inter_iff, mem_union, sub_zero]
  tauto

/-- The ball of the crossing lies before `x₀ = 7 / 4`. -/
theorem crossModel_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    1 ≤ (crossModel p).1.1 0 ∧ (crossModel p).1.1 0 ≤ 7 / 4 ∧ |(crossModel p).1.1 1| ≤ 2 := by
  obtain ⟨e0, e1, -⟩ := crossModel_val hp
  obtain ⟨h0, h0'⟩ := abs_le.1 (hp 0)
  obtain ⟨h1, h1'⟩ := abs_le.1 (hp 1)
  refine ⟨by rw [e0]; linarith, by rw [e0]; linarith, ?_⟩
  rw [e1]
  refine (abs_twistCoord_lt _ _).le.trans ?_
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- The bend is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (contDiff_crossUpperY.comp (contDiff_const.mul contDiff_id)).sub contDiff_const

/-- The slope of a slid end lies in `[-1, 1]`. -/
theorem abs_one_add_bend_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : |1 + u * bend t| ≤ 1 := by
  obtain ⟨h1, h2⟩ := bend_mem t
  exact abs_le.2 ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1]⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S] in
/-- The two ends of the slid loop in the chart. -/
theorem slideCurve_eq_chart (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 16)) :
    slideCurve ψ γ u t = ψ (pt (8 * t) (8 * t * -(1 + u * bend t))) ∧
      slideCurve ψ γ u (1 - t) = ψ (pt (8 * t) (8 * t * (1 + u * bend t))) := by
  refine ⟨if_pos ht.2, ?_⟩
  rw [slideCurve, if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2]), sub_sub_cancel]

namespace IsStandardLoop

/-- Without a slide near the middle the curve is the loop. -/
theorem slideCurve_eq (h : IsStandardLoop ψ γ P) (u : ℝ) {t : ℝ}
    (ht : t ∈ Icc (3 / 32 : ℝ) (29 / 32)) : slideCurve ψ γ u t = γ t := by
  rcases le_or_gt t (3 / 16) with h1 | h1
  · rw [(slideCurve_eq_chart u ⟨by linarith [ht.1], h1⟩).1, bend_eq_zero ht.1,
      h.start t ⟨by linarith [ht.1], h1⟩]
    ring_nf
  rcases lt_or_ge t (13 / 16) with h2 | h2
  · rw [slideCurve, if_neg (not_le.2 h1), if_pos h2]
  · have ht' : 1 - t ∈ Icc (0 : ℝ) (3 / 16) := ⟨by linarith [ht.2], by linarith⟩
    have e := (slideCurve_eq_chart (ψ := ψ) (γ := γ) u ht').2
    have e' := h.stop _ ht'
    rw [sub_sub_cancel] at e e'
    rw [e, bend_eq_zero (by linarith [ht.2]), e']
    ring_nf

/-- Without a slide the curve is the loop. -/
theorem slideCurve_zero (h : IsStandardLoop ψ γ P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slideCurve ψ γ 0 t = γ t := by
  rcases le_or_gt t (3 / 16) with h1 | h1
  · rw [(slideCurve_eq_chart 0 ⟨ht.1, h1⟩).1, h.start t ⟨ht.1, h1⟩]
    ring_nf
  rcases lt_or_ge t (13 / 16) with h2 | h2
  · rw [slideCurve, if_neg (not_le.2 h1), if_pos h2]
  · have ht' : 1 - t ∈ Icc (0 : ℝ) (3 / 16) := ⟨by linarith [ht.2], by linarith⟩
    have e := (slideCurve_eq_chart (ψ := ψ) (γ := γ) 0 ht').2
    have e' := h.stop _ ht'
    rw [sub_sub_cancel] at e e'
    rw [e, e']
    ring_nf

/-- The loop closes up at the centre of the chart. -/
theorem apply_end (h : IsStandardLoop ψ γ P) : γ 0 = ψ (pt 0 0) ∧ γ 1 = ψ (pt 0 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 16) := ⟨le_rfl, by norm_num⟩
  refine ⟨by simpa using h.start 0 h0, by simpa using h.stop 0 h0⟩

/-- The slide is smooth in the amount and the parameter. -/
theorem contMDiffOn_slideCurve (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {U T : E → ℝ} (hU : ContDiff ℝ ∞ U) (hT : ContDiff ℝ ∞ T) (hs : MapsTo T s (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (fun x => slideCurve ψ γ (U x) (T x)) s := by
  intro x hx
  rcases lt_or_ge (T x) (3 / 16) with h1 | h1
  · have hf : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞
        (fun y => ψ (pt (8 * T y) (8 * T y * -(1 + U y * bend (T y))))) s :=
      hψ.1.comp_contMDiffOn (contMDiffOn_pt (contDiff_const.mul hT).contDiffOn
        ((contDiff_const.mul hT).mul
          (contDiff_const.add (hU.mul (contDiff_bend.comp hT))).neg).contDiffOn
        fun y hy => mul_nonneg (by norm_num) (hs hy).1)
    refine (hf x hx).congr_of_eventuallyEq ?_
      (slideCurve_eq_chart _ ⟨(hs hx).1, h1.le⟩).1
    filter_upwards [self_mem_nhdsWithin, (hT.continuous.tendsto x).mono_left nhdsWithin_le_nhds
      |>.eventually (Iio_mem_nhds h1)] with y hy hy'
    exact (slideCurve_eq_chart _ ⟨(hs hy).1, le_of_lt hy'⟩).1
  rcases le_or_gt (T x) (13 / 16) with h2 | h2
  · have hev : ∀ᶠ y in 𝓝[s] x, T y ∈ Ioo (3 / 32 : ℝ) (29 / 32) :=
      (hT.continuous.tendsto x).mono_left nhdsWithin_le_nhds
        |>.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    refine ((h.smooth.comp hT.contMDiff.contMDiffOn hs) x hx).congr_of_eventuallyEq ?_
      (h.slideCurve_eq _ ⟨by linarith, by linarith⟩)
    filter_upwards [hev] with y hy
    exact h.slideCurve_eq _ (Ioo_subset_Icc_self hy)
  · have hf : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞
        (fun y => ψ (pt (8 * (1 - T y)) (8 * (1 - T y) * (1 + U y * bend (1 - T y))))) s :=
      hψ.1.comp_contMDiffOn (contMDiffOn_pt (contDiff_const.mul (contDiff_const.sub hT)).contDiffOn
        ((contDiff_const.mul (contDiff_const.sub hT)).mul
          (contDiff_const.add (hU.mul (contDiff_bend.comp (contDiff_const.sub hT))))).contDiffOn
        fun y hy => mul_nonneg (by norm_num) (by linarith [(hs hy).2]))
    have e : ∀ u t : ℝ, 13 / 16 < t → slideCurve ψ γ u t =
        ψ (pt (8 * (1 - t)) (8 * (1 - t) * (1 + u * bend (1 - t)))) := fun u t ht => by
      rw [slideCurve, if_neg (by linarith), if_neg (by linarith)]
    refine (hf x hx).congr_of_eventuallyEq ?_ (e _ _ h2)
    filter_upwards [(hT.continuous.tendsto x).mono_left nhdsWithin_le_nhds
      |>.eventually (Ioi_mem_nhds h2)] with y hy
    exact e _ _ hy

/-- The slid loop has nowhere the velocity zero. -/
theorem mfderivWithin_slideCurve_ne_zero (h : IsStandardLoop ψ γ P)
    (hψ : IsOrientedHalfDisc o ψ) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (slideCurve ψ γ u) (Icc 0 1) t ≠ 0 := by
  have hud : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
  have key : ∀ (x y : ℝ → ℝ) (c : ℝ), c ≠ 0 → (∀ᶠ s in 𝓝[Icc 0 1] t, 0 ≤ x s) → 0 ≤ x t →
      HasDerivAt x c t → DifferentiableAt ℝ y t →
      slideCurve ψ γ u =ᶠ[𝓝[Icc 0 1] t] (fun s => ψ (pt (x s) (y s))) →
      slideCurve ψ γ u t = ψ (pt (x t) (y t)) →
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (slideCurve ψ γ u) (Icc 0 1) t ≠ 0 := by
    intro x y c hc hx0 hxt hx hy heq hat h0
    rw [heq.mfderivWithin_eq hat] at h0
    set N : Set ℝ := Icc 0 1 ∩ {s | 0 ≤ x s}
    have hN : N ∈ 𝓝[Icc 0 1] t := inter_mem self_mem_nhdsWithin hx0
    have hpt : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => pt (x s) (y s)) (Icc 0 1) t
        (planeMap (E' := ℝ) (ContinuousLinearMap.toSpanSingleton ℝ c)
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv y t))) :=
      (hasMFDerivWithinAt_pt (T := N) ⟨ht, hxt⟩ hx.hasFDerivAt.hasFDerivWithinAt
        hy.hasDerivAt.hasFDerivAt.hasFDerivWithinAt fun s hs => hs.2).mono_of_mem_nhdsWithin hN
    have hc' := mfderiv_comp_mfderivWithin t ((hψ.1 (pt (x t) (y t))).mdifferentiableAt (by simp))
      hpt.mdifferentiableWithinAt hud
    have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => ψ (pt (x s) (y s))) (Icc 0 1) t (1 : ℝ) = 0 := by
      rw [h0]
      rfl
    rw [show (fun s => ψ (pt (x s) (y s))) = ψ ∘ fun s => pt (x s) (y s) from rfl, hc',
      hpt.mfderivWithin hud] at e
    obtain ⟨A, hA, -⟩ := hψ.2.1 (pt (x t) (y t))
    have e' := A.map_eq_zero_iff.1 ((hA _).trans e)
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e'
    change (ContinuousLinearMap.toSpanSingleton ℝ c) (1 : ℝ) = 0 at e0
    simp at e0
    exact hc e0
  rcases lt_or_ge t (3 / 16) with h1 | h1
  · refine key (fun s => 8 * s) (fun s => 8 * s * -(1 + u * bend s)) 8 (by norm_num) ?_ (by linarith [ht.1])
      (by simpa using (hasDerivAt_id t).const_mul (8 : ℝ)) ?_
      ?_ (slideCurve_eq_chart u ⟨ht.1, h1.le⟩).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      linarith [hs.1]
    · exact ((contDiff_const.mul contDiff_id).mul
        (contDiff_const.add (contDiff_const.mul contDiff_bend)).neg).differentiable (by simp) t
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h1)] with s hs hs'
      exact (slideCurve_eq_chart u ⟨hs.1, le_of_lt hs'⟩).1
  rcases le_or_gt t (13 / 16) with h2 | h2
  · have hev : slideCurve ψ γ u =ᶠ[𝓝[Icc 0 1] t] γ := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (3 / 32 : ℝ) < t by linarith)
        (show t < 29 / 32 by linarith))] with s hs
      exact h.slideCurve_eq u (Ioo_subset_Icc_self hs)
    rw [hev.mfderivWithin_eq (h.slideCurve_eq u ⟨by linarith, by linarith⟩)]
    exact h.immersed t ht
  · refine key (fun s => 8 * (1 - s)) (fun s => 8 * (1 - s) * (1 + u * bend (1 - s))) (-8) (by norm_num) ?_ (by linarith [ht.2])
      (by simpa using ((hasDerivAt_id t).const_sub 1).const_mul (8 : ℝ)) ?_
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      linarith [hs.2]
    · exact ((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
        (contDiff_const.add (contDiff_const.mul
          (contDiff_bend.comp (contDiff_const.sub contDiff_id))))).differentiable (by simp) t
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h2)] with s hs
      rw [slideCurve, if_neg (by linarith [show 13 / 16 < s from hs]),
        if_neg (by linarith [show 13 / 16 < s from hs])]
    · rw [slideCurve, if_neg (by linarith), if_neg (by linarith)]

/-- A slid end lies in the cone of the chart. -/
theorem end_mem_cone {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 16))
    (σ : ℝ) (hσ : |σ| = 1) :
    pt (8 * τ) (8 * τ * (σ * (1 + u * bend τ))) ∈
      standardHalfDisc ∩ {x | x.1 0 ≤ 3 / 2 ∧ |x.1 1| ≤ 2 * x.1 0} := by
  have h8 : 0 ≤ 8 * τ := by linarith [hτ.1]
  have hy : |8 * τ * (σ * (1 + u * bend τ))| ≤ 8 * τ := by
    rw [abs_mul, abs_of_nonneg h8, abs_mul, hσ, one_mul]
    exact mul_le_of_le_one_right h8 (abs_one_add_bend_le hu τ)
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · show |(pt _ _).val 0| ≤ 3
      rw [pt_val_zero, max_eq_left h8, abs_of_nonneg h8]
      linarith [hτ.2]
    · show |(pt _ _).val 1| ≤ 3
      rw [pt_val_one]
      linarith [hτ.2]
  · rw [pt_val_zero, max_eq_left h8]
    linarith [hτ.2]
  · rw [pt_val_zero, pt_val_one, max_eq_left h8]
    linarith

/-- Where the slid loop meets itself, the parameters are symmetric, and at the nearer end either
the parameter is `0` or the bend cancels the slope. -/
theorem eq_or_of_slideCurve_eq (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : slideCurve ψ γ u t = slideCurve ψ γ u t') :
    t = t' ∨ ∃ τ, 0 ≤ τ ∧ τ < 3 / 32 ∧ (τ = 0 ∨ 1 + u * bend τ = 0) ∧
      ((t = τ ∧ t' = 1 - τ) ∨ (t' = τ ∧ t = 1 - τ)) := by
  -- every parameter is at an end of the loop or in the middle
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ τ ∈ Icc (0 : ℝ) (3 / 16), ∃ σ : ℝ, |σ| = 1 ∧ (σ = -1 ∧ s = τ ∨ σ = 1 ∧ s = 1 - τ) ∧
        slideCurve ψ γ u s = ψ (pt (8 * τ) (8 * τ * (σ * (1 + u * bend τ))))) ∨
      s ∈ Ioo (3 / 16 : ℝ) (13 / 16) ∧ slideCurve ψ γ u s = γ s := by
    intro s hs
    rcases le_or_gt s (3 / 16) with h1 | h1
    · refine Or.inl ⟨s, ⟨hs.1, h1⟩, -1, by norm_num, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rw [(slideCurve_eq_chart u ⟨hs.1, h1⟩).1]
      ring_nf
    rcases lt_or_ge s (13 / 16) with h2 | h2
    · exact Or.inr ⟨⟨h1, h2⟩, h.slideCurve_eq u ⟨by linarith, by linarith⟩⟩
    · refine Or.inl ⟨1 - s, ⟨by linarith [hs.2], by linarith⟩, 1, abs_one,
        Or.inr ⟨rfl, by ring⟩, ?_⟩
      have e := (slideCurve_eq_chart (ψ := ψ) (γ := γ) u
        (t := 1 - s) ⟨by linarith [hs.2], by linarith⟩).2
      rw [sub_sub_cancel] at e
      rw [e, one_mul]
  rcases key t ht with ⟨τ, hτ, σ, hσ, hcase, e⟩ | ⟨hm, e⟩ <;>
    rcases key t' ht' with ⟨τ', hτ', σ', hσ', hcase', e'⟩ | ⟨hm', e'⟩
  · rw [e, e'] at he
    have hpt := pt_eq_iff.1 (hψ.2.2.1 (end_mem_cone hu hτ σ hσ).1 (end_mem_cone hu hτ' σ' hσ').1 he)
    rw [max_eq_left (by linarith [hτ.1]), max_eq_left (by linarith [hτ'.1])] at hpt
    obtain rfl : τ = τ' := by linarith [hpt.1]
    have hsym : σ ≠ σ' → τ < 3 / 32 ∧ (τ = 0 ∨ 1 + u * bend τ = 0) := by
      intro hne
      have h2 : τ * (1 + u * bend τ) = 0 := by
        rcases hcase with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases hcase' with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
          subst e1 e2 <;> first | exact absurd rfl hne | linarith [hpt.2]
      refine ⟨?_, mul_eq_zero.1 h2⟩
      rcases mul_eq_zero.1 h2 with e | e
      · rw [e]; norm_num
      · by_contra hge
        rw [bend_eq_zero (not_lt.1 hge), mul_zero, add_zero] at e
        exact one_ne_zero e
    rcases hcase with ⟨e1, et⟩ | ⟨e1, et⟩ <;> rcases hcase' with ⟨e2, et'⟩ | ⟨e2, et'⟩
    · exact Or.inl (et.trans et'.symm)
    · obtain ⟨h1, h2⟩ := hsym (by rw [e1, e2]; norm_num)
      exact Or.inr ⟨τ, hτ.1, h1, h2, Or.inl ⟨et, et'⟩⟩
    · obtain ⟨h1, h2⟩ := hsym (by rw [e1, e2]; norm_num)
      exact Or.inr ⟨τ, hτ.1, h1, h2, Or.inr ⟨et', et⟩⟩
    · exact Or.inl (et.trans et'.symm)
  · rw [e, e'] at he
    exact absurd ⟨_, (end_mem_cone hu hτ σ hσ).2, he⟩ (h.avoid t' hm')
  · rw [e, e'] at he
    exact absurd ⟨_, (end_mem_cone hu hτ' σ' hσ').2, he.symm⟩ (h.avoid t hm)
  · rw [e, e'] at he
    exact Or.inl (h.injOn ⟨by linarith [hm.1], by linarith [hm.2]⟩
      ⟨by linarith [hm'.1], by linarith [hm'.2]⟩ he)

/-- The slid loop is back at the marked point at both ends. -/
theorem slideCurve_end (h : IsStandardLoop ψ γ P) (u : ℝ) :
    slideCurve ψ γ u 0 = γ 0 ∧ slideCurve ψ γ u 1 = γ 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 16) := ⟨le_rfl, by norm_num⟩
  obtain ⟨e1, e2⟩ := slideCurve_eq_chart (ψ := ψ) (γ := γ) u h0
  simp only [sub_zero] at e2
  rw [e1, e2, h.apply_end.1]
  simp

/-- The slid loop reaches the boundary at its ends only. -/
theorem slideCurve_mem_boundary_iff (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slideCurve ψ γ u t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1 := by
  rcases le_or_gt t (3 / 16) with h1 | h1
  · rw [(slideCurve_eq_chart u ⟨ht.1, h1⟩).1, hψ.2.2.2, pt_val_zero,
      max_eq_left (by linarith [ht.1])]
    exact ⟨fun e => Or.inl (by linarith), fun e => by rcases e with e | e <;> linarith⟩
  rcases lt_or_ge t (13 / 16) with h2 | h2
  · rw [h.slideCurve_eq u ⟨by linarith, by linarith⟩]
    exact h.boundary_iff t ht
  · have e := (slideCurve_eq_chart (ψ := ψ) (γ := γ) u
      (t := 1 - t) ⟨by linarith [ht.2], by linarith⟩).2
    rw [sub_sub_cancel] at e
    rw [e, hψ.2.2.2, pt_val_zero, max_eq_left (by linarith [ht.2])]
    exact ⟨fun e => Or.inr (by linarith), fun e => by rcases e with e | e <;> linarith⟩

/-- Heights under which the slid loop is a tangle: far apart at the ends and where it meets
itself. -/
theorem isTangleParam_slide (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η)
    (hsep : ∀ τ : ℝ, 0 ≤ τ → τ < 3 / 32 → (τ = 0 ∨ 1 + u * bend τ = 0) →
      2 < |η τ - η (1 - τ)|) :
    IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve ψ γ u) η 1) := by
  have h01 : 2 < |η 0 - η 1| := by simpa using hsep 0 le_rfl (by norm_num) (Or.inl rfl)
  refine isTangleParam_verticalArcs (γ := fun _ => slideCurve ψ γ u) (η := fun _ => η)
    (r := fun _ => 1) (isBandFamily_fin_zero _ _) ?_
    (fun _ => h.contMDiffOn_slideCurve hψ (U := fun _ : ℝ => u) (T := id) contDiff_const contDiff_id
      fun _ h => h)
    (fun _ t ht => h.mfderivWithin_slideCurve_ne_zero hψ u ht) (fun _ => hη.contDiffOn)
    (fun _ => one_pos) ?_ (fun _ t ht => h.slideCurve_mem_boundary_iff hψ u ht) (fun _ => ?_) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' he
    rcases h.eq_or_of_slideCurve_eq hψ hu ht ht' he with e | ⟨τ, h0, h1, h2, e | e⟩
    · exact Or.inl ⟨Subsingleton.elim _ _, e⟩
    · right
      rw [e.1, e.2]
      linarith [hsep τ h0 h1 h2]
    · right
      rw [e.1, e.2, abs_sub_comm]
      linarith [hsep τ h0 h1 h2]
  · obtain ⟨e0, e1⟩ := h.slideCurve_end u
    exact ⟨e0 ▸ h.mem, e1 ▸ h.mem⟩
  · intro j j' t ht t' ht' _
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · exact Or.inr (by linarith)
    · exact Or.inr (by rw [abs_sub_comm]; linarith)
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

/-- The class does not change along a smooth family of slides and heights. -/
theorem mk_slide_eq (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ) {R : Type*} [CommRing R] (q : Rˣ)
    {U : ℝ → ℝ} {H : ℝ → ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2)
    (hpar : ∀ w ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) P
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (slideCurve ψ γ (U w)) (H w) 1)) :
    MullerSkein.mk o P R q
        (arcTangle (hpar 0 (left_mem_Icc.2 zero_le_one)) () ()) =
      MullerSkein.mk o P R q
        (arcTangle (hpar 1 (right_mem_Icc.2 zero_le_one)) () ()) := by
  refine MullerSkein.mk_eq_of_isotopic o P R q ⟨0, 1, fun _ i => i.elim0,
    fun w _ => verticalBand (slideCurve ψ γ (U w)) (H w) 1, fun _ _ => (),
    ⟨fun i => i.elim0, fun _ => ?_⟩, hpar, ?_, ?_⟩
  · have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    exact (h.contMDiffOn_slideCurve hψ (hU.comp contDiff_fst) hw fun p hp => hp.2.1).prodMk
      ((hH.comp (contDiff_fst.prodMk hw)).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).contDiffOn.contMDiffOn
  · simp [arcTangle]
  · simp [arcTangle]

/-- The raised loop is a tangle for every slide. -/
theorem isTangleParam_raised (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve ψ γ u) raisedHeight 1) := by
  refine h.isTangleParam_slide hψ hu ?_ fun τ _ hτ _ => ?_
  · exact contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
  · rw [raisedHeight_sub hτ]
    norm_num

/-- The heights between the raised and the crossed ones give tangles on the crossed loop. -/
theorem isTangleParam_hill (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve ψ γ 1)
        (fun t => (1 - w) * raisedHeight t + w * crossHeight t) 1) := by
  refine h.isTangleParam_slide hψ (right_mem_Icc.2 zero_le_one) ?_ fun τ h0 h1 h2 => ?_
  · exact (contDiff_const.mul (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))).add
      (contDiff_const.mul contDiff_crossHeight)
  · have a := raisedHeight_sub h1
    have b := crossHeight_sub_le h0 h1 (by simpa using h2)
    refine lt_abs.2 (Or.inr ?_)
    have a' := congrArg (fun z => (1 - w) * z) a
    beta_reduce at a'
    nlinarith [mul_le_mul_of_nonneg_left b hw.1]

/-- **The band over the slid loop**, at heights which vanish away from the ends, is the far part
of the γ together with two pinched ribbons. -/
theorem image_slideBand (h : IsStandardLoop ψ γ P) (u : ℝ) {η G Z Z' : ℝ → ℝ} (hmid : ∀ t ∈ Icc (3 / 16 : ℝ) (13 / 16), η t = 0)
    (hG : ∀ t ∈ Icc (0 : ℝ) (3 / 16), G (16 * t) = 1 + u * bend t)
    (hZ : ∀ t ∈ Icc (0 : ℝ) (3 / 16), η t = 4 * Z (16 * t))
    (hZ' : ∀ t ∈ Icc (0 : ℝ) (3 / 16), η (1 - t) = 4 * Z' (16 * t)) :
    verticalBand (slideCurve ψ γ u) η 1 '' bandRect =
      farPart γ ∪ pinch ψ (1 / 2) 0 1 '' ribbons G Z Z' := by
  have hfar : ∀ t ∈ Icc (3 / 16 : ℝ) (13 / 16), slideCurve ψ γ u t = γ t := fun t ht =>
    h.slideCurve_eq u ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpinch : ∀ x y s : ℝ, 0 ≤ x →
      pinch ψ (1 / 2) 0 1 (pt x y, s) = (ψ (pt (x / 2) (x / 2 * y)), 4 * s) := fun x y s hx => by
    simp [pinch, blowDown, boxHeight, pt_val_zero, pt_val_one, max_eq_left hx,
      show (1 / 2 : ℝ) * x = x / 2 by ring, show (2 : ℝ)⁻¹ * x = x / 2 by ring]
  ext y
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hs' : |s / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_le.2 hs]
    simp only [verticalBand_apply, one_mul]
    rcases le_or_gt t (3 / 16) with h1 | h1
    · have htI : t ∈ Icc (0 : ℝ) (3 / 16) := ⟨ht.1, h1⟩
      refine Or.inr ⟨(pt (16 * t) (-G (16 * t)), Z (16 * t) + s / 4), ⟨?_, Or.inl ?_⟩, ?_⟩
      · rw [pt_val_zero, max_eq_left (by linarith [ht.1])]
        linarith
      · rw [pt_val_zero, pt_val_one, max_eq_left (by linarith [ht.1]), add_sub_cancel_left]
        exact ⟨rfl, hs'⟩
      · rw [hpinch _ _ _ (by linarith [ht.1]), hG t htI, (slideCurve_eq_chart u htI).1, hZ t htI,
          show 16 * t / 2 = 8 * t by ring]
        exact Prod.ext rfl (by ring)
    rcases le_or_gt t (13 / 16) with h2 | h2
    · refine Or.inl ⟨(t, s), ⟨⟨h1.le, h2⟩, hs⟩, ?_⟩
      simp [verticalBand, hfar t ⟨h1.le, h2⟩, hmid t ⟨h1.le, h2⟩]
    · have htI : 1 - t ∈ Icc (0 : ℝ) (3 / 16) := ⟨by linarith [ht.2], by linarith⟩
      refine Or.inr ⟨(pt (16 * (1 - t)) (G (16 * (1 - t))), Z' (16 * (1 - t)) + s / 4),
        ⟨?_, Or.inr ?_⟩, ?_⟩
      · rw [pt_val_zero, max_eq_left (by linarith [ht.2])]
        linarith
      · rw [pt_val_zero, pt_val_one, max_eq_left (by linarith [ht.2]), add_sub_cancel_left]
        exact ⟨rfl, hs'⟩
      · have e1 := (slideCurve_eq_chart (ψ := ψ) (γ := γ) u htI).2
        have e2 := hZ' _ htI
        rw [sub_sub_cancel] at e1 e2
        rw [hpinch _ _ _ (by linarith [ht.2]), hG _ htI, e1, e2,
          show 16 * (1 - t) / 2 = 8 * (1 - t) by ring]
        exact Prod.ext rfl (by ring)
  · rintro (⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨x, s⟩, ⟨hx, hp⟩, rfl⟩)
    · refine ⟨(t, s), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs⟩, ?_⟩
      simp [verticalBand, hfar t ht, hmid t ht]
    · have hx0 : 0 ≤ x.1 0 := x.2
      have htI : x.1 0 / 16 ∈ Icc (0 : ℝ) (3 / 16) := ⟨by positivity, by linarith⟩
      have e : 16 * (x.1 0 / 16) = x.1 0 := by ring
      have e8 : 8 * (x.1 0 / 16) = x.1 0 / 2 := by ring
      have hxpt : x = pt (x.1 0) (x.1 1) := PuncturedHalfPlane.ext_val
        (by rw [pt_val_zero, max_eq_left hx0]) (by rw [pt_val_one])
      have hpx : pinch ψ (1 / 2) 0 1 (x, s) = (ψ (pt (x.1 0 / 2) (x.1 0 / 2 * x.1 1)), 4 * s) :=
        (congrArg (fun z => pinch ψ (1 / 2) 0 1 (z, s)) hxpt).trans (hpinch _ _ s hx0)
      have g := hG _ htI
      obtain ⟨c1, c2⟩ := slideCurve_eq_chart (ψ := ψ) (γ := γ) u htI
      have z1 := hZ _ htI
      have z2 := hZ' _ htI
      rw [e] at g z1 z2
      rw [e8] at c1 c2
      rcases hp with ⟨hy, hh⟩ | ⟨hy, hh⟩ <;> simp only at hy hh
      · refine ⟨(x.1 0 / 16, 4 * (s - Z (x.1 0))), ⟨⟨htI.1, by linarith⟩, ?_⟩, ?_⟩
        · exact abs_le.1 (by rw [abs_mul]; norm_num; linarith)
        · rw [hpx, hy, g, verticalBand_apply, c1, z1]
          exact Prod.ext rfl (by ring)
      · refine ⟨(1 - x.1 0 / 16, 4 * (s - Z' (x.1 0))), ⟨⟨by linarith, by linarith [htI.1]⟩, ?_⟩,
          ?_⟩
        · exact abs_le.1 (by rw [abs_mul]; norm_num; linarith)
        · rw [hpx, hy, g, verticalBand_apply, c2, z2]
          exact Prod.ext rfl (by ring)

/-- The pinch is injective on the strands off the boundary line. -/
theorem eq_of_pinch_half_eq (hψ : IsOrientedHalfDisc o ψ) {p q : EuclideanHalfSpace 2 × ℝ}
    (hpos : 0 < p.1.1 0) (h3 : p.1.1 0 ≤ 3) (hp : |p.1.1 1| ≤ 2) (h3' : q.1.1 0 ≤ 3)
    (hq : |q.1.1 1| ≤ 2) (h : pinch ψ (1 / 2) 0 1 p = pinch ψ (1 / 2) 0 1 q) : p = q := by
  have hmem : ∀ x : EuclideanHalfSpace 2, x.1 0 ≤ 3 → |x.1 1| ≤ 2 →
      blowDown (1 / 2) x ∈ standardHalfDisc := fun x hx hy k => by
    have hx0 : 0 ≤ x.1 0 := x.2
    fin_cases k
    · show |(blowDown _ x).val 0| ≤ 3
      rw [blowDown_val_zero (by norm_num), abs_of_nonneg (by positivity)]
      linarith
    · show |(blowDown _ x).val 1| ≤ 3
      rw [blowDown_val_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * x.1 0)]
      nlinarith [abs_nonneg (x.1 1)]
  have hb := hψ.2.2.1 (hmem _ h3 hp) (hmem _ h3' hq) (congrArg Prod.fst h)
  have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) hb
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) hb
  simp only [blowDown_val_zero (by norm_num : (0 : ℝ) ≤ 1 / 2), blowDown_val_one] at h0 h1
  have g0 : p.1.1 0 = q.1.1 0 := by linarith
  rw [← g0] at h1
  have h2 := congrArg Prod.snd h
  simp only [pinch, boxHeight] at h2
  exact Prod.ext (PuncturedHalfPlane.ext_val g0
    (mul_left_cancel₀ (by positivity) h1)) (by linarith)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The far part is closed. -/
theorem isClosed_farPart [T2Space S] (h : IsStandardLoop ψ γ P) : IsClosed (farPart γ) :=
  (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((contMDiffOn_verticalArc h.smooth contDiffOn_const).continuousOn.mono
      (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl)))).isClosed

/-- The far part does not meet the pinched pictures before `x₀ = 3`. -/
theorem pinch_notMem_farPart (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    {p : EuclideanHalfSpace 2 × ℝ} (hp : p.1.1 0 < 3) (hy : |p.1.1 1| ≤ 2) :
    pinch ψ (1 / 2) 0 1 p ∉ farPart γ := by
  rintro ⟨⟨t, s⟩, ⟨ht, -⟩, e⟩
  have he : γ t = ψ (blowDown (1 / 2) p.1) := congrArg Prod.fst e
  have hx0 : 0 ≤ p.1.1 0 := p.1.2
  have hv0 : (blowDown (1 / 2) p.1).val 0 = 1 / 2 * p.1.1 0 := blowDown_val_zero (by norm_num) _
  have hv1 : |(blowDown (1 / 2) p.1).val 1| ≤ 2 * (blowDown (1 / 2) p.1).val 0 := by
    rw [blowDown_val_one, hv0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * p.1.1 0)]
    nlinarith
  have hdisc : blowDown (1 / 2) p.1 ∈ standardHalfDisc := fun k => by
    fin_cases k
    · show |(blowDown _ p.1).val 0| ≤ 3
      rw [hv0, abs_of_nonneg (by positivity)]
      linarith
    · show |(blowDown _ p.1).val 1| ≤ 3
      linarith
  have hend : ∀ σ : ℝ, |σ| ≤ 1 → γ t = ψ (pt (3 / 2) (3 / 2 * σ)) → False := by
    intro σ hσ hσe
    have hm : pt (3 / 2) (3 / 2 * σ) ∈ standardHalfDisc := fun k => by
      fin_cases k
      · show |(pt _ _).val 0| ≤ 3
        rw [pt_val_zero]
        norm_num
      · show |(pt _ _).val 1| ≤ 3
        rw [pt_val_one, abs_mul]
        norm_num
        linarith
    have hh := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0)
      (hψ.2.2.1 hm hdisc (hσe.symm.trans he))
    simp only [hv0, pt_val_zero] at hh
    norm_num at hh
    linarith
  rcases ht.1.eq_or_lt with h1 | h1
  · refine hend (-1) (by norm_num) ?_
    rw [show t = 3 / 16 from h1.symm, h.start _ ⟨by norm_num, le_rfl⟩]
    norm_num
  rcases ht.2.eq_or_lt with h2 | h2
  · refine hend 1 (by norm_num) ?_
    have e' := h.stop (3 / 16) ⟨by norm_num, le_rfl⟩
    norm_num at e'
    rw [show t = 13 / 16 from h2, e']
    norm_num
  exact h.avoid t ⟨h1, h2⟩ ⟨_, ⟨by rw [hv0]; linarith, hv1⟩, he.symm⟩

/-- The class of a band over the loop, seen as a slid loop, depends on the order of the heights
of its ends only. -/
theorem mk_slideCurve_zero_eq (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    {η η' : ℝ → ℝ}
    (hη : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve ψ γ 0) η 1))
    (hη' : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η' 1))
    {R : Type*} [CommRing R] (q : Rˣ) (hord : 0 < (η 0 - η 1) * (η' 0 - η' 1)) :
    MullerSkein.mk o P R q (arcTangle hη () ()) = MullerSkein.mk o P R q (arcTangle hη' () ()) := by
  have hset : verticalBand γ η' 1 '' bandRect =
      verticalBand (slideCurve ψ γ 0) η' 1 '' bandRect :=
    image_congr fun p hp => by simp [verticalBand, h.slideCurve_zero hp.1]
  have hη'' : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve ψ γ 0) η' 1) :=
    hη'.congr_arcs fun _ p hp => by simp [verticalBand, h.slideCurve_zero hp.1]
  rw [show arcTangle hη' () () = arcTangle hη'' () () from
    StatedTangle.ext_of_fst_eq (by rw [arcTangle_bands, arcTangle_bands, hset])]
  refine congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R))) ?_
  refine class_arcTangle_verticalBand_eq_of_order hη hη'' (fun t ht t' ht' hne e => ?_)
    (fun _ => hord) () ()
  rcases h.eq_or_of_slideCurve_eq hψ (left_mem_Icc.2 zero_le_one) ht ht' e with
    e' | ⟨τ, -, -, hτ, hc⟩
  · exact absurd e' hne
  obtain rfl : τ = 0 := hτ.resolve_right (by simp)
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [sub_zero] <;> nlinarith

/-- **The crossed loop resolved**: it has `q⁻¹` times the class of the falling loop. -/
theorem mk_crossed_eq [T2Space S] (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    {R : Type*} [CommRing R] (q : Rˣ) {η₀ : ℝ → ℝ}
    (hη₀ : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η₀ 1)) (hgt : η₀ 1 < η₀ 0) :
    MullerSkein.mk o P R q
        (arcTangle (h.isTangleParam_hill hψ (right_mem_Icc.2 zero_le_one)) () ()) =
      ((q⁻¹ : Rˣ) : R) • MullerSkein.mk o P R q (arcTangle hη₀ () ()) := by
  have hp := h.isTangleParam_hill hψ (right_mem_Icc.2 zero_le_one)
  set T := arcTangle hp () () with hTdef
  have hη : (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) = crossHeight := by
    funext t
    ring
  have hmid : ∀ t ∈ Icc (3 / 16 : ℝ) (13 / 16), crossHeight t = 0 := fun t ht => by
    rw [crossHeight, (crossZ_eq_zero (x := 16 * t) (by linarith [ht.1])).2,
      (crossZ_eq_zero (x := 16 * (1 - t)) (by linarith [ht.2])).1]
    ring
  have hset : T.1.1 = farPart γ ∪ pinch ψ (1 / 2) 0 1 '' (crossStrands ∩ {p | p.1.1 0 ≤ 3}) := by
    rw [hTdef, arcTangle_bands, hη, ← ribbons_cross]
    exact h.image_slideBand 1 hmid (fun t _ => by rw [bend]; ring)
      (fun t ht => (crossHeight_of_le ht.2).1) (fun t ht => (crossHeight_of_le ht.2).2)
  let M : Set (EuclideanHalfSpace 2 × ℝ) := crossModel '' standardBall
  have hM : ∀ p ∈ M, 1 ≤ p.1.1 0 ∧ p.1.1 0 ≤ 7 / 4 ∧ |p.1.1 1| ≤ 2 := by
    rintro _ ⟨p, hp, rfl⟩
    exact crossModel_mem hp
  have hMW : ∀ p ∈ M, pinch ψ (1 / 2) 0 1 p ∉ farPart γ := fun p hp =>
    h.pinch_notMem_farPart hψ (by linarith [(hM p hp).2.1]) (hM p hp).2.2
  have hstr : ∀ p ∈ crossStrands, |p.1.1 1| ≤ 2 := by
    intro p hp
    have := abs_crossUpperY_le_one (p.1.1 0)
    rcases hp with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]
      linarith
    · rw [e, crossLowerY, abs_neg]
      exact this.trans one_le_two
  have hφimg : ∀ s : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => pinch ψ (1 / 2) 0 1 (crossModel p)) '' s = pinch ψ (1 / 2) 0 1 '' (crossModel '' s) :=
    fun s => (image_image _ _ _).symm
  -- in the ball: the standard crossing
  have hball : T.1.1 ∩ (fun p => pinch ψ (1 / 2) 0 1 (crossModel p)) '' standardBall =
      (fun p => pinch ψ (1 / 2) 0 1 (crossModel p)) '' (ribbonCrossing ∩ standardBall) := by
    rw [hφimg, hφimg, hset, ← crossStrands_inter_image_crossModel]
    ext y
    constructor
    · rintro ⟨hy | ⟨p, ⟨hp, hp3⟩, e⟩, x, hx, rfl⟩
      · exact absurd hy (hMW x hx)
      · obtain ⟨h1, h2, h3⟩ := hM x hx
        exact ⟨x, ⟨(eq_of_pinch_half_eq hψ (by linarith) (by linarith) h3 hp3 (hstr p hp) e.symm) ▸ hp,
          hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxM⟩, rfl⟩
      exact ⟨Or.inr ⟨x, ⟨hx, show x.1.1 0 ≤ 3 by linarith [(hM x hxM).2.1]⟩, rfl⟩, x, hxM, rfl⟩
  -- replacing the ball by a smoothing
  have hsurg : ∀ s ⊆ M, T.1.1 \ pinch ψ (1 / 2) 0 1 '' M ∪ pinch ψ (1 / 2) 0 1 '' s =
      farPart γ ∪ pinch ψ (1 / 2) 0 1 '' ((crossStrands \ M ∪ s) ∩ {p | p.1.1 0 ≤ 3}) := by
    intro s hs
    rw [hset]
    ext y
    constructor
    · rintro (⟨hy | ⟨p, ⟨hp, hp3⟩, rfl⟩, hyM⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨p, ⟨Or.inl ⟨hp, fun hpM => hyM ⟨p, hpM, rfl⟩⟩, hp3⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨Or.inr hp, show p.1.1 0 ≤ 3 by linarith [(hM p (hs hp)).2.1]⟩, rfl⟩
    · rintro (hy | ⟨p, ⟨⟨hp, hpM⟩ | hp, hp3⟩, rfl⟩)
      · exact Or.inl ⟨Or.inl hy, fun ⟨x, hx, e⟩ => hMW x hx (e ▸ hy)⟩
      · refine Or.inl ⟨Or.inr ⟨p, ⟨hp, hp3⟩, rfl⟩, ?_⟩
        rintro ⟨x, hx, e⟩
        obtain ⟨h1, h2, h3⟩ := hM x hx
        exact hpM (eq_of_pinch_half_eq hψ (by linarith) (by linarith) h3 hp3 (hstr p hp) e ▸ hx)
      · exact Or.inr ⟨p, hp, rfl⟩
  -- the two strips
  have hstrip : ∀ x ∈ Icc (1 : ℝ) (7 / 4), ∀ s : ℝ,
      verticalBand (slideCurve ψ γ 1) (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) 1
          (x / 16, s) = pinch ψ (1 / 2) 0 1 (pt x (crossLowerY x), crossLowerZ x + s / 4) ∧
      verticalBand (slideCurve ψ γ 1) (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) 1
          (1 - x / 16, s) = pinch ψ (1 / 2) 0 1 (pt x (crossUpperY x), crossUpperZ x + s / 4) := by
    intro x hx s
    have htI : x / 16 ∈ Icc (0 : ℝ) (3 / 16) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨c1, c2⟩ := slideCurve_eq_chart (ψ := ψ) (γ := γ) 1 htI
    obtain ⟨z1, z2⟩ := crossHeight_of_le htI.2
    have e : 16 * (x / 16) = x := by ring
    rw [e] at z1 z2
    rw [show 8 * (x / 16) = 1 / 2 * x by ring] at c1 c2
    simp only [verticalBand_apply, c1, c2, z1, z2, pinch, blowDown, boxHeight, pt_val_zero,
      pt_val_one, max_eq_left (zero_le_one.trans hx.1), bend, crossLowerY, crossUpperY, e]
    constructor <;> refine Prod.ext (congrArg ψ (pt_eq_iff.2 ⟨by ring_nf, by ring⟩)) (by ring)
  obtain ⟨TA, TB, hA, hB, -, -, htriple⟩ :=
    StatedTangle.exists_isSkeinTriple_of_strips (c := fun i : Fin 0 => i.elim0)
      (a := fun _ : Fin 1 => verticalBand (slideCurve ψ γ 1)
        (fun t => (1 - (1 : ℝ)) * raisedHeight t + 1 * crossHeight t) 1)
      (Tp := T) (o := o) hp rfl
      (isOrientedBall_pinch (c := 0) hψ (by norm_num) (by norm_num) one_pos)
      (ko := Sum.inr 0) (ku := Sum.inr 0)
      (so := 1 + -1 / 16 * (11 / 8)) (co := -1 / 16 / 16)
      (su := 1 / 16 * (11 / 8)) (cu := -(1 / 16) / 16)
      (e := 1) (by norm_num) (by norm_num) abs_one
      (fun x hx s hs => by
        have hx' : 11 / 8 + x / 16 ∈ Icc (1 : ℝ) (7 / 4) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, ?_⟩
        rw [one_mul, crossModel_overRibbon (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) s]
        simp only [Sum.elim_inr]
        rw [show 1 + -1 / 16 * (11 / 8) + -1 / 16 / 16 * x = 1 - (11 / 8 + x / 16) / 16 by ring]
        exact (hstrip _ hx' s).2)
      (fun y hy s hs => by
        have hy' : 11 / 8 - y / 16 ∈ Icc (1 : ℝ) (7 / 4) :=
          ⟨by linarith [hy.2], by linarith [hy.1]⟩
        refine ⟨⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩, ?_⟩
        rw [one_mul, crossModel_underRibbon (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) s]
        simp only [Sum.elim_inr]
        rw [show 1 / 16 * (11 / 8) + -(1 / 16) / 16 * y = (11 / 8 - y / 16) / 16 by ring]
        exact (hstrip _ hy' s).1)
      hball
  rw [hφimg, hφimg, hsurg _ (image_mono inter_subset_right),
    crossStrands_diff_union_bSmoothing, ← ribbons_end] at hB
  rw [hφimg, hφimg, hsurg _ (image_mono inter_subset_right),
    crossStrands_diff_union_aSmoothing] at hA
  -- the smoothing with the falling loop
  have hf : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve ψ γ 0) fallingHeight 1) := by
    refine h.isTangleParam_slide hψ (left_mem_Icc.2 zero_le_one)
      (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))) fun τ h0 h1 hτ => ?_
    obtain rfl : τ = 0 := hτ.resolve_right (by simp)
    norm_num [fallingHeight, smoothTransition.zero_of_nonpos]
  have hTB : TB = arcTangle hf () () := by
    refine StatedTangle.ext_of_fst_eq (hB.trans ?_)
    rw [arcTangle_bands, h.image_slideBand 0 (fun t ht => ?_) (fun t _ => ?_) (fun t _ => ?_)
      (fun t ht => ?_)]
    · rw [fallingHeight, smoothTransition.zero_of_nonpos (by linarith [ht.1]), mul_zero]
    · simp
    · rfl
    · rw [fallingHeight, smoothTransition.zero_of_nonpos (by linarith [ht.2])]
  have hclass : MullerSkein.mk o P R q TB = MullerSkein.mk o P R q (arcTangle hη₀ () ()) := by
    rw [hTB]
    exact h.mk_slideCurve_zero_eq hψ hf hη₀ q (by
      norm_num [fallingHeight, smoothTransition.zero_of_nonpos]
      linarith)
  rw [MullerSkein.mk_skein o P R q htriple, hclass]
  -- the other smoothing has a trivial arc
  have harc : crossArc ∩ {p | p.1.1 0 ≤ 3} = crossArc := by
    refine inter_eq_left.2 fun p ⟨s, h0, _⟩ => ?_
    show p.1.1 0 ≤ 3
    linarith [one_le_smoothAbs s]
  rw [union_inter_distrib_right, harc, image_union, ← union_assoc] at hA
  set K : Set (EuclideanHalfSpace 2 × ℝ) := (fun v : (ℝ × ℝ) × ℝ => (pt v.1.1 v.1.2, v.2)) ''
    ((Icc (23 / 16) 3 ×ˢ Icc (-2) 2) ×ˢ Icc (-1) 1)
  have hcap : crossCap ∩ {p | p.1.1 0 ≤ 3} ⊆ K := by
    rintro p ⟨⟨s, h0, h1, h2⟩, h3⟩
    refine ⟨((p.1.1 0, p.1.1 1), p.2), ⟨⟨⟨?_, h3⟩, abs_le.1 ?_⟩, abs_le.1 (h2.trans (by norm_num))⟩,
      Prod.ext (PuncturedHalfPlane.ext_val ?_ ?_) rfl⟩
    · linarith [one_le_smoothAbs s]
    · rw [h1]
      refine (abs_twistCoord_lt _ _).le.trans ?_
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    · rw [pt_val_zero, max_eq_left p.1.2]
    · rw [pt_val_one]
  have hsep : Disjoint (pinch ψ (1 / 2) 0 1 '' arcBox) (pinch ψ (1 / 2) 0 1 '' K) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', ⟨v, hv, rfl⟩, e⟩
    have h0 : v.1.1 ≤ p.1.1 0 := by
      have hpv := eq_of_pinch_half_eq hψ (p := (pt v.1.1 v.1.2, v.2)) (q := p)
        (by rw [pt_val_zero]; exact lt_max_of_lt_left (by linarith [hv.1.1.1]))
        (by rw [pt_val_zero]; exact max_le hv.1.1.2 (by norm_num))
        (by rw [pt_val_one]; exact abs_le.2 hv.1.2) (by linarith [hp.1]) (by linarith [hp.2.1]) e
      rw [← hpv, pt_val_zero]
      exact le_max_left _ _
    linarith [hp.1, hv.1.1.1]
  have hboxW : Disjoint (pinch ψ (1 / 2) 0 1 '' arcBox) (farPart γ) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact h.pinch_notMem_farPart hψ (hp.1.trans_lt (by norm_num)) (hp.2.1.trans one_le_two)
  set C : Set (S × ℝ) := farPart γ ∪ pinch ψ (1 / 2) 0 1 '' (crossCap ∩ {p | p.1.1 0 ≤ 3})
  have hCsub : C ⊆ farPart γ ∪ pinch ψ (1 / 2) 0 1 '' K :=
    union_subset_union_right _ (image_mono hcap)
  have hCcl : IsClosed C := by
    have hTA : IsClosed TA.1.1 := by
      obtain ⟨_, _, _, _, _, hpA, hBA, -⟩ := TA.2
      rw [hBA, bandSystemSet_eq_iUnion_tangleBand]
      exact isClosed_iUnion_of_finite hpA.isClosed_tangleBand
    have hcont : Continuous (pinch ψ (1 / 2) 0 1) := by
      refine (hψ.1.continuous.comp ?_).prodMk ?_
      · exact (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
      · unfold boxHeight
        fun_prop
    have hbox : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
      ((((𝓡∂ 2).continuous_symm).comp (by fun_prop)).prodMk continuous_snd)
    convert hTA.inter (h.isClosed_farPart.union (hbox.image hcont).isClosed) using 1
    rw [hA]
    refine Subset.antisymm (fun y hy => ⟨Or.inl hy, hCsub hy⟩) ?_
    rintro y ⟨hy | hy, hy'⟩
    · exact hy
    · rcases hy' with hy' | hy'
      · exact Or.inl hy'
      · exact absurd hy' (disjoint_left.1 hsep (pinch_crossArc_subset _ _ _ _ hy))
  rw [mk_eq_zero_of_pinch_crossArc R q hψ (by norm_num) (by norm_num) one_pos hCcl
    ((disjoint_union_right.2 ⟨hboxW, hsep⟩).mono_right hCsub) hA, smul_zero, zero_add]

/-- **The exchange of the two ends**: the loop whose clockwise start is the lower end is `q⁻¹`
times the loop whose clockwise start is the higher end. -/
theorem mk_band_eq_of_lt [T2Space S] (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    {R : Type*} [CommRing R] (q : Rˣ) {η η' : ℝ → ℝ}
    (hη : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η 1)) (hlt : η 0 < η 1)
    (hη' : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η' 1)) (hgt : η' 1 < η' 0) :
    MullerSkein.mk o P R q (arcTangle hη () ()) =
      ((q⁻¹ : Rˣ) : R) • MullerSkein.mk o P R q (arcTangle hη' () ()) := by
  have h1 := h.mk_slide_eq hψ (R := R) q (U := id) (H := fun _ => raisedHeight) contDiff_id
    ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      fun t : ℝ => 5 / 2 - 16 * (1 - t)))).comp contDiff_snd)
    fun w hw => h.isTangleParam_raised hψ hw
  have h2 := h.mk_slide_eq hψ (R := R) q (U := fun _ => 1)
    (H := fun w t => (1 - w) * raisedHeight t + w * crossHeight t) contDiff_const
    (((contDiff_const.sub contDiff_fst).mul ((contDiff_const.mul (smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 5 / 2 - 16 * (1 - t)))).comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_crossHeight.comp contDiff_snd)))
    fun w hw => h.isTangleParam_hill hψ hw
  have h12 : ∀ (hr : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (slideCurve ψ γ 0) raisedHeight 1)),
      MullerSkein.mk o P R q (arcTangle hr () ()) = MullerSkein.mk o P R q
        (arcTangle (h.isTangleParam_hill hψ (right_mem_Icc.2 zero_le_one)) () ()) := by
    intro hr
    refine (h1.trans ?_).trans h2
    refine congrArg _ (StatedTangle.ext_of_fst_eq ?_)
    simp [arcTangle]
  have hr := h.isTangleParam_raised hψ (left_mem_Icc.2 zero_le_one)
  rw [← h.mk_crossed_eq hψ q hη' hgt, ← h12 hr]
  refine (h.mk_slideCurve_zero_eq hψ hr hη q ?_).symm
  have e : raisedHeight 0 - raisedHeight (1 - 0) = -4 := raisedHeight_sub (by norm_num)
  rw [sub_zero] at e
  nlinarith

/-- **Muller's boundary skein relation at a loop**: `v` times the loop with the clockwise end
lower is `v⁻¹` times the loop with that end higher. -/
theorem smul_mk_band_eq [T2Space S] (h : IsStandardLoop ψ γ P) (hψ : IsOrientedHalfDisc o ψ)
    {R : Type*} [CommRing R] (v : Rˣ) {η η' : ℝ → ℝ}
    (hη : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η 1)) (hlt : η 0 < η 1)
    (hη' : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η' 1)) (hgt : η' 1 < η' 0) :
    (v : R) • MullerSkein.mk o P R (v ^ 2) (arcTangle hη () ()) =
      ((v⁻¹ : Rˣ) : R) • MullerSkein.mk o P R (v ^ 2) (arcTangle hη' () ()) := by
  rw [h.mk_band_eq_of_lt hψ (v ^ 2) hη hlt hη' hgt, smul_smul, ← Units.val_mul, pow_two,
    mul_inv, mul_inv_cancel_left]

end IsStandardLoop

end Skein.LoopExchange
