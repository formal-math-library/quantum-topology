/-
The weight within a stage: its start at a cutoff and its motion forwards.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.Coordinates
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.Step
import Canon.Lemmas.Riemannian.Surgery.Entropy.History

/-!
# The weight within a stage

Let `φ` parametrise points unscathed back to `t₁`, with the metrics in these coordinates between
`r²/2` and `2 r²` times the Euclidean one, their derivative at most `K r²` and scalar curvature at
most `Rs` (`History.IsControlledRegion`). At `t₁` the bump of the coordinates gives a weight with a
bound of the entropy that knows only `K` and a lower bound of the curvature there. Along the flow of
a stage the weight stays above the bump less `A / r²` times the time.

* `Riemannian.Surgery.History.IsControlledRegion`: the hypotheses on the parametrisation.
* `Riemannian.Surgery.Stage.exists_weight_start`, `Stage.exists_weight_forward`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set MeasureTheory Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The Laplacian does not see a constant. -/
theorem lap_sub_const {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (k : ℝ) (x : M) :
    lap g (fun z => f z - k) x = lap g f x :=
  (Coord.lap_sub (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target
    (contDiffOn_comp_symm (chart_mem_atlas _ x) hf) (contDiffOn_const (c := k))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))).trans
    (by rw [Coord.lap_const, sub_zero]; rfl)

/-- The Laplacian vanishes off the support. -/
theorem lap_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    lap g f x = 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hev : ∀ᶠ z in 𝓝 (c.symm (chartPt x)), f z = 0 := by
    rw [hl]
    exact notMem_tsupport_iff_eventuallyEq.1 hx
  have h0 : f ∘ c.symm =ᶠ[𝓝 (chartPt x)] fun _ => (0 : ℝ) :=
    (c.symm.continuousAt (c.map_source (mem_chart_source _ x))).eventually hev
  rw [lap, Entropy.lap_congr h0, Coord.lap_const]

end Global

namespace Surgery

open Coord (Space)

universe u

/-- A parametrisation by the unit ball of points unscathed back to `t₁`, through which the metrics
of the times in `[t₁, t]` are between `r²/2` and `2 r²` times the Euclidean one, with derivative at
most `K r²` and scalar curvature at most `Rs`. -/
structure History.IsControlledRegion {S : Stage.{u}} (H : History S)
    (φ : Space 3 → S.space.carrier) (r K Rs t₁ t : ℝ) : Prop where
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (Metric.ball 0 1)
  /-- It is injective. -/
  injOn : InjOn φ (Metric.ball 0 1)
  /-- No surgery touched its points. -/
  unscathed : ∀ z ∈ Metric.ball (0 : Space 3) 1, H.IsUnscathed t₁ (φ z)
  /-- The metrics are comparable with the Euclidean one. -/
  elliptic : ∀ s ∈ Icc t₁ t, ∀ z ∈ Metric.ball (0 : Space 3) 1, ∀ v,
    r ^ 2 / 2 * ‖v‖ ^ 2 ≤ H.family φ s z v v ∧ H.family φ s z v v ≤ 2 * r ^ 2 * ‖v‖ ^ 2
  /-- Their derivative is bounded. -/
  deriv_le : ∀ s ∈ Icc t₁ t, ∀ z ∈ Metric.ball (0 : Space 3) 1,
    ‖fderiv ℝ (H.family φ s) z‖ ≤ K * r ^ 2
  /-- So is the scalar curvature from above. -/
  scal_le : ∀ s ∈ Icc t₁ t, ∀ z ∈ Metric.ball (0 : Space 3) 1,
    Coord.scal (H.family φ s) z ≤ Rs

variable {S : Stage.{u}} {H : History S} {φ : Space 3 → S.space.carrier} {r K Rs t₁ t : ℝ}

/-- At a time of the last stage the family is the pullback, so the parametrisation is an
immersion. -/
theorem History.IsControlledRegion.injective_mfderiv (h : H.IsControlledRegion φ r K Rs t₁ t)
    (hr : 0 < r) (ht : t₁ ≤ t) (hSt : S.start ≤ t) :
    ∀ z ∈ Metric.ball (0 : Space 3) 1, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z) :=
  fun z hz => injective_mfderiv_of_le_pullback (S.metric t) hr fun v => by
    have := (h.elliptic t (right_mem_Icc.2 ht) z hz v).1
    rwa [History.family_eq_of_start_le hSt] at this

/-- **The weight at the start.** -/
theorem Stage.exists_weight_start {bmp : Space 3 → ℝ} (hbs : ContDiff ℝ ∞ bmp)
    (hbI : ∀ z, bmp z ∈ Icc 0 1) (hbsupp : tsupport bmp ⊆ Metric.closedBall 0 (1 / 2))
    {K A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {r : ℝ}
      {y : Space 3}, IsMetricOn g U → y ∈ U → 0 < r →
      (∀ v, r ^ 2 / 2 * ‖v‖ ^ 2 ≤ g y v v) → ‖fderiv ℝ g y‖ ≤ K * r ^ 2 →
      Coord.gradInner g bmp bmp y ≤ A / r ^ 2 ∧
        |Coord.lap g (fun z => bmp z ^ 2 / 2) y| ≤ A / r ^ 2) (R₁ : ℝ) :
    ∃ Cw : ℝ, ∀ (S : Stage.{u}) (φ : Space 3 → S.space.carrier) (r s μg c τ : ℝ), 0 < r →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (Metric.ball 0 1) → InjOn φ (Metric.ball 0 1) →
      (∀ z ∈ Metric.ball (0 : Space 3) 1, ∀ v,
        r ^ 2 / 2 * ‖v‖ ^ 2 ≤ pullback (S.metric s) φ z v v ∧
          pullback (S.metric s) φ z v v ≤ 2 * r ^ 2 * ‖v‖ ^ 2) →
      (∀ z ∈ Metric.ball (0 : Space 3) 1,
        ‖fderiv ℝ (pullback (S.metric s) φ) z‖ ≤ K * r ^ 2) →
      (∀ z ∈ Metric.ball (0 : Space 3) 1,
        -R₁ ≤ r ^ 2 * Coord.scal (pullback (S.metric s) φ) z) →
      0 < c → c ≤ 1 / 4 → -1 ≤ c * μg → S.EntropyGe s τ μg → τ ∈ Ioc 0 (2 * r ^ 2) →
        ∃ h, Global.IsEntropyWeight (S.metric s) (c / (8 * (A / r ^ 2) + 1)) c h ∧
          S.WeightedEntropyGe s τ h (-Cw) ∧
          ∀ z ∈ Metric.ball (0 : Space 3) 1, bmp z ^ 2 / 2 ≤ h (φ z) := by
  obtain ⟨C, hC⟩ := exists_le_entropySq_of_scaled_parametrisation.{u} 3 (by norm_num) 2 R₁
  refine ⟨|C| + 8 * A + 4, fun S φ r s μg c τ hr hφ hinj hell hd hR hc hc1 hcμ hglob hτ => ?_⟩
  have him : ∀ z ∈ Metric.ball (0 : Space 3) 1, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z) :=
    fun z hz => injective_mfderiv_of_le_pullback (S.metric s) hr fun v => (hell z hz v).1
  have hU : Metric.closedBall (0 : Space 3) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hbc : IsCompact (tsupport bmp) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hbsupp
  obtain ⟨η, hη, hηv, hηs, hη0⟩ :=
    exists_bump_transfer Metric.isOpen_ball hφ hinj him hbs hbc (hbsupp.trans hU)
  have hm := isMetricOn_pullback_of_injective_mfderiv (S.metric s) Metric.isOpen_ball hφ him
  have hη1 : ∀ x, η x ∈ Icc 0 1 := fun x => by
    rcases hη0 x with h | ⟨z, -, -, h⟩ <;> simp [h, (hbI _).1, (hbI _).2]
  have hηK : ∀ x, Global.gradInner (S.metric s) η η x ≤ A / r ^ 2 := fun x => by
    by_cases hx : x ∈ tsupport η
    · obtain ⟨z, hz, rfl⟩ := hηs hx
      have hz' := hU (hbsupp hz)
      rw [gradInner_eq_pullback (S.metric s) Metric.isOpen_ball hφ him hη hηv hz']
      exact (hA hm hz' hr (fun v => (hell z hz' v).1) (hd z hz')).1
    · rw [Global.gradInner_eq_zero_of_notMem_tsupport _ η hx]
      positivity
  let _ : MeasurableSpace S.space.carrier := borel _
  have : BorelSpace S.space.carrier := ⟨rfl⟩
  have hloc := hC S.space.carrier (S.metric s) φ r hr hφ hinj hell hR τ hτ
  obtain ⟨hw, hP⟩ := Global.exists_weight_start (g := S.metric s) hc hc1 hτ.1.le
    (K := A / r ^ 2) (C := C) (by positivity) hη hη1 hηK
    (fun w hw hsupp => hloc w hw (hsupp.trans (hηs.trans (image_mono (hbsupp.trans hU)))))
    (fun u hu hpos hone => hglob u hu hpos hone) hcμ
  refine ⟨_, hw, ?_, fun z hz => by rw [hηv z hz]; linarith⟩
  intro m₁ m₂
  obtain rfl : m₁ = borel _ := BorelSpace.measurable_eq
  refine hP.mono ?_
  have h := mul_le_mul_of_nonneg_right hτ.2 (div_nonneg hA0 (sq_nonneg r))
  rw [show 2 * r ^ 2 * (A / r ^ 2) = 2 * A by field_simp] at h
  linarith

/-- **The weight moves forwards in a stage.** -/
theorem Stage.exists_weight_forward {bmp : Space 3 → ℝ} (hbs : ContDiff ℝ ∞ bmp)
    (hbsupp : tsupport bmp ⊆ Metric.closedBall 0 (1 / 2)) {K A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {r : ℝ}
      {y : Space 3}, IsMetricOn g U → y ∈ U → 0 < r →
      (∀ v, r ^ 2 / 2 * ‖v‖ ^ 2 ≤ g y v v) → ‖fderiv ℝ g y‖ ≤ K * r ^ 2 →
      Coord.gradInner g bmp bmp y ≤ A / r ^ 2 ∧
        |Coord.lap g (fun z => bmp z ^ 2 / 2) y| ≤ A / r ^ 2)
    {S : Stage.{u}} {φ : Space 3 → S.space.carrier} {r s t τ age c μ d : ℝ} (hr : 0 < r)
    (hs : S.start ≤ s) (hst : s ≤ t) (ht : t ≤ S.finish)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (Metric.ball 0 1)) (hinj : InjOn φ (Metric.ball 0 1))
    (hlo : ∀ u ∈ Icc s t, ∀ z ∈ Metric.ball (0 : Space 3) 1, ∀ v,
      r ^ 2 / 2 * ‖v‖ ^ 2 ≤ pullback (S.metric u) φ z v v)
    (hd : ∀ u ∈ Icc s t, ∀ z ∈ Metric.ball (0 : Space 3) 1,
      ‖fderiv ℝ (pullback (S.metric u) φ) z‖ ≤ K * r ^ 2)
    (hτ : 0 < τ) (hage : 0 ≤ age) (hc : 0 < c) (hd0 : 0 ≤ d) {h₀ : S.space.carrier → ℝ}
    (hw : Global.IsEntropyWeight (S.metric s) age c h₀)
    (hP : S.WeightedEntropyGe s (τ + (t - s)) h₀ μ)
    (hbot : ∀ z ∈ Metric.ball (0 : Space 3) 1, bmp z ^ 2 / 2 - d ≤ h₀ (φ z)) :
    ∃ h, Global.IsEntropyWeight (S.metric t) (t - s + age) c h ∧ S.WeightedEntropyGe t τ h μ ∧
      ∀ z ∈ Metric.ball (0 : Space 3) 1, bmp z ^ 2 / 2 - d - A / r ^ 2 * (t - s) ≤ h (φ z) := by
  rcases hst.eq_or_lt with rfl | hlt
  · rw [sub_self, add_zero] at hP
    refine ⟨h₀, by simpa using hw, hP, fun z hz => by simpa using hbot z hz⟩
  let _ : MeasurableSpace S.space.carrier := borel _
  have : BorelSpace S.space.carrier := ⟨rfl⟩
  have hT : 0 < t - s := sub_pos.2 hlt
  have hG : IsRicciFlowOn (fun v => S.metric (v - -s)) (Icc 0 (t - s)) :=
    (S.flow.comp_sub (-s)).mono
      (fun v hv => show v - -s ∈ Icc S.start S.finish from
        ⟨by linarith [hv.1], by linarith [hv.2]⟩) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT.ne)
  have e0 : (0 : ℝ) - -s = s := by ring
  have e1 : t - s - -s = t := by ring
  have e2 : τ + (t - s) - (t - s) = τ := by ring
  obtain ⟨h, hh, hPh, hcomp⟩ := Global.WeightedEntropyGe.exists_forward
    (G := fun v => S.metric (v - -s)) (a := τ + (t - s)) (μ := μ) hT hG hage hc (h₀ := h₀)
    (by simpa only [e0] using hw) (by linarith) (by simpa only [e0] using hP)
  simp only [e1, e2] at hh hPh
  refine ⟨h, hh, ?_, ?_⟩
  · intro m₁ m₂
    obtain rfl : m₁ = borel _ := BorelSpace.measurable_eq
    exact hPh
  -- the lower bound
  have hU : Metric.closedBall (0 : Space 3) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hb2s : ContDiff ℝ ∞ fun z => bmp z ^ 2 / 2 := (hbs.pow 2).div_const 2
  have hb2c : tsupport (fun z => bmp z ^ 2 / 2) ⊆ Metric.closedBall 0 (1 / 2) :=
    (tsupport_comp_subset (g := fun q : ℝ => q ^ 2 / 2) (by simp) bmp).trans hbsupp
  have him : ∀ z ∈ Metric.ball (0 : Space 3) 1, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z) :=
    fun z hz => injective_mfderiv_of_le_pullback (S.metric s) hr
      (hlo s (left_mem_Icc.2 hst) z hz)
  obtain ⟨ξ, hξ, hξv, hξs, hξ0⟩ := exists_bump_transfer Metric.isOpen_ball hφ hinj him hb2s
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hb2c) (hb2c.trans hU)
  intro z hz
  rw [← hξv z hz]
  refine hcomp (fun x => ξ x - d) (A / r ^ 2) (hξ.sub contMDiff_const) (fun v hv x => ?_)
    (fun x => ?_) (φ z)
  · have hu : v - -s ∈ Icc s t := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [Global.lap_sub_const _ hξ]
    by_cases hx : x ∈ tsupport ξ
    · obtain ⟨y, hy, rfl⟩ := hξs hx
      have hy' := hU (hb2c hy)
      rw [lap_eq_pullback _ Metric.isOpen_ball hφ him hξ hξv hy']
      exact (abs_le.1 (hA (isMetricOn_pullback_of_injective_mfderiv _ Metric.isOpen_ball hφ him)
        hy' hr (hlo _ hu y hy') (hd _ hu y hy')).2).1
    · rw [Global.lap_eq_zero_of_notMem_tsupport _ hx, neg_nonpos]
      positivity
  · show ξ x - d ≤ h₀ x
    rcases hξ0 x with h0 | ⟨y, hy, rfl, h0⟩
    · rw [h0]
      linarith [hw.le_apply x]
    · rw [h0]
      exact hbot y hy

end Surgery

end Riemannian
