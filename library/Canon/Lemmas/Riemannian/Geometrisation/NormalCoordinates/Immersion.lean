/-
Normal maps are immersions of bounded geometry under a curvature bound.
-/
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Bounds
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.ExponentialMap
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Normal maps under a curvature bound

If `|∇^m Rm|² ≤ C m` on the ball of radius `r` about `p` and `C 0 · r⁴` is below a constant of
the dimension, then a normal map of radius `r` at `p` has no conjugate point: it is an immersion
of the whole coordinate ball, the pulled back metric lies between halves and twice the flat one
and all its derivatives are bounded by constants of the dimension, `r` and `C`.

* `Riemannian.exists_isNormalMapOn_bounds`: the statement.
* `Riemannian.Coord.norm_christoffel_le`: Christoffel symbols from the first derivatives.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space IsNormalMetricOn)

namespace Coord

/-- The Christoffel symbols of a metric between halves and twice the flat one are bounded by
thrice the first derivatives of the metric. -/
theorem norm_christoffel_le {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}
    (hy : (g y).IsInvertible) (hlow : ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ g y v v) {c : ℝ}
    (hc : ‖fderiv ℝ g y‖ ≤ c) (u v : Space n) :
    ‖christoffel g y u v‖ ≤ 3 * c * ‖u‖ * ‖v‖ := by
  set w := christoffel g y u v
  have hD : ∀ a b d : Space n, |fderiv ℝ g y a b d| ≤ c * (‖a‖ * ‖b‖ * ‖d‖) := fun a b d => by
    calc |fderiv ℝ g y a b d| ≤ ‖fderiv ℝ g y a‖ * ‖b‖ * ‖d‖ :=
          by simpa [Real.norm_eq_abs] using (fderiv ℝ g y a).le_opNorm₂ b d
      _ ≤ ‖fderiv ℝ g y‖ * ‖a‖ * ‖b‖ * ‖d‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ a
      _ ≤ c * ‖a‖ * ‖b‖ * ‖d‖ := by gcongr
      _ = _ := by ring
  have h1 : 1 / 2 * ‖w‖ ^ 2 ≤ 3 / 2 * c * ‖u‖ * ‖v‖ * ‖w‖ := by
    refine (hlow w).trans ?_
    show g y (christoffel g y u v) w ≤ _
    rw [christoffel, hy.self_apply_inverse, christoffelLower_eq]
    have e1 := abs_le.1 (hD u v w)
    have e2 := abs_le.1 (hD v u w)
    have e3 := abs_le.1 (hD w u v)
    linarith
  rcases eq_or_ne ‖w‖ 0 with h0 | h0
  · rw [h0]
    have := (norm_nonneg _).trans hc
    positivity
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end Coord

namespace IsNormalMapOn

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {p : M} {r : ℝ} {ψ : Space n → M} (hψ : IsNormalMapOn h p r ψ)
include hψ

/-- The pulled back form is smooth on the whole ball. -/
theorem contDiffOn_comapForm :
    ContDiffOn ℝ ∞ (F := Space n →L[ℝ] Space n →L[ℝ] ℝ) (fun y : Space n => comapForm ψ h y)
      (Metric.ball 0 r) := fun z hz =>
  have hc := hψ.pullsBackNear_chart hz
  (contDiffAt_of_pullsBackNear hc.1
    ((contDiffOn_chartMetric h (chart_mem_atlas _ (ψ z))).contDiffAt
      ((chartAt _ (ψ z)).open_target.mem_nhds
        ((chartAt _ (ψ z)).map_source (mem_chart_source _ _)))) hc.2).contDiffWithinAt

/-- The points with injective differential form a neighbourhood of each of them. -/
theorem eventually_injective {z : Space n} (hz : z ∈ Metric.ball (0 : Space n) r)
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ z)) :
    ∀ᶠ w in 𝓝 z, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w) := by
  set g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun y => comapForm ψ h y with hg
  have hgz : Function.Injective (g z) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hne => ?_
    refine (h.pos (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z u) fun h0 => hne (hi (h0.trans
      (_root_.map_zero (mfderiv (𝓡 n) (𝓡 n) ψ z)).symm))).ne' ?_
    show g z u u = 0
    rw [hu]
    simp
  have hnh : ∀ᶠ w in 𝓝 z, Function.Injective (g w) :=
    ((hψ.contDiffOn_comapForm.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds hz))).preimage_mem_nhds
      ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := Space n)
        (F := Space n →L[ℝ] ℝ)).mem_nhds hgz)
  filter_upwards [hnh] with w hw u v huv
  refine hw (ContinuousLinearMap.ext fun a => ?_)
  show h.inner (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w u) (mfderiv (𝓡 n) (𝓡 n) ψ w a) =
    h.inner (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w v) (mfderiv (𝓡 n) (𝓡 n) ψ w a)
  rw [huv]

omit hψ in
/-- A lower bound of the pulled back form makes the differential injective. -/
theorem injective_of_le {z : Space n}
    (hle : ∀ u : Space n, 1 / 2 * ‖u‖ ^ 2 ≤ comapForm ψ h z u u) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ z) := by
  have key : ∀ u : Space n, comapForm ψ h z u u = 0 → u = 0 := fun u hu => by
    have h1 := hle u
    have h3 : ‖u‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 h3)
  refine (injective_iff_map_eq_zero _).2 fun u hu => key u ?_
  show h.inner (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z u) (mfderiv (𝓡 n) (𝓡 n) ψ z u) = 0
  rw [hu]
  simp

end IsNormalMapOn

/-- **No conjugate points and bounded geometry.** There is a constant `c₀` of the dimension such
that, if `|∇^m Rm|² ≤ C m` at distance less than `r` from `p` and `C 0 · r⁴ ≤ c₀`, then a normal
map of radius `r` at `p` is immersive, the pulled back metric is in normal coordinates on the
whole ball, lies between halves and twice the flat one and has bounded derivatives of all orders,
as has its inverse. -/
theorem exists_isNormalMapOn_bounds (n : ℕ) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (r : ℝ) (C : ℕ → ℝ), C 0 * r ^ 4 ≤ c₀ → ∃ c : ℕ → ℝ,
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
        (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
        (p : M) (ψ : Space n → M), IsNormalMapOn h p r ψ →
        (∀ m x, letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
            ⟨h.toRiemannianMetric⟩
          Manifold.riemannianEDist (𝓡 n) p x < ENNReal.ofReal r → Global.derivSq h m x ≤ C m) →
        IsNormalMetricOn (fun y : Space n => comapForm ψ h y) (Metric.ball 0 r) ∧
        ∀ y ∈ Metric.ball (0 : Space n) r,
          Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ y) ∧
          (∀ v : Space n,
            1 / 2 * ‖v‖ ^ 2 ≤ comapForm ψ h y v v ∧ comapForm ψ h y v v ≤ 2 * ‖v‖ ^ 2) ∧
          ∀ k, ‖iteratedFDeriv ℝ k (F := Space n →L[ℝ] Space n →L[ℝ] ℝ)
              (fun z : Space n => comapForm ψ h z) y‖ ≤ c k ∧
            ‖iteratedFDeriv ℝ k (Coord.ginvVal fun z : Space n => comapForm ψ h z) y‖ ≤ c k := by
  obtain ⟨c₀, hc₀, hB⟩ := Coord.exists_iteratedFDeriv_normal_le n
  refine ⟨c₀, hc₀, fun r C hC => ?_⟩
  obtain ⟨c, hc⟩ := hB r C hC
  refine ⟨c, fun {M} _ _ _ h p ψ hψ hR => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  set g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun y => comapForm ψ h y with hg
  rcases le_or_gt r 0 with hr | hr
  · have he : Metric.ball (0 : Space n) r = ∅ := Metric.ball_eq_empty.2 hr
    refine ⟨⟨⟨Metric.isOpen_ball, hψ.contDiffOn_comapForm, fun z u v => h.symm (ψ z) _ _,
      fun y hy => ?_⟩, ?_, fun y hy => ?_, hψ.isometry_zero⟩, fun y hy => ?_⟩
    all_goals first
      | (exfalso; rw [he] at hy; exact hy)
      | (rw [he]; exact starConvex_empty 0)
  set D : Set (Space n) := {y | y ∈ Metric.ball (0 : Space n) r ∧
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ y)}
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy.1, hψ.eventually_injective hy.1 hy.2]
      with w h1 h2 using ⟨h1, h2⟩
  set U : Set (Space n) := {y | ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ D}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun y hy =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (continuous_snd.smul continuous_fst).continuousAt.preimage_mem_nhds (hD.mem_nhds (hy t ht))
  have hUr : U ⊆ Metric.ball 0 r := fun y hy => by
    simpa using (hy 1 (right_mem_Icc.2 zero_le_one)).1
  have hstar : StarConvex ℝ (0 : Space n) U := starConvex_zero_iff.2 fun y hy a ha0 ha1 t ht => by
    rw [smul_smul]
    exact hy _ ⟨mul_nonneg ht.1 ha0, mul_le_one₀ ht.2 ha0 ha1⟩
  have hinjU : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ y) := fun y hy => by
    have h1 := hy 1 (right_mem_Icc.2 zero_le_one)
    rw [one_smul] at h1
    exact h1.2
  have hN := hψ.isNormalMetricOn hU hUr hstar hinjU
  have hest := hc g U hN (hUr.trans Metric.ball_subset_closedBall) fun m y hy => by
    obtain ⟨hτ, hp⟩ := hψ.pullsBackNear_chart (hUr hy)
    have hmem := mem_chart_source (Space n) (ψ y)
    refine (Coord.derivSq_pullback hN.toIsMetricOn
      (isMetricOn_chartMetric h (chart_mem_atlas _ _)) hy
      ((chartAt _ (ψ y)).map_source hmem) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp m).trans_le ?_
    refine le_of_eq_of_le (Global.derivSq_eq h (chart_mem_atlas _ _) hmem m).symm (hR m _ ?_)
    exact (hψ.riemannianEDist_le (hUr hy)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr).2 (mem_ball_zero_iff.1 (hUr hy)))
  have h0 : (0 : Space n) ∈ U := fun t _ => by
    rw [smul_zero]
    refine ⟨Metric.mem_ball_self hr, fun u v huv => ?_⟩
    refine ext_inner_right ℝ fun a => ?_
    refine (hψ.isometry_zero u a).symm.trans (Eq.trans ?_ (hψ.isometry_zero v a))
    show h.inner (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 a) =
      h.inner (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) (mfderiv (𝓡 n) (𝓡 n) ψ 0 a)
    rw [huv]
  -- the lower bound passes to the closure, so the immersed star is the whole ball
  have hall : Metric.ball (0 : Space n) r ⊆ U := by
    refine (convex_ball (0 : Space n) r).isPreconnected.subset_of_closure_inter_subset hU
      ⟨0, Metric.mem_ball_self hr, h0⟩ ?_
    rintro z ⟨hzU, hz⟩ t ht
    have htz : t • z ∈ Metric.ball (0 : Space n) r :=
      (convex_ball (0 : Space n) r).smul_mem_of_zero_mem (Metric.mem_ball_self hr) hz ht
    refine ⟨htz, IsNormalMapOn.injective_of_le (h := h) fun u => ?_⟩
    have hnb : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzU
    have hlim : Tendsto (fun w => g (t • w) u u) (𝓝[U] z) (𝓝 (g (t • z) u u)) := by
      have h1 : ContinuousAt g (t • z) := hψ.contDiffOn_comapForm.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds htz)
      exact (((h1.comp (continuous_const_smul t).continuousAt).clm_apply
        continuousAt_const).clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun w hw =>
      ((hest _ (hN.smul_mem hw ht)).1 u).1)
  have hUe : U = Metric.ball 0 r := hUr.antisymm hall
  exact ⟨hUe ▸ hN, fun y hy => ⟨hinjU y (hall hy), hest y (hall hy)⟩⟩


end Riemannian

end
