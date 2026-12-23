/-
Derivative bounds of flows from nearly standard caps.
-/
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Geometrisation.PointedLimit
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBounds
import Canon.Lemmas.Riemannian.Surgery.Shi.InitialTime
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapExhaustion
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.InitialData

/-!
# Derivative bounds of flows from nearly standard caps

For flows in coordinates on balls exhausting `ℝⁿ` whose initial metrics tend to the standard cap
with all derivatives, a bound on `|Rm|²` that is uniform in space bounds every `|∇ᵐRm|²` uniformly
in space up to the initial time: the hypothesis of `exists_isStandardSolution_of_tendsto`.

* `Riemannian.StandardCap.exists_sq_fderiv_abs_hess_radius_le`: the radius on nearly standard
  caps.
* `Riemannian.exists_derivSq_le_of_tendsto_capCoord`: the bounds.
-/

open Set Filter
open scoped ContDiff Topology
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 4

namespace Riemannian

open Coord (Space Form)

variable {n : ℕ}

/-- Convergence near every point of a compact set is uniform on the set. -/
theorem eventually_forall_norm_sub_lt {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {f : ι → Space n → F} {g : Space n → F} {K : Set (Space n)} (hK : IsCompact K)
    (h : ∀ y ∈ K, TendstoNear l f g y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y ∈ K, ‖f i y - g y‖ < ε := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ y ∈ s, ‖f i y - g y‖ < ε)
    (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
    (fun s t hs ht => (hs.and ht).mono fun i hi y hy => hy.elim (hi.1 y) (hi.2 y)) fun y hy => ?_
  obtain ⟨V, hV, hyV, -, -, hd⟩ := h y hy
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV), (hd 0).eventually_norm_sub_lt hε⟩

/-- Metrics on exhausting balls that tend to a smooth metric with all derivatives, uniformly on
compact sets, tend to it near every point. -/
theorem tendstoNear_of_exhausting {F : ℕ → Space n → Form n} {g : Space n → Form n}
    (hg : ContDiff ℝ ∞ g) (hF : ∀ r : ℝ, ∀ᶠ k in atTop, IsMetricOn (F k) (Metric.ball 0 r))
    (hlim : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (F k))
      (iteratedFDeriv ℝ l g) atTop K) (y : Space n) :
    TendstoNear atTop F g y := by
  refine ⟨Metric.ball y 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, ?_,
    hg.contDiffOn, fun k j _ ε hε => ?_⟩
  · exact (hF (‖y‖ + 1)).mono fun k hk => hk.contDiffOn.mono
      (Metric.ball_subset_ball' (by rw [dist_zero_right, add_comm]))
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (hlim _ (isCompact_closedBall y 1) j) ε hε, hF (‖y‖ + 1)] with k hk hk' z hz
    have hz' : z ∈ Metric.ball (0 : Space n) (‖y‖ + 1) :=
      Metric.ball_subset_ball' (by rw [dist_zero_right, add_comm]) hz
    have h1 := hk z (Metric.ball_subset_closedBall hz)
    rw [dist_eq_norm, norm_sub_rev] at h1
    rwa [iteratedFDeriv_sub_apply
      ((hk'.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hz')).of_le
        (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))]

namespace StandardCap

/-- **The cap radius near the cap.** On a ball, a metric close to the standard cap, with close
Christoffel symbols, has `dρ² ≤ 8 g` and `|∇²ρ| ≤ 8 g` for the radius `ρ` of the cap. -/
theorem exists_sq_fderiv_abs_hess_radius_le (n : ℕ) (R : ℝ) :
    ∃ η > 0, ∀ (G : Space n → Form n), ∀ y ∈ Metric.closedBall (0 : Space n) R,
      ‖G y - capCoord y‖ < η →
      (∀ l i j, ‖Coord.gamma G l i j y - Coord.gamma capCoord l i j y‖ < η) →
      ∀ v, fderiv ℝ radius y v ^ 2 ≤ 8 * G y v v ∧
        |∑ i, ∑ j, v i * v j * Coord.hess G radius i j y| ≤ 8 * G y v v := by
  have hcap := isMetricOn_capCoord (E := Space n)
  set ρ : Space n → ℝ := radius with hρdef
  have hρ : ContDiff ℝ ∞ ρ := contDiff_radius
  set K : Set (Space n) := Metric.closedBall (0 : Space n) R with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨c, hc, hc'⟩ := Coord.exists_bounds_of_isMetricOn hcap hK (subset_univ K)
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn (f := fun y => fun l => Coord.pd l ρ y)
    (continuousOn_pi.2 fun l => (Coord.contDiffOn_pd isOpen_univ hρ.contDiffOn l).continuousOn.mono
      (subset_univ K))
  set δ : ℝ := c / ((n : ℝ) ^ 3 * |P| + 1) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨min (c / 2) δ, lt_min (half_pos hc) hδ, fun G y hy h0 h1 => ?_⟩
  have hdev : ∀ v, capCoord y v v ≤ 2 * G y v v ∧ 0 ≤ G y v v := by
    intro v
    have e := (G y - capCoord y).le_opNorm₂ v v
    rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs] at e
    have h3 := (hc' y hy v).1
    have h4 : |G y v v - capCoord y v v| ≤ c / 2 * ‖v‖ * ‖v‖ := e.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h0.le.trans (min_le_left _ _)) (norm_nonneg v)) (norm_nonneg v))
    have h5 : 0 ≤ c * ‖v‖ ^ 2 := by positivity
    rw [abs_le] at h4
    constructor <;> linarith
  intro v
  refine ⟨(sq_fderiv_radius_le y v).trans (by linarith [hdev v]), ?_⟩
  set E : ℝ := ∑ i, ∑ j, ∑ l, v i * v j * ((Coord.gamma G l i j y -
    Coord.gamma capCoord l i j y) * Coord.pd l ρ y)
  have e : ∑ i, ∑ j, v i * v j * Coord.hess G ρ i j y =
      (∑ i, ∑ j, v i * v j * Coord.hess capCoord ρ i j y) - E := by
    simp only [E, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Coord.hess, Coord.cov1, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    ring
  have hE : |E| ≤ c * ‖v‖ ^ 2 := by
    have hb : ∀ i j l, |v i * v j * ((Coord.gamma G l i j y -
        Coord.gamma capCoord l i j y) * Coord.pd l ρ y)| ≤
          ‖v‖ * ‖v‖ * (δ * |P|) := fun i j l => by
      rw [abs_mul, abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg v))
        (mul_le_mul ((h1 l i j).le.trans (min_le_right _ _)) ?_ (abs_nonneg _) hδ.le)
        (by positivity) (by positivity)
      · exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v i)
      · exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v j)
      · exact ((norm_le_pi_norm (fun l => Coord.pd l ρ y) l).trans (hP y hy)).trans
          (le_abs_self P)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hb i j l))).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6 : (n : ℝ) ^ 3 * (δ * |P|) ≤ c := by
      rw [hδdef, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖v‖)]
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith [abs_sum_hess_radius_le y v, (hc' y hy v).1, hdev v, hE]

end StandardCap

/-- **Derivative bounds of flows from nearly standard caps** that last for times at most `τ`, by
constants of the dimension, the order, `τ` and the curvature bound alone. -/
theorem exists_derivSq_le_of_tendsto_capCoord (n m : ℕ) (B : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ (G : ℕ → ℝ → Space n → Form n) (L : ℕ → ℝ), (∀ k, 0 < L k ∧ L k ≤ τ) →
      (∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r)) →
      (∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
        (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space n))) atTop K) →
      (∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
        Coord.derivSq (G k t) 0 y ≤ B) →
      ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
        Coord.derivSq (G k t) m y ≤ C := by
  choose D hD using fun j => StandardCap.exists_derivSq_capCoord_le (n := n) j
  obtain ⟨C, hC⟩ := Coord.exists_derivSq_le_of_initial n m B 8 hτ fun j => D j + 1
  refine ⟨C, fun G T hT hflow hinit hB r => ?_⟩
  have hcap := StandardCap.isMetricOn_capCoord (E := Space n)
  set ρ : Space n → ℝ := StandardCap.radius with hρdef
  have hρ : ContDiff ℝ ∞ ρ := StandardCap.contDiff_radius
  set L : ℝ := Real.log (1 + r ^ 2) / 2 with hL
  obtain ⟨R, hR⟩ :=
    (StandardCap.isCompact_radius_le (n := n) (L + m)).isBounded.subset_ball 0
  set K : Set (Space n) := Metric.closedBall 0 R with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨η, hη, hnearρ⟩ := StandardCap.exists_sq_fderiv_abs_hess_radius_le n R
  have hmet : ∀ a : ℝ, ∀ᶠ k in atTop, IsMetricOn (G k 0) (Metric.ball 0 a) := fun a =>
    (hflow a).mono fun k hk => hk.isMetricOn 0
  have hnear : ∀ y, TendstoNear atTop (fun k => G k 0) StandardCap.capCoord y :=
    tendstoNear_of_exhausting (contDiffOn_univ.1 hcap.contDiffOn) hmet hinit
  have hcap' : IsMetricOn (StandardCap.capCoord (E := Space n)) (Metric.ball 0 (R + 1)) :=
    ⟨Metric.isOpen_ball, hcap.contDiffOn.mono (subset_univ _), hcap.symm,
      fun z _ w hw => hcap.pos z (mem_univ z) w hw⟩
  have hKR : ∀ y ∈ K, y ∈ Metric.ball (0 : Space n) (R + 1) := fun y hy =>
    Metric.closedBall_subset_ball (lt_add_one R) hy
  have hG0 := eventually_forall_norm_sub_lt hK (fun y _ => hnear y) hη
  have hΓ : ∀ᶠ k in atTop, ∀ q : Fin n × Fin n × Fin n, ∀ y ∈ K,
      ‖Coord.gamma (G k 0) q.1 q.2.1 q.2.2 y -
        Coord.gamma StandardCap.capCoord q.1 q.2.1 q.2.2 y‖ < η :=
    eventually_all.2 fun q => eventually_forall_norm_sub_lt hK
      (fun y hy => Coord.tendstoNear_gamma (hnear y) (hmet _) hcap' (hKR y hy) _ _ _) hη
  have hinit' : ∀ᶠ k in atTop, ∀ j : Fin (m + 1), ∀ y ∈ K,
      ‖Coord.derivSq (G k 0) j y - Coord.derivSq StandardCap.capCoord j y‖ < 1 :=
    eventually_all.2 fun j => eventually_forall_norm_sub_lt hK
      (fun y hy => Coord.tendstoNear_derivSq (hnear y) (hmet _) hcap' (hKR y hy) j) one_pos
  filter_upwards [hflow R, hB R, hG0, hΓ, hinit'] with k hk hkB h0 h1 h2
  have hUK : Metric.ball (0 : Space n) R ⊆ K := Metric.ball_subset_closedBall
  have hρle := fun y (hy : y ∈ Metric.ball (0 : Space n) R) =>
    hnearρ (G k 0) y (hUK hy) (h0 y (hUK hy)) fun l i j => h1 (l, i, j) y (hUK hy)
  have hgrad := fun y hy v => (hρle y hy v).1
  have hhess := fun y hy v => (hρle y hy v).2
  have hlow : ∀ y ∈ Metric.ball (0 : Space n) r, ρ y ≤ L := fun y hy => by
    rw [hρdef, hL, StandardCap.radius]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg y) ?_ 2))) two_pos.le
    exact (mem_ball_zero_iff.1 hy).le
  intro t ht y hy
  refine hC (G k) _ ρ L (T k) (hT k).1 (hT k).2 hk hρ.contDiffOn (fun a ha => ?_) hgrad hhess ?_
    (fun u hu z hz _ => hkB u hu z hz) t ht y
    (hR (show ρ y ≤ L + m from (hlow y hy).trans (le_add_of_nonneg_right (Nat.cast_nonneg m))))
    (hlow y hy)
  · convert StandardCap.isCompact_radius_le (n := n) a using 1
    exact Set.ext fun z => ⟨fun hz => hz.2, fun hz =>
      ⟨hR (show ρ z ≤ L + m from le_trans (show ρ z ≤ a from hz) ha), hz⟩⟩
  · intro j hj z hz _
    have := h2 ⟨j, Nat.lt_succ_of_le hj⟩ z (hUK hz)
    rw [Real.norm_eq_abs, abs_lt] at this
    linarith [hD j z]

end Riemannian
