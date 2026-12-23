/-
Flows from nearly standard caps for a short time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapBounds
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.RateBounds

/-!
# Flows from nearly standard caps for a short time

While the curvature of a flow from a nearly standard cap is below one universal bound, for one
universal time, the scalar curvature stays below three quarters of it, every derivative of the
curvature is bounded universally and the Ricci curvature at the tip stays positive.

* `Riemannian.StandardCap.exists_young_flow_bounds`: these bounds.

Route: Shi's estimate up to the initial time, with the radius of the cap as cutoff, bounds the
rates of `R` and of `Ric`, and both are known at the initial time.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.StandardCap

open Coord (Space)

/-- The cap at its tip. -/
theorem ric_capCoord_zero (i j : Fin 3) :
    Coord.ric capCoord i j (0 : Space 3) = 4 * rate 0 * (if i = j then 1 else 0) := by
  rw [ric_capCoord]
  simp only [norm_zero, PiLp.zero_apply]
  norm_num
  split_ifs <;> ring

/-- **Flows from nearly standard caps for a short time.** There are `q ≥ 1`, a time `θ₁` and `c`
such that a form close to the standard cap on a large ball has `R ≤ q` on the ball of radius `r`,
and a flow from it for a time `τ ≤ θ₁` with `|Rm| ≤ (36 + 6 e⁴) q` has there `c ≤ R ≤ 3 q / 2` and
derivatives of the curvature of order `j ≤ m` at most `K j`, has `Ric ≥ c g` at the tip, and is
within the factor `4` of the cap on the large ball; here `K j` depends on `j` alone. -/
theorem exists_young_flow_bounds :
    ∃ q ≥ (1 : ℝ), ∃ θ₁ ∈ Ioc (0 : ℝ) 1, ∃ c > 0, ∃ K : ℕ → ℝ, ∀ r : ℝ, 0 < r → ∀ m : ℕ,
      ∃ R ≥ r, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      (∀ g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ, IsMetricOn g (Metric.ball 0 R) →
        (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) R,
          (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => g z - capCoord z) x‖ ≤ δ) →
        ∀ y ∈ Metric.ball (0 : Space 3) r, Coord.scal g y ≤ q) ∧
      ∀ τ, 0 < τ → τ ≤ θ₁ →
      ∀ G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
        Coord.IsFlowOn G (Icc 0 τ) (Metric.ball 0 R) →
        (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) R,
          (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => G 0 z - capCoord z) x‖ ≤ δ) →
        (∀ t ∈ Icc 0 τ, ∀ y ∈ Metric.ball (0 : Space 3) R,
          Coord.derivSq (G t) 0 y ≤ ((36 + 6 * Real.exp 4) * q) ^ 2) →
        ∀ t ∈ Icc 0 τ,
          (∀ y ∈ Metric.ball (0 : Space 3) r, Coord.scal (G t) y ≤ 3 * q / 2 ∧
            c ≤ Coord.scal (G t) y ∧
            ∀ j ≤ m, Coord.derivSq (G t) j y ≤ K j) ∧
          (∀ y ∈ Metric.ball (0 : Space 3) R, ∀ v,
            G t y v v ≤ 4 * capCoord y v v ∧ capCoord y v v ≤ 4 * G t y v v) ∧
          ∀ v, c * G t 0 v v ≤ ∑ i, ∑ j, v i * v j * Coord.ric (G t) i j 0 := by
  choose D hD using fun j => exists_derivSq_capCoord_le (n := 3) j
  set q := 9 * √(D 0 + 1) + 1 with hqdef
  have hq : 1 ≤ q := le_add_of_nonneg_left (by positivity)
  set B₁ := ((36 + 6 * Real.exp 4) * q) ^ 2 with hB₁
  choose K hK using fun j => Coord.exists_derivSq_le_of_initial 3 j B₁ 8 one_pos fun i => D i + 1
  set B := max (max (K 0) (K 1)) (K 2)
  obtain ⟨C, hC, hrates⟩ := Coord.exists_abs_rates_le 3 B
  set a₀ := 4 * rate 0
  have ha₀ : 0 < a₀ := mul_pos four_pos (rate_pos 0)
  set b := 2 * Real.exp (logFactor 0)
  have hb : 0 < b := by positivity
  set c₁ := a₀ / (16 * b) with hc₁def
  obtain ⟨c₂, hc₂, hscalcap⟩ := exists_pos_le_scal_capCoord (n := 3) le_rfl
  set c := min c₁ (c₂ / 4) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Λ := 2 * √((3 : ℝ) ^ 2 * B₁)
  set θ₁ := min (min 1 (q / (2 * C + 1))) (min (Real.log 2 / (Λ + 1)) (c / (C + 1))) with hθ₁def
  have hθ₁ : 0 < θ₁ := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity)
    (by positivity))
  refine ⟨q, hq, θ₁, ⟨hθ₁, (min_le_left _ _).trans (min_le_left _ _)⟩, c, hc, K,
    fun r hr m => ?_⟩
  -- the radii
  set M := max m 2
  set L := Real.log (1 + r ^ 2) / 2
  obtain ⟨R₀, hR₀⟩ := (isCompact_radius_le (n := 3) (L + M)).isBounded.subset_ball 0
  set R₁ := max R₀ r with hR₁def
  obtain ⟨η, hη, hρ⟩ := exists_sq_fderiv_abs_hess_radius_le 3 R₁
  obtain ⟨δ₁, hδ₁, hnear⟩ := exists_near_of_close R₁ M
    (lt_min hη (lt_min one_pos (lt_min (show 0 < a₀ / 18 by positivity) (show 0 < c₂ / 4 by positivity))))
  refine ⟨R₁ + 1, (le_max_right R₀ r).trans (le_add_of_nonneg_right zero_le_one), min δ₁ 1,
    lt_min hδ₁ one_pos, fun δ hδ hδle => ?_⟩
  have hscal0 : ∀ g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      IsMetricOn g (Metric.ball 0 (R₁ + 1)) →
      (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) (R₁ + 1),
        (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => g z - capCoord z) x‖ ≤ δ) →
      ∀ y ∈ Metric.ball (0 : Space 3) r, Coord.scal g y ≤ q - 1 := by
    intro g hg hc y hy
    have hy₁ : y ∈ Metric.closedBall (0 : Space 3) R₁ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_max_right _ _) hy)
    have hy' : y ∈ Metric.ball (0 : Space 3) (R₁ + 1) :=
      Metric.closedBall_subset_ball (lt_add_one R₁) hy₁
    refine (le_abs_self _).trans ((Coord.abs_scal_le hg hy').trans ?_)
    rw [Coord.curvatureNormSq_eq_derivSq_zero hg hy', hqdef, add_sub_cancel_right]
    have h2 := ((hnear δ hδ (hδle.trans (min_le_left _ _)) g hg hc y hy₁).2.2.2.2 0
      (Nat.zero_le _)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Real.norm_eq_abs, abs_lt] at h2
    have h3 : Coord.derivSq g 0 y ≤ D 0 + 1 := by linarith [hD 0 y]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (by norm_num))
    norm_num
  refine ⟨fun g hg hc y hy => (hscal0 g hg hc y hy).trans (by linarith),
    fun τ hτ hτθ G hflow hclose hbound t ht => ?_⟩
  have hR₁pos : 0 < R₁ := lt_max_of_lt_right hr
  set U := Metric.ball (0 : Space 3) R₁
  have hUV : U ⊆ Metric.ball 0 (R₁ + 1) := Metric.ball_subset_ball (by linarith)
  have hUK : U ⊆ Metric.closedBall 0 R₁ := Metric.ball_subset_closedBall
  have hflowU : Coord.IsFlowOn G (Icc 0 τ) U :=
    ⟨fun s => ⟨Metric.isOpen_ball, (hflow.isMetricOn s).contDiffOn.mono hUV,
        (hflow.isMetricOn s).symm, fun z hz => (hflow.isMetricOn s).pos z (hUV hz)⟩,
      hflow.contDiffOn.mono (prod_mono_right hUV),
      fun s hs y hy => hflow.hasDerivWithinAt s hs y (hUV hy)⟩
  have hcl := fun u hu =>
    hnear δ hδ (hδle.trans (min_le_left _ _)) (G 0) (hflow.isMetricOn 0) hclose u (hUK hu)
  set V := Metric.ball (0 : Space 3) (R₁ + 1)
  have hcl' : ∀ u ∈ V, ∀ v, capCoord u v v / 2 ≤ G 0 u v v ∧ G 0 u v v ≤ 2 * capCoord u v v :=
    fun u hu v => by
      have h0 := hclose 0 (by simpa using (inv_pos.2 hδ).le) u hu
      rw [norm_iteratedFDeriv_zero] at h0
      exact half_le_and_le_two_mul_of_close (hδle.trans (min_le_right _ _)) h0 v
  have hsub : ∀ {a : ℝ}, a ≤ L + M → {y : Space 3 | radius y ≤ a} ⊆ U := fun ha y hy =>
    Metric.ball_subset_ball (le_max_left _ _) (hR₀ (le_trans hy ha : radius y ≤ L + M))
  have hshi : ∀ j ≤ M, ∀ s ∈ Icc 0 τ, ∀ y : Space 3, radius y ≤ L →
      Coord.derivSq (G s) j y ≤ K j := by
    intro j hj s hs y hy
    have hjM : L + (j : ℝ) ≤ L + M := add_le_add le_rfl (Nat.cast_le.2 hj)
    have hy' : y ∈ U := hsub (le_add_of_nonneg_right (Nat.cast_nonneg M)) hy
    refine hK j G U radius L τ hτ (hτθ.trans ((min_le_left _ _).trans (min_le_left _ _))) hflowU
      contDiff_radius.contDiffOn (fun a ha => ?_)
      (fun z hz v => (hρ (G 0) z (hUK hz) ((hcl z hz).1.trans_le (min_le_left _ _))
        (fun l a b => ((hcl z hz).2.1 l a b).trans_le (min_le_left _ _)) v).1)
      (fun z hz v => (hρ (G 0) z (hUK hz) ((hcl z hz).1.trans_le (min_le_left _ _))
        (fun l a b => ((hcl z hz).2.1 l a b).trans_le (min_le_left _ _)) v).2)
      (fun i hi z hz _ => ?_) (fun s hs z hz _ => hbound s hs z (hUV hz)) s hs y hy' hy
    · convert isCompact_radius_le (n := 3) a using 1
      exact Set.ext fun z => ⟨fun hz => hz.2, fun hz => ⟨hsub (ha.trans hjM) hz, hz⟩⟩
    · have h1 := ((hcl z hz).2.2.2.2 i (hi.trans hj)).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
      rw [Real.norm_eq_abs, abs_lt] at h1
      linarith [hD i z]
  have hB : ∀ s ∈ Icc 0 τ, ∀ y : Space 3, radius y ≤ L → ∀ k ≤ 2,
      Coord.derivSq (G s) k y ≤ B := fun s hs y hy k hk => by
    refine (hshi k (hk.trans (le_max_right _ _)) s hs y hy).trans ?_
    interval_cases k
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hradius : ∀ y ∈ Metric.ball (0 : Space 3) r, radius y ≤ L := fun y hy => by
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg y) ?_ 2))) two_pos.le
    exact (mem_ball_zero_iff.1 hy).le
  have hcmp : ∀ t ∈ Icc 0 τ, ∀ y ∈ V, ∀ v,
      G t y v v ≤ 2 * G 0 y v v ∧ G 0 y v v ≤ 2 * G t y v v := by
    intro t ht y hy v
    have hnn : ∀ s, 0 ≤ G s y v v := fun s => by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((hflow.isMetricOn s).pos y hy v hv).le
    have hexp : Real.exp (Λ * t) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le two_pos] at *
      refine (mul_le_mul_of_nonneg_left (ht.2.trans (hτθ.trans ((min_le_right _ _).trans
        (min_le_left _ _)))) (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hcomp : ∀ s ∈ Icc 0 τ, Coord.compSq (G s) (Coord.ricComp (G s)) y ≤ 3 ^ 2 * B₁ :=
      fun s hs => (Coord.compSq_covIter_ricComp_le (hflow.isMetricOn s) hy 0).trans
        (mul_le_mul_of_nonneg_left (hbound s hs y hy) (sq_nonneg _))
    have h1 := hflow.apply_le_exp_mul subset_rfl hy hcomp (left_mem_Icc.2 hτ.le) ht v
    have h2 := hflow.apply_le_exp_mul subset_rfl hy hcomp ht (left_mem_Icc.2 hτ.le) v
    rw [sub_zero, abs_of_nonneg ht.1] at h1
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hexp (hnn 0)),
      h2.trans (mul_le_mul_of_nonneg_right hexp (hnn t))⟩
  have hcont : ∀ (f f' : ℝ → ℝ) (b : ℝ), (∀ s ∈ Icc 0 τ, HasDerivWithinAt f (f' s) (Icc 0 τ) s) →
      (∀ s ∈ Icc 0 t, |f' s| ≤ b) → |f t - f 0| ≤ b * t := fun f f' b hd hb => by
    have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => (Real.norm_eq_abs _).trans_le (hb s hs)) (left_mem_Icc.2 ht.1)
      (right_mem_Icc.2 ht.1)
    rwa [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht.1] at h
  have hI : (Icc (0 : ℝ) τ).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 hτ.le) (right_mem_Icc.2 hτ.le) hτ.ne
  refine ⟨fun y hy => ?_, fun y hy v => ⟨(hcmp t ht y hy v).1.trans ?_, ?_⟩, fun v => ?_⟩
  · have hyU : y ∈ U := Metric.ball_subset_ball (le_max_right _ _) hy
    have hyρ := hradius y hy
    suffices h : Coord.scal (G t) y ≤ 3 * q / 2 ∧ c ≤ Coord.scal (G t) y from
      ⟨h.1, h.2, fun j hj => hshi j (hj.trans (le_max_left _ _)) t ht y hyρ⟩
    have h1 := hcont (fun s => Coord.scal (G s) y) _ C
      (fun s hs => hflowU.hasDerivWithinAt_scal ordConnected_Icc hI hs hyU) fun s hs =>
        (hrates (G s) U y (hflowU.isMetricOn s) hyU (hB s ⟨hs.1, hs.2.trans ht.2⟩ y hyρ)).2
    have h0 := hscal0 (G 0) (hflow.isMetricOn 0) hclose y hy
    have hCt : C * t ≤ q / 2 := by
      refine (mul_le_mul_of_nonneg_left (ht.2.trans (hτθ.trans ((min_le_left _ _).trans
        (min_le_right _ _)))) hC).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h5 := ((hcl y hyU).2.2.2.1).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hCt' : C * t ≤ c := by
      refine (mul_le_mul_of_nonneg_left (ht.2.trans (hτθ.trans ((min_le_right _ _).trans
        (min_le_right _ _)))) hC).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [Real.norm_eq_abs, abs_lt] at h5
    rw [abs_le] at h1
    constructor <;> linarith [hscalcap y, min_le_right c₁ (c₂ / 4)]
  · linarith [(hcl' y hy v).2]
  · linarith [(hcl' y hy v).1, (hcmp t ht y hy v).2]
  · have h0U : (0 : Space 3) ∈ U := Metric.mem_ball_self hR₁pos
    have h0ρ : radius (0 : Space 3) ≤ L := hradius 0 (Metric.mem_ball_self hr)
    have hgram : G 0 (0 : Space 3) v v ≤ 2 * b * ‖v‖ ^ 2 := by
      have h := (hcl' 0 (hUV h0U) v).2
      rw [capCoord_apply, real_inner_self_eq_norm_sq, norm_zero] at h
      norm_num at h
      linarith
    have hinit : a₀ / 2 * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, v i * v j * Coord.ric (G 0) i j 0 := by
      have e : a₀ * ‖v‖ ^ 2 = ∑ i, ∑ j, v i * v j * Coord.ric capCoord i j (0 : Space 3) := by
        simp only [ric_capCoord_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.norm_eq_abs,
          sq_abs]
        exact Finset.sum_congr rfl fun i _ => by simp only [a₀]; ring
      have hd : |∑ i, ∑ j, v i * v j *
          (Coord.ric (G 0) i j 0 - Coord.ric capCoord i j (0 : Space 3))| ≤
            9 * (a₀ / 18) * ‖v‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            (?_ : _ ≤ ‖v‖ * ‖v‖ * (a₀ / 18)))).trans_eq ?_)
        · rw [abs_mul, abs_mul]
          refine mul_le_mul (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg v)) ?_ (abs_nonneg _)
            (by positivity)
          · exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v i)
          · exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v j)
          · exact (Real.norm_eq_abs _).symm.trans_le (((hcl 0 h0U).2.2.1 i j).le.trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
          ring
      simp only [mul_sub, Finset.sum_sub_distrib, ← e] at hd
      rw [abs_le] at hd
      linarith
    have h1 := hcont (fun s => ∑ i, ∑ j, v i * v j * Coord.ric (G s) i j 0)
      (fun s => ∑ i, ∑ j, v i * v j * Coord.ricRate (G s) i j 0) (C * (4 * b * ‖v‖ ^ 2))
      (fun s hs => HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
        (hflowU.hasDerivWithinAt_ric ordConnected_Icc hI hs h0U i j).const_mul _)
      fun s hs => by
        refine ((hrates (G s) U 0 (hflowU.isMetricOn s) h0U
          (hB s ⟨hs.1, hs.2.trans ht.2⟩ 0 h0ρ)).1 v).trans (mul_le_mul_of_nonneg_left ?_ hC)
        linarith [(hcmp s ⟨hs.1, hs.2.trans ht.2⟩ 0 (hUV h0U) v).1]
    have hCt : C * t ≤ c := by
      refine (mul_le_mul_of_nonneg_left (ht.2.trans (hτθ.trans ((min_le_right _ _).trans
        (min_le_right _ _)))) hC).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [abs_le] at h1
    have h2 : G t (0 : Space 3) v v ≤ 4 * b * ‖v‖ ^ 2 := by linarith [(hcmp t ht 0 (hUV h0U) v).1]
    have hcb : c * (4 * b) ≤ a₀ / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq (by
        rw [hc₁def]; field_simp; ring)
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 := mul_le_mul_of_nonneg_right hCt (show 0 ≤ 4 * b * ‖v‖ ^ 2 by positivity)
    have h5 : c * (4 * b * ‖v‖ ^ 2) ≤ a₀ / 4 * ‖v‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcb (sq_nonneg _)
    linarith

end Riemannian.StandardCap
