/-
Flows in the coordinates of a cap, and distances there.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Port.Manifold.Interior.Inverse
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapBounds
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HyperbolicBall
import Canon.Lemmas.Riemannian.Surgery.Shi.InitialTime
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapManifold
import Canon.Lemmas.RicciFlow.Continuation.ChartBound

/-!
# Coordinates of caps

* `Riemannian.StandardCap.norm_le_of_riemannianEDist_le`: balls of the cap are bounded.
* `Riemannian.Surgery.IsSurgeryCap.exists_openPartialHomeomorph`: a cap is a smooth partial
  homeomorphism.
* `Riemannian.Coord.abs_sum_hess_normSq_le`: the Hessian of the squared distance in coordinates.
* `Riemannian.Coord.exists_derivSq_le_of_initial_ball`: Shi's estimate from initial bounds on a
  small coordinate ball, at the scale of the flow.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space vec pd hess gamma derivSq)

namespace StandardCap

/-- The balls of the cap about points of the unit ball are bounded in its coordinates. -/
theorem norm_le_of_riemannianEDist_le {u₁ u : Space 3} {R : ℝ} (hR : 0 ≤ R) (hu₁ : ‖u₁‖ ≤ 1)
    (h : letI : RiemannianBundle (fun x : Space 3 => TangentSpace (𝓡 3) x) :=
        ⟨(capMetric 3).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) u₁ u ≤ ENNReal.ofReal R) :
    ‖u‖ ≤ 2 * Real.exp R := by
  let _ : RiemannianBundle (fun x : Space 3 => TangentSpace (𝓡 3) x) :=
    ⟨(capMetric 3).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x) :=
    isContinuousRiemannianBundle (capMetric 3)
  set β : Space 3 → ℝ := fun x => Real.log (1 + ‖x‖ ^ 2) / 2
  have hne : ∀ x : Space 3, (1 + ‖x‖ ^ 2) ≠ 0 := fun x => by positivity
  have hcd : ContDiff ℝ 1 β :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).log hne).div_const 2
  have hβ : ∀ (x : Space 3) (v : TangentSpace (𝓡 3) x),
      ENNReal.ofReal (@abs ℝ _ _ (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) β x v)) ≤ ‖v‖ₑ := fun x v => by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    refine ENNReal.ofReal_le_ofReal ?_
    set w : Space 3 := v
    show @abs ℝ _ _ (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) β x w) ≤ √(capCoord x w w)
    have hd : HasFDerivAt β ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
      refine (((Real.hasDerivAt_log (hne x)).comp_hasFDerivAt x
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1)).mul_const (2⁻¹ : ℝ)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
      · simp [β, div_eq_mul_inv]
      · ext w
        simp
        ring
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine Real.abs_le_sqrt (le_trans ?_ (two_div_mul_le_capCoord x w))
    show ((1 + ‖x‖ ^ 2)⁻¹ * ⟪x, w⟫) ^ 2 ≤ _
    have hcs : ⟪x, w⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x w) 2
    rw [mul_pow, inv_pow, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcs (show (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 by positivity),
      mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖x‖), sq_nonneg ‖w‖]
  have h1 := (ofReal_abs_sub_le_riemannianEDist_of_mfderiv hcd.contMDiff hβ u₁ u).trans h
  rw [ENNReal.ofReal_le_ofReal_iff hR] at h1
  have h2 : Real.log (1 + ‖u₁‖ ^ 2) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by nlinarith [norm_nonneg u₁])
  have h3 : Real.log (1 + ‖u‖ ^ 2) ≤ Real.log 2 + 2 * R := by
    have := (abs_le.1 h1).1
    simp only [β] at this
    linarith
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log two_pos,
    two_mul R, Real.exp_add] at h3
  nlinarith [norm_nonneg u, Real.exp_pos R, sq_nonneg (Real.exp R)]

end StandardCap

namespace Surgery

open Coord (Space)

/-- **A cap is a smooth partial homeomorphism.** -/
theorem IsSurgeryCap.exists_openPartialHomeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {δ Q : ℝ} {ψ : Space 3 → M} (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : 0 < Q) :
    ∃ e : OpenPartialHomeomorph (Space 3) M, e.source = Metric.ball 0 (Real.exp δ⁻¹) ∧ ⇑e = ψ ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  obtain ⟨e, h1, -, h3, h4, h5⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (I := 𝓡 3) (J := 𝓡 3) (n := ∞) Metric.isOpen_ball h.injOn fun x hx =>
      Port.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint (Metric.isOpen_ball.mem_nhds hx) h.contMDiffOn
        (by
          let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ψ x
          have hL : Function.Injective L := (h.isMetricOn_smul_pullback hδ hδ1 hQ).1 x hx
          exact ⟨hL, LinearMap.surjective_of_injective (f := L.toLinearMap) hL⟩)
  exact ⟨e, h1, h3, h4, h5⟩

end Surgery

namespace Coord

open Finset (sum_le_sum)

variable {n : ℕ}

/-- The Hessian of `a |x - u₀|²` where the Christoffel symbols are at most `D`. -/
theorem abs_sum_hess_normSq_le {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {u₀ y : Space n}
    {a D : ℝ} (ha : 0 ≤ a) (hD : ∀ l i j, |gamma g l i j y| ≤ D) (v : Space n) :
    |∑ i, ∑ j, v i * v j * hess g (fun x => a * ‖x - u₀‖ ^ 2) i j y| ≤
      2 * a * (1 + (n : ℝ) ^ 3 * (D * ‖y - u₀‖)) * ‖v‖ ^ 2 := by
  have hpd : ∀ j z, pd j (fun x => a * ‖x - u₀‖ ^ 2) z = 2 * a * (z j - u₀ j) := fun j z => by
    have hd : HasFDerivAt (fun x : Space n => a * ‖x - u₀‖ ^ 2)
        (a • (2 • innerSL ℝ (z - u₀)).comp (ContinuousLinearMap.id ℝ (Space n))) z :=
      (((hasFDerivAt_id z).sub_const u₀).norm_sq).const_mul a
    rw [pd, hd.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring
  have hess_eq : ∀ i j, hess g (fun x => a * ‖x - u₀‖ ^ 2) i j y =
      2 * a * (if i = j then 1 else 0) -
        ∑ k, gamma g k i j y * (2 * a * (y k - u₀ k)) := fun i j => by
    have hd : HasFDerivAt (fun z : Space n => 2 * a * (z j - u₀ j))
        ((2 * a) • EuclideanSpace.proj (𝕜 := ℝ) j) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (u₀ j)).const_mul (2 * a)
    simp only [hess, cov1, hpd]
    rw [show pd i (fun z => pd j (fun x => a * ‖x - u₀‖ ^ 2) z) y =
      pd i (fun z : Space n => 2 * a * (z j - u₀ j)) y by simp only [hpd]]
    congr 1
    rw [pd, hd.fderiv]
    simp [PiLp.single_apply, eq_comm]
  have hcoord : ∀ i, |v i| ≤ ‖v‖ := fun i => (Real.norm_eq_abs _).symm.le.trans
    (PiLp.norm_apply_le v i)
  have hw : ∀ k, |y k - u₀ k| ≤ ‖y - u₀‖ := fun k =>
    (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (y - u₀) k)
  have hsum : ∑ i, ∑ j, v i * v j * hess g (fun x => a * ‖x - u₀‖ ^ 2) i j y =
      2 * a * ‖v‖ ^ 2 -
        ∑ i, ∑ j, ∑ k, v i * v j * (gamma g k i j y * (2 * a * (y k - u₀ k))) := by
    simp only [hess_eq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
    ring
  rw [hsum]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * a * ‖v‖ ^ 2)]
  have hterm : ∀ i j k, |v i * v j * (gamma g k i j y * (2 * a * (y k - u₀ k)))| ≤
      ‖v‖ * ‖v‖ * (D * (2 * a * ‖y - u₀‖)) := fun i j k => by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * a)]
    exact mul_le_mul (mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (hD k i j) (mul_le_mul_of_nonneg_left (hw k) (by linarith)) (by positivity)
        ((abs_nonneg _).trans (hD k i j))) (by positivity) (by positivity)
  have hbound : |∑ i, ∑ j, ∑ k, v i * v j * (gamma g k i j y * (2 * a * (y k - u₀ k)))| ≤
      ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, ‖v‖ * ‖v‖ * (D * (2 * a * ‖y - u₀‖)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hterm i j k)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  linarith

/-- The Christoffel symbols depend only on the metric near the point. -/
theorem gamma_eq_of_eventuallyEq {g g' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}
    (h : g =ᶠ[𝓝 y] g') (k i j : Fin n) : gamma g k i j y = gamma g' k i j y := by
  unfold gamma christoffel christoffelLower
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- **Shi's estimate on a small coordinate ball.** Let a flow from `t₁` to `t ≤ t₁ + τ r²` start on
the ball of radius `κ √q ≤ 1` from `(r²/q) G₀`, where `q ≤ q₁` and `G₀` has bounded Christoffel
symbols and derivatives of curvature and is bounded below, and let `|Rm| ≤ L r⁻²`. Then at the
centre the derivatives at `t` are at most `C r^{-4-2m}`. -/
theorem exists_derivSq_le_of_initial_ball (n m : ℕ) (L D q₁ : ℝ) {τ κ lam : ℝ} (hτ : 0 < τ)
    (hκ : 0 < κ) (hlam : 0 < lam) :
    ∃ C, ∀ {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
      {G₀ : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {t₁ t r q : ℝ} {u₀ : Space n},
      0 < r → 0 < q → q ≤ q₁ → κ * √q ≤ 1 → t₁ < t → t - t₁ ≤ τ * r ^ 2 →
      IsFlowOn G (Icc t₁ t) (Metric.ball u₀ (κ * √q)) →
      IsMetricOn G₀ (Metric.ball u₀ (κ * √q)) →
      (∀ u ∈ Metric.ball u₀ (κ * √q), G t₁ u = (r ^ 2 / q) • G₀ u) →
      (∀ u ∈ Metric.ball u₀ (κ * √q), ∀ v, lam * ‖v‖ ^ 2 ≤ G₀ u v v) →
      (∀ u ∈ Metric.ball u₀ (κ * √q), (∀ l i j, |gamma G₀ l i j u| ≤ D) ∧
        ∀ j ≤ m, derivSq G₀ j u ≤ D) →
      (∀ s ∈ Icc t₁ t, ∀ u ∈ Metric.ball u₀ (κ * √q), derivSq (G s) 0 u ≤ (L / r ^ 2) ^ 2) →
      derivSq (G t) m u₀ ≤ C * (r ^ (4 + 2 * m))⁻¹ := by
  set Dp := |D| with hDp
  set S₁ := 16 * ((m : ℝ) + 1) ^ 2 / (κ ^ 2 * lam) with hS₁
  set S₂ := 4 * ((m : ℝ) + 1) * (1 + (n : ℝ) ^ 3 * Dp) / (κ ^ 2 * lam) with hS₂
  obtain ⟨C, hC⟩ := exists_derivSq_le_of_initial n m (L ^ 2) (S₁ + S₂) hτ
    fun _ => (max 1 q₁) ^ (2 + m) * Dp
  refine ⟨C, fun {G G₀ t₁ t r q u₀} hr hq hqq hσ1 ht htt hG hG₀ hinit hlow hbd hcurv => ?_⟩
  set σ := κ * √q with hσdef
  have hσ : 0 < σ := mul_pos hκ (Real.sqrt_pos.2 hq)
  have hσ2 : σ ^ 2 = κ ^ 2 * q := by rw [hσdef, mul_pow, Real.sq_sqrt hq.le]
  have hr2 : 0 < r ^ 2 := by positivity
  set a := 2 * ((m : ℝ) + 1) / σ ^ 2 with hadef
  have ha : 0 < a := by positivity
  set f : Space n → ℝ := fun x => a * ‖x - u₀‖ ^ 2 with hfdef
  set H : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ :=
    fun s y => (r ^ 2)⁻¹ • G (r ^ 2 * (s + t₁ / r ^ 2)) y with hHdef
  have htime : ∀ s ∈ Icc 0 ((t - t₁) / r ^ 2), r ^ 2 * (s + t₁ / r ^ 2) ∈ Icc t₁ t := by
    intro s hs
    have e : r ^ 2 * (s + t₁ / r ^ 2) = r ^ 2 * s + t₁ := by field_simp
    have h2 : r ^ 2 * s ≤ t - t₁ := by
      have := hs.2
      rwa [le_div_iff₀ hr2, mul_comm] at this
    rw [e]
    exact ⟨by linarith [mul_nonneg hr2.le hs.1], by linarith⟩
  have hH : IsFlowOn H (Icc 0 ((t - t₁) / r ^ 2)) (Metric.ball u₀ σ) := by
    have h1 : IsFlowOn (fun s y => (r ^ 2)⁻¹ • G (r ^ 2 * s) y)
        ((fun s => s + t₁ / r ^ 2) '' Icc 0 ((t - t₁) / r ^ 2)) (Metric.ball u₀ σ) :=
      hG.scale hr2 (by rintro _ ⟨s, hs, rfl⟩; exact htime s hs)
    exact h1.comp_add fun s hs => mem_image_of_mem _ hs
  have hH0 : ∀ u ∈ Metric.ball u₀ σ, H 0 u = q⁻¹ • G₀ u := fun u hu => by
    have e : r ^ 2 * (0 + t₁ / r ^ 2) = t₁ := by field_simp; ring
    show (r ^ 2)⁻¹ • G (r ^ 2 * (0 + t₁ / r ^ 2)) u = _
    rw [e, hinit u hu, smul_smul]
    congr 1
    field_simp
  have hG₀' : IsMetricOn (fun w => q⁻¹ • G₀ w) (Metric.ball u₀ σ) :=
    ⟨Metric.isOpen_ball, hG₀.contDiffOn.const_smul q⁻¹,
      fun z u v => congrArg (q⁻¹ • ·) (hG₀.symm z u v),
      fun z hz u hu => mul_pos (inv_pos.2 hq) (hG₀.pos z hz u hu)⟩
  have hev : ∀ u ∈ Metric.ball u₀ σ, H 0 =ᶠ[𝓝 u] fun w => q⁻¹ • G₀ w := fun u hu =>
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) hH0
  have hlow' : ∀ u ∈ Metric.ball u₀ σ, ∀ v, lam / q * ‖v‖ ^ 2 ≤ H 0 u v v := fun u hu v => by
    rw [hH0 u hu]
    show _ ≤ q⁻¹ * G₀ u v v
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlow u hu v) (inv_nonneg.2 hq.le)
  have hnn : ∀ u ∈ Metric.ball u₀ σ, ∀ v, 0 ≤ H 0 u v v := fun u hu v =>
    (by positivity : 0 ≤ lam / q * ‖v‖ ^ 2).trans (hlow' u hu v)
  have hfcd : ContDiff ℝ ∞ f :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hgrad : ∀ y ∈ Metric.ball u₀ σ, ∀ v, fderiv ℝ f y v ^ 2 ≤ (S₁ + S₂) * H 0 y v v := by
    intro y hy v
    have hd : HasFDerivAt f (a • (2 • innerSL ℝ (y - u₀)).comp
        (ContinuousLinearMap.id ℝ (Space n))) y :=
      (((hasFDerivAt_id y).sub_const u₀).norm_sq).const_mul a
    rw [hd.fderiv]
    have hyσ : ‖y - u₀‖ ≤ σ := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hy).le
    have h1 : |⟪y - u₀, v⟫| ≤ σ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hyσ (norm_nonneg _))
    have h2 : ⟪y - u₀, v⟫ ^ 2 ≤ (σ * ‖v‖) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (hnn y hy v))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlow' y hy v) (by positivity))
    calc ((a • (2 • innerSL ℝ (y - u₀)).comp (ContinuousLinearMap.id ℝ (Space n))) v) ^ 2
        = (2 * a) ^ 2 * ⟪y - u₀, v⟫ ^ 2 := by simp [inner_sub_left]; ring
      _ ≤ (2 * a) ^ 2 * (σ * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = S₁ * (lam / q * ‖v‖ ^ 2) := by
          rw [hS₁, hadef, mul_pow σ, hσ2]
          field_simp
          ring
  have hhess : ∀ y ∈ Metric.ball u₀ σ, ∀ v,
      |∑ i, ∑ j, v i * v j * hess (H 0) f i j y| ≤ (S₁ + S₂) * H 0 y v v := by
    intro y hy v
    have hΓ : ∀ l i j, |gamma (H 0) l i j y| ≤ Dp := fun l i j => by
      rw [gamma_eq_of_eventuallyEq (hev y hy), gamma_smul (inv_pos.2 hq) hG₀ hy]
      exact ((hbd y hy).1 l i j).trans (le_abs_self D)
    refine (abs_sum_hess_normSq_le ha.le hΓ v).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (hnn y hy v))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlow' y hy v) (by positivity))
    have hy1 : ‖y - u₀‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hy).le.trans hσ1
    calc 2 * a * (1 + (n : ℝ) ^ 3 * (Dp * ‖y - u₀‖)) * ‖v‖ ^ 2
        ≤ 2 * a * (1 + (n : ℝ) ^ 3 * (Dp * 1)) * ‖v‖ ^ 2 := by
          gcongr
      _ = S₂ * (lam / q * ‖v‖ ^ 2) := by
          rw [hS₂, hadef, hσ2]
          field_simp
          ring
  have hcomp : ∀ c ≤ (0 : ℝ) + m, IsCompact {y | y ∈ Metric.ball u₀ σ ∧ f y ≤ c} := by
    intro c hc
    have : {y | y ∈ Metric.ball u₀ σ ∧ f y ≤ c} =
        Metric.closedBall u₀ (3 / 4 * σ) ∩ {y | f y ≤ c} := by
      ext y
      constructor
      · rintro ⟨-, hy⟩
        refine ⟨?_, hy⟩
        have h1 : a * ‖y - u₀‖ ^ 2 ≤ m := hy.trans (by linarith)
        rw [hadef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
        rw [Metric.mem_closedBall, dist_eq_norm]
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
        nlinarith [sq_nonneg ‖y - u₀‖, sq_nonneg σ]
      · rintro ⟨hy, hyc⟩
        exact ⟨Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by linarith)), hyc⟩
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le hfcd.continuous continuous_const)
  have hder0 : ∀ j ≤ m, ∀ y ∈ Metric.ball u₀ σ, f y ≤ 0 + (m : ℝ) →
      derivSq (H 0) j y ≤ (max 1 q₁) ^ (2 + m) * Dp := by
    intro j hj y hy _
    rw [derivSq_eq_of_eventuallyEq (hH.isMetricOn 0) hy hG₀' hy (hev y hy),
      derivSq_smul (inv_pos.2 hq) hG₀ hy, inv_pow, inv_inv]
    refine mul_le_mul ?_ (((hbd y hy).2 j hj).trans (le_abs_self D)) ?_ (by positivity)
    · exact (pow_le_pow_left₀ hq.le (hqq.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    · exact compSq_nonneg hG₀ hy _
  have hcurv' : ∀ s ∈ Icc 0 ((t - t₁) / r ^ 2), ∀ y ∈ Metric.ball u₀ σ, f y ≤ 0 + (m : ℝ) →
      derivSq (H s) 0 y ≤ L ^ 2 := by
    intro s hs y hy _
    rw [show H s = fun w => (r ^ 2)⁻¹ • G (r ^ 2 * (s + t₁ / r ^ 2)) w from rfl,
      derivSq_smul (inv_pos.2 hr2) (hG.isMetricOn _) hy]
    refine (mul_le_mul_of_nonneg_left (hcurv _ (htime s hs) y hy) (by positivity)).trans_eq ?_
    rw [add_zero, inv_pow, inv_inv, div_pow]
    field_simp
  have hend := hC H (Metric.ball u₀ σ) f 0 _ (div_pos (sub_pos.2 ht) hr2)
    ((div_le_iff₀ hr2).2 htt) hH hfcd.contDiffOn hcomp hgrad hhess hder0 hcurv' _
    (right_mem_Icc.2 (div_nonneg (sub_nonneg.2 ht.le) hr2.le)) u₀ (Metric.mem_ball_self hσ)
    (le_of_eq (by simp [hfdef]))
  have e1 : r ^ 2 * ((t - t₁) / r ^ 2 + t₁ / r ^ 2) = t := by field_simp; ring
  rw [show H ((t - t₁) / r ^ 2) = fun w => (r ^ 2)⁻¹ • G t w from
      funext fun w => by rw [hHdef]; simp only [e1],
    derivSq_smul (inv_pos.2 hr2) (hG.isMetricOn t) (Metric.mem_ball_self hσ), inv_pow, inv_inv,
    ← pow_mul, show 2 * (2 + m) = 4 + 2 * m by ring] at hend
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hend

end Coord

end Riemannian
