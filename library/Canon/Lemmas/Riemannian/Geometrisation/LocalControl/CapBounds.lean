/-
Uniform bounds in the coordinates of caps of small quality.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.CurvatureConvergence
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapDerivBounds
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapExhaustion

/-!
# Bounds on caps of small quality

In its coordinates a surgery cap of quality `δ ≤ 1` is within the factor `2` of the standard cap,
and on a fixed ball its Christoffel symbols and the derivatives of its curvature are bounded when
`δ` is small.

* `Riemannian.StandardCap.half_le_and_le_two_mul_of_close`: the factor `2`.
* `Riemannian.StandardCap.exists_near_of_close`, `exists_bounds_of_close`: closeness and bounds
  on a ball.
* `Riemannian.Surgery.IsSurgeryCap.isMetricOn_smul_pullback`: a cap in its coordinates.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space)

namespace StandardCap

variable {G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {δ : ℝ}

/-- A form `δ / (1 + |x|)²` near the standard cap, `δ ≤ 1`, is within the factor `2` of it. -/
theorem half_le_and_le_two_mul_of_close (hδ : δ ≤ 1) {x : Space 3}
    (hx : (1 + ‖x‖) ^ 2 * ‖G x - capCoord x‖ ≤ δ) (v : Space 3) :
    capCoord x v v / 2 ≤ G x v v ∧ G x v v ≤ 2 * capCoord x v v := by
  have h1 : |G x v v - capCoord x v v| ≤ ‖G x - capCoord x‖ * ‖v‖ * ‖v‖ := by
    simpa [Real.norm_eq_abs] using (G x - capCoord x).le_opNorm₂ v v
  have h2 := two_div_mul_le_capCoord x v
  have h3 : (1 + ‖x‖ ^ 2) * ‖G x - capCoord x‖ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hx.trans hδ)
    nlinarith [norm_nonneg x]
  have h4 : ‖G x - capCoord x‖ * ‖v‖ * ‖v‖ ≤ capCoord x v v / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h2 two_pos.le)
    rw [mul_assoc, ← sq]
    rw [show 2 / (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2 / 2 = (1 + ‖x‖ ^ 2)⁻¹ * ‖v‖ ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rwa [← one_div, le_div_iff₀ (by positivity), mul_comm]
  rw [abs_le] at h1
  constructor <;> linarith [mul_nonneg (div_nonneg two_pos.le (by positivity :
    (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)) (sq_nonneg ‖v‖)]

/-- **Close to the cap on a ball.** For small `δ`, forms on the ball of radius `R + 1` that are
`δ`-close to the standard cap with the weights of surgery caps have metric, Christoffel symbols,
Ricci components, scalar curvature and derivatives of curvature within `η` of those of the cap on
the ball of radius `R`. -/
theorem exists_near_of_close (R : ℝ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      IsMetricOn G (Metric.ball 0 (R + 1)) →
      (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) (R + 1),
        (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => G z - capCoord z) x‖ ≤ δ) →
      ∀ u ∈ Metric.closedBall (0 : Space 3) R, ‖G u - capCoord u‖ < η ∧
        (∀ l i j, ‖Coord.gamma G l i j u - Coord.gamma capCoord l i j u‖ < η) ∧
        (∀ i j, ‖Coord.ric G i j u - Coord.ric capCoord i j u‖ < η) ∧
        ‖Coord.scal G u - Coord.scal capCoord u‖ < η ∧
        ∀ j ≤ m, ‖Coord.derivSq G j u - Coord.derivSq capCoord j u‖ < η := by
  by_contra h
  have hne : ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (i + 1) ∧
      ∃ G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ, IsMetricOn G (Metric.ball 0 (R + 1)) ∧
      (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) (R + 1),
        (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => G z - capCoord z) x‖ ≤ δ) ∧
      ∃ u ∈ Metric.closedBall (0 : Space 3) R, ¬(‖G u - capCoord u‖ < η ∧
        (∀ l i j, ‖Coord.gamma G l i j u - Coord.gamma capCoord l i j u‖ < η) ∧
        (∀ i j, ‖Coord.ric G i j u - Coord.ric capCoord i j u‖ < η) ∧
        ‖Coord.scal G u - Coord.scal capCoord u‖ < η ∧
        ∀ j ≤ m, ‖Coord.derivSq G j u - Coord.derivSq capCoord j u‖ < η) := fun i => by
    by_contra hi
    exact h ⟨1 / ((i : ℝ) + 1), by positivity, fun δ hδ hle G hG hc u hu =>
      by_contra fun hn => hi ⟨δ, hδ, hle, G, hG, hc, u, hu, hn⟩⟩
  choose δ hδ hδle G hG hclose u hu hbad using hne
  have hδinv : ∀ i : ℕ, (i : ℝ) + 1 ≤ (δ i)⁻¹ := fun i => by
    rw [le_inv_comm₀ (by positivity) (hδ i), ← one_div]
    exact hδle i
  have hcap := isMetricOn_capCoord (E := Space 3)
  have hsmooth := contDiffOn_univ.1 hcap.contDiffOn
  have hcap' : IsMetricOn (capCoord (E := Space 3)) (Metric.ball 0 (R + 1)) :=
    ⟨Metric.isOpen_ball, hcap.contDiffOn.mono (subset_univ _), hcap.symm,
      fun z _ w hw => hcap.pos z (mem_univ z) w hw⟩
  have hK : IsCompact (Metric.closedBall (0 : Space 3) R) := isCompact_closedBall _ _
  have hKR : Metric.closedBall (0 : Space 3) R ⊆ Metric.ball 0 (R + 1) :=
    Metric.closedBall_subset_ball (lt_add_one R)
  have hev : ∀ᶠ i in atTop, IsMetricOn (G i) (Metric.ball 0 (R + 1)) := Eventually.of_forall hG
  have hnear : ∀ y ∈ Metric.closedBall (0 : Space 3) R,
      SmoothConvergence.TendstoNear atTop G capCoord y := fun y hy => by
    refine ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball, hKR hy, hev.mono fun i hi => hi.contDiffOn,
      hsmooth.contDiffOn, fun k j _ ε hε => ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (j : ℝ)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ε⁻¹)] with i hij hiε z hz
    refine ((le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))).trans
        (hclose i j (by linarith [hδinv i]) z hz)).trans_lt ((hδle i).trans_lt ?_)
    rw [one_div, inv_lt_comm₀ (by positivity) hε]
    linarith
  have hev0 := eventually_forall_norm_sub_lt hK hnear hη
  have hevΓ : ∀ᶠ i in atTop, ∀ q : Fin 3 × Fin 3 × Fin 3, ∀ y ∈ Metric.closedBall (0 : Space 3) R,
      ‖Coord.gamma (G i) q.1 q.2.1 q.2.2 y - Coord.gamma capCoord q.1 q.2.1 q.2.2 y‖ < η :=
    eventually_all.2 fun q => eventually_forall_norm_sub_lt hK
      (fun y hy => Coord.tendstoNear_gamma (hnear y hy) hev hcap' (hKR hy) _ _ _) hη
  have hevR : ∀ᶠ i in atTop, ∀ q : Fin 3 × Fin 3, ∀ y ∈ Metric.closedBall (0 : Space 3) R,
      ‖Coord.ric (G i) q.1 q.2 y - Coord.ric capCoord q.1 q.2 y‖ < η :=
    eventually_all.2 fun q => eventually_forall_norm_sub_lt hK
      (fun y hy => Coord.tendstoNear_ric hev hcap' (hKR hy) (hnear y hy) _ _) hη
  have hevD : ∀ᶠ i in atTop, ∀ j : Fin (m + 1), ∀ y ∈ Metric.closedBall (0 : Space 3) R,
      ‖Coord.derivSq (G i) j y - Coord.derivSq capCoord j y‖ < η :=
    eventually_all.2 fun j => eventually_forall_norm_sub_lt hK
      (fun y hy => Coord.tendstoNear_derivSq (hnear y hy) hev hcap' (hKR hy) j) hη
  have hevS := eventually_forall_norm_sub_lt hK
    (fun y hy => Coord.tendstoNear_scal (hnear y hy) hev hcap' (hKR hy)) hη
  obtain ⟨i, h0, hΓ, hR, hS, hD⟩ := (hev0.and (hevΓ.and (hevR.and (hevS.and hevD)))).exists
  exact hbad i ⟨h0 _ (hu i), fun l a b => hΓ (l, a, b) _ (hu i), fun a b => hR (a, b) _ (hu i),
    hS _ (hu i),
    fun j hj => hD ⟨j, Nat.lt_succ_of_le hj⟩ _ (hu i)⟩

/-- **Bounds on a ball.** For small `δ`, forms `δ`-close to the standard cap with the weights of
surgery caps have bounded Christoffel symbols and derivatives of curvature on a fixed ball. -/
theorem exists_bounds_of_close (R : ℝ) (m : ℕ) :
    ∃ δ₀ > 0, ∃ D : ℝ, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      IsMetricOn G (Metric.ball 0 (Real.exp δ⁻¹)) →
      (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹),
        (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => G z - capCoord z) x‖ ≤ δ) →
      ∀ u ∈ Metric.closedBall (0 : Space 3) R,
        (∀ l i j, |Coord.gamma G l i j u| ≤ D) ∧ ∀ j ≤ m, Coord.derivSq G j u ≤ D := by
  obtain ⟨δ₁, hδ₁, hnear⟩ := exists_near_of_close R m one_pos
  have hcap := isMetricOn_capCoord (E := Space 3)
  have hK : IsCompact (Metric.closedBall (0 : Space 3) R) := isCompact_closedBall _ _
  obtain ⟨PΓ, hPΓ⟩ := hK.exists_bound_of_continuousOn
    (f := fun y => fun q : Fin 3 × Fin 3 × Fin 3 =>
      Coord.gamma (capCoord (E := Space 3)) q.1 q.2.1 q.2.2 y)
    (continuousOn_pi.2 fun q =>
      (Coord.contDiffOn_gamma hcap _ _ _).continuousOn.mono (subset_univ _))
  obtain ⟨PD, hPD⟩ := hK.exists_bound_of_continuousOn
    (f := fun y => fun j : Fin (m + 1) => Coord.derivSq (capCoord (E := Space 3)) j y)
    (continuousOn_pi.2 fun j =>
      (Coord.contDiffOn_derivSq hcap _).continuousOn.mono (subset_univ _))
  refine ⟨min δ₁ (1 / (|R| + 1)), lt_min hδ₁ (by positivity), max (PΓ + 1) (PD + 1),
    fun δ hδ hle G hG hclose u hu => ?_⟩
  have hsub : Metric.ball (0 : Space 3) (R + 1) ⊆ Metric.ball 0 (Real.exp δ⁻¹) := by
    refine Metric.ball_subset_ball ?_
    have h := hle.trans (min_le_right _ _)
    rw [one_div, le_inv_comm₀ hδ (by positivity)] at h
    linarith [le_abs_self R, Real.add_one_le_exp δ⁻¹]
  obtain ⟨-, hΓ, -, -, hD⟩ := hnear δ hδ (hle.trans (min_le_left _ _)) G
    ⟨Metric.isOpen_ball, hG.contDiffOn.mono hsub, hG.symm, fun z hz => hG.pos z (hsub hz)⟩
    (fun j hj x hx => hclose j hj x (hsub hx)) u hu
  refine ⟨fun l a b => ?_, fun j hj => ?_⟩
  · have h1 := (norm_le_pi_norm _ (l, a, b)).trans (hPΓ u hu)
    have h2 := (norm_le_norm_add_norm_sub' (Coord.gamma G l a b u)
      (Coord.gamma capCoord l a b u)).trans (add_le_add h1 (hΓ l a b).le)
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (le_max_left _ _)
  · have h1 := (norm_le_pi_norm _ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))).trans (hPD u hu)
    have h2 := (norm_le_norm_add_norm_sub' (Coord.derivSq G j u)
      (Coord.derivSq capCoord j u)).trans (add_le_add h1 (hD j hj).le)
    rw [Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans (h2.trans (le_max_right _ _))

end StandardCap

namespace Surgery

open StandardCap (capCoord)

/-- A surgery cap of quality `δ ≤ 1` has injective differential and is a metric in its
coordinates, within the factor `2` of the standard cap after rescaling. -/
theorem IsSurgeryCap.isMetricOn_smul_pullback {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {δ Q : ℝ} {ψ : Space 3 → M} (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : 0 < Q) :
    (∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ x)) ∧
    IsMetricOn (fun z => Q • pullback g ψ z) (Metric.ball 0 (Real.exp δ⁻¹)) ∧
    ∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹), ∀ v,
      capCoord x v v / 2 ≤ Q * pullback g ψ x v v ∧
        Q * pullback g ψ x v v ≤ 2 * capCoord x v v := by
  have hcmp : ∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹), ∀ v,
      capCoord x v v / 2 ≤ Q * pullback g ψ x v v ∧
        Q * pullback g ψ x v v ≤ 2 * capCoord x v v := fun x hx v => by
    have h0 := h.close 0 (by simpa using (inv_pos.2 hδ).le) x hx
    rw [norm_iteratedFDeriv_zero] at h0
    exact StandardCap.half_le_and_le_two_mul_of_close (G := fun z => Q • pullback g ψ z) hδ1 h0 v
  have hinj : ∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ x) := fun x hx => by
    let A : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ψ x
    refine (injective_iff_map_eq_zero A).2 fun v hv => by_contra fun h0 => ?_
    have h1 := (hcmp x hx v).1
    have h2 := StandardCap.isMetricOn_capCoord.pos x (mem_univ x) v h0
    have h3 : pullback g ψ x v v = g.inner (ψ x) (A v) (A v) := rfl
    have h4 : g.inner (ψ x) (0 : TangentSpace (𝓡 3) (ψ x)) 0 = 0 := by simp
    rw [h3, hv] at h1
    rw [show g.inner (ψ x) (0 : Space 3) (0 : Space 3) = 0 from h4] at h1
    linarith
  have hP := isMetricOn_pullback_of_injective_mfderiv g Metric.isOpen_ball h.contMDiffOn hinj
  exact ⟨hinj, ⟨hP.isOpen, hP.contDiffOn.const_smul Q, fun z u v => congrArg (Q • ·) (hP.symm z u v),
    fun z hz u hu => mul_pos hQ (hP.pos z hz u hu)⟩, hcmp⟩

end Surgery

end Riemannian
