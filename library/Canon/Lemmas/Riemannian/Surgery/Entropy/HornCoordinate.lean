/-
A coordinate along the horns of a surgery.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.NeckCutoff
import Canon.Lemmas.Riemannian.Surgery.Existence.TwoCaps
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarGradient
import Canon.Lemmas.Riemannian.Surgery.Necks.SurgeryCap

/-!
# The coordinate along the horns

Let a metric have canonical neighbourhoods where `R ≥ r⁻²` and a point with `R ≤ 2 r⁻²` in every
component. In a component of `{R > R₀}` that reaches a surgery cap of scale `h⁻²` every point is
the centre of a neck or lies in such a cap, as a second cap would close the component up. A
smoothed multiple of `log (R / R₀)` there, and `0` elsewhere, is a coordinate along the horns: it
climbs by two when `R` grows by the factor `5/4`, its gradient is small against `R`, and it is
beyond the level `2N + 1`, with `(5/4)^N` of size `h⁻² / R₀`, on the caps.

* `Riemannian.Surgery.exists_hornProfile`: the profile.
* `Riemannian.Surgery.exists_hornCoordinate`: the coordinate.

Route: `exists_connectedComponent_high_of_two_caps` and `exists_surgeryCap_core` for the shape,
`exists_gradInner_scal_le` for the gradient.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A smooth function of bounded slope that is zero up to `0`, at most the identity after it and
equal to it from `1` on. -/
theorem exists_hornProfile : ∃ G : ℝ → ℝ, ∃ K > 0, ContDiff ℝ ∞ G ∧ (∀ x ≤ 0, G x = 0) ∧
    (∀ x, 1 ≤ x → G x = x) ∧ (∀ x, 0 ≤ x → G x ≤ x) ∧ ∀ x, deriv G x ^ 2 ≤ K := by
  set G : ℝ → ℝ := fun x => x * Real.smoothTransition x with hG
  have hs : ContDiff ℝ ∞ G := contDiff_id.mul Real.smoothTransition.contDiff
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((hs.continuous_deriv (by simp)).pow 2).continuousOn
  have h0 : ∀ x ≤ 0, G x = 0 := fun x hx => by
    simp [hG, Real.smoothTransition.zero_of_nonpos hx]
  have h1 : ∀ x, 1 ≤ x → G x = x := fun x hx => by
    simp [hG, Real.smoothTransition.one_of_one_le hx]
  refine ⟨G, max K 1, lt_max_of_lt_right one_pos, hs, h0, h1,
    fun x hx => mul_le_of_le_one_right hx (Real.smoothTransition.le_one x), fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have : G =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with z hz using h0 z (le_of_lt hz)
    rw [this.deriv_eq, deriv_const]
    exact le_trans (by norm_num) (le_max_right K 1)
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (le_abs_self _).trans ((hK x ⟨hx, hx1⟩).trans (le_max_left _ _))
  · have : G =ᶠ[𝓝 x] id := by
      filter_upwards [Ioi_mem_nhds hx1] with z hz using h1 z (le_of_lt hz)
    rw [this.deriv_eq, deriv_id]
    exact le_trans (by norm_num) (le_max_right K 1)

/-- The squared gradient depends on the function near the point only. -/
theorem gradInner_self_congr {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {f f' : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] f') :
    Global.gradInner g f f x = Global.gradInner g f' f' x := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have h' : f ∘ c.symm =ᶠ[𝓝 (Global.chartPt x)] f' ∘ c.symm := by
    refine h.comp_tendsto ?_
    have hc : ContinuousAt c.symm (Global.chartPt x) :=
      c.continuousAt_symm (c.map_source (mem_chart_source _ x))
    have hl : c.symm (Global.chartPt x) = x := c.left_inv (mem_chart_source _ x)
    rwa [ContinuousAt, hl] at hc
  unfold Global.gradInner Coord.gradInner
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Coord.pd_congr h' i, Coord.pd_congr h' j]

set_option maxHeartbeats 1000000 in
/-- **The coordinate along the horns.** For small `ε` and each `C` there is a quality `δ₀` such
that on a metric with canonical neighbourhoods at the scale `r` and a point with `R ≤ 2 r⁻²` in
every component, for `R₀` a large multiple of `r⁻²` and `h` small against it, there is a smooth
`s` that is zero where `R ≤ R₀`, beyond `2N + 1` on the balls of the caps of scale at least
`h⁻² / 2`, with gradient small against `R₀ (5/4)^j` on the band of `j`; the closure of the part
beyond the level `2j` has only centres of necks and points near the centres of caps, all with
`R ≥ R₀ (5/4)^j`. -/
theorem exists_hornCoordinate :
    ∃ ε₀ > 0, ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ C : ℝ, ∃ δ₀ > 0,
      ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
        [IsManifold (𝓡 3) ∞ M]
        (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
        {δ h r R₀ : ℝ}, 0 < δ → δ ≤ δ₀ → 0 < h → 0 < r →
        16 * max C Λ ^ 3 * (r ^ 2)⁻¹ ≤ R₀ → Λ * R₀ * h ^ 2 ≤ 1 →
        HasCanonicalNeighbourhoods g ε C r →
        (∀ x, ∃ y ∈ connectedComponent x, Global.scal g y ≤ 2 * (r ^ 2)⁻¹) →
        ∃ (N : ℕ) (s : M → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
          (h ^ 2)⁻¹ ≤ Λ * (R₀ * (5 / 4) ^ N) ∧
          (∀ (Q : ℝ) (ψ : Space 3 → M), (h ^ 2)⁻¹ / 2 ≤ Q → IsSurgeryCap g δ Q ψ →
            ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹), 2 * (N : ℝ) + 1 < s (ψ z)) ∧
          (∀ x, Global.scal g x ≤ R₀ → s x = 0) ∧
          (∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
            32 * angleSpeed * Global.gradInner g s s x ≤ R₀ * (5 / 4) ^ j) ∧
          ∀ (j : ℕ), ∀ x ∈ closure {x | 2 * (j : ℝ) < s x}, R₀ * (5 / 4) ^ j ≤ Global.scal g x ∧
            (IsNeckCentre g ε x ∨ ∃ (Q : ℝ) (ψ : Space 3 → M) (z : Space 3), 0 < Q ∧
              IsSurgeryCap g δ Q ψ ∧ ‖z‖ ≤ Real.exp ε⁻¹ ∧ ψ z = x) := by
  obtain ⟨G, K, hK, hGs, hG0, hG1, hGle, hGd⟩ := exists_hornProfile
  have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hA := angleSpeed_pos
  set ℓ := Real.log (5 / 4) with hℓdef
  set η := ℓ ^ 2 / (32 * angleSpeed * K * 4 * (5 / 4) ^ 2) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨εg, hεg, hgrad⟩ := exists_gradInner_scal_le.{u} hη
  obtain ⟨εt, hεt, htwo⟩ := exists_connectedComponent_high_of_two_caps.{u}
  obtain ⟨δs, hδs, c, hc, hc2, hscal⟩ := exists_scal_surgeryCap_ball.{u}
  set Λ := max 1 (max c⁻¹ (2 * (5 / 4) ^ 3 / c)) with hΛdef
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛc : c⁻¹ ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hΛtop : 2 * (5 / 4) ^ 3 / c ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min εg εt, lt_min hεg hεt, Λ, hΛ1, fun ε hε hε₀ C => ?_⟩
  set C' := max C Λ with hC'def
  have hC' : 1 ≤ C' := hΛ1.trans (le_max_right _ _)
  obtain ⟨δc, hδc, t, ht, hcore⟩ := exists_surgeryCap_core.{u} ε hε C' hC'
  refine ⟨min δs δc, lt_min hδs hδc, ?_⟩
  intro M _ _ _ _ g δ h r R₀ hδ hδ₀ hh hr hR₀ hh0 hCN hlow
  have hLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Space 3) M
  set R : M → ℝ := Global.scal g with hRdef
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R := Global.contMDiff_scal g
  set Λ₀ := 2 * (r ^ 2)⁻¹ with hΛ₀def
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  have hΛ₀ : 0 < Λ₀ := by positivity
  have hR₀high : 4 * C' ^ 3 * Λ₀ < R₀ := by
    have : 0 < C' ^ 3 * (r ^ 2)⁻¹ := by positivity
    rw [hΛ₀def]
    linarith
  have hR₀pos : 0 < R₀ := lt_trans (by positivity) hR₀high
  have hh2 : 0 < (h ^ 2)⁻¹ := by positivity
  set q := c * ((h ^ 2)⁻¹ / 2) with hqdef
  have hq : 0 < q := by positivity
  -- the top level
  have hx1 : 1 ≤ q / (R₀ * (5 / 4) ^ 2) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : 2 * (5 / 4) ^ 2 / c * R₀ * h ^ 2 ≤ 1 := by
      refine le_trans ?_ hh0
      gcongr
      refine le_trans ?_ hΛtop
      gcongr <;> norm_num
    rw [hqdef]
    calc R₀ * (5 / 4) ^ 2 = 2 * (5 / 4) ^ 2 / c * R₀ * h ^ 2 * (c * ((h ^ 2)⁻¹ / 2)) := by
          field_simp
      _ ≤ 1 * (c * ((h ^ 2)⁻¹ / 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near hx1 (show (1 : ℝ) < 5 / 4 by norm_num)
  rw [le_div_iff₀ (by positivity)] at hN1
  rw [div_lt_iff₀ (by positivity)] at hN2
  -- the balls of the caps
  set T : Set M := {y | ∃ (Q : ℝ) (ψ : Space 3 → M), (h ^ 2)⁻¹ / 2 ≤ Q ∧ IsSurgeryCap g δ Q ψ ∧
    y ∈ ψ '' Metric.ball 0 (Real.exp (2 * t))} with hTdef
  have hcapR : ∀ {Q : ℝ} {ψ : Space 3 → M}, (h ^ 2)⁻¹ / 2 ≤ Q → IsSurgeryCap g δ Q ψ →
      0 < Q ∧ ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹), q ≤ R (ψ z) := fun {Q ψ} hQ hψ => by
    have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
    exact ⟨hQ0, fun z hz => (mul_le_mul_of_nonneg_left hQ hc.le).trans
      (hscal g hψ hδ (hδ₀.trans (min_le_left _ _)) hQ0 z hz).1⟩
  have hRq : R₀ < q := by
    have h1 : R₀ * 1 < R₀ * (5 / 4) ^ 2 := mul_lt_mul_of_pos_left (by norm_num) hR₀pos
    have h2 : (1 : ℝ) ≤ (5 / 4) ^ N := one_le_pow₀ (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ R₀ * (5 / 4) ^ 2 by positivity)
    linarith
  set O : Set M := {y | R₀ < R y}
  have hO : IsOpen O := isOpen_lt continuous_const hR.continuous
  set V : Set M := {x | R₀ < R x ∧ (connectedComponentIn O x ∩ T).Nonempty} with hVdef
  -- the function of the scalar curvature
  set F : ℝ → ℝ := fun a => if 0 < a then G (2 * (Real.log (a / R₀) / ℓ) - 2) else 0 with hFdef
  have hFlow : ∀ a, a < R₀ * (5 / 4) → F a = 0 := fun a ha => by
    simp only [hFdef]
    split
    · next ha0 =>
      refine hG0 _ ?_
      have h1 : Real.log (a / R₀) ≤ ℓ :=
        Real.log_le_log (div_pos ha0 hR₀pos) ((div_le_iff₀ hR₀pos).2 (by linarith))
      have h2 : Real.log (a / R₀) / ℓ ≤ 1 := (div_le_one hlog).2 h1
      linarith
    · rfl
  have hFd : ∀ a, 0 < a → HasDerivAt F
      (deriv G (2 * (Real.log (a / R₀) / ℓ) - 2) * (2 / (ℓ * a))) a := fun a ha => by
    have hl : HasDerivAt (fun b => 2 * (Real.log (b / R₀) / ℓ) - 2) (2 / (ℓ * a)) a := by
      refine (((((hasDerivAt_id a).div_const R₀).log (div_pos ha hR₀pos).ne').div_const
        ℓ).const_mul 2 |>.sub_const 2).congr_deriv ?_
      simp only [id]
      field_simp
    refine ((((hGs.differentiable (by simp)) _).hasDerivAt).comp a hl).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ha] with b hb
    simp [hFdef, show 0 < b from hb]
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun a => by
    rcases lt_or_ge a (R₀ * (5 / 4)) with ha | ha
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ha] with b hb using hFlow b hb
    · have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
      refine (hGs.contDiffAt.comp a
        ((((contDiffAt_id.div_const R₀).log (div_pos ha0 hR₀pos).ne').div_const ℓ).const_smul
          (2 : ℝ) |>.sub (contDiffAt_const (c := (2 : ℝ))))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ha0] with b hb
      simp [hFdef, show 0 < b from hb]
  classical
  set s : M → ℝ := fun x => if x ∈ V then F (R x) else 0 with hsdef
  have hVcomp : ∀ {x y : M}, R₀ < R x → y ∈ connectedComponentIn O x → (y ∈ V ↔ x ∈ V) :=
    fun {x y} hx hy => by
    have hyO : y ∈ O := connectedComponentIn_subset _ _ hy
    simp only [hVdef, mem_ofPred_eq, connectedComponentIn_eq hy]
    exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨hyO, h.2⟩⟩
  have hloc : ∀ x, s =ᶠ[𝓝 x] (fun _ => 0) ∨ (x ∈ V ∧ s =ᶠ[𝓝 x] fun y => F (R y)) := fun x => by
    rcases lt_or_ge R₀ (R x) with hx | hx
    · have hW : connectedComponentIn O x ∈ 𝓝 x :=
        hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
      by_cases hxV : x ∈ V
      · refine Or.inr ⟨hxV, ?_⟩
        filter_upwards [hW] with y hy
        simp [hsdef, (hVcomp hx hy).2 hxV]
      · refine Or.inl ?_
        filter_upwards [hW] with y hy
        have hyV : y ∉ V := fun h => hxV ((hVcomp hx hy).1 h)
        simp [hsdef, hyV]
    · refine Or.inl ?_
      have hx' : R x < R₀ * (5 / 4) := by linarith
      filter_upwards [(isOpen_lt hR.continuous continuous_const).mem_nhds hx'] with y hy
      simp only [hsdef]
      split_ifs
      exacts [hFlow (R y) hy, rfl]
  have hupper : ∀ (j : ℕ) (x : M), 2 * (j : ℝ) < s x → x ∈ V ∧
      R₀ * (5 / 4) ^ (j + 1) ≤ R x ∧ s x = F (R x) ∧
      2 * (j : ℝ) < 2 * (Real.log (R x / R₀) / ℓ) - 2 := fun j x hx => by
    have hxV : x ∈ V := by
      by_contra hn
      simp [hsdef, hn] at hx
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hs : s x = F (R x) := by simp [hsdef, hxV]
    have hRx : 0 < R x := hR₀pos.trans hxV.1
    set w := 2 * (Real.log (R x / R₀) / ℓ) - 2 with hw
    have hFw : F (R x) = G w := by simp [hFdef, hRx, hw]
    rw [hs, hFw] at hx
    have hw0 : 0 < w := by
      by_contra hn
      rw [hG0 w (not_lt.1 hn)] at hx
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hwj : 2 * (j : ℝ) < w := hx.trans_le (hGle w hw0.le)
    refine ⟨hxV, ?_, hs, hwj⟩
    have h1 : ((j + 1 : ℕ) : ℝ) * ℓ ≤ Real.log (R x / R₀) := by
      rw [← le_div_iff₀ hlog]
      push_cast
      linarith
    rw [hℓdef, ← Real.log_pow, Real.log_le_log_iff (by positivity) (div_pos hRx hR₀pos),
      le_div_iff₀ hR₀pos] at h1
    linarith
  -- only necks outside the balls of the caps
  have hshape : ∀ x ∈ V, x ∉ T → IsNeckCentre g ε x := by
    intro x ⟨hxR, y, hyU, Q, ψ, hQ, hψ, z₀, hz₀, hzy⟩ hxT
    obtain ⟨hQ0, hqR⟩ := hcapR hQ hψ
    obtain ⟨h2t, -, hN', hKk, hKc, hKf, hKint, hsep⟩ :=
      hcore g hψ hδ (hδ₀.trans (min_le_right _ _)) hQ0
    have hCN' := hCN.mono le_rfl (show C ≤ C' from le_max_left _ _) hr le_rfl
    have hcover : ∀ w, Λ₀ < R w → IsNeckCentre g ε w ∨ IsCapPoint g ε C' w ∨
        IsPositiveComponentPoint g C' w := fun w hw =>
      (hCN' w (show (r ^ 2)⁻¹ ≤ R w by rw [hΛ₀def] at hw; linarith)).1
    have hC3 : C' ≤ C' ^ 3 := le_self_pow₀ hC' (by norm_num)
    have hΛR : C' * Λ₀ < R x := by
      have := mul_le_mul_of_nonneg_right hC3 hΛ₀.le
      have : 0 ≤ C' * Λ₀ := by positivity
      linarith
    obtain ⟨w, hw, hwR⟩ := hlow x
    rcases hcover x (lt_of_le_of_lt (le_mul_of_one_le_left hΛ₀.le hC') hΛR) with hx | hx | hx
    · exact hx
    · exfalso
      have hball : ψ '' Metric.ball 0 (Real.exp δ⁻¹) ⊆ connectedComponentIn O x := by
        rw [connectedComponentIn_eq hyU]
        refine ((convex_ball _ _).isPreconnected.image _
          hψ.contMDiffOn.continuousOn).subset_connectedComponentIn ⟨z₀, ?_, hzy⟩ ?_
        · exact Metric.ball_subset_ball (Real.exp_le_exp.2 (by linarith [inv_pos.2 hε])) hz₀
        · rintro _ ⟨z, hz, rfl⟩
          exact hRq.trans_le (hqR z hz)
      have hK₁R : ∀ w ∈ ψ '' closedBall 0 (Real.exp t),
          Q ≤ C' * Global.scal g w ∧ Global.scal g w ≤ C' * Q := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨h1, h2⟩ := hscal g hψ hδ (hδ₀.trans (min_le_left _ _)) hQ0 z
          (Metric.closedBall_subset_ball (Real.exp_lt_exp.2 (by linarith [inv_pos.2 hε])) hz)
        have hcC : c⁻¹ ≤ C' := hΛc.trans (le_max_right _ _)
        refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_right hcC hQ0.le)⟩
        have hpos : 0 ≤ Global.scal g (ψ z) := le_trans (by positivity) h1
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hcC hpos)
        rw [le_inv_mul_iff₀ hc]
        exact h1
      have hnot : x ∉ ψ '' Metric.ball 0 (Real.exp (2 * t)) := fun hm => hxT ⟨Q, ψ, hQ, hψ, hm⟩
      have hhigh := htwo g (hε₀.trans (min_le_right _ _)) hC' hΛ₀ hcover
        (isPreconnected_connectedComponentIn (F := O) (x := x))
        (fun v hv => hR₀high.trans (connectedComponentIn_subset O x hv : v ∈ O))
        (mem_connectedComponentIn hxR)
        (hball ⟨0, Metric.mem_ball_self (Real.exp_pos _), rfl⟩) hx hN' hKk hKc hKf hK₁R
        (hKint ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
        (fun hm => hnot (image_mono
          (Metric.closedBall_subset_ball (Real.exp_lt_exp.2 (by linarith))) hm))
        (hsep x hnot) hw
      exact (not_lt.2 hwR) hhigh
    · exfalso
      have h1 := (hx w hw).2.1
      have h2 := mul_le_mul_of_nonneg_left hwR (zero_le_one.trans hC')
      linarith
  refine ⟨N, s, fun x => ?_, ?_, fun Q ψ hQ hψ z hz => ?_, fun x hx => ?_,
    fun j hj x hx hx' => ?_, fun j x hx => ?_⟩
  · rcases hloc x with h' | ⟨-, h'⟩
    · exact contMDiffAt_const.congr_of_eventuallyEq h'
    · exact (hFs.contMDiff.comp hR x).congr_of_eventuallyEq h'
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hΛtop (by positivity))
    have e : (h ^ 2)⁻¹ = 2 / c * q := by rw [hqdef]; field_simp
    rw [e, show 2 * (5 / 4 : ℝ) ^ 3 / c * (R₀ * (5 / 4) ^ N) =
      2 / c * ((5 / 4) ^ (N + 1) * (R₀ * (5 / 4) ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left hN2.le (by positivity)
  · obtain ⟨hQ0, hqR⟩ := hcapR hQ hψ
    obtain ⟨h2t, -⟩ := hcore g hψ hδ (hδ₀.trans (min_le_right _ _)) hQ0
    have hzR := hqR z hz
    have hzV : ψ z ∈ V := by
      refine ⟨hRq.trans_le hzR, ψ 0, ?_, Q, ψ, hQ, hψ, 0,
        Metric.mem_ball_self (Real.exp_pos _), rfl⟩
      refine ((convex_ball _ _).isPreconnected.image _
        hψ.contMDiffOn.continuousOn).subset_connectedComponentIn ⟨z, hz, rfl⟩ ?_
        ⟨0, Metric.mem_ball_self (Real.exp_pos _), rfl⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hRq.trans_le (hqR w hw)
    have hlogz : ((N : ℝ) + 2) * ℓ ≤ Real.log (R (ψ z) / R₀) := by
      rw [show ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ) by push_cast; ring, hℓdef, ← Real.log_pow]
      refine Real.log_le_log (by positivity) ((le_div_iff₀ hR₀pos).2 ?_)
      rw [pow_add]
      linarith
    have hw1 : (N : ℝ) + 2 ≤ Real.log (R (ψ z) / R₀) / ℓ := (le_div_iff₀ hlog).2 hlogz
    have hRz : 0 < R (ψ z) := hR₀pos.trans hzV.1
    simp only [hsdef, hzV, hFdef, hRz, if_true]
    rw [hG1 _ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])]
    linarith
  · rcases em (x ∈ V) with h' | h'
    · exact absurd h'.1 (not_lt.2 hx)
    · simp [hsdef, h']
  · obtain ⟨hxV, hlow', hsx, hwj⟩ := hupper j x hx
    have hRx : 0 < R x := hR₀pos.trans hxV.1
    set w := 2 * (Real.log (R x / R₀) / ℓ) - 2 with hw
    have hFw : F (R x) = G w := by simp [hFdef, hRx, hw]
    have hw' : w < 2 * (j : ℝ) + 1 := by
      rcases lt_or_ge w 1 with h' | h'
      · linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      · rw [hsx, hFw, hG1 w h'] at hx'
        exact hx'
    have hup : R x < R₀ * (5 / 4) ^ (j + 2) := by
      have h1 : Real.log (R x / R₀) < ((j + 2 : ℕ) : ℝ) * ℓ := by
        rw [← div_lt_iff₀ hlog]
        push_cast
        linarith
      rw [hℓdef, ← Real.log_pow, Real.log_lt_log_iff (div_pos hRx hR₀pos) (by positivity),
        div_lt_iff₀ hR₀pos] at h1
      linarith
    have hxT : x ∉ T := by
      rintro ⟨Q, ψ, hQ, hψ, z, hz, rfl⟩
      obtain ⟨hQ0, hqR⟩ := hcapR hQ hψ
      obtain ⟨h2t, -⟩ := hcore g hψ hδ (hδ₀.trans (min_le_right _ _)) hQ0
      have h1 := hqR z (Metric.ball_subset_ball (Real.exp_le_exp.2
        (by linarith [inv_pos.2 hε])) hz)
      have h2 : R₀ * (5 / 4) ^ (j + 2) ≤ q := by
        refine le_trans ?_ hN1
        rw [pow_add, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      linarith
    have hg0 : Global.gradInner g R R x ≤ η * R x ^ 3 :=
      hgrad g (hε₀.trans (min_le_left _ _)) (hshape x hxV hxT)
    rcases hloc x with h' | ⟨-, h'⟩
    · rw [h'.self_of_nhds] at hx
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [gradInner_self_congr g h', gradInner_comp g (hFs.differentiable (by simp)) hR x,
      (hFd _ hRx).deriv]
    set D := deriv G w
    have hd : (D * (2 / (ℓ * R x))) ^ 2 * Global.gradInner g R R x ≤
        K * (4 / ℓ ^ 2) * η * R x := by
      calc (D * (2 / (ℓ * R x))) ^ 2 * Global.gradInner g R R x
          ≤ (D * (2 / (ℓ * R x))) ^ 2 * (η * R x ^ 3) :=
            mul_le_mul_of_nonneg_left hg0 (sq_nonneg _)
        _ = D ^ 2 * ((4 / ℓ ^ 2) * η * R x) := by field_simp; ring
        _ ≤ K * ((4 / ℓ ^ 2) * η * R x) := mul_le_mul_of_nonneg_right (hGd w) (by positivity)
        _ = _ := by ring
    calc 32 * angleSpeed * ((D * (2 / (ℓ * R x))) ^ 2 * Global.gradInner g R R x)
        ≤ 32 * angleSpeed * (K * (4 / ℓ ^ 2) * η * R x) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = R x / (5 / 4) ^ 2 := by rw [hηdef]; field_simp
      _ ≤ R₀ * (5 / 4) ^ j := by
          rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add]
          exact hup.le
  · have hlow' : R₀ * (5 / 4) ^ (j + 1) ≤ R x :=
      closure_minimal (t := {y | R₀ * (5 / 4) ^ (j + 1) ≤ R y}) (fun y hy => (hupper j y hy).2.1)
        (isClosed_le continuous_const hR.continuous) hx
    have hpow : R₀ * (5 / 4) ^ j ≤ R₀ * (5 / 4) ^ (j + 1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) hR₀pos.le
    have hxR : R₀ < R x := by
      refine lt_of_lt_of_le ?_ hlow'
      exact lt_mul_of_one_lt_right hR₀pos (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j))
    have hxV : x ∈ V := by
      obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 hx _ hO.connectedComponentIn
        (mem_connectedComponentIn hxR)
      exact (hVcomp hxR hyW).1 (hupper j y hy).1
    refine ⟨hpow.trans hlow', ?_⟩
    by_cases hxT : x ∈ T
    · obtain ⟨Q, ψ, hQ, hψ, z, hz, rfl⟩ := hxT
      obtain ⟨hQ0, -⟩ := hcapR hQ hψ
      obtain ⟨h2t, hδε, -⟩ := hcore g hψ hδ (hδ₀.trans (min_le_right _ _)) hQ0
      rcases le_or_gt ‖z‖ (Real.exp ε⁻¹) with hz1 | hz1
      · exact Or.inr ⟨Q, ψ, z, hQ0, hψ, hz1, rfl⟩
      · have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz1
        have h1 : ε⁻¹ ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).2 hz1.le
        have h2 : Real.log ‖z‖ < 2 * t :=
          (Real.log_lt_iff_lt_exp hz0).2 (mem_ball_zero_iff.1 hz)
        exact Or.inl (hψ.isNeckCentre_far hQ0 hε hδ hδε (norm_pos_iff.1 hz0) h1 (by linarith))
    · exact Or.inl (hshape x hxV hxT)

end Riemannian.Surgery

end
