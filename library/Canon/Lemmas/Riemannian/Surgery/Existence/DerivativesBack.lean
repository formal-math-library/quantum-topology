/-
Derivatives of the curvature along trajectories on which the scalar curvature is bounded.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CoveringMetric
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Component
import Canon.Lemmas.Riemannian.Surgery.Compactness.DerivativeBounds
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow

/-!
# Derivatives of the curvature backwards along a history

If the points of a ball of radius `r` exist for the time `τ r²` before the present with
`R ≤ B r⁻²` along them, pinching bounds `|Rm|` along them and Shi's estimates bound all
derivatives of the curvature along the points of the ball of radius `r / 4` for half that time,
with constants that depend on `τ` and `B` alone.

* `Riemannian.Surgery.History.exists_derivSq_family_le`: the bounds.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open TopologicalSpace (Opens)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space)

namespace Surgery

universe u

/-- **Derivatives along trajectories.** For `τ`, `B` there are bounds `C m` such that: where the
points of a ball of radius `r` exist back to `t - τ r²` with `R ≤ B r⁻²` along them, `t` the
present, the family of every parametrisation of the ball of radius `r / 4` has
`|∇ᵐ Rm|² ≤ C m r^(-4-2m)` on `[t - τ r² / 2, t]`. -/
theorem History.exists_derivSq_family_le {τ B : ℝ} (hτ : 0 < τ) (hB : 0 < B) :
    ∃ C : ℕ → ℝ, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      ∀ (y : S.space.carrier) {r : ℝ}, 0 < r → τ * r ^ 2 ≤ S.finish →
      r ^ 2 ≤ B * (1 + (S.finish - τ * r ^ 2)) →
      (∀ z ∈ Riemannian.ball (S.metric S.finish) y r,
        H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z) →
      ∀ (φ : Space 3 → S.space.carrier) (W : Set (Space 3)), IsOpen W →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W →
        (∀ z ∈ W, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) →
        MapsTo φ W (Riemannian.ball (S.metric S.finish) y (r / 4)) →
        ∀ t ∈ Icc (S.finish - τ * r ^ 2 / 2) S.finish, ∀ z ∈ W, ∀ m,
          Coord.derivSq (H.family φ t) m z ≤ C m * (r ^ (4 + 2 * m))⁻¹ := by
  choose C hC using fun k => Shi.exists_derivSq_le_region 3
    (((36 + 6 * Real.exp 4) * B / 16) ^ 2) (b := -(8 * τ)) (T := 0) (τ := 8 * τ)
    (by positivity) k
  refine ⟨fun m => C m * 16 ^ (2 + m), fun {P S H} hbo y r hr hτS hBS hback φ W hW hφ hinj hmaps
    t ht z hz m => ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  set g₀ := S.metric S.finish
  set T := S.finish with hT
  set s := T - τ * r ^ 2 with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 hτS
  have hsT : s < T := sub_lt_self _ (by positivity)
  let U : Opens S.space.carrier := ⟨Riemannian.ball g₀ y r, isOpen_ball g₀ y r⟩
  obtain ⟨g, A, ι, hg, hA, hfin, hscal, hfam⟩ :=
    hbo.exists_isRicciFlowOn_opens_family U hs0 hsT fun x hx => (hback x hx).isUnscathed
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hp : φ z ∈ Riemannian.ball g₀ y (r / 4) := hmaps hz
  have hsub : Riemannian.ball g₀ y (r / 4) ⊆ U := Riemannian.ball_subset_ball g₀ y (by linarith)
  let p : U := ⟨φ z, hsub hp⟩
  have hUne : Nonempty U := ⟨p⟩
  -- pinching bounds the curvature tensor
  have hRm : ∀ u ∈ Icc s T, ∀ x : U,
      Global.derivSq (g u) 0 x ≤ ((36 + 6 * Real.exp 4) * (B / r ^ 2)) ^ 2 := by
    intro u hu x
    obtain ⟨hAmem, -, ⟨_, hH', -⟩, hemb, hsm, hiso⟩ := hA u hu
    set Φ := hemb.toOpenPartialHomeomorph (fun x : U => ι u x) with hΦ
    have hΦs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source := by
      rw [hΦ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
      exact hsm.contMDiffOn
    have hΦiso : ∀ w ∈ Φ.source, ∀ v v', ((A u).metric u).inner (Φ w)
        (mfderiv (𝓡 3) (𝓡 3) Φ w v) (mfderiv (𝓡 3) (𝓡 3) Φ w v') = (g u).inner w v v' := by
      rw [hΦ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
      exact fun w _ => hiso w
    have hx : x ∈ Φ.source := by simp [hΦ]
    rw [Geometrisation.derivSq_comp_eq hΦs hΦiso hx 0]
    have hR := (hscal x _).1 (hback x x.2) u hu
    rw [Global.scal_comp_eq hΦs hΦiso hx] at hR
    refine (hH'.isValid.pinched u hAmem).derivSq_zero_le_of_scal_le (hs0.trans hu.1) ?_
      (hR.trans (le_mul_of_one_le_left (by positivity) one_le_two))
    rw [div_mul_eq_mul_div, one_le_div hr2]
    exact hBS.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hB.le)
  -- the flow at the scale of the ball
  set c := r ^ 2 / 16 with hc
  have hc0 : 0 < c := by positivity
  set G := fun σ => scaleMetric (g (c * σ - -T)) c⁻¹
  have hG : IsRicciFlowOn G (Icc (-(8 * τ) - 8 * τ) 0) := by
    refine ((hg.comp_sub (-T)).rescale hc0).mono (fun σ hσ => ?_) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith))
    simp only [mem_preimage, mem_Icc, sub_neg_eq_add]
    refine ⟨?_, by nlinarith [hσ.2]⟩
    nlinarith [mul_le_mul_of_nonneg_left hσ.1 hc0.le]
  let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨g₀.toRiemannianMetric⟩
  have hKsub : {x | Manifold.riemannianEDist (𝓡 3) (φ z) x ≤ ENNReal.ofReal (r / 2)} ⊆ U := by
    intro x hx
    refine (Manifold.riemannianEDist_triangle (y := φ z)).trans_lt ?_
    calc Manifold.riemannianEDist (𝓡 3) y (φ z) + Manifold.riemannianEDist (𝓡 3) (φ z) x
        < ENNReal.ofReal (r / 4) + ENNReal.ofReal (3 * r / 4) := by
          refine ENNReal.add_lt_add hp (lt_of_le_of_lt hx ?_)
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hKc : IsCompact {x | Manifold.riemannianEDist (𝓡 3) (φ z) x ≤ ENNReal.ofReal (r / 2)} := by
    have : IsContinuousRiemannianBundle (Space 3)
        (fun x : S.space.carrier => TangentSpace (𝓡 3) x) := isContinuousRiemannianBundle g₀
    let _ : PseudoEMetricSpace S.space.carrier := PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) _
    exact (isClosed_le (continuous_const.edist continuous_id) continuous_const).isCompact
  set K : Set U := Subtype.val ⁻¹'
    {x | Manifold.riemannianEDist (𝓡 3) (φ z) x ≤ ENNReal.ofReal (r / 2)}
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage' hKc
    (hKsub.trans Subtype.range_coe.ge)
  have hball : Riemannian.ball (G 0) p 1 ⊆ K := by
    have h1 : (1 : ℝ) = √c⁻¹ * (r / 4) := by
      rw [hc, inv_div, Real.sqrt_div' _ hr2.le, Real.sqrt_sq hr.le,
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      field_simp
    intro x hx
    simp only [G, mul_zero, zero_sub, neg_neg, h1, ball_scaleMetric (inv_pos.2 hc0)] at hx
    have hle := riemannianEDist_le_of_comap_le (g T) g₀ (f := (Subtype.val : U → S.space.carrier))
      ((contMDiff_subtype_val (n := ∞)).of_le (by simp)) (fun x v => (hfin x v v).le) p x
    exact (hle.trans hx.le).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hGB : ∀ σ ∈ Icc (-(8 * τ) - 8 * τ) 0, ∀ x ∈ K,
      Global.derivSq (G σ) 0 x ≤ ((36 + 6 * Real.exp 4) * B / 16) ^ 2 := by
    intro σ hσ x _
    have hu : c * σ - -T ∈ Icc s T := by
      rw [sub_neg_eq_add]
      refine ⟨?_, by nlinarith [hσ.2]⟩
      nlinarith [mul_le_mul_of_nonneg_left hσ.1 hc0.le]
    simp only [G, Global.derivSq_scaleMetric (inv_pos.2 hc0)]
    refine (mul_le_mul_of_nonneg_left (hRm _ hu x) (by positivity)).trans_eq ?_
    rw [hc, inv_div, add_zero, ← inv_pow, inv_div, ← mul_pow]
    congr 1
    field_simp
  have hσ : (t - T) / c ∈ Icc (-(8 * τ)) 0 := by
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hc0.le⟩
    rw [le_div_iff₀ hc0, hc]
    linarith [ht.1]
  have key := hC m G 0 p K hG (right_mem_Icc.2 (by linarith)) hK hball hGB m le_rfl _ hσ
  simp only [G, mul_div_cancel₀ _ hc0.ne', sub_neg_eq_add, sub_add_cancel,
    Global.derivSq_scaleMetric (inv_pos.2 hc0)] at key
  -- read in the parametrisation
  have htS : t ∈ Icc s T := ⟨le_trans (by linarith [mul_pos hτ hr2]) ht.1, ht.2⟩
  classical
  set ψ : Space 3 → U := fun w => if h : φ w ∈ U then ⟨φ w, h⟩ else p with hψdef
  have hψW : ∀ w ∈ W, (Subtype.val ∘ ψ) w = φ w := fun w hw => by
    have h : φ w ∈ U := hsub (hmaps hw)
    simp [hψdef, h]
  have hψs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ W := fun w hw => by
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact (hφ w hw).congr hψW (hψW w hw)
  have hev : ∀ w ∈ W, φ =ᶠ[𝓝 w] Subtype.val ∘ ψ := fun w hw =>
    eventually_of_mem (hW.mem_nhds hw) fun w' hw' => (hψW w' hw').symm
  have hψd : ∀ w ∈ W, MDifferentiableAt (𝓡 3) (𝓡 3) ψ w := fun w hw =>
    (hψs.contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt hne
  have he := chart_mem_atlas (Space 3) (ψ z)
  obtain ⟨hτ', hpn⟩ := pullsBackNear_pullback_of_contMDiffOn (g t) hW hψs hz he
    (mem_chart_source _ (ψ z))
  have hcongr : ∀ w ∈ W, H.family φ t w = pullback (g t) ψ w := fun w hw =>
    hfam t htS φ ψ w (hev w hw) (hψd w hw)
  have hmF : IsMetricOn (H.family φ t) W := by
    have h := (hbo.isFlowOn_family hW hφ hinj fun w hw =>
      (hback _ (hsub (hmaps hw))).isUnscathed).isMetricOn t
    rwa [max_eq_right htS.1] at h
  rw [Coord.derivSq_pullback hmF (isMetricOn_chartMetric (g t) he) hz
    ((chartAt (Space 3) (ψ z)).map_source (mem_chart_source _ _))
    (hτ'.of_le (WithTop.coe_le_coe.2 le_top))
    (by filter_upwards [hpn, hW.mem_nhds hz] with w hw hwW u v
        rw [hcongr w hwW]
        exact hw u v)]
  have hψz : ψ z = p := Subtype.ext (hψW z hz)
  calc Coord.derivSq _ m _ = Global.derivSq (g t) m p := by rw [← hψz]; rfl
    _ ≤ C m * 16 ^ (2 + m) * (r ^ (4 + 2 * m))⁻¹ := by
        have hc2 : (c⁻¹ ^ (2 + m))⁻¹ = (r ^ (4 + 2 * m)) / 16 ^ (2 + m) := by
          rw [inv_pow, inv_inv, hc, div_pow, ← pow_mul]
          ring_nf
        rw [hc2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at key
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith

end Surgery

end Riemannian
