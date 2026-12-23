/-
Curvature at bounded distance in a history at a late time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BackwardFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.Main
import Canon.Lemmas.Riemannian.Surgery.Existence.ComponentRestriction
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Curvature at bounded distance, along a history

In the last stage of a history let `R x ≤ Q` with `Q (1 + t)` large.  Pinching makes the curvature
almost non-negative on the scale `Q`, and the bounds along the trajectories near necks give flows
backwards in time.  So where points of curvature above `Q` have canonical neighbourhoods and the
necks such bounds, the curvature at distance `A / √Q` from `x` is at most `K(A) Q`.

* `Riemannian.Surgery.IsNeck.comp_isometry`: necks map forward.
* `Riemannian.Surgery.History.IsUnscathed.nonneg`: trajectories begin after the time zero.
* `Riemannian.Surgery.History.exists_scal_le_at_bounded_distance`: the bound.

Route: bounded curvature at bounded distance on the component of `x`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- An injective isometric immersion maps necks to necks. -/
theorem IsNeck.comp_isometry {M N : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (Space 3) N]
    [IsManifold (𝓡 3) ∞ N]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : N => TangentSpace (𝓡 3) x)}
    {f : M → N} {ε Q : ℝ} {φ : Space 3 → M} (hφ : IsNeck g ε Q φ)
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hfg : ∀ x v w, g.inner x v w =
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)) :
    IsNeck h ε Q (f ∘ φ) where
  quality_pos := hφ.quality_pos
  scale_pos := hφ.scale_pos
  contMDiffOn := hf.comp_contMDiffOn hφ.contMDiffOn
  injOn := hinj.comp_injOn hφ.injOn
  close j hj y hy := by
    have heq : EqOn (fun z => Q • pullback h (f ∘ φ) z - cylinder z)
        (fun z => Q • pullback g φ z - cylinder z) (shell 3 ε⁻¹) := fun z hz => by
      dsimp only
      rw [pullback_comp_of_isometry hfg (hf.mdifferentiableAt (by simp))
        ((hφ.contMDiffOn.contMDiffAt ((isOpen_shell _ _).mem_nhds hz)).mdifferentiableAt (by simp))]
    rw [((Filter.eventuallyEq_of_mem ((isOpen_shell _ _).mem_nhds hy) heq).iteratedFDeriv
      ℝ j).self_of_nhds]
    exact hφ.close j hj y hy

namespace History

/-- In a bubbling-off solution trajectories reach back at most to the time zero. -/
theorem IsUnscathed.nonneg {P : SurgeryParams} {s : ℝ} :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.IsBubblingOff P → H.IsUnscathed s x → 0 ≤ s
  | _, .start _, _, h, hx => h.1 ▸ hx
  | _, .surgery _ _ _, _, h, hx =>
      hx.elim (fun h1 => h.2.2.start_nonneg.trans h1) fun h1 => IsUnscathed.nonneg h.1 h1.2

/-- **Curvature at bounded distance, along a history.** If `R x ≤ Q`, `Q (1 + t)` is at least
`Φ(A)`, the points near `x` with `Q ≤ R ≤ K Q` are canonical and each neck there that a path with
`R ≤ Λ R z` joins to `x` has `R ≤ 8 Λ R z` along the trajectories of its ball for the time
`τ Λ / R z`, then `R ≤ K(A) Q` on the ball of radius `A / √Q`. -/
theorem exists_scal_le_at_bounded_distance :
    ∃ ε₀ > 0, ∀ ε C A : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∀ τ : ℝ → ℝ, (∀ Λ, 0 < τ Λ) →
      ∃ K ≥ 1, ∃ Φ, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
        ∀ {x : S.space.carrier} {Q : ℝ}, 0 < Q → Global.scal (S.metric S.finish) x ≤ Q →
        Φ ≤ Q * (1 + S.finish) →
        (∀ z ∈ ball (S.metric S.finish) x ((A + 1) / √Q),
          Q ≤ Global.scal (S.metric S.finish) z → Global.scal (S.metric S.finish) z ≤ K * Q →
          IsCanonicalAt (S.metric S.finish) ε C z) →
        (∀ z ∈ ball (S.metric S.finish) x ((A + 1) / √Q),
          IsNeckCentre (S.metric S.finish) (2 * ε) z → Q ≤ Global.scal (S.metric S.finish) z →
          ∀ Λ ≥ (1 : ℝ), Λ * Global.scal (S.metric S.finish) z ≤ K * Q →
          ∀ γ : ℝ → S.space.carrier, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1) → γ 0 = x → γ 1 = z →
            (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
              ⟨(S.metric S.finish).toRiemannianMetric⟩
             Manifold.pathELength (𝓡 3) γ 0 1) < ENNReal.ofReal ((A + 1) / √Q) →
            (∀ v ∈ Icc (0 : ℝ) 1, Global.scal (S.metric S.finish) (γ v) ≤
              Λ * Global.scal (S.metric S.finish) z) →
            ∀ w ∈ ball (S.metric S.finish) z (3 / √(Global.scal (S.metric S.finish) z)),
              H.ScalLEBack (S.finish - τ Λ / Global.scal (S.metric S.finish) z)
                (fun _ => 8 * Λ * Global.scal (S.metric S.finish) z) w) →
        ∀ w ∈ ball (S.metric S.finish) x (A / √Q), Global.scal (S.metric S.finish) w ≤ K * Q := by
  obtain ⟨ε₀, hε₀, hmain⟩ := Surgery.exists_scal_le_at_bounded_distance.{u}
  refine ⟨ε₀, hε₀, fun ε C A hε hεε hC τ hτ => ?_⟩
  have hτ' : ∀ Λ, 0 < min (τ Λ) 1 := fun Λ => lt_min (hτ Λ) one_pos
  choose B hB using fun Λ => exists_backwardFlow.{u} (L := 8 * max Λ 1)
    (by linarith [le_max_right Λ 1]) (hτ' Λ)
  obtain ⟨K, hK, δ, hδ, hbd⟩ :=
    hmain ε C A hε hεε hC (fun Λ => min (τ Λ) 1 / 2) (fun Λ => half_pos (hτ' Λ)) B
  have hK0 : 0 < K := one_pos.trans_le hK
  set ε' := δ / (16 * K) with hε'def
  have hε' : 0 < ε' := by positivity
  set E := Real.exp (3 + ε'⁻¹) with hE
  refine ⟨K, hK, max 2 (4 * E / δ),
    fun {P S H} h {x Q} hQ hx hΦ hcan hneck w hw => ?_⟩
  set g₀ := S.metric S.finish
  have hfin : 0 ≤ S.finish := h.isValid.start_nonneg.trans S.start_lt_finish.le
  have hΦ2 : 2 ≤ Q * (1 + S.finish) := (le_max_left _ _).trans hΦ
  -- the negative curvature allowed by pinching is small against `δ Q`
  have hEδ : E / (1 + S.finish) ≤ δ * Q / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have := (le_max_right (2 : ℝ) (4 * E / δ)).trans hΦ
    rw [div_le_iff₀ hδ] at this
    nlinarith
  obtain ⟨U, g, hxU, hcpt, hconn, hd, hfg⟩ := exists_comap_connectedComponent g₀ x
  obtain ⟨m, hm, hdist⟩ := exists_metricSpace g
  let _ : MetricSpace U := m.replaceTopology hm.symm
  have hball : ∀ y r, ball g y r = Metric.ball y r := ball_eq_metricBall hdist
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → S.space.carrier) := contMDiff_subtype_val
  have himage : ∀ y : U, ∀ r, ball g₀ (y : S.space.carrier) r = Subtype.val '' ball g y r :=
    Geometrisation.ball_eq_image_comap hsm Subtype.val_injective hd hfg
  have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hscal : ∀ y : U, Global.scal g₀ (y : S.space.carrier) = Global.scal g y := fun y =>
    (Global.scal_comp_eq (Φ := U.openPartialHomeomorphSubtypeCoe hne) hsm.contMDiffOn
      (fun z _ v w => (hfg z v w).symm) (mem_univ y)).symm
  have hin : ∀ (y : U) {r : ℝ}, dist (⟨x, hxU⟩ : U) y < r → (y : S.space.carrier) ∈ ball g₀ x r :=
    fun y r hy => by
      rw [himage ⟨x, hxU⟩, hball]
      exact mem_image_of_mem _ (Metric.mem_ball'.2 hy)
  rw [himage ⟨x, hxU⟩, hball] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  rw [hscal]
  refine hbd hdist hQ (by rwa [← hscal]) (fun e he p hp _ hR u v huv => ?_) (fun z hz hQz hzK => ?_)
    (fun z hzn hQz Λ hΛ hΛK γ hγ hγ0 hγ1 hlen hγR => ?_) y (Metric.mem_ball'.1 hy)
  · -- sectional curvature from pinching
    have hpinch : HamiltonIvey.IsPinched g S.finish := fun z => ?_
    · refine le_trans ?_ (hpinch.neg_le_sectionalCurvature_of_one_le hfin hε'
        (Q := (1 + S.finish)⁻¹) (inv_mul_cancel₀ (by linarith)).ge he (e.map_target hp) huv
        |>.trans_eq (by rw [e.right_inv hp]))
      refine neg_le_neg ?_
      rw [← div_eq_mul_inv]
      have h1 : ε' * max (Global.scal g (e.symm p)) 0 ≤ ε' * (K * Q) :=
        mul_le_mul_of_nonneg_left (max_le hR (by positivity)) hε'.le
      have h2 : ε' * (K * Q) = δ * Q / 16 := by rw [hε'def]; field_simp
      nlinarith [mul_pos hδ hQ]
    · obtain ⟨h1, h2⟩ := h.isValid.pinched S.finish (right_mem_Icc.2 S.start_lt_finish.le) z
      refine ⟨(hscal z) ▸ h1, fun v hv => ?_⟩
      have hdef : HamiltonIvey.defectAt g z v =
          HamiltonIvey.defectAt g₀ (z : S.space.carrier) (mfderiv (𝓡 3) (𝓡 3) Subtype.val z v) := by
        rw [HamiltonIvey.defectAt, HamiltonIvey.defectAt,
          ricciTensor_comp_eq (Φ := U.openPartialHomeomorphSubtypeCoe hne)
            hsm.contMDiffOn (fun z _ v w => (hfg z v w).symm) (mem_univ z), hfg, hscal]
        rfl
      rw [hdef, ← hscal]
      exact h2 _ fun h0 => hv (hd z (h0.trans (map_zero _).symm))
  · exact (hcan z (hin z hz) (hscal z ▸ hQz) (hscal z ▸ hzK)).comap hsm Subtype.val_injective
      hd hfg
  · -- flows backwards from the bounds along trajectories
    set R := Global.scal g z
    have hR : 0 < R := hQ.trans_le hQz
    have hsR : Global.scal g₀ (z : S.space.carrier) = R := hscal z
    have hzx : (z : S.space.carrier) ∈ ball g₀ x ((A + 1) / √Q) := by
      refine hin z ?_
      let _ : RiemannianBundle (fun x : U => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      have := (Manifold.riemannianEDist_le_pathELength (I := 𝓡 3) hγ hγ0 hγ1 zero_le_one).trans_lt
        hlen
      rw [hdist] at this
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
    have hRK : R ≤ K * Q := le_trans (le_mul_of_one_le_left hR.le hΛ) hΛK
    have hback := hneck z hzx (hzn.imp fun N hN => by
        obtain ⟨φ, hφ, p, hp, rfl⟩ := hN
        exact ⟨Subtype.val ∘ φ, hφ.comp_isometry hsm Subtype.val_injective hfg, p, hp, rfl⟩)
      (hsR.symm ▸ hQz) Λ hΛ
      (hsR.symm ▸ hΛK) (Subtype.val ∘ γ) ((hsm.of_le (by simp)).comp_contMDiffOn hγ)
      (by simp [hγ0]) (by simp [hγ1])
      (by rw [Geometrisation.pathELength_comap hsm hfg hγ]; exact hlen)
      (fun v hv => by rw [Function.comp_apply, hscal, hsR]; exact hγR v hv)
    rw [hsR] at hback
    set τ' := min (τ Λ) 1
    have hs : S.finish - τ Λ / R ≤ S.finish - τ' / R :=
      sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) hR.le) _
    have hs0 : 0 ≤ S.finish - τ' / R :=
      (hback z (mem_ball_self _ _ (by positivity))).isUnscathed.mono hs |>.nonneg h
    have hRt : 2 ≤ R * (1 + S.finish) :=
      hΦ2.trans (mul_le_mul_of_nonneg_right hQz (by linarith))
    have hτR : τ' / R ≤ (1 + S.finish) / 2 := by
      rw [div_le_div_iff₀ hR two_pos]
      nlinarith [min_le_right (τ Λ) 1]
    intro χ V hV hχ hinj hmaps
    have hχd : ∀ q ∈ V, MDifferentiableAt (𝓡 3) (𝓡 3) χ q := fun q hq =>
      (hχ.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)
    obtain ⟨G, hG, hG0, hb⟩ := hB Λ h (z := (z : S.space.carrier)) hR (by linarith)
      (by
        have : R * (τ' / R) = τ' := mul_div_cancel₀ _ hR.ne'
        nlinarith [min_le_right (τ Λ) 1])
      (fun q hq => ((hback q hq).mono_time hs).mono fun t _ => by rw [max_eq_left hΛ])
      (Subtype.val ∘ χ) V hV (hsm.comp_contMDiffOn hχ)
      (fun q hq => by
        rw [mfderiv_comp q (hsm.mdifferentiableAt (by simp)) (hχd q hq)]
        exact (hd _).comp (hinj q hq))
      (fun q hq => by
        rw [himage z, hball]
        exact mem_image_of_mem _ (hmaps hq))
    refine ⟨G, hG, fun q hq => (hG0 q hq).trans ?_,
      fun t ht q hq => ⟨?_, fun m => (hb t ht q hq).1 m⟩⟩
    · exact pullback_comp_of_isometry hfg (hsm.mdifferentiableAt (by simp)) (hχd q hq)
    · rw [div_mul_cancel₀ _ hR.ne']
      refine (hb t ht q hq).2 ε' hε' _ ?_
      have h1 : ε' * (8 * max Λ 1 * R) ≤ δ * Q / 2 := by
        rw [max_eq_left hΛ]
        refine (mul_le_mul_of_nonneg_left (show 8 * Λ * R ≤ 8 * (K * Q) by linarith) hε'.le).trans
          (le_of_eq ?_)
        rw [hε'def]
        field_simp
        ring
      have h2 : E / (1 + (S.finish - τ' / R)) ≤ δ * Q / 2 := by
        rw [div_le_iff₀ (by linarith)]
        rw [div_le_iff₀ (by linarith)] at hEδ
        nlinarith [mul_pos hδ hQ]
      linarith

end History

end Riemannian.Surgery
