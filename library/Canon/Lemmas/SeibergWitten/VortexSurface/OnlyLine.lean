/-
Rigid solutions for moving one-forms that are the only ones near a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearLineEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLabels

/-!
# The only solution near a curve

If trajectories between two labels follow curves, then the limits of solutions for small changes of
the equations do so, too. So a rigid solution is the only one in a region, if it is the only one
that follows its curve.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.isOnlyIn_of_followsCurves`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

section Energy

variable {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z v : ℝ → MonopoleFloer.Field D.Slice} (h : D.IsRigidLine w S b η x y z)
  {α : ℝ → D.Slice → Fin 3 → ℝ} (hα : IsSmoothFunctionFamily α) (hαS : ∀ t, S ≤ |t| → α t = 0)
  (hw : ∀ t y k, deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y)
include hα hαS hw

/-- The drop of the functional along a solution is its energy, up to the flux of its curvature. -/
private theorem IsRigidLine.drop_eq
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v) {T : ℝ} (hT : S ≤ T) :
    h.drop (v (-T)) (v T) = (∫ t in -T..T, fieldInner D.frame (timeDeriv 1 v t) (timeDeriv 1 v t)) +
      (h.drop 0 0 + (curvatureFlux D.isLocalFrameOn D.field α 0 -
        curvatureFlux D.isLocalFrameOn D.field α v) / 4) := by
  have h0 : IsSmoothFamily (0 : ℝ → MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have hz := h.isMovingLine.smooth
  have h1 := h.fall_sub_fall hv.1 hα hw hT
  have h2 := h.fall_sub_fall h0 hα hw hT
  rw [intervalIntegral_sub_starCurvature hα hαS hv.1 hz hT, fall_of_isFlowOn hv] at h1
  rw [intervalIntegral_sub_starCurvature hα hαS h0 hz hT] at h2
  have h3 : D.fall w 0 (-T) T = 0 := by simp [fall, timeDeriv, fieldInner]
  simp only [Pi.zero_apply] at h2
  linarith

/-- The energy of a solution, compared with that of the rigid one: the difference is at most the
flux of the curvature, if the functional falls no more. -/
private theorem IsRigidLine.integral_le_of_drop_le {E₀ R : ℝ}
    (hz : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E₀) (hS : 0 ≤ S)
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
    (hvz : curvatureFlux D.isLocalFrameOn D.field α v -
      curvatureFlux D.isLocalFrameOn D.field α z ≤ R)
    (hd : ∀ T ≥ S, h.drop (v (-T)) (v T) ≤ h.drop x y) :
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ 4 * E₀ + R) ∧
      4 * (h.drop x y - h.drop (v (-S)) (v S)) ≤ 4 * E₀ + R := by
  have he := D.isLocalFrameOn
  have hz' : IsFlowOn he D.field (fun t _ => (w t, 0)) univ z :=
    ⟨h.isMovingLine.smooth, fun t _ => h.isMovingLine.flow t⟩
  have hzs := isSmoothField_slice hz'.1
  have hx := h.isNondegenerate_left.1.smooth
  have hy := h.isNondegenerate_right.1.smooth
  have hc {v : ℝ → MonopoleFloer.Field D.Slice} (hv : IsSmoothFamily v) (a b : ℝ) :
      IntervalIntegrable (fun t => fieldInner D.frame (timeDeriv 1 v t) (timeDeriv 1 v t)) volume
        a b :=
    (contDiff_fieldInner he (MonopoleFloer.isSmoothFamily_timeDeriv hv 1)
      (MonopoleFloer.isSmoothFamily_timeDeriv hv 1)).continuous.intervalIntegrable _ _
  have hc' {v : ℝ → MonopoleFloer.Field D.Slice} (hv : IsSmoothFamily v) (a b : ℝ) :
      IntervalIntegrable (fun t => fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2) volume a b :=
    (MonopoleFloer.continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hv 1)
      0).intervalIntegrable _ _
  -- the drop between the ends of the rigid solution
  have h1 : h.drop x y ≤ E₀ + (h.drop 0 0 + (curvatureFlux he D.field α 0 -
      curvatureFlux he D.field α z) / 4) := by
    refine le_of_tendsto (h.tendsto_drop (l := atTop) (fun T : ℝ => ⟨hzs (-T), hzs T⟩) hx hy
      (fun k => ((tendsToField_iff he hzs hx).1 h.isMovingLine.tendsto_atBot k).comp
        tendsto_neg_atTop_atBot) ((tendsToField_iff he hzs hy).1 h.tendsto_atTop)) ?_
    filter_upwards [eventually_ge_atTop S] with T hT
    rw [h.drop_eq hα hαS hw hz' hT]
    refine add_le_add_left ((intervalIntegral.integral_mono_on (by linarith) (hc hz'.1 _ _)
      (hc' hz'.1 _ _) fun t _ => ?_).trans (hz (-T) T (by linarith))) _
    have h3 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz'.1 1) t
    exact (le_abs_self _).trans ((abs_fieldInner_le he h3 h3).trans_eq (sq _).symm)
  refine ⟨fun a b hab => ?_, ?_⟩
  · set T := max S (max |a| |b|)
    have hT : S ≤ T := le_max_left _ _
    have ha : -T ≤ a := neg_le.1 ((neg_le_abs a).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hb : b ≤ T := (le_abs_self b).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 := hd T hT
    rw [h.drop_eq hα hαS hw hv hT] at h2
    refine (intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ fun _ => sq_nonneg _)
      (hc' hv.1 _ _)).trans ((intervalIntegral.integral_mono_on (by linarith) (hc' hv.1 _ _)
        ((hc hv.1 _ _).const_mul 4) fun t _ => fieldNorm_zero_sq_le_fieldInner he
          (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hv.1 1) t)).trans ?_)
    rw [intervalIntegral.integral_const_mul]
    linarith
  · have h2 : 0 ≤ ∫ t in -S..S, fieldInner D.frame (timeDeriv 1 v t) (timeDeriv 1 v t) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t _ => ?_
      have h3 := fieldNorm_zero_sq_le_fieldInner he
        (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hv.1 1) t)
      linarith [sq_nonneg (fieldNorm D.frame 0 (timeDeriv 1 v t))]
    rw [h.drop_eq hα hαS hw hv le_rfl]
    linarith

end Energy

/-- A path of functions has no velocity at times after which, or before which, it is constant. -/
private theorem deriv_eq_zero_of_const {ξ : ℝ → D.Slice → Fin 3 → ℝ} (hξ : IsSmoothFunctionFamily ξ)
    {S : ℝ} (hξ0 : ∀ t, t ≤ -S → ξ t = ξ (-S)) (hξ1 : ∀ t, S ≤ t → ξ t = ξ S) {t : ℝ}
    (ht : S ≤ |t|) : (fun y => deriv (fun t => ξ t y) t) = 0 := by
  refine funext fun y => ?_
  have h1 := (hξ.differentiableAt y t).hasDerivAt
  rcases le_abs.1 ht with ht | ht
  · exact (uniqueDiffWithinAt_Ici t).eq_deriv _ h1.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici t) (ξ S y)).congr (fun s hs => by
        rw [hξ1 s (ht.trans hs)]) (by rw [hξ1 t ht]))
  · exact (uniqueDiffWithinAt_Iic t).eq_deriv _ h1.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Iic t) (ξ (-S) y)).congr (fun s hs => by
        rw [hξ0 s (le_trans hs (by linarith))]) (by rw [hξ0 t (by linarith)]))

variable {Λ κ Q : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}

/-- **The only solution in a region.** The trajectories between the labels `l 0` and `l 1` follow
curves, and only one of them follows the curve `c q` with the same clocks as `z`. Then `z` is the
only limit of solutions for small changes in a region about this curve. -/
theorem IsRigidLine.isOnlyIn_of_followsCurves
    (hgl : ∀ g ∈ gaugeGroup D.Slice, ∀ m, ∀ x ∈ lab m, IsSmoothField x → ∀ k l, D.HasDegree x k →
      D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l →
        gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + l - k⟩)
    (hlab : IsLabelling D.isLocalFrameOn D.field lab) {l : Fin 2 → GradedLabel A}
    (hd : (l 0).degree = (l 1).degree + 1) {ξ : ℝ → D.Slice → Fin 3 → ℝ}
    (hξ : IsSmoothFunctionFamily ξ) {S : ℝ} (hS : 0 ≤ S)
    (hξ0 : ∀ t, t ≤ -S → ξ t = ξ (-S)) (hξ1 : ∀ t, S ≤ t → ξ t = ξ S) {m : ℕ} {b : Fin m → ℝ → ℝ}
    {η' : Fin m → D.Slice → Fin 3 → ℝ} {x' y' : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (h : D.IsRigidLine (fun t => exactForm D.isLocalFrameOn (ξ t)) S b η' x' y' z)
    (hx : x' ∈ lab (l 0)) (hy : y' ∈ lab (l 1)) {E₀ R E : ℝ}
    (hz : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E₀)
    (hE : 4 * E₀ + R < E) (hR : 0 ≤ R)
    (hK : ∀ s ∈ ({-S, S} : Set ℝ), KeepsLabels D.isLocalFrameOn D.field lab
      (fun (_ : Unit) _ => (exactForm D.isLocalFrameOn (ξ s), 0)) (fun _ => 1) 0 0 E)
    {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
    {V : Set ((κ → ℝ) × (κ → ℝ))}
    (hf : D.FollowsCurves lab l (D.curvatureMeans ρ η) x c V
      (fun v => (D.velocityFlux ξ v - D.velocityFlux ξ z) ^ 2 - R ^ 2) E
        fun t => exactPerturbation D.isLocalFrameOn (ξ t))
    -- the place at the time zero
    {J : Finset κ} {r : ℝ} {q : Q} {V' : Set ((κ → ℝ) × (κ → ℝ))}
    (hV : ∀ T : ℝ → κ → ℝ, ∑ j ∈ J, (T 0 j - c q 0 j) ^ 2 ≤ r → (∀ i, ∃ τ, (x i, T τ) ∉ V) ∧
      ∀ q' σ, (∀ τ, (c q' τ, T (σ + τ)) ∈ V) → ∀ τ, (c q τ, T τ) ∈ V')
    -- the only solution that follows the curve
    (h1 : ∀ v, IsFlowOn D.isLocalFrameOn D.field
        (fun t _ => (exactForm D.isLocalFrameOn (ξ t), 0)) univ v →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) →
      (∀ᶠ t in atBot, v t ∈ lab (l 0)) → (∀ᶠ t in atTop, v t ∈ lab (l 1)) →
      (∀ i, curvatureMean D.isLocalFrameOn D.field (b i) (η' i) v =
        curvatureMean D.isLocalFrameOn D.field (b i) (η' i) z) →
      (∀ τ, (c q τ, D.curvatureMeans ρ η fun t => v (t + τ)) ∈ V') →
        ∃ γ ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field γ (v t) = z t)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q' : TameFamily D.isLocalFrameOn D.field H) :
    h.IsOnlyIn Q' fun v => max (∑ j ∈ J, (D.curvatureMeans ρ η v j - c q 0 j) ^ 2 - r)
      ((D.velocityFlux ξ v - D.velocityFlux ξ z) ^ 2 - R ^ 2) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  intro v hv hvb hB hdrop ⟨ε, θ, x₁, y₁, z₁, hz₁, g, hg, hlim⟩
  obtain ⟨hB1, hB2⟩ := max_le_iff.1 hB
  have hflux := (abs_le_of_sq_le_sq' (sub_nonpos.1 hB2) hR).2
  obtain ⟨hvE, hvd⟩ := h.integral_le_of_drop_le hξ.deriv
    (fun t ht => deriv_eq_zero_of_const hξ hξ0 hξ1 ht) (fun t y k =>
      (SeibergWitten.LargeField.deriv_frameCurl hξ k t y).trans (congrArg
        (fun f => frameCurl he f k y) (funext₂ fun i y =>
          (hasDerivAt_pi.1 (hξ.differentiableAt y t).hasDerivAt i).deriv))) hz hS hv hflux hdrop
  -- the labels of the limit
  obtain ⟨k, hk, ⟨l', hl', hbot⟩, htop⟩ := h.exists_gaugeField_mem hgl hz₁ hlab hg hv hlim
    (hvd.trans_lt hE) hK hx hy
  have hv' : IsFlowOn he D.field (fun t _ => (exactForm he (ξ t), 0)) univ
      fun t => gaugeField he D.field k (v t) :=
    hv.gaugeField hu hu0 hk fun t _ x hx => apply_gaugeField_of_isTame (h.isTame t) hu0 hn hk hx
  have hvE' (a b : ℝ) (hab : a ≤ b) : ∫ t in a..b, fieldNorm D.frame 0
      (timeDeriv 1 (fun t => gaugeField he D.field k (v t)) t) ^ 2 ≤ E := by
    simp only [timeDeriv_gaugeField he _ hv.1, fieldNorm_zero_turnField hu0 hk]
    exact (hvE a b hab).trans hE.le
  have hmean (b : ℝ → ℝ) (η : D.Slice → Fin 3 → ℝ) :=
    curvatureMean_gaugeField (he := he) hu hu0 hk b η hv.1
  have hB' : (D.velocityFlux ξ (fun t => gaugeField he D.field k (v t)) - D.velocityFlux ξ z) ^ 2 -
      R ^ 2 ≤ 0 := by
    simp only [velocityFlux, curvatureFlux, SeibergWitten.LargeField.starCurvature_gaugeField hn
      (fun y => SeibergWitten.dotProduct_direction_self he D.field (hu0 y)) hk
        (isSmoothField_slice hv.1 _)]
    exact hB2
  obtain ⟨m', hm', htop'⟩ := hf.exists_le hv' hvE' hB' hl' hbot
  have hm := htop m' htop'
  have hl (p : GradedLabel A) (h0 : p ≤ l 0) (h1 : l 1 ≤ p) : ∃ i, l i = p := by
    rcases h0 with rfl | h0
    · exact ⟨0, rfl⟩
    rcases h1 with h1 | h1
    · exact ⟨1, h1⟩
    · omega
  obtain ⟨i, rfl⟩ := hl l' hl' (hm.trans hm')
  obtain ⟨j, rfl⟩ := hl m' (hm'.trans hl') hm
  obtain ⟨hV0, hV1⟩ := hV (fun τ => D.curvatureMeans ρ η fun t =>
    gaugeField he D.field k (v (t + τ))) (by simpa [curvatureMeans, hmean] using hB1)
  obtain ⟨-, ⟨-, h2⟩ | ⟨rfl, rfl, q', σ, h2⟩⟩ := hf.follows hv' hvE' hB' hbot htop'
  · obtain ⟨τ, hτ⟩ := hV0 i
    exact (hτ (h2 τ)).elim
  · obtain ⟨γ, hγ, h3⟩ := h1 _ hv' hvE' hbot htop' (fun i => (hmean _ _).trans (hvb i))
      (hV1 q' σ h2)
    exact ⟨_, mul_mem_gaugeGroup hk hγ, fun t =>
      (gaugeField_gaugeField hu0 hγ hk (v t)).symm.trans (h3 t)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
