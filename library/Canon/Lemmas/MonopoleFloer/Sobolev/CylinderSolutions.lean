/-
Solutions of the monopole equations of Sobolev class on the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Slices
import Canon.Lemmas.MonopoleFloer.Sobolev.GaugeRegularity
import Canon.Lemmas.MonopoleFloer.Sobolev.SliceLimits
import Canon.Lemmas.MonopoleFloer.Sobolev.SmoothLimits

/-!
# Solutions of Sobolev class

The configurations on the cylinder `ℝ × Y` may be taken of class `L²_k` on compact sets.  They are
limits of smooth ones, and the equations extend to them by continuity.  For `k ≥ 4` a solution is
smooth after a gauge transformation.

## Main definition

* `MonopoleFloer.IsSobolevMonopole he u q k P`: the solutions of class `L²_k`.

## Main results

* `MonopoleFloer.tendsto_residual`: the equations hold in the slices.
* `MonopoleFloer.IsSobolevMonopole.exists_phase`: the gauge transformation.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory UniformSpace Module Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction contMDiff_direction)
open SpectralFlow (SolvableOperator)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_zero)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- The configuration `P` on the cylinder, blown up without a norm, solves the perturbed monopole
equations and is of class `L²_k` on compact sets.  It is the limit in `L²_k` on compact sets of
smooth configurations, along which the left side of the equations tends to zero in `L²` on compact
sets.  For `k ≥ 3` functions of class `L²_k` are continuous, and the limit is one at each point. -/
structure IsSobolevMonopole {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (k : ℕ) (P : CylinderField Y) :
    Prop where
  scale_nonneg : 0 ≤ P.scale
  exists_ne_zero : ∃ t, (P.fields t).2 ≠ 0
  exists_seq : ∃ (c : ℕ → ℝ → Y → ℝ) (z : ℕ → ℝ → Field Y),
    IsSobolevCauchy (cylinderFrame e) k (fun n => slabField (c n) (z n)) ∧
      (∀ p, Tendsto (fun n => slabField (c n) (z n) p) atTop (𝓝 (slabField P.time P.fields p))) ∧
      ∀ K : Set (ℝ × Y), IsCompact K → Tendsto (fun n => eLpNorm (cylinderField fun t =>
        gaugeVelocity he u (c n) (z n) t + rayGradient he u q P.scale (z n t)) 2
          ((frameVolume (cylinderFrame e)).restrict K)) atTop (𝓝 0)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

omit [T2Space Y] in
/-- Joint limits of sections which tend to zero in square mean are zero. -/
theorem eq_zero_of_tendsto_lintegral {ρ : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    {x : Completion (FrameFields e.isFrame SpinorPair)} {m : ℕ} {t : ℝ}
    (h : Tendsto (fun p : ℕ × ℝ => hT.embed m (ρ p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 x))
    (h0 : Tendsto (fun n => ∫⁻ s in Icc (t - 1) (t + 1), ENNReal.ofReal (‖ρ n s‖ ^ 2)) atTop
      (𝓝 0)) : x = 0 := by
  refine hT.injective_inclusion_pow m (Eq.trans (norm_eq_zero.1 ?_) (map_zero _).symm)
  by_contra hx
  have hδ : 0 < ‖(hT.inclusion ^ m) x‖ / 2 := half_pos ((norm_nonneg _).lt_of_ne' hx)
  set δ := ‖(hT.inclusion ^ m) x‖ / 2
  have h1 : Tendsto (fun p : ℕ × ℝ => ‖ρ p.1 p.2‖) (atTop ×ˢ 𝓝 t) (𝓝 (2 * δ)) := by
    have h2 := (((hT.inclusion ^ m).continuous.tendsto x).comp h).norm
    simp only [Function.comp_def, FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self,
      Completion.norm_coe] at h2
    rwa [mul_div_cancel₀ _ (two_ne_zero)]
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1
    (h1.eventually_const_lt (show δ < 2 * δ by linarith))
  obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hB
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  have h2 : 0 < ENNReal.ofReal (δ ^ 2) * volume (Icc (t - min r 1) (t + min r 1)) := by
    rw [Real.volume_Icc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨n, hn1, hn2⟩ := ((h0.eventually_lt_const h2).and hA).exists
  refine hn1.not_ge ((setLIntegral_const _ _).symm.trans_le ((setLIntegral_mono' measurableSet_Icc
    fun s hs => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le (hAB hn2 (hrB ?_)).le 2)).trans
      (lintegral_mono_set (Icc_subset_Icc ?_ ?_))))
  · rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hs.1, min_le_left r 1], by linarith [hs.2, min_le_left r 1]⟩
  · linarith [min_le_right r 1]
  · linarith [min_le_right r 1]

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The left sides of the equations converge in the second order, for a Cauchy sequence in `L²_4`.
So they tend to zero there if they do in square mean. -/
theorem tendsto_residual {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {s : ℝ}
    {c : ℕ → ℝ → Y → ℝ} {z : ℕ → ℝ → Field Y} {v ρ : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n t, ⇑(v n t) = extendedSection (fun y => c n t y / 2, z n t))
    (h : IsSobolevCauchy (cylinderFrame e.toFun) 4 fun n (p : ℝ × Y) => v n p.1 p.2)
    (hρ : ∀ n t, ⇑(ρ n t) = extendedSection
      (0, gaugeVelocity e.isFrame u (c n) (z n) t + rayGradient e.isFrame u q s (z n t))) {t : ℝ}
    (h0 : Tendsto (fun n => ∫⁻ r in Icc (t - 1) (t + 1), ENNReal.ofReal (‖ρ n r‖ ^ 2)) atTop
      (𝓝 0)) : Tendsto (fun p : ℕ × ℝ => hT.embed 2 (ρ p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have he := isLocalFrameOn_cylinderFrame e.isFrame
  have hvs (n : ℕ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v n t) := h.contMDiff n
  let v' (n : ℕ) (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv (hvs n)) t)
  have h' : IsSobolevCauchy (cylinderFrame e.toFun) 3 fun n (p : ℝ × Y) => v' n p.1 p.2 := by
    have h1 := h.frameDeriv he 0
    have h2 (n : ℕ) : frameDeriv (cylinderFrame e.toFun) 0 (fun p : ℝ × Y => v n p.1 p.2) =
        fun p => v' n p.1 p.2 := funext fun p =>
      frameDeriv_cylinderFrame_zero ((hvs n).mdifferentiableAt (by simp))
    simpa only [h2] using h1
  obtain ⟨x, hx, hxv⟩ := h.exists_tendsto_embed hj (m := 3)
  obtain ⟨x', hx', hxv'⟩ := h'.exists_tendsto_embed hj (m := 2)
  obtain ⟨N, hN, hNG⟩ := exists_rayTerm hu hu0 (hT := hT) hq s
  choose G hG hNG using hNG
  -- the sections of the velocities and the values of the vector field
  obtain ⟨y, hy⟩ : ∃ y, Tendsto (fun p : ℕ × ℝ => hT.embed 2 (v' p.1 p.2 + G (v p.1 p.2)))
      (atTop ×ˢ 𝓝 t) (𝓝 y) := by
    have hι := hT.isScaleBounded_id (Nat.le_succ 2)
    have hτ := hT.isScaleBounded_self 2
    have h1 : Continuous fun x => N 0 (SolvableOperator.scaleMap hι x) -
        SolvableOperator.scaleMap hτ x :=
      ((hN 0).continuous.comp (SolvableOperator.scaleMap hι).continuous).sub
        (SolvableOperator.scaleMap hτ).continuous
    refine ⟨_, ((hxv' t).add ((h1.tendsto _).comp (hxv t))).congr fun p => ?_⟩
    rw [Function.comp_apply, SolvableOperator.scaleMap_embed, SolvableOperator.scaleMap_embed,
      LinearMap.id_apply, map_add]
    exact congrArg _ (sub_eq_of_eq_add ((hNG _ 0).trans (map_add _ _ _)))
  have h1 (n : ℕ) (t : ℝ) :
      ρ n t = v' n t + G (v n t) - extendedFunction e (v' n t + G (v n t)) := by
    have h3 := isSmoothFamily_extendedSection_iff.1 ((funext (hv n)) ▸ hvs n)
    have h4 : ⇑(v' n t) = extendedSection (fun y => deriv (fun s => c n s y / 2) t,
        timeDeriv 1 (z n) t) := funext fun y => by
      have h6 := hasDerivAt_timeDeriv h3.2 t y
      have h7 : DifferentiableAt ℝ (fun s => c n s y / 2) t :=
        (h3.1.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t
      have h8 := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ]
        SpinorPair).hasFDerivAt.comp_hasDerivAt t (h7.hasDerivAt.prodMk (h6.1.prodMk h6.2))
      refine Eq.trans ?_ h8.deriv
      exact congrArg (deriv · t) (funext fun s => by rw [hv, extendedSection_eq]; rfl)
    have h5 : ⇑(v' n t + G (v n t)) = extendedSection ((fun y => deriv (fun s => c n s y / 2) t,
        timeDeriv 1 (z n) t) + rayField e.isFrame u q s (fun y => c n t y / 2, z n t)) := by
      rw [FrameFields.coe_add, h4, hG, hv, LinearEquiv.symm_apply_apply, map_add]
    refine FrameFields.ext' ?_
    rw [FrameFields.coe_sub, coe_extendedFunction h5, h5, hρ, ← map_sub]
    refine congrArg extendedSection (Prod.ext (sub_self _).symm ?_)
    simp only [gaugeVelocity, rayField, Prod.snd_sub, Prod.snd_add, sub_zero]
    abel
  have hσ := isScaleBounded_extendedFunction hj 2
  have h2 : Tendsto (fun p : ℕ × ℝ => hT.embed 2 (ρ p.1 p.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (y - SolvableOperator.scaleMap hσ y)) := by
    refine (hy.sub (((SolvableOperator.scaleMap hσ).continuous.tendsto _).comp hy)).congr
      fun p => ?_
    rw [Function.comp_apply, SolvableOperator.scaleMap_embed, h1, map_sub]
  rwa [eq_zero_of_tendsto_lintegral h2 h0] at h2

omit [ConnectedSpace Y] hu hu0 in
/-- The norm of a section in square mean is that of its fields on the cylinder, up to a factor. -/
theorem exists_lintegral_le_eLpNorm (hj : IsJetScale hT) (a : ℝ) : ∃ C : ℝ≥0,
    ∀ (x : ℝ → Field Y) (ρ : ℝ → FrameFields e.isFrame SpinorPair), IsSmoothFamily x →
      (∀ t, ⇑(ρ t) = extendedSection (0, x t)) →
        ∫⁻ t in Icc (a - 1) (a + 1), ENNReal.ofReal (‖ρ t‖ ^ 2) ≤ C * eLpNorm (cylinderField x) 2
          ((frameVolume (cylinderFrame e.toFun)).restrict (Icc (a - 1) (a + 1) ×ˢ univ)) ^ 2 := by
  obtain ⟨A, hA⟩ := hj.exists_norm_embed_le 0
  obtain ⟨C, hC⟩ := exists_lintegral_jetNorm_sq_le e SpinorPair 0
  let L : (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair :=
    (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L .inr ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])
  obtain ⟨B, hB⟩ := exists_sobolevSize_apply_le (isLocalFrameOn_cylinderFrame e.isFrame)
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (a - 1) (a + 1) ×ˢ (univ : Set Y)))
    (contMDiff_const (c := L)) 0
  refine ⟨(A ^ 2).toNNReal * (C * B ^ 2), fun x ρ hx hρ => ?_⟩
  have h1 : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(ρ t) := by
    simp only [hρ]
    exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hx⟩
  have h2 : (fun p : ℝ × Y => ρ p.1 p.2) = fun p => L (cylinderField x p) := funext fun p => by
    rw [hρ, extendedSection_eq]
    rfl
  have h3 := hC (a - 1) (a + 1) _ h1
  rw [h2] at h3
  have h4 (t : ℝ) : ENNReal.ofReal (‖ρ t‖ ^ 2) ≤ ENNReal.ofReal (A ^ 2) *
      ENNReal.ofReal (FarTopology.InstantonClosed.jetNorm e.toFun 0 ⇑(ρ t) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg A), ← mul_pow, ← Completion.norm_coe]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hA (ρ t)) 2)
  refine (lintegral_mono h4).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  push_cast
  rw [mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul_right (h3.trans (mul_le_mul_right (pow_le_pow_left'
    (hB _ (contMDiff_cylinderField hx)) 2) _)) _

/-- **Solutions of Sobolev class are smooth up to gauge**, for an oriented frame. -/
theorem IsSobolevMonopole.exists_phase {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {k : ℕ}
    (hk : 4 ≤ k) {P : CylinderField Y} (h : IsSobolevMonopole e.isFrame u q k P) :
    ∃ θ : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × Y => θ p.1 p.2) ∧
      IsCylinderMonopole e.isFrame u q (P.gauge e.isFrame u
        (fun t y => Complex.exp (θ t y * Complex.I)) 1) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have he := isLocalFrameOn_cylinderFrame e.isFrame
  obtain ⟨κ, hκ⟩ := exists_isExactPart (hT := hT) hu hu0
  obtain ⟨c, z, h1, h2, h3⟩ := h.exists_seq
  have hc (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2 :=
    pairToTime.contMDiff.comp (h1.contMDiff n)
  have hz (n : ℕ) : IsSmoothFamily (z n) := by
    have h4 := pairToField.contMDiff.comp (h1.contMDiff n)
    exact ⟨(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp h4,
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp h4⟩
  have hR (n : ℕ) : IsSmoothFamily fun t => gaugeVelocity e.isFrame u (c n) (z n) t +
      rayGradient e.isFrame u q P.scale (z n t) := by
    have h5 := isSmoothFamily_gaugeVelocity e.isFrame hn (hc n) (hz n)
    have h6 := (isSmoothMap_gradient hn hq.smooth (he := e.isFrame)).isSmoothFamily_apply
      (z := fun t => ((z n t).1, P.scale • (z n t).2)) ⟨(hz n).1,
        (P.scale • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hz n).2⟩
    exact isSmoothFamily_add h5 ⟨h6.1, contMDiff_spinorGradient_family hu hu0 hq (hz n)
      (contDiff_const (c := P.scale))⟩
  -- the sections of the slices
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ → FrameFields e.isFrame SpinorPair,
      ∀ n t, ⇑(v n t) = extendedSection (fun y => c n t y / 2, z n t) :=
    ⟨fun n t => .mk e.isFrame _ (contMDiff_extendedSection
      ⟨(contMDiff_slice (hc n) t).div_const 2, isSmoothField_slice (hz n) t⟩), fun _ _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ → FrameFields e.isFrame SpinorPair,
      ∀ n t, ⇑(p n t) = extendedSection (0, z n t) :=
    ⟨fun n t => pairSection e.isFrame (isSmoothField_slice (hz n) t), fun _ _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ → FrameFields e.isFrame SpinorPair, ∀ n t, ⇑(ρ n t) =
      extendedSection (0, gaugeVelocity e.isFrame u (c n) (z n) t +
        rayGradient e.isFrame u q P.scale (z n t)) :=
    ⟨fun n t => pairSection e.isFrame (isSmoothField_slice (hR n) t), fun _ _ => rfl⟩
  have h4 : IsSobolevCauchy (cylinderFrame e.toFun) 4 fun n (p : ℝ × Y) => v n p.1 p.2 := by
    have h5 (n : ℕ) (p : ℝ × Y) : v n p.1 p.2 =
        ((extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
          (((1 / 2 : ℝ) • pairToTime).prod pairToField)) (slabField (c n) (z n) p) := by
      rw [hv, extendedSection_eq]
      exact congrArg extendedValue (Prod.ext (by ring : c n p.1 p.2 / 2 = 1 / 2 * c n p.1 p.2) rfl)
    simp only [h5]
    exact (h1.mono hk).clm_comp he _
  obtain ⟨x, hx, hxv⟩ := (h4.mono (by norm_num : 3 ≤ 4)).exists_tendsto_embed hj (m := 2)
  have hc₀ : TendstoLocallyUniformly (fun n (p : ℝ × Y) => c n p.1 p.2) (fun p => P.time p.1 p.2)
      atTop := by
    obtain ⟨L, -, hL⟩ := exists_valueMap hj
    let A : SpinorPair →L[ℝ] ℝ := (2 : ℝ) • .fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
    have h5 := (A.uniformContinuous.comp_tendstoLocallyUniformly (hL hx hxv)).congr
      (G := fun n (p : ℝ × Y) => c n p.1 p.2) fun n p => by
        have h6 := extendedValue.symm_apply_apply
          (c n p.1 p.2 / 2, (z n p.1).1 p.2, (z n p.1).2 p.2)
        simp only [A, Function.comp_apply, hv, extendedSection_eq]
        exact (congrArg (fun w : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] => 2 * w.1) h6).trans
          (mul_div_cancel₀ _ two_ne_zero)
    refine h5.congr_right fun p => tendsto_nhds_unique ?_
      ((pairToTime.continuous.tendsto _).comp (h2 p))
    exact (tendstoLocallyUniformlyOn_univ.2 h5).tendsto_at (mem_univ p)
  have hz₀ (t : ℝ) (y : Y) : Tendsto (fun n => ((z n t).1 y, (z n t).2 y)) atTop
      (𝓝 ((P.fields t).1 y, (P.fields t).2 y)) :=
    (pairToField.continuous.tendsto _).comp (h2 (t, y))
  obtain ⟨y, hy, hpy⟩ : ∃ y : ℝ → Completion (FrameFields e.isFrame SpinorPair), Continuous y ∧
      ∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (p k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 (y t)) := by
    have hσ := isScaleBounded_extendedFunction hj 2
    have h5 : Continuous fun x => x - SolvableOperator.scaleMap hσ x :=
      continuous_id.sub (SolvableOperator.scaleMap hσ).continuous
    refine ⟨_, h5.comp hx, fun t => ((h5.tendsto _).comp (hxv t)).congr fun k => ?_⟩
    have h6 : p k.1 k.2 = v k.1 k.2 - extendedFunction e (v k.1 k.2) := FrameFields.ext' (by
      rw [FrameFields.coe_sub, coe_extendedFunction (hv k.1 k.2), hv, hp, ← map_sub]
      exact congrArg extendedSection (Prod.ext (sub_self _).symm (sub_zero _).symm))
    rw [Function.comp_apply, SolvableOperator.scaleMap_embed, h6, map_sub]
  have hρ0 (t : ℝ) : Tendsto (fun k : ℕ × ℝ => hT.embed 2 (ρ k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
    obtain ⟨C, hC⟩ := exists_lintegral_le_eLpNorm hj t
    have h5 := ENNReal.Tendsto.const_mul ((ENNReal.continuous_pow 2).tendsto _ |>.comp
      (h3 (Icc (t - 1) (t + 1) ×ˢ univ) (isCompact_Icc.prod isCompact_univ)))
        (.inr (ENNReal.coe_ne_top (r := C)))
    refine tendsto_residual hu hu0 hq hv h4 hρ (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using h5) (fun _ => zero_le) fun n => hC _ _ (hR n) (hρ n))
  obtain ⟨θ, hθ, -, hP⟩ := hκ.exists_isCylinderMonopole hu hu0 hq h.scale_nonneg hc hc₀ hz hz₀
    h.exists_ne_zero hp hρ hy hpy hρ0
  exact ⟨θ, hθ, hP⟩

end MonopoleFloer
