/-
The equation on the blow-up for triples which move against the gradient.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombDerivative
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.Limits.Below

/-!
# Triples which move against the gradient

Triples in Coulomb gauge, which move against the vector field at some time, record points of the
blow-up which do so there, after gauge transformations which depend on the time.

## Main results

* `MonopoleFloer.tangentTimeDeriv_pairPoint`: the velocity of the points which pairs record.
* `MonopoleFloer.tangentTimeDeriv_pairPoint_gaugeField`: **the equation on the blow-up**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (contMDiff_direction direction_sq_add_sq_add_sq norm_spinorSMul spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The velocity of the points which a smooth path of pairs records. -/
theorem tangentTimeDeriv_pairPoint {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {z : ℝ → Field Y}
    (hz : IsSmoothFamily z) (h0 : ∀ t, (z t).2 ≠ 0) {t : ℝ} {v : Tangent Y} (hv : Continuous v.2.2)
    (hv0 : ∫ y, ⟪(pairPoint e (z t)).spinor y, v.2.2 y⟫ ∂frameVolume e = 0)
    (h : timeDeriv 1 z t = pushTangent (blowUp e (z t)) v) :
    tangentTimeDeriv (coordinates fun t => pairPoint e (z t)) t = v := by
  have h1 := isConfiguration_blowUp he (isSmoothField_slice hz t) (h0 t)
  have h2 := tangentTimeDeriv_blowUp he hz h0 t
  rw [h, liftTangent_pushTangent he h1.1 h1.2.ne' hv hv0] at h2
  rw [← h2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact (((isSmoothTangentPath_blowUp he hz h0).2.differentiable (by simp) t).hasDerivAt.sub_const
    1).deriv

variable [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The equation on the blow-up** for triples which move against the gradient in Coulomb gauge at
the time `t`, after the gauge transformations `exp (i θ)`. -/
theorem tangentTimeDeriv_pairPoint_gaugeField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q) {s : ℝ} {z : ℝ → FrameFields e.isFrame SpinorPair}
    (hz : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(z t))
    (h0 : ∀ t, (extendedSection.symm ⇑(z t)).2.2 ≠ 0) {θ : ℝ → Y → ℝ}
    (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) {t : ℝ}
    (hθt : ∀ y, HasDerivAt (fun r => θ r y) ((extendedSection.symm ⇑(z t)).1 y) t)
    (hd : ∀ y, HasDerivAt (fun r => z r y)
      (-extendedSection (coulombField e.isFrame u s q (extendedSection.symm ⇑(z t))) y) t)
    {c : ℝ → BlownUp Y} (hc : c = fun t => pairPoint e.toFun (gaugeField e.isFrame u
      (fun y => Complex.exp (θ t y * Complex.I)) (extendedSection.symm ⇑(z t)).2)) :
    tangentTimeDeriv (coordinates c) t = -((blownGradient e.isFrame u q (c t)).1,
      s * (blownGradient e.isFrame u q (c t)).2.1 + (1 - s) * (c t).radius,
      (blownGradient e.isFrame u q (c t)).2.2) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hg (t : ℝ) : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice hθ t) 1
  have hx := (isSmoothFamily_triple hz).2
  set x : ℝ → Field Y := fun t => (extendedSection.symm ⇑(z t)).2
  set ξ := (extendedSection.symm ⇑(z t)).1
  have hX : IsSmoothFamily fun t => gaugeField e.isFrame u
      (fun y => Complex.exp (θ t y * Complex.I)) (x t) :=
    isSmoothFamily_gaugeField e.isFrame hu hu0 hx
      (G := fun t y => Complex.exp (θ t y * Complex.I)) ((show ContDiff ℝ ∞ fun t : ℝ =>
        Complex.exp (t * Complex.I) from (Complex.ofRealCLM.contDiff.mul
          contDiff_const).cexp).comp_contMDiff hθ) fun t y => Complex.norm_exp_ofReal_mul_I _
  set g : ℝ → Y → ℂ := fun t y => Complex.exp (θ t y * Complex.I)
  have hX0 (t : ℝ) : (gaugeField e.isFrame u (g t) (x t)).2 ≠ 0 := fun h => h0 t (funext fun y =>
    norm_eq_zero.1 ((norm_spinorSMul (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) ((hg t).2 y)
      _).symm.trans (norm_eq_zero.2 (congrFun h y))))
  -- the velocity of the pairs
  set c₀ := pairPoint e.toFun (x t)
  set V := blownGradient e.isFrame u q c₀
  have h1 : timeDeriv 1 x t = -((V.1, (1 + c₀.radius) • V.2.2 +
      (s * V.2.1 + (1 - s) * c₀.radius) • c₀.spinor) + orbitDirection e.isFrame u (x t) ξ) := by
    have h1 (y : Y) := (hasDerivAt_components (w := -extendedSection (coulombField e.isFrame u s q
      (extendedSection.symm ⇑(z t)))) (hd y)).2
    simp only [map_neg, LinearEquiv.symm_apply_apply] at h1
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => (h1 y).1.deriv) (funext fun y => (h1 y).2.deriv)
  have h2 : (fun y => -deriv (fun s => θ s y) t) = (0 : Y → ℝ) + (-1 : ℝ) • ξ :=
    funext fun y => by simp [(hθt y).deriv, ξ]
  have h3 := timeDeriv_gaugeField_exp e.isFrame hu0 hθ hx t
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ := (isSmoothExtended_symm (z t).contMDiff).1
  rw [h1, h2, orbitDirection_add_smul (f := 0) (g := ξ) contMDiff_const hξ,
    orbitDirection_zero, orbitDirection_gaugeField hu0, zero_add, neg_one_smul, sub_neg_eq_add,
    ← turnField_add, neg_add, neg_add_cancel_right, turnField_neg] at h3
  -- the points
  have hb : blowUp e.toFun (gaugeField e.isFrame u (g t) (x t)) =
      (blowUp e.toFun (x t)).gauge e.isFrame u (g t) := blowUp_gaugeField hu0 (hg t) (x t)
  have hct : c t = c₀.gauge e.isFrame u (g t) := by
    rw [hc]
    exact BlownUp.ext rfl (congrArg (· - 1) (congrArg BlownUp.radius hb :))
      (congrArg BlownUp.spinor hb :)
  have h4 := isConfiguration_blowUp e.isFrame (isSmoothField_slice hx t) (h0 t)
  have h5 : IsSmoothField (c₀.form, c₀.spinor) := h4.1.1
  have h6 := isConfiguration_blowUp e.isFrame (isSmoothField_slice hX t) (hX0 t)
  have h7 : IsSmoothField ((c t).form, (c t).spinor) := by
    rw [hc]
    exact h6.1.1
  have h8 := integral_spinor_blownGradient hu hu0 hq h7
  have h9 : ∫ y, ⟪(c t).spinor y, (c t).spinor y⟫ ∂frameVolume e.toFun = 1 := by
    simp only [real_inner_self_eq_norm_sq, hc]
    exact h6.1.2.2
  rw [h9, sub_self, mul_zero] at h8
  have h10 : Continuous (blownGradient e.isFrame u q (c t)).2.2 :=
    (contMDiff_spinorGradient_of_isTame hu hu0 hq h7).continuous.sub
      (h7.2.continuous.const_smul (rate e.isFrame u q (c t)))
  rw [hct, blownGradient_gauge hu hu0 hq (hg t) h5] at h8 h10 ⊢
  subst hc
  refine tangentTimeDeriv_pairPoint e.isFrame hX hX0 h10.neg ?_ (h3.trans ?_)
  · simp only [← hct] at h8
    simp only [Prod.snd_neg, Pi.neg_apply, inner_neg_right, integral_neg]
    exact neg_eq_zero.2 h8
  · rw [hb]
    refine Prod.ext rfl (funext fun y => ?_)
    have hr : (blowUp e.toFun (x t)).radius = 1 + c₀.radius := (add_sub_cancel _ _).symm
    have hφ : (blowUp e.toFun (x t)).spinor = c₀.spinor := rfl
    simp only [turnField, turnTangent, pushTangent, BlownUp.gauge, gaugeField, spinorSMul, hr, hφ,
      Prod.snd_neg, Prod.fst_neg, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, BlownUp.radius_mk,
      BlownUp.spinor_mk, add_mul, smul_mul_assoc, smul_neg, neg_smul]
    exact (neg_add _ _).trans (add_comm _ _)

end MonopoleFloer
