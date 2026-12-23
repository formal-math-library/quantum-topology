/-
Lines in Coulomb gauge as functions on the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Limits.SlabBound
import Canon.Lemmas.MonopoleFloer.Limits.Triples

/-!
# Lines on slabs

A line in Coulomb gauge is a trajectory on the cylinder, for a connection with a time component and
with divergence zero.  So lines of finite energy are bounded in `L²_1` on slabs.

## Main results

* `MonopoleFloer.IsFiniteLine.slabDivergence_eq_zero`: the divergence.
* `MonopoleFloer.IsSmoothLine.gaugeVelocity_eq`: the velocity.
* `MonopoleFloer.exists_sobolevSize_cylinderTriple_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer (cylinderFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The divergence on the cylinder in terms of the slices. -/
theorem slabDivergence_eq [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) {c : ℝ → Y → ℝ} {w : ℝ → Field Y}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (hw : IsSmoothFamily w) (p : ℝ × Y) :
    slabDivergence he c w p =
      deriv (fun s => c s p.2) p.1 + 2 * orbitAdjoint he u 0 (w p.1) p.2 := by
  have h0 (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun x => (slabField c w x).fst i :=
    Fin.cases hc (fun k => contMDiff_pi_space.1 hw.1 k) i
  rw [slabDivergence, Fin.sum_univ_succ,
    FurtherProofs.PropertyP.frameDeriv_cylinderFrame_zero ((h0 0).mdifferentiableAt (by simp))]
  simp only [FurtherProofs.PropertyP.frameDivergence_cylinderFrame he,
    FurtherProofs.PropertyP.frameDeriv_cylinderFrame_succ ((h0 _).mdifferentiableAt (by simp))]
  simp [orbitAdjoint, spinorSMul, slabField]

variable [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : ℝ → Field Y → Field Y} {A : ℝ} {I : Set ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair}

/-- The velocity of a line for its connection. -/
theorem IsSmoothLine.gaugeVelocity_eq (hv : IsSmoothLine (fun t => pairField e.isFrame u (q t)) I v)
    {t : ℝ} (ht : t ∈ I) :
    gaugeVelocity e.isFrame u (fun t y => 2 * (extendedSection.symm ⇑(v t)).1 y)
      (fun t => (extendedSection.symm ⇑(v t)).2) t =
        -gradient e.isFrame u (q t) (extendedSection.symm ⇑(v t)).2 := by
  have h0 := hasDerivAt_timeDeriv hv.isSmoothFamily_symm.2 t
  have h1 : timeDeriv 1 (fun t => (extendedSection.symm ⇑(v t)).2) t =
      -(pairField e.isFrame u (q t) (extendedSection.symm ⇑(v t))).2 :=
    Prod.ext (funext fun y => (h0 y).1.unique (hv.hasDerivAt_triple ht y).2.1)
      (funext fun y => (h0 y).2.unique (hv.hasDerivAt_triple ht y).2.2)
  simp only [gaugeVelocity, h1, pairField, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), neg_add]
  exact neg_add_cancel_right _ _

variable [CompactSpace Y] [T2Space Y]

/-- Lines of finite energy are in Coulomb gauge. -/
theorem IsFiniteLine.slabDivergence_eq_zero (hv : IsFiniteLine u q A I v) {x : ℝ × Y}
    (hx : x.1 ∈ I) : slabDivergence e.isFrame (fun t y => 2 * (extendedSection.symm ⇑(v t)).1 y)
      (fun t => (extendedSection.symm ⇑(v t)).2) x = 0 := by
  have hw := hv.isSmoothFamily_symm
  have h1 := (hv.hasDerivAt_triple hx x.2).1.const_mul (2 : ℝ)
  rw [slabDivergence_eq e.isFrame u (contMDiff_const.mul hw.1) hw.2, h1.deriv]
  simp [pairField, hv.integral_eq_zero x.1 hx]

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Lines of finite energy are bounded in `L²_1`** on slabs. -/
theorem exists_sobolevSize_cylinderTriple_le {m : ℕ∞} {q' : ℕ → ℝ → Field Y → Field Y}
    (hq' : IsTameFamily e.isFrame u m q') (A M : ℝ) {a a' b' b : ℝ} (ha : a < a')
    (hab : a' ≤ b') (hb : b' < b) (h0 : 0 ∈ Icc a b) : ∃ D : ℝ≥0, ∀ n
      (v : ℝ → FrameFields e.isFrame SpinorPair), IsFiniteLine u (q' n) A (Icc a b) v → ‖v 0‖ ≤ M →
        sobolevSize (cylinderFrame e.toFun) (Icc a' b' ×ˢ univ) 1 (cylinderTriple v) ≤ D := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hab' : a ≤ b := h0.1.trans h0.2
  obtain ⟨B, hB⟩ := hq'.linear_bound
  obtain ⟨C₀, hC0, hC₀⟩ := exists_sliceEnergy_le_of_linear e.isFrame u hu hu0 B
  set N := M + |A| * (1 + (b - a))
  obtain ⟨D, hD⟩ := exists_sobolevSize_slabField_le_of_integral e.isFrame hu hu0
    ((C₀ + 1) * A + (b - a) * (C₀ + 4 * N ^ 2)) ha hab hb
  refine ⟨D, fun n v hv hM => hD _ _ (contMDiff_const.mul hv.isSmoothFamily_symm.1)
    hv.isSmoothFamily_symm.2 (fun x hx => hv.slabDivergence_eq_zero hx) ?_⟩
  have hw := hv.isSmoothFamily_symm
  set c : ℝ → Y → ℝ := fun t y => 2 * (extendedSection.symm ⇑(v t)).1 y
  set w : ℝ → Field Y := fun t => (extendedSection.symm ⇑(v t)).2
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2 :=
    contMDiff_const.mul hw.1
  have hG := hw.2.gradient hn (hq'.smooth n)
  have hGc : Continuous fun t => fieldNorm e.toFun 0 (gradient e.isFrame u (q' n t) (w t)) ^ 2 :=
    (continuous_fieldNorm_family e.isFrame hG 0).pow 2
  have hs := contMDiff_slabField hc hw.2
  have hi {F : ℝ → ℝ} (hF : Continuous F) : IntervalIntegrable F volume a b :=
    hF.intervalIntegrable _ _
  have h1 : ∫ t in a..b, (sliceEnergy e.isFrame u (w t) +
      fieldNorm e.toFun 0 (gaugeVelocity e.isFrame u c w t) ^ 2 +
        ∫ y, ‖slabField c w (t, y)‖ ^ 2 ∂frameVolume e.toFun) ≤ ∫ t in a..b, ((C₀ + 1) *
          fieldNorm e.toFun 0 (gradient e.isFrame u (q' n t) (w t)) ^ 2 + (C₀ + 4 * N ^ 2)) := by
    refine intervalIntegral.integral_mono_on hab' (hi (((continuous_integral_frameVolume e.isFrame
      (continuous_sliceDensity e.isFrame hn hw.2)).add ((continuous_fieldNorm_family e.isFrame
        (isSmoothFamily_gaugeVelocity e.isFrame hn hc hw.2) 0).pow 2)).add
          (continuous_integral_frameVolume e.isFrame (hs.continuous.norm.pow 2))))
            (hi (by fun_prop)) fun t ht => ?_
    have hx := isSmoothField_slice hw.2 t
    have h2 := hC₀ _ _ hx (isSmoothField_slice (hq'.smooth n _ hw.2) t) (hB n t _ hx)
    have h3 : fieldNorm e.toFun 0 (gaugeVelocity e.isFrame u c w t) =
        fieldNorm e.toFun 0 (gradient e.isFrame u (q' n t) (w t)) := by
      rw [hv.gaugeVelocity_eq ht]
      simp [fieldNorm, derivNormSq, w]
    have h4 : ∫ y, ‖slabField c w (t, y)‖ ^ 2 ∂frameVolume e.toFun ≤ 4 * N ^ 2 := by
      have h5 : ‖v t‖ ≤ N := by
        refine (hv.norm_le_add 0 t h0 ht).trans (add_le_add hM ?_)
        rw [sub_zero]
        have h6 : |t| ≤ b - a := abs_le.2 ⟨by linarith [ht.1, h0.2], by linarith [ht.2, h0.1]⟩
        exact mul_le_mul (le_abs_self A) (by linarith) (by positivity) (abs_nonneg A)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h5 2)
        zero_le_four)
      rw [norm_sq_extendedSection (extendedSection.apply_symm_apply ⇑(v t)).symm,
        ← integral_const_mul]
      have h6 := isSmoothExtended_symm (v t).contMDiff
      refine integral_mono (integrable_frameVolume e.isFrame ((hs.continuous.comp
        (Continuous.prodMk_right t)).norm.pow 2)) ((integrable_frameVolume e.isFrame
          ((h6.1.continuous.pow 2).add ((h6.2.2.continuous.norm.pow 2).add
            ((continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
              h6.2.1.continuous).pow 2).const_mul _)))).const_mul 4) fun y => ?_
      have h7 : ‖slabField c w (t, y)‖ ^ 2 =
          c t y ^ 2 + ∑ i, (w t).1 y i ^ 2 + ‖(w t).2 y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [slabField]
      simp only [h7, c, w]
      linarith [sq_nonneg ‖(extendedSection.symm ⇑(v t)).2.2 y‖]
    rw [h3]
    change sliceEnergy e.isFrame u (w t) ≤
      C₀ * (1 + fieldNorm e.toFun 0 (gradient e.isFrame u (q' n t) (w t)) ^ 2) at h2
    linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_add ((hi hGc).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hv.integral_le a b (left_mem_Icc.2 hab')
    (right_mem_Icc.2 hab')) (by positivity)) _

end MonopoleFloer
