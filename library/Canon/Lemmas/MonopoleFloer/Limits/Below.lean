/-
Lines on the blow-up in Coulomb gauge, their points and the lines below them.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac

/-!
# Lines below lines on the blow-up

The points `(a, r, φ)` of a line on the blow-up in Coulomb gauge move against the vector field of
the blow-up and along the gauge orbits.  The triples `(ξ, a, r φ)` move against the gradient in
Coulomb gauge.

## Main results

* `MonopoleFloer.IsLineOver.coe_sub`: a line and the line below differ by the unit spinor.
* `MonopoleFloer.IsSmoothLine.hasDerivAt_pairPoint`: the velocity of the points.
* `MonopoleFloer.IsSmoothLine.exists_isLineOver`: **the line below**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul spinorSMul_smul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A pair whose point has no negative radius has a spinor. -/
theorem ne_zero_of_radius_pairPoint_nonneg {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {x : Field Y} (h : 0 ≤ (pairPoint e x).radius) : x.2 ≠ 0 := fun h0 => by
  have h1 : (pairPoint e x).radius = -1 := by simp [pairPoint, blowUp, h0]
  linarith

variable [CompactSpace Y]

/-- The point of a pair is on the blow-up if its radius is not negative. -/
theorem isConfiguration_pairPoint {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x : Field Y}
    (hx : IsSmoothField x) (h : 0 ≤ (pairPoint e x).radius) :
    IsConfiguration e (pairPoint e x) :=
  ⟨isSmoothField_pairPoint hx, h,
    (isConfiguration_blowUp he hx (ne_zero_of_radius_pairPoint_nonneg h)).1.2.2⟩

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : ℝ → Field Y → Field Y} {F : ℝ → Extended Y → Extended Y}
  {I : Set ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] [CompactSpace Y] [TopologicalSpace Y] in
/-- The derivative of a section at a point, in terms of the triples. -/
theorem hasDerivAt_extendedSection_iff {w : ℝ → Extended Y} {w' : Extended Y} {t : ℝ} {y : Y} :
    HasDerivAt (fun s => extendedSection (w s) y) (extendedSection w' y) t ↔
      HasDerivAt (fun s => (w s).1 y) (w'.1 y) t ∧ HasDerivAt (fun s => (w s).2.1 y) (w'.2.1 y) t ∧
        HasDerivAt (fun s => (w s).2.2 y) (w'.2.2 y) t := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (L : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] V) :
        HasDerivAt (fun s => L ((w s).1 y, (w s).2.1 y, (w s).2.2 y))
          (L (w'.1 y, w'.2.1 y, w'.2.2 y)) t := by
      simpa [extendedSection_eq, Function.comp_def] using
        (L ∘L extendedValue.symm).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨h1 (.fst ℝ _ _), h1 (.fst ℝ _ _ ∘L .snd ℝ _ _), h1 (.snd ℝ _ _ ∘L .snd ℝ _ _)⟩
  · exact (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt t
      (h.1.prodMk (h.2.1.prodMk h.2.2))

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- **Smooth lines** in terms of the triples. -/
theorem isSmoothLine_iff : IsSmoothLine F I v ↔
    FarTopology.InstantonClosed.IsSmoothFamily (fun t => (extendedSection.symm ⇑(v t)).1) ∧
      IsSmoothFamily (fun t => (extendedSection.symm ⇑(v t)).2) ∧ ∀ t ∈ I, ∀ y,
        HasDerivAt (fun s => (extendedSection.symm ⇑(v s)).1 y)
          (-(F t (extendedSection.symm ⇑(v t))).1 y) t ∧
        HasDerivAt (fun s => (extendedSection.symm ⇑(v s)).2.1 y)
          (-(F t (extendedSection.symm ⇑(v t))).2.1 y) t ∧
        HasDerivAt (fun s => (extendedSection.symm ⇑(v s)).2.2 y)
          (-(F t (extendedSection.symm ⇑(v t))).2.2 y) t := by
  have h1 := isSmoothFamily_extendedSection_iff (w := fun t => extendedSection.symm ⇑(v t))
  have h2 (t : ℝ) (y : Y) := hasDerivAt_extendedSection_iff
    (w := fun t => extendedSection.symm ⇑(v t)) (w' := -F t (extendedSection.symm ⇑(v t)))
    (t := t) (y := y)
  simp only [LinearEquiv.apply_symm_apply, map_neg] at h1 h2
  refine ⟨fun h => ?_, fun h => ⟨h1.2 ⟨h.1, h.2.1⟩, fun t y ht => (h2 t y).2 (h.2.2 t ht y)⟩⟩
  exact ⟨(h1.1 h.1).1, (h1.1 h.1).2, fun t ht y => (h2 t y).1 (h.2 t y ht)⟩

omit [CompactSpace Y] in
/-- The pairs of a line on the blow-up have spinors. -/
theorem IsLineOver.spinor_ne_zero {w : ℝ → FrameFields e.isFrame SpinorPair}
    (h : IsLineOver u I q v w) (t : ℝ) : (extendedSection.symm ⇑(v t)).2.2 ≠ 0 :=
  ne_zero_of_radius_pairPoint_nonneg (h.radius_nonneg t)

omit [CompactSpace Y] in
/-- A line on the blow-up differs from the line below by its unit spinor. -/
theorem IsLineOver.coe_sub {w : ℝ → FrameFields e.isFrame SpinorPair} (h : IsLineOver u I q v w)
    (t : ℝ) : ⇑(v t - w t) =
      extendedSection (0, 0, (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).spinor) := by
  set x := extendedSection.symm ⇑(v t)
  have h3 : ⇑(v t - w t) = extendedSection x - extendedSection (belowTriple e.toFun x) :=
    congrArg₂ (· - ·) (extendedSection.apply_symm_apply ⇑(v t)).symm (h.coe_eq t)
  have h4 : (blowUp e.toFun x.2).radius ≠ 0 := fun h4 => by
    have h5 := h.radius_nonneg t
    rw [pairPoint, BlownUp.radius_mk, h4] at h5
    linarith
  have h5 : (blowUp e.toFun x.2).radius • (blowUp e.toFun x.2).spinor = x.2.2 :=
    smul_inv_smul₀ h4 x.2.2
  rw [h3, ← map_sub]
  refine congrArg extendedSection (Prod.ext (sub_self x.1) (Prod.ext (sub_self x.2.1) ?_))
  change x.2.2 - ((blowUp e.toFun x.2).radius - 1) • (blowUp e.toFun x.2).spinor =
    (blowUp e.toFun x.2).spinor
  rw [sub_smul, h5, one_smul, sub_sub_cancel]

/-- A line on the blow-up has distance one from the line below. -/
theorem IsLineOver.norm_sub_eq_one {w : ℝ → FrameFields e.isFrame SpinorPair}
    (h : IsLineOver u I q v w) (t : ℝ) : ‖v t - w t‖ = 1 := by
  have h2 := isConfiguration_pairPoint e.isFrame (isSmoothExtended_symm (v t).contMDiff).2
    (h.radius_nonneg t)
  have h4 := norm_sq_extendedSection (h.coe_sub t)
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Finset.sum_const_zero, mul_zero, add_zero, h2.2.2] at h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4

section Points

variable (hv : IsSmoothLine (fun t => coulombField e.isFrame u 1 (q t)) I v)

include hv

section Velocity

variable (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0)

include h0

/-- The points of a line on the blow-up are a smooth path. -/
theorem IsSmoothLine.isSmoothTangentPath : IsSmoothTangentPath
    (coordinates fun t => pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) := by
  have hx := (isSmoothLine_iff.1 hv).2.1
  set x : ℝ → Field Y := fun t => (extendedSection.symm ⇑(v t)).2
  have hz : IsSmoothFamily fun t => ((0, (x t).2) : Field Y) := ⟨contMDiff_const, hx.2⟩
  have h1 := contDiff_fieldInner e.isFrame hz hz
  have h2 (t : ℝ) : fieldInner e.toFun (0, (x t).2) (0, (x t).2) =
      ∫ y, ‖(x t).2 y‖ ^ 2 ∂frameVolume e.toFun := by simp [fieldInner]
  simp only [h2] at h1
  have h3 (t : ℝ) :=
    integral_norm_sq_pos e.isFrame (isSmoothField_slice hx t).2.continuous (h0 t)
  have h4 := h1.sqrt fun t => (h3 t).ne'
  exact ⟨⟨hx.1, ((h4.inv fun t => (Real.sqrt_pos.2 (h3 t)).ne').contMDiff.comp contMDiff_fst).smul
    hx.2⟩, h4.sub contDiff_const⟩

/-- **The points of a line on the blow-up** move against the vector field and along the gauge
orbits. -/
theorem IsSmoothLine.hasDerivAt_pairPoint {t : ℝ} (ht : t ∈ I) :
    let c := fun t => pairPoint e.toFun (extendedSection.symm ⇑(v t)).2
    let w := blownGradient e.isFrame u (q t) (c t) +
      gaugeDirection e.isFrame u (c t) (extendedSection.symm ⇑(v t)).1
    HasDerivAt (fun s => (c s).radius) (-w.2.1) t ∧ ∀ y,
      HasDerivAt (fun s => (c s).form y) (-w.1 y) t ∧
        HasDerivAt (fun s => (c s).spinor y) (-w.2.2 y) t := by
  intro c w
  have hp := (isSmoothLine_iff.1 hv).2
  have hx := hp.1
  set x : ℝ → Field Y := fun t => (extendedSection.symm ⇑(v t)).2
  set N : ℝ → ℝ := fun t => ∫ y, ‖(x t).2 y‖ ^ 2 ∂frameVolume e.toFun
  have hN : 0 < N t :=
    integral_norm_sq_pos e.isFrame (isSmoothField_slice hx t).2.continuous (h0 t)
  have hct : ∫ y, ‖(c t).spinor y‖ ^ 2 ∂frameVolume e.toFun = 1 :=
    (isConfiguration_blowUp e.isFrame (isSmoothField_slice hx t) (h0 t)).1.2.2
  set ν := √(N t)
  have hν : 0 < ν := Real.sqrt_pos.2 hN
  set Λr := (blownGradient e.isFrame u (q t) (c t)).2.1
  have hr : 1 + (c t).radius = ν := add_sub_cancel _ _
  have hxφ (y : Y) : (x t).2 y = ν • (c t).spinor y :=
    (smul_inv_smul₀ hν.ne' ((x t).2 y)).symm
  have hd (y : Y) : HasDerivAt (fun s => (x s).2 y) (-(ν • w.2.2 y + Λr • (c t).spinor y)) t := by
    refine (hp.2 t ht y).2.2.congr_deriv (congrArg Neg.neg ?_)
    have h1 : (coulombField e.isFrame u 1 (q t) (extendedSection.symm ⇑(v t))).2.2 y =
        ν • (blownGradient e.isFrame u (q t) (c t)).2.2 y +
          (1 * Λr + (1 - 1) * (c t).radius) • (c t).spinor y +
          (extendedSection.symm ⇑(v t)).1 y •
            spinorSMul (direction e.isFrame u y) Complex.I ((x t).2 y) := by
      rw [← hr]
      rfl
    have h2 : w.2.2 y = (blownGradient e.isFrame u (q t) (c t)).2.2 y +
        (extendedSection.symm ⇑(v t)).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I ((c t).spinor y) := rfl
    rw [h1, h2, hxφ, spinorSMul_smul]
    module
  have hφ : Continuous (c t).spinor :=
    (isSmoothField_pairPoint (isSmoothField_slice hx t)).2.continuous
  have hw : Continuous w.2.2 := by
    have h1 := (contMDiff_slice (contMDiff_timeDeriv (F := fun t => (x t).2) hx.2) t).continuous
    simp only [(hd _).deriv] at h1
    exact ((h1.neg.sub (hφ.const_smul Λr)).const_smul ν⁻¹).congr fun y => by simp [hν.ne']
  have hI (a b : ℝ) : ∫ y, (a * ⟪(c t).spinor y, w.2.2 y⟫ + b * ‖(c t).spinor y‖ ^ 2)
      ∂frameVolume e.toFun = a * ∫ y, ⟪(c t).spinor y, w.2.2 y⟫ ∂frameVolume e.toFun + b := by
    rw [integral_add ((integrable_frameVolume e.isFrame (hφ.inner hw)).const_mul a)
      ((integrable_frameVolume e.isFrame (hφ.norm.fun_pow 2)).const_mul b), integral_const_mul,
      integral_const_mul, hct, mul_one]
  have hφw : ∫ y, ⟪(c t).spinor y, w.2.2 y⟫ ∂frameVolume e.toFun = 0 := by
    have h1 := hI 1 (rate e.isFrame u (q t) (c t))
    have h2 : ∫ y, (1 * ⟪(c t).spinor y, w.2.2 y⟫ +
        rate e.isFrame u (q t) (c t) * ‖(c t).spinor y‖ ^ 2) ∂frameVolume e.toFun =
          rate e.isFrame u (q t) (c t) := integral_congr_ae (ae_of_all _ fun y => by
      simp [w, blownGradient, gaugeDirection, inner_add_right, inner_sub_right,
        real_inner_smul_right, inner_spinorSMul_I])
    linarith
  have h2 : HasDerivAt N (-(2 * ν * Λr)) t := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ‖(x p.1).2 p.2‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp_contMDiff hx.2
    refine (hasDerivAt_integral e.isFrame h1 t).congr_deriv ?_
    have h3 := hI (-(2 * ν * ν)) (-(2 * ν * Λr))
    rw [hφw, mul_zero, zero_add] at h3
    refine (integral_congr_ae (ae_of_all _ fun y => (hd y).norm_sq.deriv.trans ?_)).trans h3
    rw [hxφ]
    simp [inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have h3 : HasDerivAt (fun s => √(N s)) (-Λr) t := (h2.sqrt hN.ne').congr_deriv (by
    rw [div_eq_iff (by positivity)]
    ring)
  have h4 : w.2.1 = Λr := add_zero _
  refine ⟨h4 ▸ h3.sub_const 1, fun y => ⟨(hp.2 t ht y).2.1, ?_⟩⟩
  refine ((h3.fun_inv hν.ne').fun_smul (hd y)).congr_deriv ?_
  rw [hxφ, show √(N t) = ν from rfl]
  match_scalars
  · field_simp
  · field_simp
    ring

end Velocity

variable (h0 : ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius) [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include h0 hu hu0

/-- **The line below a line on the blow-up** moves against the gradient. -/
theorem IsSmoothLine.exists_isLineOver (hq : ∀ t, IsTame e.isFrame u (q t)) :
    ∃ w, IsLineOver u I q v w ∧ IsSmoothLine (fun t => pairField e.isFrame u (q t)) I w := by
  have h0' (t : ℝ) := ne_zero_of_radius_pairPoint_nonneg (h0 t)
  have h1 := hv.isSmoothTangentPath h0'
  have h2 {t : ℝ} (ht : t ∈ I) := hv.hasDerivAt_pairPoint h0' ht
  have h3 := isSmoothLine_iff.1 hv
  set c : ℝ → BlownUp Y := fun t => pairPoint e.toFun (extendedSection.symm ⇑(v t)).2 with hc
  have h4 : IsSmoothFamily fun t => (c t).blowDown :=
    ⟨h1.1.1, (h1.2.contMDiff.comp contMDiff_fst).smul h1.1.2⟩
  let w (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (belowTriple e.toFun (extendedSection.symm ⇑(v t))))
    (contMDiff_extendedSection
      ⟨(isSmoothExtended_symm (v t).contMDiff).1, isSmoothField_slice h4 t⟩)
  have hw (t : ℝ) : extendedSection.symm ⇑(w t) =
      ((extendedSection.symm ⇑(v t)).1, (c t).blowDown) := extendedSection.symm_apply_apply _
  refine ⟨w, ⟨hv, h0, fun t => rfl⟩, isSmoothLine_iff.2 ?_⟩
  simp only [hw]
  refine ⟨h3.1, h4, fun t ht y => ⟨?_, ?_, ?_⟩⟩
  · refine (h3.2.2 t ht y).1.congr_deriv ?_
    simp [coulombField, pairField, orbitAdjoint, spinorSMul, BlownUp.blowDown, hc, pairPoint]
  · exact ((h2 ht).2 y).1
  · have hs : IsSmoothField ((c t).form, (c t).spinor) := isSmoothField_slice h1.1 t
    have h5 : (gradient e.isFrame u (q t) (c t).blowDown).2 y =
        (c t).radius • spinorGradient e.isFrame u (q t) (c t) y := by
      by_cases hr : (c t).radius = 0
      · have h6 : (c t).blowDown = ((c t).form, 0) := Prod.ext rfl (by simp [BlownUp.blowDown, hr])
        rw [h6, gradient_reducible_snd hu hu0 (hq t) hs.1, hr, zero_smul]
        rfl
      · exact gradient_blowDown_snd hr hs.2 y
    refine ((h2 ht).1.smul ((h2 ht).2 y).2).congr_deriv ?_
    simp only [pairField, orbitDirection, Prod.snd_add, Pi.add_apply, h5, blownGradient,
      gaugeDirection, Prod.fst_add]
    simp only [BlownUp.blowDown, Pi.smul_apply, spinorSMul_smul]
    module

end Points

end MonopoleFloer
