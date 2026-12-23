/-
Collars at the two boundary circles of the cylinder, run in the boundary orientation.
-/
import Canon.Lemmas.FiniteGauge.CylinderSurface
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Manifold.PuncturedTangentBundle

/-!
# Collars of the cylinder

Collars at the boundary circles of the oriented cylinder `[0, 1] × S¹`: the circle `{1} × S¹` and
its neighbours are run counterclockwise, the circle `{0} × S¹` and its neighbours clockwise, so
that both run in the boundary orientation, outward normal first.

* `FiniteGauge.cylinderCollar`: the two collars, `(z, t) ↦ (t/3, z⁻¹)` and `(1 - t/3, z)`.
* `FiniteGauge.injective_cylinderCollar`, `FiniteGauge.iUnion_range_cylinderCollar`,
  `FiniteGauge.contMDiff_cylinderCollar`, `FiniteGauge.mfderiv_cylinderCollar_ne_zero`: they are
  disjoint, start at the boundary, are smooth and have regular circles.
* `FiniteGauge.cylinderCollar_positive`: an outward vector followed by the velocity of the
  boundary circle is a positive basis.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace FiniteGauge

attribute [local instance] fact_finrank_cylinder

/-- The height `t/3` of the lower collar. -/
def lowHeight (t : unitInterval) : unitInterval := ⟨t / 3, by constructor <;> linarith [t.2.1,
    t.2.2]⟩

/-- The collars at the two boundary circles of the cylinder. -/
def cylinderCollar : Fin 2 → Circle × unitInterval → unitInterval × Circle :=
  ![fun x => (lowHeight x.2, x.1⁻¹), fun x => (unitInterval.symm (lowHeight x.2), x.1)]

/-- The collars are continuous. -/
theorem continuous_cylinderCollar (i : Fin 2) : Continuous (cylinderCollar i) := by
  have h : Continuous lowHeight := Continuous.subtype_mk (by fun_prop) _
  fin_cases i <;> simp only [cylinderCollar] <;> dsimp <;> fun_prop

/-- The collars are disjoint and injective. -/
theorem injective_cylinderCollar :
    Function.Injective fun q : Fin 2 × (Circle × unitInterval) => cylinderCollar q.1 q.2 := by
  rintro ⟨i, z, t⟩ ⟨j, w, u⟩ h
  have h1 := congrArg (fun q : unitInterval × Circle => (q.1 : ℝ)) h
  have h2 := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [cylinderCollar, lowHeight] at h1 h2 ⊢
  · exact ⟨h2, Subtype.ext h1⟩
  · linarith [t.2.2, u.2.2]
  · linarith [t.2.2, u.2.2]
  · exact ⟨h2, Subtype.ext h1⟩

/-- The circles at height `0` make up the boundary. -/
theorem iUnion_range_cylinderCollar :
    (⋃ i, range fun z => cylinderCollar i (z, 0)) =
      ((𝓡∂ 1).prod (𝓡 1)).boundary (unitInterval × Circle) := by
  rw [← iUnion_range_cylinderParam]
  refine iUnion_congr fun i => ?_
  fin_cases i
  · refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨z, rfl⟩ <;> refine ⟨z⁻¹, ?_⟩ <;>
      simp [cylinderCollar, cylinderParam, lowHeight]
  · refine congrArg range (funext fun z => ?_)
    simp [cylinderCollar, cylinderParam, lowHeight]

/-- The collars are smooth in the angle and the height. -/
theorem contMDiff_cylinderCollar (i : Fin 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      fun x : ℝ × unitInterval => cylinderCollar i (Circle.exp x.1, x.2) := by
  have hlow : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ lowHeight := by
    have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun r : unitInterval => (r : ℝ) / 3) :=
      (contDiff_id.div_const 3).contMDiff.comp contMDiff_subtypeVal_Icc
    exact (contMDiffOn_projIcc.comp_contMDiff h1 fun r => (lowHeight r).2).congr
      fun r => (projIcc_of_mem zero_le_one (lowHeight r).2).symm
  have hunitInterval.symm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := by
    have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun r : unitInterval => 1 - (r : ℝ)) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc
    exact (contMDiffOn_projIcc.comp_contMDiff h1 fun r => (unitInterval.symm r).2).congr
      fun r => (projIcc_of_mem zero_le_one (unitInterval.symm r).2).symm
  fin_cases i
  · refine ((hlow.comp contMDiff_snd).prodMk
      ((contMDiff_circleExp.comp contDiff_neg.contMDiff).comp contMDiff_fst)).congr fun x => ?_
    simp [cylinderCollar]
  · refine (((hunitInterval.symm.comp hlow).comp contMDiff_snd).prodMk
      (contMDiff_circleExp.comp contMDiff_fst)).congr fun x => ?_
    simp [cylinderCollar]

/-- The velocity of the circles of a collar: vertical, clockwise below and counterclockwise
above. -/
theorem mfderiv_cylinderCollar (i : Fin 2) (t : unitInterval) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1))
        (fun s => cylinderCollar i (Circle.exp s, t)) s (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      (0, ![-Manifold.circleExpVelocity (-s), Manifold.circleExpVelocity s] i) := by
  fin_cases i
  · have h := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 1) (lowHeight t) s).prodMk
      ((Manifold.mdifferentiableAt_circleExp (-s)).hasMFDerivAt.comp s
        ((hasDerivAt_neg s).hasFDerivAt.hasMFDerivAt))
    have he : (fun s => cylinderCollar 0 (Circle.exp s, t)) =
        fun s => (lowHeight t, Circle.exp (-s)) := funext fun s => by simp [cylinderCollar]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [he]
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      L 1) h.mfderiv).trans (Prod.ext rfl ?_)
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (-s)) ((1 : ℝ) • (-1 : ℝ)) = _
    rw [one_smul]
    exact (Manifold.mfderiv_circleExp_apply (-s) (-1)).trans (neg_one_smul ℝ _)
  · have h := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 1) (unitInterval.symm
      (lowHeight t)) s).prodMk
      (Manifold.mdifferentiableAt_circleExp s).hasMFDerivAt
    have he : (fun s => cylinderCollar 1 (Circle.exp s, t)) =
        fun s => (unitInterval.symm (lowHeight t), Circle.exp s) := funext fun s => by simp
            [cylinderCollar]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [he]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => L 1)
      h.mfderiv

/-- The circles of the collars are regular. -/
theorem mfderiv_cylinderCollar_ne_zero (i : Fin 2) (t : unitInterval) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) (fun s => cylinderCollar i (Circle.exp s, t)) s ≠ 0 :=
  fun h => by
    have hne : ∀ u, Manifold.circleExpVelocity u ≠ 0 := fun u h0 =>
      Manifold.mfderiv_circleExp_ne_zero u (ContinuousLinearMap.ext_ring h0)
    have hv := (congrArg Prod.snd (mfderiv_cylinderCollar i t s)).symm.trans
      (congrArg Prod.snd (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) => L 1) h))
    fin_cases i
    · exact hne (-s) (neg_eq_zero.1 hv)
    · exact hne s hv

/-- An outward vector at a boundary circle followed by the velocity of the collar's circle is a
positive basis. -/
theorem cylinderCollar_positive (i : Fin 2) (z : Circle)
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) ℝ
      (TangentSpace ((𝓡∂ 1).prod (𝓡 1)) (cylinderCollar i (z, 0))))
    (hout : Manifold.IsOutwardPointing ((𝓡∂ 1).prod (𝓡 1)) (cylinderCollar i (z, 0))
      (c (Fin.cast fact_finrank_cylinder.out.symm 0)))
    (hvel : (c (Fin.cast fact_finrank_cylinder.out.symm 1) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      (Manifold.PuncturedTangentBundle.circleVelocity (I := (𝓡∂ 1).prod (𝓡 1))
        (fun w => cylinderCollar i (w, 0)) z).2) :
    c.orientation = cylinderOrientation.toFun (cylinderCollar i (z, 0)) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have hsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) 1
      fun t : ℝ => cylinderCollar i (Circle.exp t, 0) :=
    ((contMDiff_cylinderCollar i).comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)
  have hv := (Manifold.mfderiv_circle_mul_exp (fun w => cylinderCollar i (w, 0)) hsm s).trans
    (mfderiv_cylinderCollar i 0 s)
  replace hv := hvel.trans hv
  let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := c
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    c'.reindex (finCongr fact_finrank_cylinder.out)
  have hb0 : (b 0).1 0 < 0 := by
    rw [show b 0 = c' (Fin.cast fact_finrank_cylinder.out.symm 0) from Basis.reindex_apply _ _ _]
    exact ((isOutwardPointing_cylinder_iff _ _).1 hout).2
  have hb1 : b 1 = (0, ![-Manifold.circleExpVelocity (-s), Manifold.circleExpVelocity s] i) :=
    (Basis.reindex_apply _ _ _).trans hv
  have hc : c'.orientation = (b.reindex (finCongr fact_finrank_cylinder.out.symm)).orientation :=
    congrArg Basis.orientation (Basis.eq_of_apply_eq fun j => by simp [b])
  refine hc.trans ?_
  rw [Manifold.Orientation.prod_toFun]
  fin_cases i
  · let d := b.unitsSMul ![1, -1]
    have hd : d.orientation = -b.orientation := by
      rw [Basis.orientation_unitsSMul]
      simp [Fin.prod_univ_two]
    have hd0 : d 0 = b 0 := (b.unitsSMul_apply _).trans (one_smul _ _)
    have hd1 : d 1 = (0, Manifold.circleExpVelocity (-s)) := by
      refine (b.unitsSMul_apply _).trans ((congrArg _ hb1).trans ?_)
      simp [Units.smul_def]
    have h1 := cylinder_orientation_eq_of_outward (t := -s) d (hd0 ▸ hb0) hd1
    rw [Basis.orientation_reindex, hd, _root_.Orientation.reindex_neg,
      _root_.Orientation.prod_neg_left] at h1
    rw [Basis.orientation_reindex]
    refine (neg_inj.1 h1).trans (congrArg₂ (_root_.Orientation.prod (R := ℝ))
      (Manifold.Orientation.icc_toFun_of_lt ?_).symm ?_)
    · simp [cylinderCollar, lowHeight]
    · exact congrArg (fun z : Circle => show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from Surface.circleOrientation.toFun z)
        (Circle.exp_neg s)
  · refine (cylinder_orientation_eq_of_outward (t := s) b hb0 hb1).trans
      (congrArg₂ (_root_.Orientation.prod (R := ℝ))
        (Manifold.Orientation.icc_toFun_of_le ?_).symm ?_)
    · simp [cylinderCollar, lowHeight]
    · rfl

end FiniteGauge

end
