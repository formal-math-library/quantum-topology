/-
Trajectories on the blow-up are determined by one point.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.CylinderFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FlowUnique

/-!
# Trajectories are determined by one point

Two paths on the blow-up which move against the gradient and have one common point are equal, also in
the boundary: there the connections are equal, and the difference of two spinors on the same rays
solves a linear equation.

## Main result

* `MonopoleFloer.IsTrajectoryOn.eq_of_apply_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The pairs below two paths against the gradient with one common point are equal. -/
private theorem blowDown_eq_of_apply_eq {γ γ' : ℝ → BlownUp Y}
    (h : IsTrajectoryOn he u (fun _ => q) univ γ) (h' : IsTrajectoryOn he u (fun _ => q) univ γ')
    {t₀ : ℝ} (h0 : γ t₀ = γ' t₀) (t : ℝ) : (γ t).blowDown = (γ' t).blowDown := by
  have h1 {γ : ℝ → BlownUp Y} (h : IsTrajectoryOn he u (fun _ => q) univ γ) :
      IsSmoothFamily fun t => (γ t).blowDown :=
    ⟨h.isSmoothTangentPath.1.1,
      (h.isSmoothTangentPath.2.contMDiff.comp contMDiff_fst).smul h.isSmoothTangentPath.1.2⟩
  have h2 {γ : ℝ → BlownUp Y} (h : IsTrajectoryOn he u (fun _ => q) univ γ) (t : ℝ) :
      timeDeriv 1 (fun t => (γ t).blowDown) t = -gradient he u q (γ t).blowDown := by
    rw [timeDeriv_blowDown h.isSmoothTangentPath, h.tangentTimeDeriv_eq t (mem_univ t),
      ← pushTangent_blownGradient_of_isTame hu hu0 hq (h.isConfiguration t).1]
    refine Prod.ext rfl ?_
    simp [pushTangent, neg_add_rev, add_comm]
  exact congrFun (eq_of_flow hu hu0 hq (h1 h) (h1 h') (h2 h) (h2 h') (t₀ := t₀) (by rw [h0])) t

/-- **Paths against the gradient on the blow-up** with one common point are equal. -/
theorem IsTrajectoryOn.eq_of_apply_eq {γ γ' : ℝ → BlownUp Y}
    (h : IsTrajectoryOn he u (fun _ => q) univ γ) (h' : IsTrajectoryOn he u (fun _ => q) univ γ')
    {t₀ : ℝ} (h0 : γ t₀ = γ' t₀) : γ = γ' := by
  have hd := blowDown_eq_of_apply_eq hu hu0 hq h h' h0
  obtain ⟨P, hP, hPt, rfl⟩ := h.exists_isCylinderMonopole hu hu0 hq
  obtain ⟨P', hP', hPt', rfl⟩ := h'.exists_isCylinderMonopole hu hu0 hq
  have h1 {P : CylinderField Y} (hP : IsCylinderMonopole he u q P) (hPt : P.time = 0) (t : ℝ) :=
    isConfiguration_blowUp he (isSmoothField_slice hP.isSmoothFamily t)
      (hP.spinor_ne_zero hu hu0 hq hPt t)
  have h2 {P : CylinderField Y} (hP : IsCylinderMonopole he u q P) (hPt : P.time = 0) (t : ℝ) :
      (P.fields t).2 = (blowUp e (P.fields t)).radius • (blowUp e (P.fields t)).spinor :=
    (congrArg Prod.snd (blowDown_blowUp he (isSmoothField_slice hP.isSmoothFamily t)
      (hP.spinor_ne_zero hu hu0 hq hPt t))).symm
  have hr0 := congrArg BlownUp.radius h0
  funext t
  by_cases hs : P.scale = 0
  · have hs' : P'.scale = 0 := by
      simp only [CylinderField.slice, hs, zero_mul] at hr0
      exact (mul_eq_zero.1 hr0.symm).resolve_right (h1 hP' hPt' t₀).2.ne'
    -- a combination of the spinors which vanishes at one time
    set N := (blowUp e (P.fields t₀)).radius
    set N' := (blowUp e (P'.fields t₀)).radius
    have hN : 0 < N := (h1 hP hPt t₀).2
    have hN' : 0 < N' := (h1 hP' hPt' t₀).2
    have ha (t : ℝ) : (P.fields t).1 = (P'.fields t).1 := (congrArg Prod.fst (hd t) :)
    have key (t : ℝ) : N' • (P.fields t).2 - N • (P'.fields t).2 = 0 := by
      by_contra ht
      let Q : CylinderField Y :=
        ⟨0, fun t => ((P.fields t).1, N' • (P.fields t).2 - N • (P'.fields t).2), 0⟩
      have hQ : IsCylinderMonopole he u q Q := by
        refine ⟨contMDiff_const, ⟨hP.isSmoothFamily.1, ((N' • ContinuousLinearMap.id ℝ
          ℍ[ℝ]).contMDiff.comp hP.isSmoothFamily.2).sub ((N • ContinuousLinearMap.id ℝ
          ℍ[ℝ]).contMDiff.comp hP'.isSmoothFamily.2)⟩, le_rfl, ⟨t, ht⟩, fun t =>
            (gaugeVelocity_zero _ t).trans ?_⟩
        have h3 := hP.timeDeriv_eq hPt t
        have h4 := hP'.timeDeriv_eq hPt' t
        have h5 (y : Y) := hasDerivAt_timeDeriv hP.isSmoothFamily t y
        have h6 (y : Y) := hasDerivAt_timeDeriv hP'.isSmoothFamily t y
        have hw := isSmoothField_slice hP.isSmoothFamily t
        have hw' := isSmoothField_slice hP'.isSmoothFamily t
        simp only [h3, hs] at h5
        simp only [h4, hs'] at h6
        rw [timeDeriv_one]
        refine Prod.ext (funext fun y => (h5 y).1.deriv.trans ?_) (funext fun y =>
          (((h5 y).2.const_smul N').sub ((h6 y).2.const_smul N)).deriv.trans ?_)
        · simp [rayGradient, Q]
        · have h7 : N' • (P.fields t).2 - N • (P'.fields t).2 =
              N' • (P.fields t).2 + (-N) • (P'.fields t).2 := by rw [neg_smul, sub_eq_add_neg]
          have h8 (c : ℝ) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
              ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c • φ) :=
            (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
          simp only [rayGradient, Q, h7, spinorGradient_reducible, ← ha,
            reducibleDirac_add hu hu0 hq hw.1 (h8 N' hw.2) (h8 (-N) hw'.2),
            reducibleDirac_smul hu hu0 hq hw.1 hw.2, reducibleDirac_smul hu hu0 hq hw.1 hw'.2]
          simp
          abel
      refine hQ.spinor_ne_zero hu hu0 hq rfl t₀ ?_
      have h3 : (blowUp e (P.fields t₀)).spinor = (blowUp e (P'.fields t₀)).spinor :=
        (congrArg BlownUp.spinor h0 :)
      change N' • (P.fields t₀).2 - N • (P'.fields t₀).2 = 0
      rw [h2 hP hPt, h2 hP' hPt', h3, smul_smul, smul_smul, mul_comm, sub_self]
    -- the spinors have the same ray
    have h3 : (P.fields t).2 = (N'⁻¹ * N * (blowUp e (P'.fields t)).radius) •
        (blowUp e (P'.fields t)).spinor := by
      rw [mul_smul, ← h2 hP' hPt', mul_smul, ← sub_eq_zero.1 (key t), inv_smul_smul₀ hN'.ne']
    have h4 : 0 < N'⁻¹ * N * (blowUp e (P'.fields t)).radius :=
      mul_pos (mul_pos (inv_pos.2 hN') hN) (h1 hP' hPt' t).2
    have h5 := blowUp_blowDown (e := e)
      (c := ⟨(P.fields t).1, N'⁻¹ * N * (blowUp e (P'.fields t)).radius,
        (blowUp e (P'.fields t)).spinor⟩)
      ⟨⟨(h1 hP hPt t).1.1.1, (h1 hP' hPt' t).1.1.2⟩, h4.le, (h1 hP' hPt' t).1.2.2⟩ h4.ne'
    rw [BlownUp.blowDown, BlownUp.form_mk, BlownUp.radius_mk, BlownUp.spinor_mk, ← h3] at h5
    simp only [CylinderField.slice, hs, hs', zero_mul, h5, ha]
  · have hs' : P'.scale ≠ 0 := fun h => by
      simp only [CylinderField.slice, h, zero_mul] at hr0
      exact (mul_ne_zero hs (h1 hP hPt t₀).2.ne') hr0
    have h3 := congrArg (blowUp e) (hd t)
    rwa [blowUp_blowDown (h.isConfiguration t) (mul_ne_zero hs (h1 hP hPt t).2.ne'),
      blowUp_blowDown (h'.isConfiguration t) (mul_ne_zero hs' (h1 hP' hPt' t).2.ne')] at h3

end MonopoleFloer
