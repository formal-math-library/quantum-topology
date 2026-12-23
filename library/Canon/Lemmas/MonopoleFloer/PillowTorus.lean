/-
The pillowcase spin-c structure of the flat three-torus has no monopoles on the blow-up.
-/
import Canon.MonopoleFloer.CriticalPoint
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.PillowCurvaturePeriod
import Canon.Lemmas.SeibergWitten.PillowFieldHalfSpace
import Canon.Lemmas.SeibergWitten.TorusWeitzenbockField

/-!
# The pillowcase structure of the flat three-torus in monopole Floer theory

The first Chern class of the spin-c structure of the pillowcase field is not torsion, so no
connection on the determinant line is flat, and with it the unperturbed gradient has no zero
with vanishing spinor.  By the Weitzenböck formula of the flat metric it has none with a spinor
either.  So the blow-up has no critical point at all.

* `MonopoleFloer.not_hasFlatConnection_pillow`: no connection is flat.
* `MonopoleFloer.not_isCriticalPoint_pillow`: there is no critical point for the perturbation `0`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus Manifold.FrameHodge MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- **No connection on the determinant line of the pillowcase structure is flat.** -/
theorem not_hasFlatConnection_pillow :
    ¬ HasFlatConnection (isLocalFrameOn_torusFrame (d := 3)) pillowField := by
  rintro ⟨a, ha, hF⟩
  let J := smoothJet (isLocalFrameOn_torusFrame (d := 3)) ha
  have hae : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
      curvature isLocalFrameOn_torusFrame pillowField x (J.1 x).1 (J.1 x).2 (2 + 1) (2 + 2) = 0 := by
    filter_upwards [coeFn_smoothJet (isLocalFrameOn_torusFrame (d := 3)) ha] with x hx
    have h1 : (fun i j => frameDeriv torusFrame i (fun y => a y j) x) =
        fun i => frameDeriv torusFrame i a x := by
      funext i j
      exact frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.proj (R := ℝ) j)
        (ha.mdifferentiableAt (by simp))
    have h2 := congrFun (congrFun hF x) 2
    rw [hx]
    simpa [starCurvature, h1] using h2
  have h := (integral_curvature_pillowField J 2).2
  rw [integral_eq_zero_of_ae hae, if_pos rfl] at h
  linarith [integral_pillowJacobian_pos]

variable {c : BlownUp (FlatTorus 3)}

/-- **The pillowcase structure has no critical points** for the unperturbed gradient of the flat
metric. -/
theorem not_isCriticalPoint_pillow :
    ¬ IsCriticalPoint (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 c := by
  rintro ⟨⟨⟨ha, hφ⟩, -, hnorm⟩, hV⟩
  set he := isLocalFrameOn_torusFrame (d := 3) with hhe
  have h1 : (gradient he pillowField 0 c.blowDown).1 = 0 := congrArg Prod.fst hV
  have h2 : rate he pillowField 0 c * c.radius = 0 := congrArg (fun v => v.2.1) hV
  have h3 : ∀ y, spinorGradient he pillowField 0 c y -
      rate he pillowField 0 c • c.spinor y = 0 := congrFun (congrArg (fun v => v.2.2) hV)
  rcases eq_or_ne c.radius 0 with hr | hr
  · refine not_hasFlatConnection_pillow ⟨c.form, ha, funext fun y => funext fun k => ?_⟩
    have := congrFun (congrFun h1 y) k
    simpa [gradient, BlownUp.blowDown, hr, quadratic, spinorInner, spinorSMul] using this
  · have hrate : rate he pillowField 0 c = 0 := by simpa [hr] using h2
    have hD : ∀ y, diracOperator he pillowField c.form c.spinor y = 0 := fun y => by
      simpa [spinorGradient, blownPerturbation, hr, hrate] using h3 y
    let F : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) := fun y => ((2 * c.radius) • c.spinor y, c.form y)
    have hsp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (2 * c.radius) • c.spinor y :=
      ((2 * c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
    have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ F := hsp.prodMk_space ha
    have hd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) F y := fun y =>
      hF.mdifferentiableAt (by simp)
    have hd1 : ∀ i y, (frameDeriv torusFrame i F y).1 =
        (2 * c.radius) • frameDeriv torusFrame i c.spinor y := fun i y =>
      (frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (hd y)).symm.trans (frameDeriv_clm_apply torusFrame i
          ((2 * c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]) (hφ.mdifferentiableAt (by simp)))
    have hd2 : ∀ i y, (frameDeriv torusFrame i F y).2 =
        fun j => frameDeriv torusFrame i (fun z => c.form z j) y := fun i y => by
      funext j
      exact (frameDeriv_clm_apply torusFrame i ((ContinuousLinearMap.proj (R := ℝ) j).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) (hd y)).symm
    let C : Configuration he := smoothJet he hF
    have hmono : IsMonopole he pillowField 0 C := by
      filter_upwards [coeFn_smoothJet he hF] with x hx
      rw [show (C.1 x) = (F x, fun i => frameDeriv torusFrame i F x) from hx]
      refine Prod.ext ?_ (funext fun k => ?_)
      · have hd0 : SeibergWitten.dirac he pillowField x (c.form x) (c.spinor x)
            (fun i => frameDeriv torusFrame i c.spinor x) = 0 := by
          simpa [diracOperator] using hD x
        simp only [seibergWittenAt, hd1, F, Prod.fst_zero]
        exact (dirac_smul he pillowField x (c.form x) (2 * c.radius) (c.spinor x)
          fun i => frameDeriv torusFrame i c.spinor x).trans (by rw [hd0, smul_zero])
      · have hq : ∀ (r : ℝ) (ψ : ℍ[ℝ]),
            (quadratic (direction he pillowField x) (r • ψ) (Pi.single k 1)).im =
              r ^ 2 * (quadratic (direction he pillowField x) ψ (Pi.single k 1)).im := fun r ψ => by
          simp only [im_quadratic_single_eq, unitPairing, Fin.sum_univ_three, Quaternion.star_smul,
            smul_mul_assoc, mul_smul_comm, smul_smul, Quaternion.re_smul, smul_eq_mul]
          ring
        have := congrFun (congrFun h1 x) k
        simp only [gradient, BlownUp.blowDown, starCurvature, Pi.zero_apply, Prod.fst_zero,
          add_zero, Pi.smul_apply, hq] at this
        simp only [seibergWittenAt, hd2, F, Pi.zero_apply, Prod.snd_zero, hq]
        simp at this ⊢
        linarith
    have h0 := hmono.ae_spinor_eq_zero_torusFrame contMDiff_pillowField pillowField_ne_zero
      (Filter.Eventually.of_forall fun q k => rfl)
    rw [← frameVolume_torusFrame_eq_haar] at h0
    have hz : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ‖c.spinor x‖ ^ 2 = (0 : ℝ) := by
      filter_upwards [h0, coeFn_smoothJet he hF] with x hx hx'
      have hx'' : (2 * c.radius) • c.spinor x = 0 := by
        rw [show (C.1 x) = (F x, fun i => frameDeriv torusFrame i F x) from hx'] at hx
        exact hx
      rcases smul_eq_zero.1 hx'' with h | h
      · exact absurd h (by simp [hr])
      · simp [h]
    rw [integral_eq_zero_of_ae hz] at hnorm
    exact zero_ne_one hnorm

end MonopoleFloer

end
