/-
Unperturbed monopoles of the half-turn manifold, through its double cover by the three-torus.
-/
import Canon.Lemmas.Manifold.HalfTurnLift
import Canon.Lemmas.SeibergWitten.FrameRotation.Monopole
import Canon.Lemmas.SeibergWitten.HalfTurnPillow
import Canon.Lemmas.SeibergWitten.TorusWeitzenbockField

/-!
# Monopoles of the half-turn manifold on its double cover

A monopole of the half-turn manifold pulls back to the three-torus, in the lift of the twisted
frame, and a rotation of the frame turns it into a monopole of the coordinate frame, where the
Weitzenböck argument kills the spinor.  So the monopole is reducible, and its gauge field has
vanishing curvature, which is impossible when the zero form is a restricted perturbation.

* `Manifold.HalfTurn.liftedFrame`: the lift of the twisted frame to the torus.
* `SeibergWitten.IsMonopole.liftedFrame`: monopoles pull back to the lifted frame.
* `SeibergWitten.ae_spinor_eq_zero_halfTurn`: the spinor of an unperturbed monopole vanishes.
* `SeibergWitten.not_isMonopole_zero_halfTurn`: there is no unperturbed monopole when the zero
  form is a restricted perturbation.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace HalfTurn

/-- The lift to the three-torus of the twisted frame of the half-turn manifold. -/
def liftedFrame (i : Fin 3) (q : FlatTorus 3) : TangentSpace (𝓡 3) q :=
  ∑ m, torusTwist q i m • FlatTorus.torusFrame m q

/-- The rotation is orthogonal of determinant one. -/
theorem torusTwist_mul_transpose (q : FlatTorus 3) :
    torusTwist q * (torusTwist q)ᵀ = 1 ∧ (torusTwist q).det = 1 := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  rw [torusTwist_proj]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * z 0)
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [twistMatrix] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp [twistMatrix]
    nlinarith

/-- The lift of a twisted field at the image of a point of `ℝ³` is the twisted field of `ℝ³`. -/
theorem liftedFrame_proj (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    liftedFrame i (FlatTorus.proj z) = twist i z := by
  have h : (∑ m, torusTwist (FlatTorus.proj z) i m • EuclideanSpace.single m (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = twist i z := by
    ext l
    simp [torusTwist_proj, twist_apply, Pi.single_apply]
  refine Eq.trans ?_ h
  rfl

/-- The lift of the twisted frame is a smooth frame of the torus. -/
theorem isLocalFrameOn_liftedFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ liftedFrame univ where
  linearIndependent {q} _ := by
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    have h : @Orthonormal ℝ (EuclideanSpace ℝ (Fin 3)) _ _ _ (Fin 3) (fun i => twist i z) :=
      orthonormal_iff_ite.2 fun i j => inner_twist i j z
    simp only [liftedFrame_proj]
    exact h.linearIndependent
  generating {q} _ := by
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    have h : @Orthonormal ℝ (EuclideanSpace ℝ (Fin 3)) _ _ _ (Fin 3) (fun i => twist i z) :=
      orthonormal_iff_ite.2 fun i j => inner_twist i j z
    simp only [liftedFrame_proj]
    exact (h.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  contMDiffOn i :=
    ContMDiffOn.sum_section fun m _ =>
      (contMDiff_torusTwist i m).contMDiffOn.smul_section
        (FlatTorus.contMDiff_torusFrame m).contMDiffOn

/-- The matrix of the lifted frame in the coordinate frame is the rotation, and that of the
coordinate frame in the lifted frame is its transpose. -/
theorem frameMatrix_liftedFrame (q : FlatTorus 3) :
    frameMatrix (FlatTorus.isLocalFrameOn_torusFrame (d := 3)) liftedFrame q = torusTwist q ∧
      frameMatrix isLocalFrameOn_liftedFrame FlatTorus.torusFrame q = (torusTwist q)ᵀ := by
  have h : frameMatrix (FlatTorus.isLocalFrameOn_torusFrame (d := 3)) liftedFrame q =
      torusTwist q :=
    SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul _ fun i => rfl
  refine ⟨h, ?_⟩
  rw [SeibergWitten.frameMatrix_eq_transpose FlatTorus.isLocalFrameOn_torusFrame
    isLocalFrameOn_liftedFrame, h]
  rw [h]
  exact (torusTwist_mul_transpose q).1

/-- Derivatives along the lifted frame are those along the twisted frame at the image. -/
theorem frameDeriv_liftedFrame_comp_mk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 3) (f : HalfTurn → V) (q : FlatTorus 3) :
    frameDeriv liftedFrame i (f ∘ mk) q = frameDeriv frame i f (mk q) := by
  rw [frameDeriv_frame_mk]
  simp only [frameDeriv, liftedFrame, map_sum, map_smul, torusTwistDeriv]
  rfl

/-- The Lie brackets of the lifted frame are those of the twisted frame. -/
theorem structureFunction_liftedFrame (i j k : Fin 3) (q : FlatTorus 3) :
    structureFunction isLocalFrameOn_liftedFrame i j k q = structureConst i j k := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  have hV : ∀ k, MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun q : FlatTorus 3 => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q
        (liftedFrame k q) : TangentBundle (𝓡 3) (FlatTorus 3))) (FlatTorus.proj z) :=
    fun k => ((isLocalFrameOn_liftedFrame.contMDiffOn k).contMDiffAt
      Filter.univ_mem).mdifferentiableAt (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have h := VectorField.mpullback_mlieBracket (I := 𝓡 3) (I' := 𝓡 3) (n := ∞)
    (f := (FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3)) (V := liftedFrame i)
    (W := liftedFrame j) (x₀ := z) (hV i) (hV j) (FlatTorus.contMDiff_proj ∞ z) h2
  have hpull : ∀ k, VectorField.mpullback (𝓡 3) (𝓡 3)
      (FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3) (liftedFrame k) = twist k :=
    fun k => funext fun y => (FlatTorus.mfderiv_proj_inverse_apply y _).trans (liftedFrame_proj k y)
  have hb : ∀ V' W' : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x,
      V' = twist i → W' = twist j →
        VectorField.mlieBracket (𝓡 3) V' W' z = ∑ k, structureConst i j k • twist k z := by
    intro V' W' hV' hW'
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    subst hV' hW'
    rw [VectorField.lieBracketWithin_univ]
    exact lieBracket_twist i j z
  have h1 : VectorField.mpullback (𝓡 3) (𝓡 3)
      (FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3)
      (VectorField.mlieBracket (𝓡 3) (liftedFrame i) (liftedFrame j)) z =
      VectorField.mlieBracket (𝓡 3) (liftedFrame i) (liftedFrame j) (FlatTorus.proj z) :=
    FlatTorus.mfderiv_proj_inverse_apply z _
  have key : VectorField.mlieBracket (𝓡 3) (liftedFrame i) (liftedFrame j) (FlatTorus.proj z) =
      ∑ k, structureConst i j k • liftedFrame k (FlatTorus.proj z) := by
    simp only [liftedFrame_proj]
    exact (h1.symm.trans h).trans (hb _ _ (hpull i) (hpull j))
  rw [structureFunction, key]
  exact isLocalFrameOn_liftedFrame.coeff_sum_smul (mem_univ _) _ k

end HalfTurn

end Manifold

namespace SeibergWitten

open Manifold.HalfTurn Manifold.FlatTorus

variable {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}

/-- The lift to the torus of a vector field of the half-turn manifold. -/
def liftedField (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q) (q : FlatTorus 3) :
    TangentSpace (𝓡 3) q :=
  ∑ j, HalfTurn.isLocalFrameOn_frame.coeff j (HalfTurn.mk q) (u (HalfTurn.mk q)) •
    liftedFrame j q

/-- The coordinates of the lifted field in the lifted frame are those of the field. -/
theorem coeff_liftedField (j : Fin 3) (q : FlatTorus 3) :
    isLocalFrameOn_liftedFrame.coeff j q (liftedField u q) =
      HalfTurn.isLocalFrameOn_frame.coeff j (HalfTurn.mk q) (u (HalfTurn.mk q)) :=
  isLocalFrameOn_liftedFrame.coeff_sum_smul (mem_univ q) _ j

/-- At a point the Seiberg-Witten map of the lifted frame and field, for a two-form with the
components of `η` in the lifted frame, is that of the twisted frame and of `η` at the image. -/
theorem seibergWittenAt_liftedFrame {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    {ηT : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ} (q : FlatTorus 3)
    (hη : ∀ k, ηT q ![liftedFrame (k + 1) q, liftedFrame (k + 2) q] =
      η (HalfTurn.mk q) ![HalfTurn.frame (k + 1) (HalfTurn.mk q),
        HalfTurn.frame (k + 2) (HalfTurn.mk q)])
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt isLocalFrameOn_liftedFrame (liftedField u) ηT q J =
      seibergWittenAt HalfTurn.isLocalFrameOn_frame u η (HalfTurn.mk q) J := by
  have hd : direction isLocalFrameOn_liftedFrame (liftedField u) =
      direction HalfTurn.isLocalFrameOn_frame u ∘ HalfTurn.mk := by
    funext q'
    simp only [Function.comp_apply, direction, coeff_liftedField]
  have hd' : (fun y => imQ (direction isLocalFrameOn_liftedFrame (liftedField u) y)) =
      (fun y => imQ (direction HalfTurn.isLocalFrameOn_frame u y)) ∘ HalfTurn.mk := by
    rw [hd]
    rfl
  have hs : ∀ i, spinCoeff isLocalFrameOn_liftedFrame i q =
      spinCoeff HalfTurn.isLocalFrameOn_frame i (HalfTurn.mk q) := by
    intro i
    simp only [spinCoeff, frameLeviCivitaCoeff, structureFunction_liftedFrame,
      structureFunction_frame]
    rfl
  have hD : ∀ i, frameDeriv liftedFrame i
      (fun y => imQ (direction isLocalFrameOn_liftedFrame (liftedField u) y)) q =
      frameDeriv HalfTurn.frame i
        (fun y => imQ (direction HalfTurn.isLocalFrameOn_frame u y)) (HalfTurn.mk q) := fun i => by
    rw [hd', frameDeriv_liftedFrame_comp_mk]
  have hD' : ∀ i, frameDeriv liftedFrame i
      (direction isLocalFrameOn_liftedFrame (liftedField u)) q =
      frameDeriv HalfTurn.frame i (direction HalfTurn.isLocalFrameOn_frame u) (HalfTurn.mk q) :=
    fun i => by rw [hd, frameDeriv_liftedFrame_comp_mk]
  simp only [seibergWittenAt, dirac, spinorDeriv, curvature, hs, hD, hD',
    structureFunction_liftedFrame, structureFunction_frame, hη]
  simp only [hd, Function.comp_apply]

/-- The lift of a smooth field is smooth, and it has no zeros if the field has none. -/
theorem contMDiff_liftedField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => (⟨q, liftedField u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) :=
  contMDiffOn_univ.1 <| ContMDiffOn.sum_section fun j _ =>
    (HalfTurn.contMDiff_comp_mk
      (((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contMDiff.comp
        (contMDiff_frame_coeff HalfTurn.isLocalFrameOn_frame hu)))).contMDiffOn.smul_section
      (isLocalFrameOn_liftedFrame.contMDiffOn j)

/-- The lift of a field without zeros has no zeros. -/
theorem liftedField_ne_zero (hu0 : ∀ Q, u Q ≠ 0) (q : FlatTorus 3) : liftedField u q ≠ 0 := by
  intro h
  apply hu0 (HalfTurn.mk q)
  rw [HalfTurn.isLocalFrameOn_frame.coeff_sum_eq u (mem_univ (HalfTurn.mk q))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← coeff_liftedField j q, h, map_zero, zero_smul]

/-- A configuration of the twisted frame pulls back to one of the lifted frame. -/
theorem exists_configuration_liftedFrame (c : Configuration HalfTurn.isLocalFrameOn_frame) :
    ∃ cT : Configuration isLocalFrameOn_liftedFrame,
      ∀ᵐ q ∂frameVolume liftedFrame, cT.1 q = c.1 (HalfTurn.mk q) := by
  have heT := isLocalFrameOn_liftedFrame
  have he₀ := isLocalFrameOn_torusFrame (d := 3)
  have hTmem : MemLp (fun q => c.1 (HalfTurn.mk q)) 2 (haar 3) :=
    (HalfTurn.memLp_comp_mk_iff 2).2 (Lp.memLp c.1)
  have hTmem' : MemLp (fun q => c.1 (HalfTurn.mk q)) 2 (frameVolume liftedFrame) := by
    have h : MemFrameL2Sobolev he₀ 0 (fun q => c.1 (HalfTurn.mk q)) :=
      hTmem.mono_measure frameVolume_torusFrame_eq_haar.le
    exact h.of_frames he₀ heT
  have hmem : MemLp (fun Q => c.1 Q) 2 (frameVolume HalfTurn.frame) := Lp.memLp c.1
  have hweak : ∀ i, IsWeakFrameDeriv heT i (fun q => (c.1 (HalfTurn.mk q)).1)
      (fun q => (c.1 (HalfTurn.mk q)).2 i) := by
    intro i
    have h := IsWeakFrameDeriv.of_frames he₀ heT
      (fun m => HalfTurn.isWeakFrameDeriv_torusFrame_comp_mk hmem.fst
        (fun i => (memLp_pi_iff.mp hmem.snd) i) c.2 m) i
    refine h.congr (ae_eq_refl _) (ae_of_all _ fun q => ?_)
    have hT := (torusTwist_mul_transpose q).1
    simp only [(frameMatrix_liftedFrame q).1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single i]
    · have h1 := congrFun (congrFun hT i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      rw [h1, one_smul]
    · intro l _ hl
      have h1 := congrFun (congrFun hT i) l
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne (Ne.symm hl)] at h1
      rw [h1, zero_smul]
    · simp
  refine ⟨⟨hTmem'.toLp _, fun i => (hweak i).congr ?_ ?_⟩, hTmem'.coeFn_toLp⟩
  · filter_upwards [hTmem'.coeFn_toLp] with q hq
    rw [hq]
  · filter_upwards [hTmem'.coeFn_toLp] with q hq
    rw [hq]

/-- The pull-back of a monopole is a monopole, for a two-form with the components of the
perturbation in the lifted frame. -/
theorem IsMonopole.liftedFrame {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    {ηT : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration HalfTurn.isLocalFrameOn_frame}
    {cT : Configuration isLocalFrameOn_liftedFrame}
    (hc : IsMonopole HalfTurn.isLocalFrameOn_frame u η c)
    (hcT : ∀ᵐ q ∂frameVolume HalfTurn.liftedFrame, cT.1 q = c.1 (HalfTurn.mk q))
    (hη : ∀ q k, ηT q ![HalfTurn.liftedFrame (k + 1) q, HalfTurn.liftedFrame (k + 2) q] =
      η (HalfTurn.mk q) ![HalfTurn.frame (k + 1) (HalfTurn.mk q),
        HalfTurn.frame (k + 2) (HalfTurn.mk q)]) :
    IsMonopole isLocalFrameOn_liftedFrame (liftedField u) ηT cT := by
  have hac : frameVolume HalfTurn.liftedFrame ≪ haar 3 := by
    rw [← frameVolume_torusFrame_eq_haar]
    exact frameVolume_absolutelyContinuous_of_frames isLocalFrameOn_torusFrame
      isLocalFrameOn_liftedFrame
  filter_upwards [hcT, hac.ae_le ((HalfTurn.ae_comp_mk_iff _).2 hc)] with q hq hq'
  rw [hq, seibergWittenAt_liftedFrame q (hη q)]
  exact hq'

/-- The matrix of the coordinate frame in the lifted frame is a rotation. -/
theorem frameMatrix_liftedFrame_torusFrame_rotation (q : FlatTorus 3) :
    frameMatrix isLocalFrameOn_liftedFrame torusFrame q *
        (frameMatrix isLocalFrameOn_liftedFrame torusFrame q)ᵀ = 1 ∧
      (frameMatrix isLocalFrameOn_liftedFrame torusFrame q).det = 1 := by
  rw [(frameMatrix_liftedFrame q).2, transpose_transpose, det_transpose]
  exact ⟨mul_eq_one_comm.mp (torusTwist_mul_transpose q).1, (torusTwist_mul_transpose q).2⟩

/-- **Unperturbed monopoles of the half-turn manifold have no spinor**, for every smooth field
without zeros and the twisted frame. -/
theorem ae_spinor_eq_zero_halfTurn
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hu0 : ∀ Q, u Q ≠ 0) {c : Configuration HalfTurn.isLocalFrameOn_frame}
    (hc : IsMonopole HalfTurn.isLocalFrameOn_frame u 0 c) :
    ∀ᵐ Q ∂frameVolume HalfTurn.frame, (c.1 Q).1.1 = 0 := by
  have heT := isLocalFrameOn_liftedFrame
  have he₀ := isLocalFrameOn_torusFrame (d := 3)
  have hw := contMDiff_liftedField hu
  have hw0 := liftedField_ne_zero hu0
  have hac' : haar 3 ≪ frameVolume HalfTurn.liftedFrame := by
    rw [← frameVolume_torusFrame_eq_haar]
    exact frameVolume_absolutelyContinuous_of_frames heT he₀
  obtain ⟨cT, hcT⟩ := exists_configuration_liftedFrame c
  have hmT := hc.liftedFrame (ηT := 0) hcT fun q k => rfl
  -- rotate to the coordinate frame
  have hA := fun q => (frameMatrix_liftedFrame_torusFrame_rotation q).1
  have hdet := fun q => (frameMatrix_liftedFrame_torusFrame_rotation q).2
  obtain ⟨c', hc', hiff⟩ := exists_configuration_isMonopole_iff_of_rotation heT he₀ hA hdet hw hw0
    0 cT
  have h0 := IsMonopole.ae_spinor_eq_zero_torusFrame hw hw0
    (ae_of_all _ fun q k => by simp) (hiff.1 hmT)
  rw [ae_frameVolume_torusFrame_eq_ae_haar] at hc'
  refine (HalfTurn.ae_comp_mk_iff _).1 ?_
  filter_upwards [h0, hc', hac'.ae_le hcT] with q hq hq' hq''
  rw [hq', hq''] at hq
  exact (rotQ_eq_zero_iff (hA q)).1 hq

/-- **No unperturbed monopole off the wall.**  On the half-turn manifold with its twisted frame,
for the spin-c structure of a smooth field without zeros whose wall does not contain the zero
form, the unperturbed Seiberg-Witten equations have no solution of class `L²_1`: the spinor of a
solution would vanish, and its gauge field would have vanishing curvature. -/
theorem not_isMonopole_zero_halfTurn
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hu0 : ∀ Q, u Q ≠ 0) {k : ℕ}
    (h0 : 0 ∈ restrictedPerturbations HalfTurn.isLocalFrameOn_frame u k)
    (c : Configuration HalfTurn.isLocalFrameOn_frame) :
    ¬ IsMonopole HalfTurn.isLocalFrameOn_frame u 0 c := by
  intro hc
  refine h0.2 ⟨frameSobolevJetsMap HalfTurn.isLocalFrameOn_frame
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) c, ?_⟩
  filter_upwards [hc, ae_spinor_eq_zero_halfTurn hu hu0 hc,
    frameSobolevJetsMap_ae HalfTurn.isLocalFrameOn_frame
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) c] with Q hQ hψ hJ i
  have h := congrFun (congrArg Prod.snd hQ) i
  simp only [seibergWittenAt, hψ] at h
  rw [hJ]
  simp [quadratic, spinorInner, clifford] at h ⊢
  linarith

end SeibergWitten
