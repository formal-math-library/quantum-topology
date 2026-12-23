/-
The monopoles of a flat cylinder are conjugate to the constant one.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Model
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.RotatedFlat
import Canon.Lemmas.SeibergWitten.SpinorConjugationEquation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.EndLimit
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.Straighten

/-!
# The monopoles of a flat cylinder

A monopole of a flat cylinder, conjugated to the first flat field and read in the flat frame along
the cover, is a periodic monopole of three-space tending to the constant solution at both ends,
so it has `β = 0` and `|α|² = 4`.  So half the conjugate of its spinor conjugates its field to
the flat one and itself to the constant spinor with zero gauge field, which is non-degenerate.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.FlatCylinder.exists_trivialisation`: the conjugation.
* `SeibergWitten.TorsionSide.TorusManifold.FlatCylinder.eq_zero_of_linearisation`: monopoles are
  non-degenerate.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Manifold Module AlgebraicTopology Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.FlatCylinder

open Cylinder

/-- A unit quaternion commuting with a direction keeps the part of a spinor normal to it. -/
theorem normalBetaSq_mul_of_commute {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) {g : ℍ[ℝ]}
    (hg : normSq g = 1) (h : star g * imQ m * g = imQ m) (q : ℍ[ℝ]) :
    normalBetaSq m (q * g) = normalBetaSq m q := by
  have hgg : g * star g = 1 := by rw [Quaternion.self_mul_star, hg, Quaternion.coe_one]
  have hcomm : g * imQ m = imQ m * g := by
    conv_lhs => rw [← h]
    rw [← mul_assoc, ← mul_assoc, hgg, one_mul]
  have hnorm : ‖q * g‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [pow_two, pow_two, ← Quaternion.normSq_eq_norm_mul_self,
      ← Quaternion.normSq_eq_norm_mul_self, map_mul, hg, mul_one]
  have hm' : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
    rw [← hm]
    simp [dotProduct, Fin.sum_univ_three, pow_two]
  have hk : ∀ k, cliffordCLM k (q * g) (q * g * imQ m) = cliffordCLM k q (q * imQ m) := fun k => by
    rw [show q * g * imQ m = q * imQ m * g by rw [mul_assoc, hcomm, ← mul_assoc]]
    simp only [cliffordCLM_apply, Quaternion.inner_def]
    congr 1
    rw [← mul_assoc (imQ _) _ g, star_mul]
    simp only [← mul_assoc]
    rw [mul_assoc q g, hgg, mul_one]
  have e1 := sum_direction_mul_cliffordCLM hm' (q * g)
  have e2 := sum_direction_mul_cliffordCLM hm' q
  simp only [hk, hnorm] at e1
  linarith

variable {W : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ W.H} {x : Fin n → ℝ}
  (K : W.FlatCylinder b x)

/-- The perturbation in the flat frame. -/
theorem form_frame (p : W.carrier) (k : Fin 3) :
    K.form p ![K.frame (k + 1) p, K.frame (k + 2) p] = 1 * (Pi.single 0 1 : Fin 3 → ℝ) k := by
  set T := turnMatrix (K.angle p)
  have hT : Tᵀ * Tᵀᵀ = 1 ∧ Tᵀ.det = 1 := by
    rw [Matrix.transpose_transpose, Matrix.det_transpose]
    exact ⟨mul_eq_one_comm.1 (turnMatrix_orthogonal _).1, (turnMatrix_orthogonal _).2⟩
  have hback : ∀ i, K.frame i p = ∑ a, Tᵀ i a • K.modelFrame a p := fun i => by
    have h := congrFun (congrFun (frameMatrix_eq_transpose K.isFrame K.isModelFrame (x := p)
      ((rotation_turnedFrame K.isFrame).1 p)) i)
    simp only [frameMatrix_turnedFrame K.isFrame, modelFrame] at h
    rw [← sum_frameMatrix_smul K.isModelFrame K.frame i p]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show T = turnMatrix (K.angle p) from rfl, ← h a]
    rfl
  rw [hback, hback, twoForm_apply_rotation _ (fun a => K.modelFrame a p) hT.1 hT.2 k]
  simp only [K.form_apply, one_mul]
  rw [K.direction_frame]
  show (Tᵀ *ᵥ (T *ᵥ Pi.single 0 1)) k = _
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (turnMatrix_orthogonal _).1, Matrix.one_mulVec]

/-- The flat frame is a flat region of its first field. -/
theorem isFlatRegion : IsFlatRegion K.isFrame (K.frame 0) univ :=
  ⟨isOpen_univ, fun p _ i j k => K.structureFunction_eq_zero i j k p,
    fun p _ => congrFun (direction_frame_eq K.isFrame 0) p⟩

theorem flatField_frame (i : Fin 3) (p : W.carrier) :
    flatField K.isFrame (K.frame 0) i p = K.frame i p := by
  simp only [flatField, direction_frame_eq K.isFrame 0]
  fin_cases i <;> simp [axisTurn, Fin.sum_univ_three]

theorem flatReading_frame (w : W.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) :
    flatReading K.isFrame (K.frame 0) w = w := by
  funext p
  have h1 : axisTurn (Pi.single 0 1 : Fin 3 → ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisTurn]
  simp only [flatReading, direction_frame_eq K.isFrame 0, h1, Matrix.one_mulVec]
  exact Prod.ext (ext_re_imVec (by simp [rotQ]) (by
    funext i; fin_cases i <;> simp [rotQ, imVec])) rfl

/-- **The flat reading of a monopole of the flat field is constant in size**: it has `β = 0` and
`|α|² = 4`. -/
theorem betaSq_eq_zero_and_alphaSq_eq {w : W.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w)
    (hsol : ∀ p, seibergWittenAt K.isModelFrame (K.frame 0) K.form p
      (w p, fun i => frameDeriv K.modelFrame i w p) = 0)
    (hend : ∀ ε > 0, ∃ T, ∀ p, T ≤ |K.height p| →
      betaSq (turnedBack K.angle w p).1 ≤ ε ∧ |alphaSq (turnedBack K.angle w p).1 - 4 * 1| ≤ ε)
    (p : W.carrier) :
    (turnedBack K.angle w p).1.imJ = 0 ∧ (turnedBack K.angle w p).1.imK = 0 ∧
      alphaSq (turnedBack K.angle w p).1 = 4 * 1 := by
  set wf := turnedBack K.angle w
  have hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun q => (⟨q, K.frame 0 q⟩ : TangentBundle (𝓡 3) W.carrier) :=
    contMDiff_totalSpace_of_isLocalFrameOn K.isFrame 0
  have hwf := fun q => seibergWittenAt_turnedBack K.isFrame K.contMDiff_angle hu hw (hsol q)
  obtain ⟨hΨ, heq⟩ := K.isFlatRegion.isRotatedFlatRegion.pullback hu K.isEndField_frame.ne_zero
    isOpen_univ K.contMDiff_cover.contMDiffOn (mapsTo_univ _ _)
    (fun y _ k => (K.mfderiv_cover y k).trans (K.flatField_frame k _).symm)
    (η := K.form)
    (η₀ := frameTwoForm isLocalFrameOn_stdFrame fun (_ : Fin 3 → ℝ) =>
      (1 : ℝ) • (Pi.single 0 1 : Fin 3 → ℝ))
    (fun y _ k => by
      rw [frameTwoForm_apply_succ, K.flatField_frame, K.flatField_frame, K.form_frame]
      rfl)
    (hwf p).1.contMDiffOn fun q _ => (hwf q).2
  simp only [K.flatReading_frame] at hΨ heq
  change ContDiffOn ℝ ∞ (fun y => wf (K.cover y)) univ at hΨ
  rw [contDiffOn_univ] at hΨ
  have hd : ∀ y, DifferentiableAt ℝ (fun z => wf (K.cover z)) y :=
    fun y => (hΨ.differentiable (by simp)) y
  obtain ⟨y, rfl⟩ := K.surjective_cover p
  obtain ⟨R, hR⟩ := K.exists_box
  have hper : ∀ l ∈ K.periods, ∀ z, wf (K.cover (z + l)) = wf (K.cover z) := fun l hl z => by
    rw [K.cover_add l hl]
  obtain ⟨hJ, hK, hα, -, -⟩ := monopole_eq_constant
    (ψ := fun z => (wf (K.cover z)).1) (a := fun z => (wf (K.cover z)).2)
    (r := 1) (R := R)
    (η := frameTwoForm isLocalFrameOn_stdFrame fun (_ : Fin 3 → ℝ) =>
      (1 : ℝ) • (Pi.single 0 1 : Fin 3 → ℝ))
    (contDiff_fst.comp (hΨ.of_le (WithTop.coe_le_coe.2 le_top)))
    (fun z k => by rw [frameTwoForm_apply_succ]; rfl)
    (contDiff_snd.comp (hΨ.of_le (WithTop.coe_le_coe.2 le_top)))
    (fun z => by
      refine Eq.trans ?_ (heq z (mem_univ z))
      congr 1
      refine Prod.ext rfl (funext fun i => ?_)
      rw [(hd z).hasFDerivAt.fst.fderiv, (hd z).hasFDerivAt.snd.fderiv]
      rfl)
    one_pos K.periods
    (fun z => let ⟨l, hl, h0, h1⟩ := hR z; ⟨l, hl, h0, h1, K.periods_two l hl⟩)
    (fun l hl z => by simp only [hper l hl z])
    (fun ε hε => (hend ε hε).imp fun T hT z hz => (hT _ (by rwa [K.height_cover])).1)
    (K.dense_periods.mono (image_mono fun l hl => ⟨hl, K.periods_two l hl⟩))
    (fun l hl z => by simp only [hper l hl z])
    (fun ε hε => (hend ε hε).imp fun T hT z hz => (hT _ (by rwa [K.height_cover])).2)
    y
  exact ⟨hJ, hK, hα⟩

/-- A monopole conjugated by a straightening map tends to the constant one along both ends. -/
theorem exists_height_close {u : W.Field} (hu : IsEndField K.isModelFrame (K.frame 0) u)
    {f : W.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole K.isModelFrame u K.form reference f) {g : W.carrier → ℍ[ℝ]} {a : ℝ}
    (hg1 : ∀ p, normSq (g p) = 1)
    (hfar : ∀ p, a < |K.height p| → direction K.isModelFrame u p =
      direction K.isModelFrame (K.frame 0) p)
    (hgc : ∀ p, imQ (direction K.isModelFrame (K.frame 0) p) =
      star (g p) * imQ (direction K.isModelFrame u p) * g p) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ p, T ≤ |K.height p| →
      betaSq (turnedBack K.angle
        (fun q => ((f q).1 * g q, (f q).2 + conjugationForm K.isModelFrame u g q)) p).1 ≤ ε ∧
      |alphaSq (turnedBack K.angle
        (fun q => ((f q).1 * g q, (f q).2 + conjugationForm K.isModelFrame u g q)) p).1 -
          4 * 1| ≤ ε := by
  obtain ⟨T, hT⟩ := exists_forall_close (he := K.isModelFrame) K.contMDiff_exhaustion.continuous
    K.isEndField_frame K.isRotatedFlatRegion K.endCoord_two
    (fun i y hy => K.preData.exhaustion_endMap i hy)
    (fun p hp => K.preData.exists_endMap_eq hp) K.preData.mfderiv_endMap K.dense_endCoord
    one_pos (η := K.form) (fun p _ => K.form_apply p) (R := reference) (fun _ _ => rfl) hu hf hε
  refine ⟨max (T + 1) (max a 0 + 1), fun p hp => ?_⟩
  have h1 : max a 0 + 1 ≤ |K.height p| := (le_max_right _ _).trans hp
  have h2 : T < K.exhaustion p := by
    have h3 : T + 1 ≤ |K.height p| := (le_max_left _ _).trans hp
    rcases lt_abs.1 (show 1 / 2 < |K.height p| by linarith [le_max_right a 0]) with h | h
    · rw [exhaustion, (heightAngle_of_le h.le).2]
      rw [abs_of_pos (by linarith)] at h3
      linarith
    · rw [exhaustion, (heightAngle_of_le_neg (by linarith)).2]
      rw [abs_of_neg (by linarith)] at h3
      linarith
  obtain ⟨e1, e2⟩ := hT p h2
  have hp' := hfar p (by linarith [le_max_left a 0])
  set m := direction K.isModelFrame (K.frame 0) p with hm
  have hd : m = ![Real.cos (K.angle p), 0, -Real.sin (K.angle p)] :=
    direction_turnedFrame K.isFrame p
  rw [hp'] at e1 e2
  obtain ⟨b1, b2⟩ := normalBetaSq_turnedBack (θ := K.angle)
    (fun q => ((f q).1 * g q, (f q).2 + conjugationForm K.isModelFrame u g q)) p
  have hcm : star (g p) * imQ m * g p = imQ m := by
    have h := hgc p
    rw [hp'] at h
    exact h.symm
  simp only [← hd] at b1 b2
  rw [normalBetaSq_mul_of_commute
    (dotProduct_direction_self _ _ (K.isEndField_frame.ne_zero p)) (hg1 p) hcm] at b1 b2
  rw [pow_two ‖(f p).1 * g p‖, ← Quaternion.normSq_eq_norm_mul_self, map_mul, hg1, mul_one,
    Quaternion.normSq_eq_norm_mul_self, ← pow_two] at b2
  rw [b1, b2]
  exact ⟨e2, e1⟩

/-- **The spinor of a monopole turns the flat field into its own.** -/
theorem normSq_and_conj_of_monopole {u : W.Field}
    (hu : IsEndField K.isModelFrame (K.frame 0) u) {f : W.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole K.isModelFrame u K.form reference f) (p : W.carrier) :
    normSq (f p).1 = 4 ∧ (4 : ℝ) • imQ (direction K.isModelFrame (K.frame 0) p) =
      (f p).1 * imQ (direction K.isModelFrame u p) * star (f p).1 := by
  obtain ⟨g, a, hg, hg1, hfar, hgc⟩ := K.exists_conjugating hu
  have hdir := contMDiff_direction K.isModelFrame u hu.contMDiff hu.ne_zero
  have hn1 : ∀ q, direction K.isModelFrame u q ⬝ᵥ direction K.isModelFrame u q = 1 := fun q =>
    dotProduct_direction_self _ u (hu.ne_zero q)
  obtain ⟨hJ, hK, hα⟩ := K.betaSq_eq_zero_and_alphaSq_eq
    (contMDiff_conjugated hdir hg hf.contMDiff)
    (fun q => seibergWittenAt_conjugated hdir hn1 hg hg1 hgc hf.contMDiff (hf.equation q))
    (fun ε hε => K.exists_height_close hu hf hg1 hfar hgc hε) p
  have hd : direction K.isModelFrame (K.frame 0) p =
      ![Real.cos (K.angle p), 0, -Real.sin (K.angle p)] := direction_turnedFrame K.isFrame p
  have hcs := Real.sin_sq_add_cos_sq (K.angle p)
  obtain ⟨q, hq⟩ : ∃ q, q = (f p).1 * g p := ⟨_, rfl⟩
  simp only [turnedBack, alphaSq, ← hq] at hJ hK hα
  simp [rotQ, imVec, turnMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hJ hK hα
  have hN : normSq q = 4 := by
    rw [Quaternion.normSq_def', hJ]
    linear_combination hα +
      (Real.cos (K.angle p) * q.imK + Real.sin (K.angle p) * q.imI) * hK -
        (q.imI ^ 2 + q.imK ^ 2) * hcs
  refine ⟨by rw [← hN, hq, map_mul, hg1, mul_one], ?_⟩
  set m := imQ (direction K.isModelFrame (K.frame 0) p) with hm
  have hcomm : q * m = m * q := by
    rw [hm, hd]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hJ] <;> linarith
  have hgg : g p * star (g p) = 1 := by
    rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
  have hq' : (f p).1 = q * star (g p) := by rw [hq, mul_assoc, hgg, mul_one]
  calc (4 : ℝ) • m = m * (q * star q) := by
        rw [Quaternion.self_mul_star, hN, Quaternion.mul_coe_eq_smul]
    _ = q * m * star q := by rw [hcomm, mul_assoc]
    _ = q * (star (g p) * imQ (direction K.isModelFrame u p) * g p) * star q := by
        rw [hm, hgc p]
    _ = _ := by rw [hq', star_mul, star_star]; simp only [mul_assoc]

/-- **Every monopole is conjugate to the constant one.** -/
theorem exists_trivialisation {u : W.Field} (hu : IsEndField K.isModelFrame (K.frame 0) u)
    {f : W.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole K.isModelFrame u K.form reference f) :
    ∃ G : W.carrier → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ p, normSq (G p) = 1) ∧
      (∀ p, imQ (direction K.isModelFrame (K.frame 0) p) =
        star (G p) * imQ (direction K.isModelFrame u p) * G p) ∧
      (∀ p, (f p).1 * G p = ((2 * √1 : ℝ) : ℍ[ℝ])) ∧
      ∀ p, (f p).2 + conjugationForm K.isModelFrame u G p = 0 := by
  have hkey := K.normSq_and_conj_of_monopole hu hf
  have hdir := contMDiff_direction K.isModelFrame u hu.contMDiff hu.ne_zero
  set G := fun p => (1 / 2 : ℝ) • star (f p).1 with hGdef
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (contMDiff_star_quaternion
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf.contMDiff))
  have hG1 : ∀ p, normSq (G p) = 1 := fun p => by
    simp only [G, Quaternion.normSq_smul, Quaternion.normSq_star, (hkey p).1]
    norm_num
  have hGc : ∀ p, imQ (direction K.isModelFrame (K.frame 0) p) =
      star (G p) * imQ (direction K.isModelFrame u p) * G p := fun p => by
    simp only [G, Quaternion.star_smul, star_star, smul_mul_assoc, mul_smul_comm]
    rw [← (hkey p).2, smul_smul, smul_smul]
    norm_num
  have hGψ : ∀ p, (f p).1 * G p = ((2 * √1 : ℝ) : ℍ[ℝ]) := fun p => by
    simp only [G, mul_smul_comm, Quaternion.self_mul_star, (hkey p).1]
    rw [← Quaternion.coe_smul]
    norm_num
  refine ⟨G, hG, hG1, hGc, hGψ, fun p => ?_⟩
  have hn1 : ∀ q, direction K.isModelFrame u q ⬝ᵥ direction K.isModelFrame u q = 1 := fun q =>
    dotProduct_direction_self _ u (hu.ne_zero q)
  have h := congrArg Prod.fst
    (seibergWittenAt_conjugated hdir hn1 hG hG1 hGc hf.contMDiff (hf.equation p))
  have hs := contMDiff_conjugated (he := K.isModelFrame) hdir hG hf.contMDiff
  set w := fun q => ((f q).1 * G q, (f q).2 + conjugationForm K.isModelFrame u G q)
  have hd : ∀ i, (frameDeriv K.modelFrame i w p).1 = 0 := fun i => by
    refine (frameDeriv_clm_apply K.modelFrame i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (hs.mdifferentiableAt (by simp))).symm.trans ?_
    show frameDeriv K.modelFrame i (fun q => (f q).1 * G q) p = 0
    simp only [hGψ]
    exact frameDeriv_fun_const _ i _ p
  refine (K.isParallelRegion.isParallelAt p (mem_univ p)).eq_zero_of_dirac_constant
    (s := 2 * √1) (by norm_num) ?_
  simp only [seibergWittenAt, hd, hGψ] at h
  exact h

/-- **Every monopole is non-degenerate.** -/
theorem eq_zero_of_linearisation {u : W.Field} (hu : IsEndField K.isModelFrame (K.frame 0) u)
    {f : W.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole K.isModelFrame u K.form reference f)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) K.isModelFrame))
    (hJ : ∀ᵐ p ∂frameVolume K.modelFrame,
      linearizationSymbol K.isModelFrame u p (f p).1 (f p).2 (J.1 p) = 0) : J = 0 := by
  obtain ⟨G, hG, hG1, hGc, hGψ, hGa⟩ := K.exists_trivialisation hu hf
  obtain ⟨N, hN⟩ := K.exists_bound_structureFunction
  obtain ⟨B, hB⟩ := K.exists_bound_frameDeriv_exhaustion
  exact K.isParallelRegion.eq_zero_of_conjugate
    ⟨K.isEndField_frame.contMDiff, K.isEndField_frame.ne_zero⟩ hN K.contMDiff_exhaustion
    K.isCompact_exhaustion_le hB (by norm_num : (2 * √1 : ℝ) ≠ 0)
    (contMDiff_direction _ u hu.contMDiff hu.ne_zero)
    (fun p => dotProduct_direction_self _ u (hu.ne_zero p)) hG hG1 hGc hGψ hGa J hJ

end SeibergWitten.TorsionSide.TorusManifold.FlatCylinder

end
