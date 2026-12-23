/-
Monopoles of the half-turn manifold for large perturbations along its axis.
-/
import Canon.Lemmas.SeibergWitten.HalfTurnNoMonopole
import Canon.Lemmas.SeibergWitten.HalfTurnWallClass
import Canon.Lemmas.SeibergWitten.HalfTurnSpectrum
import Canon.Lemmas.SeibergWitten.TorusLargePerturbation

/-!
# Large perturbations against the degree on the half-turn manifold

For a field `u` of the half-turn manifold with direction `n` in the twisted frame `e`, let `A` be
the integral of `n · (e 1 n × e 2 n)`, which depends on the Euler structure only.  If `R A ≤ 0`,
the perturbations near `R θ¹ ∧ θ²` have no monopole, however large `|R|` is: the double cover
reduces this to the flat three-torus.  The opposite of the pillowcase field has `A < 0`.

* `SeibergWitten.frameMatrix_rotation_of_orthonormal`: two positively oriented orthonormal frames
  differ by rotations.
* `SeibergWitten.apply_frame_of_rotation`, `SeibergWitten.abs_apply_frame_le_of_rotation`: a
  two-form in a rotated frame.
* `SeibergWitten.areaComponent_liftedField`: the degree density on the double cover.
* `SeibergWitten.not_isMonopole_halfTurn_of_axis_perturbation`: there is no monopole.
* `SeibergWitten.integral_areaComponent_neg_halfTurnPillowField`: the case of the opposite of the
  pillowcase field.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

section Rotation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- Two frames which are orthonormal for one metric and define one orientation differ by a
rotation. -/
theorem frameMatrix_rotation_of_orthonormal
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    {x : M} (hg : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (hg' : ∀ i j, g.inner x (e' i x) (e' j x) = if i = j then 1 else 0)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (σ : Fin 3 ≃ ι')
    (ho : ((he.toBasisAt (mem_univ x)).reindex σ).orientation =
      ((he'.toBasisAt (mem_univ x)).reindex σ).orientation) :
    frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1 ∧ (frameMatrix he e' x).det = 1 := by
  have hA : frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1 := by
    ext i j
    have h := hg' i j
    rw [← sum_frameMatrix_smul he e' i x, ← sum_frameMatrix_smul he e' j x] at h
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, hg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  refine ⟨hA, ?_⟩
  have hpos : 0 < (frameMatrix he e' x).det := by
    have h1 := dotProduct_cross_coeff_frame_pos he he' σ ho
    rw [triple_product_eq_det] at h1
    have h2 : frameMatrix he e' x = Matrix.of ![fun k => he.coeff k x (e' 0 x),
        fun k => he.coeff k x (e' 1 x), fun k => he.coeff k x (e' 2 x)] := by
      ext i j
      fin_cases i <;> rfl
    rw [h2]
    exact h1
  have h3 := congrArg Matrix.det hA
  rw [det_mul, det_transpose, det_one] at h3
  nlinarith

/-- The components of a two-form in a rotated frame are the rotated components. -/
theorem apply_frame_of_rotation (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {x : M} (hA : frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : (frameMatrix he e' x).det = 1)
    (β : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin 3) :
    β ![e' (i + 1) x, e' (i + 2) x] =
      ∑ p, frameMatrix he e' x i p * β ![e (p + 1) x, e (p + 2) x] := by
  conv_lhs => rw [← sum_frameMatrix_smul he e' (i + 1) x, ← sum_frameMatrix_smul he e' (i + 2) x]
  rw [apply_sum_smul_sum_smul β (fun k => e k x)]
  refine sum_mul_mul_of_rotation hA hdet (G := fun k l => β ![e k x, e l x]) (fun k l => ?_) i
  have h1 := β.map_swap ![e k x, e l x] (i := 0) (j := 1) (by decide)
  have h2 : ![e k x, e l x] ∘ (Equiv.swap (0 : Fin 2) 1) = ![e l x, e k x] := by
    funext m
    fin_cases m <;> simp
  rw [h2] at h1
  exact h1

/-- Components bounded by `ε` are bounded by `3 ε` in a rotated frame. -/
theorem abs_apply_frame_le_of_rotation (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {x : M} (hA : frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : (frameMatrix he e' x).det = 1)
    (β : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {ε : ℝ}
    (hβ : ∀ k, |β ![e (k + 1) x, e (k + 2) x]| ≤ ε) (i : Fin 3) :
    |β ![e' (i + 1) x, e' (i + 2) x]| ≤ 3 * ε := by
  rw [apply_frame_of_rotation he hA hdet β i]
  have hrow : ∑ p, frameMatrix he e' x i p ^ 2 = 1 := by
    have h := congrFun (congrFun hA i) i
    simpa [Matrix.mul_apply, pow_two] using h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ε fun p _ => ?_).trans (by simp)
  rw [abs_mul]
  have h1 : |frameMatrix he e' x i p| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, ← hrow]
    exact Finset.single_le_sum (fun p _ => sq_nonneg (frameMatrix he e' x i p))
      (Finset.mem_univ p)
  exact (mul_le_mul h1 (hβ p) (abs_nonneg _) zero_le_one).trans (one_mul ε).le

end Rotation

open Manifold.HalfTurn Manifold.FlatTorus

variable {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}

/-- **The degree density on the double cover.**  For a smooth field without zeros, the value of
`n · (∂₁ n × ∂₂ n)` for the lifted field in the coordinate frame is that of
`n · (e 1 n × e 2 n)` for the field at the image. -/
theorem areaComponent_liftedField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hu0 : ∀ Q, u Q ≠ 0) (q : FlatTorus 3) :
    areaComponent torusFrame
        (direction (isLocalFrameOn_torusFrame (d := 3)) (liftedField u)) 1 2 q =
      areaComponent HalfTurn.frame (direction HalfTurn.isLocalFrameOn_frame u) 1 2
        (HalfTurn.mk q) := by
  set nH := direction HalfTurn.isLocalFrameOn_frame u with hnH
  set m : FlatTorus 3 → Fin 3 → ℝ := nH ∘ HalfTurn.mk with hm
  set nT := direction (isLocalFrameOn_torusFrame (d := 3)) (liftedField u) with hnT
  have hms : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m :=
    HalfTurn.contMDiff_comp_mk (contMDiff_direction HalfTurn.isLocalFrameOn_frame u hu hu0)
  have hcomp : ∀ k y, nT y k = ∑ j, torusTwist y j k * m y j := by
    intro k y
    rw [hnT, direction_eq_mulVec isLocalFrameOn_liftedFrame isLocalFrameOn_torusFrame
      (frameMatrix_liftedFrame_torusFrame_rotation y).1]
    rw [(frameMatrix_liftedFrame y).2]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hm, hnH, Function.comp_apply,
      direction, coeff_liftedField]
  have hns : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ nT :=
    contMDiff_direction _ _ (contMDiff_liftedField hu) (liftedField_ne_zero hu0)
  have hmj : ∀ j y, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => m y j) y := fun j y =>
    ((contMDiff_pi_space.1 hms j) y).mdifferentiableAt (by simp)
  have hTj : ∀ i j y, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => torusTwist y i j) y := fun i j y =>
    ((contMDiff_torusTwist i j) y).mdifferentiableAt (by simp)
  have hd : ∀ a : Fin 3, a ≠ 0 → ∀ k, frameDeriv torusFrame a nT q k =
      ∑ j, torusTwist q j k * frameDeriv torusFrame a m q j := by
    intro a ha k
    have h1 : frameDeriv torusFrame a nT q k = frameDeriv torusFrame a (fun y => nT y k) q :=
      (frameDeriv_clm_apply (e := torusFrame) (i := a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
        ((hns q).mdifferentiableAt (by simp))).symm
    have h2 : ∀ j, frameDeriv torusFrame a m q j = frameDeriv torusFrame a (fun y => m y j) q :=
      fun j => (frameDeriv_clm_apply (e := torusFrame) (i := a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
        ((hms q).mdifferentiableAt (by simp))).symm
    rw [h1, funext (hcomp k)]
    refine (frameDeriv_finsetSum torusFrame a Finset.univ
      (fun j _ => (hTj j k q).mul (hmj j q))).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (frameDeriv_fun_mul torusFrame a (hTj j k q) (hmj j q)).trans ?_
    rw [frameDeriv_torusTwist, if_neg ha, h2 j]
    simp
  simp only [areaComponent, frameDeriv_frame_mk, torusTwistDeriv]
  rw [← hm, show nH (HalfTurn.mk q) = m q from rfl]
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, hcomp, hd 1 (by decide), hd 2 (by decide),
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [torusTwist_eq q]
  simp
  ring

/-- The degree on the double cover is twice the degree on the half-turn manifold. -/
theorem integral_areaComponent_liftedField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hu0 : ∀ Q, u Q ≠ 0) :
    ∫ q, areaComponent torusFrame
        (direction (isLocalFrameOn_torusFrame (d := 3)) (liftedField u)) 1 2 q ∂haar 3 =
      2 * ∫ Q, areaComponent HalfTurn.frame (direction HalfTurn.isLocalFrameOn_frame u) 1 2 Q
        ∂frameVolume HalfTurn.frame := by
  rw [integral_congr_ae (ae_of_all _ (areaComponent_liftedField hu hu0)),
    HalfTurn.integral_comp_mk, smul_eq_mul]

/-- **No monopole against the degree on the half-turn manifold.**  Let `e` be a frame orthonormal
for the metric and positively oriented, `u` a smooth field without zeros and `A` the integral of
`n · (e 1 n × e 2 n)` in the twisted frame.  If `R A ≤ 0` and `18 ε < |A|`, a two-form whose
components in `e` differ by at most `ε` from those of `R θ¹ ∧ θ²` has no monopole. -/
theorem not_isMonopole_halfTurn_of_axis_perturbation
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ Q i j, HalfTurn.metric.inner Q (e i Q) (e j Q) = if i = j then 1 else 0)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hu0 : ∀ Q, u Q ≠ 0) {R ε : ℝ}
    (hR : R * ∫ Q, areaComponent HalfTurn.frame (direction HalfTurn.isLocalFrameOn_frame u) 1 2 Q
      ∂frameVolume HalfTurn.frame ≤ 0)
    (hA : 18 * ε < |∫ Q, areaComponent HalfTurn.frame (direction HalfTurn.isLocalFrameOn_frame u)
      1 2 Q ∂frameVolume HalfTurn.frame|)
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ᵐ Q ∂frameVolume e, ∀ i, |η Q ![e (i + 1) Q, e (i + 2) Q] -
      frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => ![R, 0, 0]) Q
        ![e (i + 1) Q, e (i + 2) Q]| ≤ ε) (c : Configuration he) :
    ¬ IsMonopole he u η c := by
  intro hc
  have hf := HalfTurn.isLocalFrameOn_frame
  have heT := HalfTurn.isLocalFrameOn_liftedFrame
  have he₀ := isLocalFrameOn_torusFrame (d := 3)
  have hrot := fun Q => frameMatrix_rotation_of_orthonormal he hf HalfTurn.metric (hg Q)
    (fun i j => HalfTurn.inner_frame i j Q) _ ((ho Q).trans (HalfTurn.orientation_frame Q).symm)
  obtain ⟨c₁, -, hiff⟩ := exists_configuration_isMonopole_iff_of_rotation he hf
    (fun Q => (hrot Q).1) (fun Q => (hrot Q).2) hu hu0 η c
  set θ := frameTwoForm hf fun _ : HalfTurn => ![R, 0, 0] with hθ
  have hη₁ : ∀ᵐ Q ∂frameVolume HalfTurn.frame, ∀ k,
      |η Q ![HalfTurn.frame (k + 1) Q, HalfTurn.frame (k + 2) Q] - ![R, 0, 0] k| ≤ 3 * ε := by
    filter_upwards [(frameVolume_absolutelyContinuous_of_frames he hf).ae_le hη] with Q hQ k
    have h := abs_apply_frame_le_of_rotation he (hrot Q).1 (hrot Q).2 (η Q - θ Q)
      (fun i => by simpa using hQ i) k
    simpa [hθ, frameTwoForm_apply_succ] using h
  set ηT := frameTwoForm heT fun q k => η (HalfTurn.mk q)
    ![HalfTurn.frame (k + 1) (HalfTurn.mk q), HalfTurn.frame (k + 2) (HalfTurn.mk q)] with hηT
  obtain ⟨cT, hcT⟩ := exists_configuration_liftedFrame c₁
  have hmT := (hiff.1 hc).liftedFrame (ηT := ηT) hcT fun q k => frameTwoForm_apply_succ heT _ q k
  obtain ⟨c₂, -, hiff₂⟩ := exists_configuration_isMonopole_iff_of_rotation heT he₀
    (fun q => (frameMatrix_liftedFrame_torusFrame_rotation q).1)
    (fun q => (frameMatrix_liftedFrame_torusFrame_rotation q).2) (contMDiff_liftedField hu)
    (liftedField_ne_zero hu0) ηT cT
  have hA' := integral_areaComponent_liftedField hu hu0
  refine not_isMonopole_torusFrame_of_axis_perturbation (contMDiff_liftedField hu)
    (liftedField_ne_zero hu0) (R := R) (ε := 9 * ε) ?_ ?_ ?_ c₂ (hiff₂.1 hmT)
  · rw [hA']
    linarith
  · rw [hA', abs_mul, abs_two]
    linarith
  · filter_upwards [(HalfTurn.ae_comp_mk_iff _).2 hη₁] with q hq k
    set θT := frameTwoForm heT fun _ : FlatTorus 3 => ![R, 0, 0] with hθT
    have h := abs_apply_frame_le_of_rotation heT
      (frameMatrix_liftedFrame_torusFrame_rotation q).1
      (frameMatrix_liftedFrame_torusFrame_rotation q).2 (ηT q - θT q) (ε := 3 * ε)
      (fun i => by simpa [hηT, hθT, frameTwoForm_apply_succ] using hq i) k
    have h' : θT q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = if k = 0 then R else 0 := by
      rw [apply_frame_of_rotation heT (frameMatrix_liftedFrame_torusFrame_rotation q).1
        (frameMatrix_liftedFrame_torusFrame_rotation q).2 (θT q) k, (frameMatrix_liftedFrame q).2,
        torusTwist_eq q]
      fin_cases k <;> simp [hθT, frameTwoForm_apply_succ, Fin.sum_univ_three]
    rw [← h']
    simpa [mul_assoc] using h.trans (by linarith)

/-- The opposite of the pillowcase field has negative degree: its density is minus the Jacobian
of the pillowcase field. -/
theorem integral_areaComponent_neg_halfTurnPillowField :
    ∫ Q, areaComponent HalfTurn.frame
        (direction HalfTurn.isLocalFrameOn_frame fun Q => -halfTurnPillowField Q) 1 2 Q
        ∂frameVolume HalfTurn.frame =
      -∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  have hf := HalfTurn.isLocalFrameOn_frame
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction hf halfTurnPillowField) :=
    contMDiff_direction hf _ contMDiff_halfTurnPillowField halfTurnPillowField_ne_zero
  have hdir : direction hf (fun Q => -halfTurnPillowField Q) =
      fun Q => -direction hf halfTurnPillowField Q := by
    funext Q k
    simp [direction]
  have hd : ∀ (l : Fin 3) Q, frameDeriv HalfTurn.frame l
      (fun Q => -direction hf halfTurnPillowField Q) Q =
      -frameDeriv HalfTurn.frame l (direction hf halfTurnPillowField) Q := fun l Q =>
    frameDeriv_clm_apply HalfTurn.frame l (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
      ((hn Q).mdifferentiableAt (by simp))
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun Q => ?_)
  have h := curvature_halfTurnPillowField hf Q 0 0 0
  rw [curvature_frame] at h
  simp [curvature] at h
  rw [hdir, areaComponent, hd, hd]
  simp [← h]

end SeibergWitten
