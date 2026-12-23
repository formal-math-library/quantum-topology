/-
The wall of the flat three-torus depends on the smooth Euler structure only.
-/
import Canon.Lemmas.Manifold.TorusFrameHalfSpace
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.PillowClass
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation
import Canon.Lemmas.SeibergWitten.TorusBaseCurvature

/-!
# The restricted perturbations of the three-torus and the Euler structure

The restricted perturbation space `P_k (σ)` is defined with a frame and a vector field.  On the
flat three-torus it depends only on the orientation of the frame and on the smooth Euler
structure of the field, as the condition `[η] ≠ 2π c(σ)` of the source does.

## Main results

* `SeibergWitten.restrictedPerturbations_eq_of_orientation_eq`: on a compact three-manifold two
  frames which define the same orientation at every point have the same restricted
  perturbations.
* `SeibergWitten.integral_halfChernForm_torusFrame_eq_of_homologous`: the periods of the form
  `n^* (area form) / 4π` over the coordinate two-tori are the same for homologous fields.
* `SeibergWitten.restrictedPerturbations_flatTorus_eq_of_homologous`: the restricted
  perturbations for a positively oriented frame and a smooth field without zeros are those for
  the coordinate frame and any homologous field.
-/

open scoped Manifold ContDiff Real Matrix
open Set MeasureTheory Manifold Manifold.FlatTorus Module

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **The restricted perturbations depend on the orientation of the frame only.**  On a compact
Hausdorff three-manifold without boundary, two smooth frames which define the same orientation
of the tangent space at every point, orthonormal for any two metrics, have the same restricted
perturbation spaces `P_k (σ)`, for every smooth vector field without zeros. -/
theorem restrictedPerturbations_eq_of_orientation_eq [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (σ : Fin 3 ≃ ι')
    (h : ∀ x, ((he.toBasisAt (mem_univ x)).reindex σ).orientation =
      ((he'.toBasisAt (mem_univ x)).reindex σ).orientation)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k := by
  refine restrictedPerturbations_eq_of_det_pos he he' (fun x => ?_) hu hu0 k
  have h1 := dotProduct_cross_coeff_frame_pos he he' σ (h x)
  rw [triple_product_eq_det] at h1
  have h2 : frameMatrix he e' x = Matrix.of ![fun k => he.coeff k x (e' 0 x),
      fun k => he.coeff k x (e' 1 x), fun k => he.coeff k x (e' 2 x)] := by
    ext i j
    fin_cases i <;> rfl
  rw [h2]
  exact h1

end General

section Torus

/-- On the flat three-torus, the integral of the wedge product of the coordinate one-form
`dqᵢ`, the angular form of the character `exp (2 π i qᵢ)`, with the form
`n^* (area form) / 4π` of a smooth vector field without zeros is the period of that two-form
over the coordinate two-torus: the integral of its value on the coordinate fields
`e (i + 1), e (i + 2)`. -/
theorem integral_wedgeOne_angularForm_torusPhase_halfChernForm
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ x, u x ≠ 0) (i : Fin 3) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (angularForm (𝓡 3) (torusPhase (Pi.single i 1 : Fin 3 → ℤ))) (halfChernForm he u)) =
      ∫ q, halfChernForm he u q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 := by
  have hdir : ContDiff ℝ ∞ (direction he u ∘ proj) :=
    (contMDiff_iff_contDiff_comp_proj _).1 (contMDiff_direction he u hu hu0)
  have hdir1 : ∀ l, ContDiff ℝ 1 ((fun y => direction he u y l) ∘ proj) := fun l =>
    ((contDiff_pi.1 hdir) l).of_le (by simp)
  have hω : Continuous (pullback (halfChernForm he u)) :=
    continuous_pullback_halfChernForm he u hdir1
  have hc : Continuous (pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 3) (torusPhase (Pi.single i 1 : Fin 3 → ℤ))) (halfChernForm he u))) :=
    Gauge.continuous_wedgeOneAt _
      (continuous_pullback_angularForm ((contDiff_torusPhase _).of_le (by simp))) hω
  have hcoef : ∀ z : EuclideanSpace ℝ (Fin 3),
      pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (angularForm (𝓡 3) (torusPhase (Pi.single i 1 : Fin 3 → ℤ))) (halfChernForm he u)) z
          (fun l => EuclideanSpace.single l (1 : ℝ)) =
      halfChernForm he u (proj z) ![torusFrame (i + 1) (proj z), torusFrame (i + 2) (proj z)] := by
    intro z
    have h := wedgeOneAt_mul_apply_three
      (pullback (angularForm (𝓡 3) (torusPhase (Pi.single i 1 : Fin 3 → ℤ))) z)
      (pullback (halfChernForm he u) z) (fun l => EuclideanSpace.single l (1 : ℝ))
    refine h.trans ?_
    simp only [angularForm_torusPhase_apply_single]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp only [Pi.single_eq_same, Int.cast_one, one_mul]
    rfl
  have hg : Continuous fun q : FlatTorus 3 =>
      halfChernForm he u q ![torusFrame (i + 1) q, torusFrame (i + 2) q] := by
    refine isQuotientMap_proj.continuous_iff.2 ?_
    exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      ![EuclideanSpace.single (i + 1) (1 : ℝ),
        EuclideanSpace.single (i + 2) (1 : ℝ)]).continuous.comp hω).congr fun z => rfl
  rw [integral_flatTorus_of_continuous 3 hc, integral_haar_eq_integral_unitBox
    hg.aestronglyMeasurable]
  simp only [hcoef]
  rfl

/-- **The periods of the form of `c₁(det S) / 2` depend on the Euler structure only.**  On the
flat three-torus, homologous smooth vector fields without zeros have two-forms
`n^* (area form) / 4π` with the same periods over the coordinate two-tori. -/
theorem integral_halfChernForm_torusFrame_eq_of_homologous
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u v : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hv0 : ∀ x, v x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) (i : Fin 3) :
    ∫ q, halfChernForm he u q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 =
      ∫ q, halfChernForm he v q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 := by
  have : LocallyPathConnectedSpace (FlatTorus 3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)
  rw [← integral_wedgeOne_angularForm_torusPhase_halfChernForm he hu hu0 i,
    ← integral_wedgeOne_angularForm_torusPhase_halfChernForm he hv hv0 i]
  exact integral_wedgeOne_halfChernForm_eq_of_homologous (FlatTorus.orientation 3) he
    (orientation_torusFrame 3)
    ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _))
    (norm_torusPhase _) hu hu0 hv hv0 h

/-- **The wall of the three-torus depends on the Euler structure only.**  On the flat
three-torus with its coordinate frame, homologous smooth vector fields without zeros have the
same restricted perturbation spaces `P_k (σ)`: the wall is the class `2π c₁(det S)`, which is
the same for the two fields. -/
theorem restrictedPerturbations_torusFrame_eq_of_homologous
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u v : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hv0 : ∀ x, v x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he v k := by
  have key : ∀ {w : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
      (hw : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hw0 : ∀ x, w x ≠ 0)
      (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ),
      η ∈ restrictedPerturbations he w k ↔ η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 ≠
          4 * π * ∫ q, halfChernForm he w q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
            ∂haar 3 := by
    intro w hw hw0 η
    have hdirm := contMDiff_direction he w hw hw0
    have hdir : ContDiff ℝ ∞ (direction he w ∘ proj) :=
      (contMDiff_iff_contDiff_comp_proj _).1 hdirm
    have hω : Continuous (pullback (halfChernForm he w)) :=
      continuous_pullback_halfChernForm he w fun l => ((contDiff_pi.1 hdir) l).of_le (by simp)
    rw [mem_restrictedPerturbations_torusFrame_iff_halfChernForm he w k
      (fun q => (hdirm q).mdifferentiableAt (by simp))
      (frameTwoForm_curvature_mem_closedTwoForms_torusFrame he hw hw0 0) η]
    refine and_congr_right fun hη => exists_congr fun i => ?_
    have hg : Continuous fun q : FlatTorus 3 =>
        halfChernForm he w q ![torusFrame (i + 1) q, torusFrame (i + 2) q] := by
      refine isQuotientMap_proj.continuous_iff.2 ?_
      exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        ![EuclideanSpace.single (i + 1) (1 : ℝ),
          EuclideanSpace.single (i + 2) (1 : ℝ)]).continuous.comp hω).congr fun z => rfl
    have i1 : Integrable (fun q : FlatTorus 3 =>
        η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) (haar 3) := by
      have h2 := (hη.1 (i + 1) (i + 2)).memLp
      rw [frameVolume_torusFrame_eq_haar] at h2
      exact h2.integrable (by norm_num)
    have i2 : Integrable (fun q : FlatTorus 3 => 4 * π *
        halfChernForm he w q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) (haar 3) :=
      ((memLp_haar_of_continuous hg 1).integrable le_rfl).const_mul _
    rw [integral_sub i1 i2, integral_const_mul, sub_ne_zero]
  ext η
  rw [key hu hu0 η, key hv hv0 η]
  simp only [integral_halfChernForm_torusFrame_eq_of_homologous he hu hu0 hv hv0 h]

/-- **The restricted perturbations of the three-torus depend on the orientation and the Euler
structure only.**  On the flat three-torus with its standard orientation, let `e'` be a smooth
frame, positively oriented at every point, orthonormal for any metric, and `u`, `v` homologous
smooth vector fields without zeros.  The restricted perturbation space `P_k (σ)` for the frame
`e'` and the field `u` is the one for the coordinate frame and the field `v`. -/
theorem restrictedPerturbations_flatTorus_eq_of_homologous
    {e' : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (FlatTorus.orientation 3).toFun x)
    {u v : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hv0 : ∀ x, v x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) (k : ℕ) :
    restrictedPerturbations he' u k =
      restrictedPerturbations (isLocalFrameOn_torusFrame (d := 3)) v k := by
  rw [← restrictedPerturbations_torusFrame_eq_of_homologous isLocalFrameOn_torusFrame hu hu0 hv
    hv0 h k]
  exact restrictedPerturbations_eq_of_orientation_eq he' isLocalFrameOn_torusFrame _
    (fun x => (ho' x).trans (orientation_torusFrame 3 x).symm) hu hu0 k

end Torus

end SeibergWitten
