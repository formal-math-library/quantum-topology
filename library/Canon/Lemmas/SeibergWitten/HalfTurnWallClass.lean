/-
The wall of the half-turn manifold depends on the smooth Euler structure only, and the classes
of its closed two-forms in terms of the axis loop.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.HalfTurnPeriod
import Canon.Lemmas.Manifold.Integral.FrameVolumeIntegrable
import Canon.Lemmas.SeibergWitten.ClosedFormsFrames
import Canon.Lemmas.SeibergWitten.HalfTurnPillow
import Canon.Lemmas.SeibergWitten.TorusWallClass

/-!
# The restricted perturbations of the half-turn manifold

The half-turn manifold is a closed oriented three-manifold with first Betti number one.  For a
smooth vector field `u` without zeros the restricted perturbation space `P_k (σ)` is the
complement, in the closed two-forms of class `L²_k`, of an affine hyperplane: the forms whose
period, the integral of `η (e 1, e 2)` for the twisted frame `e`, is the period of the pull-back
of the area form of the sphere by the direction of `u`.  This period depends only on the smooth
Euler structure of `u`, and the period of a closed two-form is read off from the homology class
to which the form is Poincaré dual.

## Main results

* `SeibergWitten.frameTwoForm_areaComponent_mem_closedTwoForms`: on a compact three-manifold
  with a frame, the pull-back of the area form by the direction of a smooth field without zeros
  is a closed two-form of every Sobolev class.
* `SeibergWitten.mem_restrictedPerturbations_halfTurn_iff_integral_ne`: the wall of a field on
  the half-turn manifold is the hyperplane of the forms with the period of that pull-back.
* `SeibergWitten.integral_areaComponent_halfTurn_eq_of_homologous`,
  `SeibergWitten.restrictedPerturbations_halfTurn_eq_of_homologous`: the period, and so the
  restricted perturbation space, is the same for homologous fields and for all positively
  oriented frames.
* `SeibergWitten.isPeriodDual_frameTwoForm_halfTurn`: the constant form `r θ¹ ∧ θ²` is Poincaré
  dual to `r` times the axis loop.
* `SeibergWitten.two_mul_integral_eq_of_isPeriodDual_halfTurn`: twice the period of a closed
  two-form which is dual to `r` times a homology class `c` is `r` times the winding number of
  `exp (4 π i x)` along `c`; so the period is `r m / 2` for the multiple `m` of the axis loop
  and zero for a torsion class.
* `SeibergWitten.sameComponent_halfTurn_iff_of_homologous_pillowField`,
  `SeibergWitten.mem_restrictedPerturbations_halfTurn_iff_of_homologous_frame`: the chambers of
  the class of the pillowcase field and the wall of the class of the field of the axis, for
  every positively oriented frame and every smooth field of the class.
-/

open scoped Manifold ContDiff Real
open Set MeasureTheory Manifold Module AlgebraicTopology

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The pull-back of the area form by the direction of a field is a closed two-form.**  On a
compact Hausdorff three-manifold without boundary with a smooth frame `e`, let `u` be a smooth
vector field without zeros, with direction `n` in the frame.  The two-form with the components
`n · (e (i + 1) n × e (i + 2) n)`, the pull-back by `n` of the area form of the unit sphere, is
a closed two-form of every Sobolev class.  It is minus the curvature form `F_{A₀} / i` of the
base gauge field of the spin-c structure of `u`. -/
theorem frameTwoForm_areaComponent_mem_closedTwoForms [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    frameTwoForm he (fun x i => areaComponent e (direction he u) (i + 1) (i + 2) x) ∈
      closedTwoForms he k := by
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hsm : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ) ∞
      (areaComponent e (direction he u) (i + 1) (i + 2)) :=
    fun i => contMDiff_areaComponent he hn _ _
  refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm he
    (fun m => memFrameL2Sobolev_of_contMDiff he k (hsm m)) i l, fun w hw _ => ?_⟩
  simp only [frameTwoForm_apply_succ]
  exact integral_sum_frameDeriv_mul_eq_zero he hw hsm fun x =>
    sum_frameDeriv_areaComponent he hn
      (Filter.Eventually.of_forall fun y => dotProduct_direction_self he u (hu0 y))

/-- **The wall of a field is the wall of a field of the frame, translated.**  On a compact
three-manifold with a smooth frame `e`, let `u` be a smooth vector field without zeros.  A
two-form `η` is a restricted perturbation for `u` if and only if it is closed of class `L²_k`
and `η` minus the pull-back of the area form by the direction of `u` is a restricted
perturbation for the field `e j` of the frame, whose base gauge field is flat. -/
theorem mem_restrictedPerturbations_iff_sub_areaComponent [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) (j : Fin 3) (k : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧
        η - frameTwoForm he (fun x i => areaComponent e (direction he u) (i + 1) (i + 2) x) ∈
          restrictedPerturbations he (e j) k :=
  mem_restrictedPerturbations_iff_sub_of_curvature_eq (j := j)
    (c := fun x i => areaComponent e (direction he u) (i + 1) (i + 2) x)
    (fun x a da i => by
      rw [curvature_frame]
      rfl)
    (frameTwoForm_areaComponent_mem_closedTwoForms he hu hu0 k)

end General

section HalfTurn

/-- The half-turn manifold is locally path connected. -/
instance : LocallyPathConnectedSpace HalfTurn :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) HalfTurn

/-- **The wall of a field on the half-turn manifold.**  Let `u` be a smooth vector field
without zeros on the half-turn manifold, with direction `n` in the twisted frame `e`.  A
two-form `η` is a restricted perturbation for the spin-c structure of `u` if and only if it is
a closed two-form of class `L²_k` whose period, the integral of `η (e 1, e 2)`, is not the
integral of `n · (e 1 n × e 2 n)`, the period of the pull-back of the area form of the sphere by
`n`: the wall is an affine hyperplane. -/
theorem mem_restrictedPerturbations_halfTurn_iff_integral_ne
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations hframe u k ↔
      η ∈ closedTwoForms hframe k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠
          ∫ Q, areaComponent HalfTurn.frame (direction hframe u) 1 2 Q
            ∂frameVolume HalfTurn.frame := by
  have hω := frameTwoForm_areaComponent_mem_closedTwoForms hframe hu hu0 k
  rw [mem_restrictedPerturbations_iff_sub_areaComponent hframe hu hu0 0 k]
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction hframe u) :=
    contMDiff_direction hframe u hu hu0
  have hJ : Integrable (areaComponent HalfTurn.frame (direction hframe u) 1 2)
      (frameVolume HalfTurn.frame) :=
    (contMDiff_areaComponent hframe hn 1 2).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hper : η ∈ closedTwoForms hframe k →
      ∫ Q, (η - frameTwoForm hframe (fun Q i =>
          areaComponent HalfTurn.frame (direction hframe u) (i + 1) (i + 2) Q)) Q
        ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
        ∫ Q, areaComponent HalfTurn.frame (direction hframe u) 1 2 Q
          ∂frameVolume HalfTurn.frame := by
    intro hη
    rw [← integral_sub (integrable_apply_halfTurn hη 1 2) hJ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
    have h1 := frameTwoForm_apply_succ hframe (fun Q i =>
      areaComponent HalfTurn.frame (direction hframe u) (i + 1) (i + 2) Q) Q 0
    change η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] - frameTwoForm hframe (fun Q i =>
      areaComponent HalfTurn.frame (direction hframe u) (i + 1) (i + 2) Q) Q
        ![HalfTurn.frame (0 + 1) Q, HalfTurn.frame (0 + 2) Q] = _
    rw [h1]
    rfl
  constructor
  · rintro ⟨hη, hζ⟩
    refine ⟨hη, fun heq => ?_⟩
    exact notMem_restrictedPerturbations_halfTurn_of_integral_eq_zero hframe k
      (sub_mem_closedTwoForms hη hω) (by rw [hper hη, heq, sub_self]) hζ
  · rintro ⟨hη, hne⟩
    refine ⟨hη, ?_⟩
    by_contra hζ
    have h0 := integral_halfTurn_eq_zero_of_notMem_restrictedPerturbations hframe k
      (sub_mem_closedTwoForms hη hω) hζ
    rw [hper hη] at h0
    exact hne (sub_eq_zero.1 h0)

/-- **The period of the wall depends on the Euler structure only.**  On the half-turn manifold,
homologous smooth vector fields without zeros have pull-backs of the area form of the sphere,
by their directions in the twisted frame, with the same period: the integrals of
`n · (e 1 n × e 2 n)` are equal. -/
theorem integral_areaComponent_halfTurn_eq_of_homologous
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ)
    {u v : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, v Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hv0 : ∀ Q, v Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) :
    ∫ Q, areaComponent HalfTurn.frame (direction hframe u) 1 2 Q ∂frameVolume HalfTurn.frame =
      ∫ Q, areaComponent HalfTurn.frame (direction hframe v) 1 2 Q
        ∂frameVolume HalfTurn.frame := by
  have key : ∀ {w : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
      (hw : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun Q => (⟨Q, w Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hw0 : ∀ Q, w Q ≠ 0),
      Manifold.integral (𝓡 3) HalfTurn.orientation
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (angularForm (𝓡 3) HalfTurn.axisPhase) (halfChernForm hframe w)) =
      (4 * π)⁻¹ * (2 * ∫ Q, areaComponent HalfTurn.frame (direction hframe w) 1 2 Q
        ∂frameVolume HalfTurn.frame) := by
    intro w hw hw0
    rw [integral_wedgeOne_angularForm_halfChernForm HalfTurn.orientation hframe
      HalfTurn.orientation_frame HalfTurn.contMDiff_axisPhase hframe w hw hw0]
    congr 1
    refine (integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)).trans
      (integral_const_mul (2 : ℝ) _)
    simp only [HalfTurn.angularForm_axisPhase_apply_frame, Fin.sum_univ_three]
    simp
  have h1 := integral_wedgeOne_halfChernForm_eq_of_homologous HalfTurn.orientation hframe
    HalfTurn.orientation_frame HalfTurn.contMDiff_axisPhase HalfTurn.norm_axisPhase hu hu0 hv hv0 h
  rw [key hu hu0, key hv hv0] at h1
  have hpi : (4 * π : ℝ)⁻¹ ≠ 0 := by positivity
  linarith [mul_left_cancel₀ hpi h1]

/-- **The restricted perturbations of the half-turn manifold depend on the orientation and the
Euler structure only.**  On the half-turn manifold with its standard orientation, let `e'` be a
smooth frame, positively oriented at every point, orthonormal for any metric, and `u`, `v`
homologous smooth vector fields without zeros.  The restricted perturbation space `P_k (σ)` for
the frame `e'` and the field `u` is the one for the twisted frame and the field `v`. -/
theorem restrictedPerturbations_halfTurn_eq_of_homologous
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u v : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, v Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hv0 : ∀ Q, v Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) (k : ℕ) :
    restrictedPerturbations he' u k =
      restrictedPerturbations HalfTurn.isLocalFrameOn_frame v k := by
  rw [restrictedPerturbations_eq_of_orientation_eq he' HalfTurn.isLocalFrameOn_frame _
    (fun Q => (ho' Q).trans (HalfTurn.orientation_frame Q).symm) hu hu0 k]
  ext η
  rw [mem_restrictedPerturbations_halfTurn_iff_integral_ne _ hu hu0,
    mem_restrictedPerturbations_halfTurn_iff_integral_ne _ hv hv0,
    integral_areaComponent_halfTurn_eq_of_homologous _ hu hu0 hv hv0 h]

/-- **The closed forms dual to the multiples of the axis loop.**  On the half-turn manifold
with its standard orientation and its twisted frame `e`, the two-form `r θ¹ ∧ θ²`, whose only
component is `r` on the fields `e 1, e 2`, is Poincaré dual to `r` times the class of the axis
loop, for every real number `r`. -/
theorem isPeriodDual_frameTwoForm_halfTurn
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (r : ℝ) :
    Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation
      (frameTwoForm hframe (fun _ i => if i = 0 then r else 0)) r HalfTurn.axisClass := by
  refine ⟨inferInstance, inferInstance, finrank_euclideanSpace_fin.symm, fun F α hF _ hα => ?_⟩
  have hval : ∀ Q : HalfTurn, ∑ k : Fin 3, angularForm (𝓡 3) F Q (fun _ => HalfTurn.frame k Q) *
      frameTwoForm hframe (fun _ i => if i = 0 then r else 0) Q
        ![HalfTurn.frame (k + 1) Q, HalfTurn.frame (k + 2) Q] =
      r * angularForm (𝓡 3) F Q (fun _ => HalfTurn.frame 0 Q) := by
    intro Q
    simp only [frameTwoForm_apply_succ, Fin.sum_univ_three]
    simp
    ring
  have hc : Continuous fun Q => angularForm (𝓡 3) F Q (fun _ => HalfTurn.frame 0 Q) :=
    (contMDiff_angularForm_frame hframe hF 0).continuous
  rw [integral_wedgeOne_eq_integral_frameVolume (𝓡 3) HalfTurn.orientation hframe
    HalfTurn.orientation_frame _ _ (by
      simp only [hval]
      exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul
        r)]
  simp only [hval]
  rw [integral_const_mul, HalfTurn.integral_angularForm_frame_zero hF hα]

/-- **The period of a closed two-form, from its dual class.**  On the half-turn manifold with
its twisted frame `e`, let `η` be a closed two-form of class `L²_k` which is Poincaré dual to
`r` times the homology class `c`, and let `α` be the class of the function `exp (4 π i x)`.
Then twice the period of `η`, the integral of `η (e 1, e 2)`, is `r * α c`. -/
theorem two_mul_integral_eq_of_isPeriodDual_halfTurn
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) {k : ℕ}
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe k) {r : ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ}
    (hα : IsWindingHom HalfTurn.axisPhase α)
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r c) :
    2 * ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      r * α c := by
  have h := hd.2.2.2 HalfTurn.axisPhase α HalfTurn.contMDiff_axisPhase hα.2.1 hα
  have hval : ∀ Q : HalfTurn, ∑ k : Fin 3,
      angularForm (𝓡 3) HalfTurn.axisPhase Q (fun _ => HalfTurn.frame k Q) *
        η Q ![HalfTurn.frame (k + 1) Q, HalfTurn.frame (k + 2) Q] =
      2 * η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] := by
    intro Q
    simp only [HalfTurn.angularForm_axisPhase_apply_frame, Fin.sum_univ_three]
    simp
  rw [integral_wedgeOne_eq_integral_frameVolume (𝓡 3) HalfTurn.orientation hframe
    HalfTurn.orientation_frame _ _ (by
      simp only [hval]
      exact (integrable_apply_halfTurn hη 1 2).const_mul 2)] at h
  simp only [hval] at h
  rw [integral_const_mul] at h
  exact h

/-- **The period of a form dual to a multiple of the axis loop.**  On the half-turn manifold with
its twisted frame `e`, a closed two-form of class `L²_k` which is Poincaré dual to `r` times the
multiple `m` of the class of the axis loop has the period `r m / 2`: the function
`exp (4 π i x)` winds once along the axis loop. -/
theorem integral_eq_of_isPeriodDual_halfTurn_zsmul_axisClass
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) {k : ℕ}
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe k) {r : ℝ} {m : ℤ}
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r (m • HalfTurn.axisClass)) :
    ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      r * m / 2 := by
  obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
  have h := two_mul_integral_eq_of_isPeriodDual_halfTurn hframe hη hα hd
  rw [map_zsmul, HalfTurn.windingHom_axisPhase_axisClass hα, smul_eq_mul, mul_one] at h
  linarith

/-- **The period of a form dual to a multiple of a torsion class vanishes.**  On the half-turn
manifold with its twisted frame `e`, a closed two-form of class `L²_k` which is Poincaré dual
to `r` times a torsion class of the first homology group has period zero: a homomorphism to
the integers vanishes on the torsion classes. -/
theorem integral_eq_zero_of_isPeriodDual_halfTurn_of_torsion
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) {k : ℕ}
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe k) {r : ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)}
    (hc : ∃ m : ℕ, 0 < m ∧ m • c = 0)
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r c) :
    ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0 := by
  obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
  obtain ⟨m, hm, hmc⟩ := hc
  have h := two_mul_integral_eq_of_isPeriodDual_halfTurn hframe hη hα hd
  have h0 : α c = 0 := by
    have h1 : m • α c = 0 := by rw [← map_nsmul, hmc, map_zero]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · omega
    · exact h2
  rw [h0, Int.cast_zero, mul_zero] at h
  linarith

/-- The pillowcase field of the half-turn manifold is a relative vector field: it is continuous
and has no zeros, and the manifold has no boundary. -/
theorem isRelativeVectorField_halfTurnPillowField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) halfTurnPillowField :=
  ⟨contMDiff_halfTurnPillowField.continuous, halfTurnPillowField_ne_zero, fun Q hQ => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hQ
    exact absurd hQ (notMem_empty Q)⟩

/-- **The chambers of the class of the pillowcase field, for every frame and field.**  On the
half-turn manifold with its standard orientation, let `e'` be a smooth frame, positively
oriented at every point, and `u` a smooth vector field without zeros homologous to the
pillowcase field.  Two perturbations lie in the same chamber for `e'` and `u` if and only if
both are closed two-forms of the Sobolev class for the twisted frame `e` and their periods, the
integrals of `η (e 1, e 2)`, lie on the same side of the integral of the Jacobian of the
direction of the pillowcase field. -/
theorem sameComponent_halfTurn_iff_of_homologous_pillowField
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField) (k : ℕ)
    (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent he' u k η η' ↔
      η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        η' ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        0 < ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) *
          ((∫ Q, η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  rw [← sameComponent_halfTurnPillowField_iff]
  unfold chamber.SameComponent
  rw [restrictedPerturbations_halfTurn_eq_of_homologous he' ho' hu hu0
    contMDiff_halfTurnPillowField halfTurnPillowField_ne_zero h k]

/-- **The chambers of the class of the field of the axis, for every frame and field.**  On the
half-turn manifold with its standard orientation, let `e'` be a smooth frame, positively
oriented at every point, and `u` a smooth vector field without zeros homologous to the field
`e 0` of the twisted frame `e`.  A two-form is a restricted perturbation for `e'` and `u` if
and only if it is a closed two-form of the Sobolev class for the twisted frame whose period,
the integral of `η (e 1, e 2)`, is not zero. -/
theorem mem_restrictedPerturbations_halfTurn_iff_of_homologous_frame
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u (HalfTurn.frame 0)) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he' u k ↔
      η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0 := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  rw [restrictedPerturbations_halfTurn_eq_of_homologous he' ho' hu hu0
    (contMDiff_totalSpace_of_isLocalFrameOn hframe 0)
    (fun Q => (hframe.linearIndependent (mem_univ Q)).ne_zero 0) h k]
  constructor
  · intro hη
    exact ⟨hη.1, fun h0 =>
      notMem_restrictedPerturbations_halfTurn_of_integral_eq_zero hframe k hη.1 h0 hη⟩
  · rintro ⟨hη, hne⟩
    by_contra hnot
    exact hne (integral_halfTurn_eq_zero_of_notMem_restrictedPerturbations hframe k hη hnot)

/-- **The positive and the negative chamber of the class of the pillowcase field are
half-spaces.**  On the half-turn manifold with its standard orientation, let `e'` be a smooth
frame, positively oriented at every point, `u` a smooth vector field without zeros homologous
to the pillowcase field, `η₀` a closed two-form on the wall for `e'` and `u`, and `μ` a closed
two-form which is Poincaré dual to a positive multiple of the class of the axis loop.  A
two-form `ζ` lies in the positive chamber, for the sign `1`, or in the negative chamber, for the
sign `-1`, if and only if it is a closed two-form of the Sobolev class and the period of
`ζ - η₀`, the integral of `(ζ - η₀) (e 1, e 2)` for the twisted frame `e`, is positive,
respectively negative. -/
theorem mem_chamber_halfTurn_iff_of_isPeriodDual
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField) (k : ℕ)
    {η₀ μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms he' k) (hη₀' : η₀ ∉ restrictedPerturbations he' u k)
    (hμ : μ ∈ closedTwoForms he' k) {s : ℝ} (hs : 0 < s)
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation μ s HalfTurn.axisClass) (σ : ℤˣ)
    (ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    ζ ∈ chamber he' u k μ η₀ σ ↔
      ζ ∈ closedTwoForms he' k ∧
        0 < ((σ : ℤ) : ℝ) * ∫ Q, (ζ - η₀) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hcl : closedTwoForms he' k = closedTwoForms hframe k :=
    closedTwoForms_eq_of_frames he' hframe k
  have hη₀e := hη₀
  have hP : ∀ ξ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ,
      ξ ∈ restrictedPerturbations he' u k ↔ ξ ∈ closedTwoForms hframe k ∧
        ∫ Q, ξ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    intro ξ
    rw [restrictedPerturbations_halfTurn_eq_of_homologous he' ho' hu hu0
      contMDiff_halfTurnPillowField halfTurnPillowField_ne_zero h k,
      mem_restrictedPerturbations_halfTurnPillowField_iff]
  rw [hcl] at hη₀ hμ ⊢
  have h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame :=
    not_not.mp fun hne => hη₀' ((hP η₀).2 ⟨hη₀, hne⟩)
  have hμp : ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      s / 2 := by
    rw [integral_eq_of_isPeriodDual_halfTurn_zsmul_axisClass hframe hμ (r := s) (m := 1)
      (by rwa [one_zsmul])]
    simp
  have hadd : ∫ Q, (η₀ + μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      (∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) +
        ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    integral_add (integrable_apply_halfTurn hη₀ 1 2) (integrable_apply_halfTurn hμ 1 2)
  have hηm : η₀ + μ ∈ closedTwoForms hframe k := by
    have h1 := smul_add_smul_mem_closedTwoForms (1 : ℝ) 1 hη₀ hμ
    rwa [one_smul, one_smul] at h1
  have hηmP : η₀ + μ ∈ restrictedPerturbations he' u k :=
    (hP _).2 ⟨hηm, by rw [hadd, h₀, hμp]; intro h2; linarith⟩
  have hs2 : 0 < s / 2 := by linarith
  have hsame : ∀ ξ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ,
      chamber.SameComponent he' u k (η₀ + μ) ξ ↔ ξ ∈ closedTwoForms hframe k ∧
        0 < (∫ Q, ξ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    intro ξ
    rw [sameComponent_halfTurn_iff_of_homologous_pillowField he' ho' hu hu0 h k, hadd, h₀, hμp,
      add_sub_cancel_left]
    constructor
    · rintro ⟨-, hξ, hpos⟩
      exact ⟨hξ, (mul_pos_iff_of_pos_left hs2).mp hpos⟩
    · rintro ⟨hξ, hpos⟩
      exact ⟨hηm, hξ, mul_pos hs2 hpos⟩
  have hsub : ζ ∈ closedTwoForms hframe k →
      ∫ Q, (ζ - η₀) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      (∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
        ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := fun hζ => by
    rw [← h₀]
    exact integral_sub (integrable_apply_halfTurn hζ 1 2) (integrable_apply_halfTurn hη₀ 1 2)
  change (η₀ ∈ closedTwoForms he' k ∧ η₀ ∉ restrictedPerturbations he' u k ∧
    η₀ + μ ∈ restrictedPerturbations he' u k ∧ ζ ∈ restrictedPerturbations he' u k ∧
    (chamber.SameComponent he' u k (η₀ + μ) ζ ↔ σ = 1)) ↔ _
  rcases Int.units_eq_one_or σ with rfl | rfl
  · constructor
    · rintro ⟨-, -, -, -, hiff⟩
      obtain ⟨hζ, hpos⟩ := (hsame ζ).1 (hiff.2 rfl)
      refine ⟨hζ, ?_⟩
      rw [hsub hζ]
      simpa using hpos
    · rintro ⟨hζ, hpos⟩
      rw [hsub hζ] at hpos
      have hpos' : 0 < (∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
        simpa using hpos
      exact ⟨hη₀e, hη₀', hηmP, (hP ζ).2 ⟨hζ, (sub_pos.mp hpos').ne'⟩,
        iff_of_true ((hsame ζ).2 ⟨hζ, hpos'⟩) rfl⟩
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    constructor
    · rintro ⟨-, -, -, hζP, hiff⟩
      obtain ⟨hζ, hζne⟩ := (hP ζ).1 hζP
      have hnot : ¬ chamber.SameComponent he' u k (η₀ + μ) ζ := fun h2 => hne (hiff.1 h2)
      have hle : ¬ 0 < (∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame :=
        fun h2 => hnot ((hsame ζ).2 ⟨hζ, h2⟩)
      refine ⟨hζ, ?_⟩
      rw [hsub hζ]
      have hlt : (∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) (sub_ne_zero.mpr hζne)
      simpa using hlt
    · rintro ⟨hζ, hpos⟩
      rw [hsub hζ] at hpos
      have hlt : (∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame < 0 := by
        simpa using hpos
      refine ⟨hη₀e, hη₀', hηmP, (hP ζ).2 ⟨hζ, (sub_neg.mp hlt).ne⟩,
        iff_of_false (fun h2 => ?_) hne⟩
      exact lt_asymm hlt ((hsame ζ).1 h2).2

end HalfTurn

end SeibergWitten
