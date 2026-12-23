import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Radial
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeGerms
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.EmbeddingOrientation
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Germs of radial parametrisations

A positive parametrisation of punctured space near a point, in which the first coordinate is the
logarithm of the dilation, gives a positive parametrisation of the sphere and a height. Finitely
many of them at points in different directions are carried to any others by a map commuting with
dilations.

## Main definitions

* `Canon.sliceProj`, `Canon.sliceIncl`: all but the first coordinate.
* `Canon.IsRadialGerm`: a positive parametrisation turning the first coordinate into dilations.

## Main results

* `Canon.exists_dilationExtend_germs`
-/

noncomputable section

open Set Function Filter Metric Module Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {m : ℕ}

/-- All coordinates but the first. -/
def sliceProj (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun l => z l.succ
      map_add' := fun z w => by ext l; simp
      map_smul' := fun a z => by ext l; simp }

/-- The vectors with vanishing first coordinate. -/
def sliceIncl (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (Fin.cons 0 fun l => z l)
      map_add' := fun z w => by ext l; refine Fin.cases ?_ ?_ l <;> simp
      map_smul' := fun a z => by ext l; refine Fin.cases ?_ ?_ l <;> simp }

/-- The coordinates of the projection. -/
@[simp]
theorem sliceProj_apply (z : EuclideanSpace ℝ (Fin (m + 1))) (l : Fin m) :
    sliceProj m z l = z l.succ :=
  rfl

/-- The first coordinate of a vector of the slice. -/
@[simp]
theorem sliceIncl_zero (z : EuclideanSpace ℝ (Fin m)) : sliceIncl m z 0 = 0 :=
  rfl

/-- The other coordinates of a vector of the slice. -/
@[simp]
theorem sliceIncl_succ (z : EuclideanSpace ℝ (Fin m)) (l : Fin m) : sliceIncl m z l.succ = z l :=
  rfl

/-- A positive parametrisation of space near a non-zero point that turns the first coordinate into
dilations. -/
structure IsRadialGerm (P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) :
    Prop where
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ P 0
  ne_zero : P 0 ≠ 0
  smul : ∀ᶠ z in 𝓝 0, P z = exp (z 0) • P (sliceIncl m (sliceProj m z))
  positive : PreservesOrientationAt (standardOrientation (m + 1)) (standardOrientation (m + 1)) P 0

/-- The direction of a germ on the slice. -/
def dirGerm (P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (w : EuclideanSpace ℝ (Fin m)) : UnitSphere m :=
  sphereDir (P (sliceIncl m w))

/-- The logarithmic length of a germ on the slice. -/
def logGerm (P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  log ‖P (sliceIncl m w)‖

namespace IsRadialGerm

variable {P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
  (hP : IsRadialGerm P)
include hP

/-- The germ is smooth near the origin and does not vanish there. -/
theorem eventually_slice :
    ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ ∞ P (sliceIncl m w) ∧ P (sliceIncl m w) ≠ 0 := by
  obtain ⟨Φ, hΦ, hPΦ⟩ := hP.isLocalDiffeomorphAt
  have hc : ∀ z ∈ Φ.source, ContDiffAt ℝ ∞ P z := fun z hz =>
    (contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_toFun |>.congr hPΦ).contDiffAt
      (Φ.open_source.mem_nhds hz)
  have h0 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (m + 1))), ContDiffAt ℝ ∞ P z ∧ P z ≠ 0 := by
    filter_upwards [Φ.open_source.mem_nhds hΦ,
      (hc 0 hΦ).continuousAt.eventually_ne hP.ne_zero] with z hz hz'
    exact ⟨hc z hz, hz'⟩
  have ht : Tendsto (sliceIncl m) (𝓝 0) (𝓝 0) := by
    simpa using (sliceIncl m).continuous.tendsto 0
  exact ht.eventually h0

/-- The direction and the logarithmic length on the slice are smooth near the origin. -/
theorem eventually_contDiffAt :
    ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ ∞ (fun w => (dirGerm P w : EuclideanSpace ℝ (Fin (m + 1)))) w ∧
        ContMDiffAt (𝓡 m) (𝓡 m) ∞ (dirGerm P) w ∧ ContDiffAt ℝ ∞ (logGerm P) w := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  filter_upwards [hP.eventually_slice] with w hw
  have h1 : ContDiffAt ℝ ∞ (fun w => P (sliceIncl m w)) w :=
    hw.1.comp w (sliceIncl m).contDiff.contDiffAt
  have h2 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (dirGerm P) w :=
    (contMDiffAt_sphereDir hw.2).comp w h1.contMDiffAt
  exact ⟨contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (m := ∞)
      (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).contMDiffAt.comp w h2), h2,
    (h1.norm ℝ hw.2).log (norm_ne_zero_iff.2 hw.2)⟩

/-- The direction on the slice is a positive parametrisation of the sphere. -/
theorem dirGerm_positive :
    IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ (dirGerm P) 0 ∧
      PreservesOrientationAt (standardOrientation m) (ManifoldOrientation.sphere m) (dirGerm P) 0
    := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set D := fderiv ℝ P 0
  have hPd : HasFDerivAt P D 0 :=
    ((contMDiffAt_iff_contDiffAt.1 hP.isLocalDiffeomorphAt.contMDiffAt).differentiableAt
      (by simp)).hasFDerivAt
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    have := hP.positive
    unfold PreservesOrientationAt differential at this
    rw [mfderiv_eq_fderiv] at this
    exact (preservesOrientation_self_iff_det_pos _ _).1 this
  -- the derivative in the first direction
  have he0 : D (EuclideanSpace.single 0 1) = P 0 := by
    have h1 : HasDerivAt (fun t : ℝ => P (t • EuclideanSpace.single 0 1))
        (D (EuclideanSpace.single 0 1)) 0 := by
      have hc : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single 0 1 :
          EuclideanSpace ℝ (Fin (m + 1)))) (EuclideanSpace.single 0 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))
      have hPd' : HasFDerivAt P D ((0 : ℝ) • EuclideanSpace.single 0 1) := by simpa using hPd
      exact hPd'.comp_hasDerivAt (0 : ℝ) hc
    have h2 : HasDerivAt (fun t : ℝ => exp t • P 0) (P 0) 0 := by
      simpa using (hasDerivAt_exp 0).smul_const (P 0)
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun t : ℝ => t • (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin (m + 1)))) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ => t • (EuclideanSpace.single 0 1 :
          EuclideanSpace ℝ (Fin (m + 1))) := continuous_id.smul continuous_const
      simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hP.smul] with t ht
    rw [ht]
    simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one, map_smul]
    rw [show sliceProj m (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = 0 from by
      ext l; simp [Fin.succ_ne_zero]]
    simp
  set p := fun w => P (sliceIncl m w)
  have hp0 : p 0 = P 0 := by simp [p]
  have hpd : HasFDerivAt p (D.comp (sliceIncl m)) 0 := by
    have hPd' : HasFDerivAt P D (sliceIncl m 0) := by simpa using hPd
    exact hPd'.comp 0 (sliceIncl m).hasFDerivAt
  set a := ‖P 0‖⁻¹
  have ha : 0 < a := inv_pos.2 (norm_pos_iff.2 hP.ne_zero)
  set b := fderiv ℝ (fun w => ‖p w‖⁻¹) 0
  have hbd : HasFDerivAt (fun w => ‖p w‖⁻¹) b 0 :=
    ((hpd.differentiableAt.norm ℝ (by rw [hp0]; exact hP.ne_zero)).inv
      (by rw [hp0]; exact norm_ne_zero_iff.2 hP.ne_zero)).hasFDerivAt
  have hne : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), p w ≠ 0 :=
    hP.eventually_slice.mono fun w hw => hw.2
  have hL : HasFDerivAt (fun w => (dirGerm P w : EuclideanSpace ℝ (Fin (m + 1))))
      (a • D.comp (sliceIncl m) + b.smulRight (P 0)) 0 := by
    have h := hbd.smul hpd
    rw [hp0] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hne] with w hw
    exact coe_sphereDir hw
  have hval : (dirGerm P 0 : EuclideanSpace ℝ (Fin (m + 1))) = a • P 0 := by
    rw [dirGerm, _root_.map_zero, coe_sphereDir hP.ne_zero]
  -- the frame
  classical
  set B := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  set A := LinearMap.toMatrix B B D.toLinearMap
  set T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    Fin.cases (if i = 0 then a else 0)
      (fun c => Fin.cases (b (EuclideanSpace.single c 1)) (fun d => if d = c then a else 0) i) j
  have hframe : (Matrix.of fun i j : Fin (m + 1) =>
      Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (m + 1)))
        (dirGerm P 0 : EuclideanSpace ℝ (Fin (m + 1)))
        (fun c => (a • D.comp (sliceIncl m) + b.smulRight (P 0)) (EuclideanSpace.single c 1)) j i)
      = A * T := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have hA : ∀ l, A i l = D (EuclideanSpace.single l 1) i := fun l => by
      simp [A, B, LinearMap.toMatrix_apply]
    simp only [hA, Fin.sum_univ_succ, T, Matrix.of_apply]
    refine Fin.cases ?_ (fun c => ?_) j
    · simp only [Fin.cons_zero, hval, Fin.cases_zero, if_true, Fin.succ_ne_zero, if_false,
        mul_zero, Finset.sum_const_zero, add_zero, PiLp.smul_apply, smul_eq_mul, he0]
      ring
    · simp only [Fin.cons_succ, Fin.cases_succ, Fin.cases_zero, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, he0, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [show sliceIncl m (EuclideanSpace.single c (1 : ℝ)) = EuclideanSpace.single c.succ 1
          from by
        ext l; refine Fin.cases ?_ ?_ l <;> simp [eq_comm, Fin.succ_ne_zero]]
      ring
  have hT : T.det = a ^ (m + 1) := by
    rw [Matrix.det_of_isUpperTriangular]
    · rw [show (fun i => T i i) = fun _ => a from funext fun i => by
        refine Fin.cases ?_ (fun c => ?_) i <;> simp [T]]
      simp
    · intro i j hij
      simp only [id_eq] at hij
      revert hij
      refine Fin.cases (fun hij => ?_) (fun c => ?_) j
      · simp [T, hij.ne']
      · refine Fin.cases (fun hij => absurd hij (Fin.not_lt_zero _)) (fun d hij => ?_) i
        simp [T, (Fin.succ_lt_succ_iff.1 hij).ne']
  have hpos : 0 < (A * T).det := by
    rw [Matrix.det_mul, hT, LinearMap.det_toMatrix]
    exact mul_pos hdet (pow_pos ha _)
  have hs := hP.eventually_contDiffAt.self_of_nhds.2.1
  have hor : PreservesOrientationAt (standardOrientation m) (ManifoldOrientation.sphere m)
      (dirGerm P) 0 := preservesOrientationAt_unitSphere_of_det (hs.mdifferentiableAt (by simp)) hL
    (hframe ▸ hpos)
  obtain ⟨U, hUs, hU, hU0⟩ := _root_.eventually_nhds_iff.1 hP.eventually_contDiffAt
  exact ⟨isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint (hU.mem_nhds hU0)
    (fun w hw => (hUs w hw).2.1.contMDiffWithinAt) (PreservesOrientation.bijective
        (E := EuclideanSpace ℝ (Fin m))
      (F := EuclideanSpace ℝ (Fin m)) hor), hor⟩

end IsRadialGerm

/-- Radial germs in different directions are carried to any others by a map commuting with
dilations. -/
theorem exists_dilationExtend_germs (hm : 2 ≤ m) {ι : Type*} [Finite ι]
    {P Q : ι → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hP : ∀ i, IsRadialGerm (P i)) (hQ : ∀ i, IsRadialGerm (Q i))
    (hPd : Injective fun i => sphereDir (P i 0)) (hQd : Injective fun i => sphereDir (Q i 0)) :
    ∃ g f, IsCompactlyIsotopicToId (𝓡 m) g ∧ ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f ∧
      ∀ i, dilationExtend g f ∘ P i =ᶠ[𝓝 0] Q i := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (UnitSphere m) := by
    refine Subtype.connectedSpace (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 1)
  have hd : ∀ {R : ι → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))},
      (Injective fun i => sphereDir (R i 0)) → Injective fun i => dirGerm (R i) 0 :=
    fun {R} h => by simpa [dirGerm] using h
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs hm (p := euclideanOrientation m)
    (j := fun i => dirGerm (P i)) (j' := fun i => dirGerm (Q i))
    (fun i => (hP i).dirGerm_positive.1) (fun i => (hQ i).dirGerm_positive.1)
    (fun i => (hP i).dirGerm_positive.2) (fun i => (hQ i).dirGerm_positive.2) (hd hPd) (hd hQd)
  -- the height near the centres
  have hℓ : ∀ i, ∃ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (ℓ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), IsOpen U ∧
      (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ U ∧ ContDiffOn ℝ ∞ ℓ U ∧
      ∀ᶠ w in 𝓝 0, ℓ (dirGerm (P i) w : EuclideanSpace ℝ (Fin (m + 1))) =
        logGerm (Q i) w - logGerm (P i) w := fun i => by
    set hl := (hP i).dirGerm_positive.1
    set L := hl.localInverse
    have hL0 : L (dirGerm (P i) 0) = 0 := hl.localInverse_left_inv hl.localInverse_mem_target
    have hx : (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 :=
      ne_zero_of_mem_unit_sphere _
    have hd0 : sphereDir (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1))) = dirGerm (P i) 0 := by
      conv_lhs => rw [← one_smul ℝ (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1)))]
      exact sphereDir_smul one_pos _
    obtain ⟨V, hVs, hV, hV0⟩ :=
      _root_.eventually_nhds_iff.1 ((hP i).eventually_contDiffAt.and (hQ i).eventually_contDiffAt)
    set A := fun v => L (sphereDir v)
    have hA : ∀ v, v ≠ 0 → sphereDir v ∈ L.source → ContDiffAt ℝ ∞ A v := fun v hv hv' =>
      contMDiffAt_iff_contDiffAt.1 ((L.contMDiffOn_toFun.contMDiffAt
        (L.open_source.mem_nhds hv')).comp v (contMDiffAt_sphereDir hv))
    have hsrc : sphereDir (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ L.source := by
      rw [hd0]; exact hl.localInverse_mem_source
    have h1 : ∀ᶠ v in 𝓝 (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1))),
        sphereDir v ∈ L.source :=
      (contMDiffAt_sphereDir hx).continuousAt.preimage_mem_nhds (L.open_source.mem_nhds hsrc)
    have h2 : ∀ᶠ v in 𝓝 (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1))), A v ∈ V :=
      (hA _ hx hsrc).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (by simp only [A, hd0, hL0]; exact hV0))
    obtain ⟨U, hUs, hU, hU0⟩ :=
      _root_.eventually_nhds_iff.1 ((eventually_ne_nhds hx).and (h1.and h2))
    refine ⟨U, fun v => logGerm (Q i) (A v) - logGerm (P i) (A v), hU, hU0, fun v hv => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hUs v hv
      exact (((hVs _ h3).2.2.2.comp v (hA v h1 h2)).sub
        ((hVs _ h3).1.2.2.comp v (hA v h1 h2))).contDiffWithinAt
    · filter_upwards [hl.localInverse_eventuallyEq_left] with w hw
      simp only [A]
      rw [show sphereDir (dirGerm (P i) w : EuclideanSpace ℝ (Fin (m + 1))) =
          dirGerm (P i) w from by
        conv_lhs => rw [← one_smul ℝ (dirGerm (P i) w : EuclideanSpace ℝ (Fin (m + 1)))]
        exact sphereDir_smul one_pos _]
      change L (dirGerm (P i) w) = w at hw
      rw [hw]
  choose U ℓ hU hU0 hℓs hℓe using hℓ
  obtain ⟨F, hF, -, hFe⟩ := Cone.exists_contDiff_eventuallyEq
    (x := fun i => (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1))))
    (Subtype.val_injective.comp (hd hPd)) hU hU0 hℓs
  refine ⟨g, fun v => F v, hg, hF.contMDiff.comp contMDiff_coe_sphere, fun i => ?_⟩
  have ht : Tendsto (fun z => sliceProj m z) (𝓝 0) (𝓝 0) := by
    simpa using (sliceProj m).continuous.tendsto 0
  have hc : Tendsto (fun w => (dirGerm (P i) w : EuclideanSpace ℝ (Fin (m + 1)))) (𝓝 0)
      (𝓝 (dirGerm (P i) 0 : EuclideanSpace ℝ (Fin (m + 1)))) :=
    ((hP i).eventually_contDiffAt.self_of_nhds).1.continuousAt
  filter_upwards [(hP i).smul, (hQ i).smul, ht.eventually (hgerm i), ht.eventually (hℓe i),
    ht.eventually (hc.eventually (hFe i)), ht.eventually (hP i).eventually_slice,
    ht.eventually (hQ i).eventually_slice] with z hz hz' hg' hl hF' hp hq
  rw [comp_apply, hz, dilationExtend_smul _ _ (exp_pos _), hz']
  congr 1
  simp only [comp_apply, dirGerm] at hg'
  simp only [dilationExtend, logGerm] at hl ⊢
  change (exp (F (dirGerm (P i) (sliceProj m z))) * _) • _ = _
  rw [hF', hl, hg', exp_sub, exp_log (norm_pos_iff.2 hq.2), exp_log (norm_pos_iff.2 hp.2),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp.2), norm_smul_sphereDir]

end Canon

end
