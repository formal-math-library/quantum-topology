/-
Dilations, the adjoint and the orthogonal splitting of the system of a model along a straight knot.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Angular

/-!
# Dilations and the angular operator

The angular operator commutes with the dilations and with their generator `u ↦ (x · ∇) u + u`,
which is skew for the weight `R⁻¹`.  So the two parts of the system are orthogonal.  In the
unknown `σᵀ v / R` the adjoint system is `-((x · ∇) + 1) + T`.

## Main results

* `KapustinWitten.KnotEstimate.System.angular_sphere`: the restriction to a sphere.
* `KapustinWitten.KnotEstimate.System.integral_cross_eq_zero`: the orthogonality.
* `KapustinWitten.KnotEstimate.System.radius_smul_opThreeAdj`: the adjoint system.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace KapustinWitten.KnotEstimate.System

variable (S : System F)

/-- The adjoint radial symbol is linear in the point. -/
theorem radialAdj_smul (c : ℝ) (x : Fin 3 → ℝ) : S.radialAdj (c • x) = c • S.radialAdj x := by
  simp [radialAdj, Finset.smul_sum, smul_smul]

/-- So are the angular coefficients. -/
theorem angularSymbol_smul (b : Fin 3) (c : ℝ) (x : Fin 3 → ℝ) :
    S.angularSymbol b (c • x) = c • S.angularSymbol b x := by
  ext p
  simp [angularSymbol, radialAdj_smul, smul_sub, smul_smul]

/-- The term of order zero of the angular operator is constant on rays. -/
theorem radialAdj_zero_smul {c : ℝ} (hc : 0 < c) {x : Fin 3 → ℝ} (hx : x ∈ upperThree) (p : F) :
    S.radialAdj (c • x) (S.zero (c • x) p) = S.radialAdj x (S.zero x p) := by
  simp [radialAdj_smul, S.zero_smul c hc x hx, smul_smul, hc.ne']

/-- The degree `-1` extension of the restriction to the sphere of radius `s`. -/
def sphereExtend (s : ℝ) (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) : F :=
  (s / radius x) • u ((s / radius x) • x)

/-- The angular operator commutes with the extension. -/
theorem angular_sphere {s : ℝ} (hs : 0 < s) {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ}
    (hx : x ∈ upperThree) (hu : DifferentiableAt ℝ u ((s / radius x) • x)) :
    S.angular (sphereExtend s u) x = sphereExtend s (S.angular u) x := by
  set k := s / radius x with hk
  set π : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ b : Fin 3, (x b / radius x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b
  have hk' : HasFDerivAt (fun y => s / radius y) ((-(s / radius x ^ 2)) • π) x := by
    refine (((hasDerivAt_inv (radius_pos hx).ne').comp_hasFDerivAt x
      (hasFDerivAt_radius hx)).const_mul s).congr_fderiv ?_
    rw [smul_smul, div_eq_mul_inv, mul_neg]
  have hp : HasFDerivAt (fun y => (s / radius y) • y)
      (k • ContinuousLinearMap.id ℝ (Fin 3 → ℝ) + ((-(s / radius x ^ 2)) • π).smulRight x) x :=
    hk'.smul (hasFDerivAt_id x)
  have hf := hk'.smul (hu.hasFDerivAt.comp (g := u) (f := fun y => (s / radius y) • y) x hp)
  have hb : ∀ b : Fin 3, fderiv ℝ (sphereExtend s u) x (Pi.single b 1) =
      k ^ 2 • fderiv ℝ u (k • x) (Pi.single b 1) +
        (x b) • ((-(s / radius x ^ 3)) • (k • fderiv ℝ u (k • x) x + u (k • x))) := by
    intro b
    have e : π (Pi.single b 1) = x b / radius x := by
      simp [π, sum_apply, Pi.single_apply]
    rw [show fderiv ℝ (sphereExtend s u) x = _ from hf.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, e, map_add,
      map_smul, Function.comp_apply, ← hk]
    match_scalars <;> ring
  have hk0 : 0 < k := div_pos hs (radius_pos hx)
  have h0 : ∀ p : F, ∑ b, x b • S.angularSymbol b x p = 0 := S.sum_angularSymbol x
  have hb' : ∀ b, S.angularSymbol b x (fderiv ℝ (sphereExtend s u) x (Pi.single b 1)) =
      k ^ 2 • S.angularSymbol b x (fderiv ℝ u (k • x) (Pi.single b 1)) +
        x b • S.angularSymbol b x
          ((-(s / radius x ^ 3)) • (k • fderiv ℝ u (k • x) x + u (k • x))) := fun b => by
    rw [hb, map_add, map_smul, map_smul]
  simp only [angular, hb', Finset.sum_add_distrib, h0, add_zero]
  simp only [sphereExtend, angular, ← hk, map_smul, S.radialAdj_zero_smul hk0 hx,
    S.angularSymbol_smul, smul_apply, smul_add, smul_sub, Finset.smul_sum, smul_smul, sq]

/-- The generator of dilations in degree `-1`. -/
def euler (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) : F := fderiv ℝ u x x + u x

/-- The angular operator commutes with the generator. -/
theorem angular_euler {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ}
    (hx : x ∈ upperThree) (hu : ContDiffAt ℝ 2 u x) :
    S.angular (euler u) x = euler (S.angular u) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  have hsym := hu.isSymmSndFDerivAt (by simp)
  have he : ∀ w, fderiv ℝ (euler u) x w =
      fderiv ℝ (fderiv ℝ u) x w x + (2 : ℝ) • fderiv ℝ u x w := fun w => by
    rw [show fderiv ℝ (euler u) x = _ from
      ((hd.hasFDerivAt.clm_apply (hasFDerivAt_id x)).add hu1.hasFDerivAt).fderiv]
    simp [two_smul]
    abel
  set Z : (Fin 3 → ℝ) → F →L[ℝ] F := fun y => S.radialAdj y ∘L S.zero y
  have hZd : DifferentiableAt ℝ Z x :=
    (((ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b).smul contDiff_const).differentiable
      (n := ∞) (by simp)).differentiableAt).clm_comp
      ((S.contDiffOn_zero.contDiffAt (isOpen_upperThree.mem_nhds hx)).differentiableAt (by simp))
  have hZx : fderiv ℝ Z x x = 0 := by
    have h1 : HasDerivAt (fun c : ℝ => Z (c • x)) (fderiv ℝ Z x x) 1 := by
      refine (hZd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) ?_ (one_smul ℝ x).symm)
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    refine h1.unique ((hasDerivAt_const (1 : ℝ) (Z x)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_gt_nhds one_pos] with c hc
    exact ContinuousLinearMap.ext fun p => S.radialAdj_zero_smul hc hx p
  have hS : ∀ b, HasFDerivAt (fun y => S.angularSymbol b y)
      ((∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
        (S.spatialAdj a ∘L S.spatial b)) -
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).smulRight
            (ContinuousLinearMap.id ℝ F)) x := fun b => by
    refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    ext p
    simp [angularSymbol, radialAdj, sum_apply]
  have hSx : ∀ b, ((∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
        (S.spatialAdj a ∘L S.spatial b)) -
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).smulRight
            (ContinuousLinearMap.id ℝ F)) x = S.angularSymbol b x := fun b => by
    ext p
    simp [angularSymbol, radialAdj, sum_apply]
  have hT : HasFDerivAt (S.angular u) _ x :=
    ((HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun b _ =>
      (hS b).clm_apply (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b 1) x))).add
      (hZd.hasFDerivAt.clm_apply hu1.hasFDerivAt)).sub hu1.hasFDerivAt
  unfold euler at he ⊢
  rw [hT.fderiv]
  simp only [angular, Z, he, sum_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hSx, hZx, zero_apply, map_zero, map_add,
    zero_add, add_zero, hsym x, Finset.sum_add_distrib, two_smul]
  abel

/-- The generator is skew, so **the two parts of the system are orthogonal**. -/
theorem integral_cross_eq_zero [FiniteDimensional ℝ F] {u : (Fin 3 → ℝ) → F} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ upperThree) :
    ∫ x, (radius x)⁻¹ * ⟪euler u x, S.angular u x⟫ = 0 := by
  set t : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have he : ContDiff ℝ 1 (euler u) :=
    ((hu2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_id).add hu1
  have hz : ∀ x ∉ tsupport u, u x = 0 ∧ fderiv ℝ u x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have hes : tsupport (euler u) ⊆ tsupport u := closure_minimal (fun x hx => by
    by_contra h
    exact hx (show euler u x = 0 by simp [euler, (hz x h).1, (hz x h).2])) (isClosed_tsupport _)
  have hTu : ∀ x ∈ upperThree, ContDiffAt ℝ 1 (S.angular u) x := fun x hx => by
    have hr : ContDiff ℝ 1 S.radialAdj :=
      ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b).smul contDiff_const
    exact ((ContDiffAt.sum fun b _ => (((hr.clm_comp contDiff_const).sub
        ((contDiff_apply ℝ ℝ b).smul contDiff_const)).contDiffAt.clm_apply
        ((hu2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).contDiffAt)).add
      (hr.contDiffAt.clm_apply (((S.contDiffOn_zero.contDiffAt
        (isOpen_upperThree.mem_nhds hx)).of_le (by simp)).clm_apply hu1.contDiffAt))).sub
      hu1.contDiffAt
  set g : (Fin 3 → ℝ) → ℝ := fun x => (radius x)⁻¹ * ⟪u x, S.angular u x⟫ with hgdef
  have hinv : ∀ x ∈ upperThree, ContDiffAt ℝ 1 (fun y => (radius y)⁻¹) x := fun x hx => by
    have hsum : ∑ a, x a ^ 2 ≠ 0 := by rw [← radius_sq]; exact pow_ne_zero 2 (radius_pos hx).ne'
    exact ((ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).pow 2).contDiffAt.sqrt hsum).inv
      (radius_pos hx).ne'
  have hφ : ∀ b, ContDiff ℝ 1 fun x => x b * g x := fun b =>
    NahmPole.contDiff_of_support (t := t) hus (fun x hx => (contDiff_apply ℝ ℝ b).contDiffAt.mul
      ((hinv x hx).mul (hu1.contDiffAt.inner ℝ (hTu x hx)))) fun x hx => by simp [g, hx]
  have hφs : ∀ b, HasCompactSupport fun x => x b * g x := fun b =>
    huc.mono fun x hx hx' => hx (by simp [g, hx'])
  have hdiv : ∀ b, ∫ x, fderiv ℝ (fun y => y b * g y) x (Pi.single b 1) = 0 := fun b =>
    DiracSystem.integral_fderiv_apply_eq_zero (hφ b) (hφs b) _
  have key : ∀ x, ∑ b, fderiv ℝ (fun y => y b * g y) x (Pi.single b 1) =
      (radius x)⁻¹ * ⟪euler u x, S.angular u x⟫ +
        (radius x)⁻¹ * ⟪u x, S.angular (euler u) x⟫ := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hxu := hus hx
      have hgd : HasFDerivAt g _ x :=
        ((hasDerivAt_inv (radius_pos hxu).ne').comp_hasFDerivAt x (hasFDerivAt_radius hxu)).fun_mul
          ((hu1.differentiable one_ne_zero x).hasFDerivAt.inner ℝ
            ((hTu x hxu).differentiableAt one_ne_zero).hasFDerivAt)
      have hb : ∀ b, fderiv ℝ (fun y => y b * g y) x (Pi.single b 1) =
          g x + x b * fderiv ℝ g x (Pi.single b 1) := fun b => by
        rw [show fderiv ℝ (fun y => y b * g y) x = _ from
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).hasFDerivAt
            (x := x)).fun_mul hgd.differentiableAt.hasFDerivAt).fderiv]
        simp [add_comm]
      have hx' : fderiv ℝ g x x = -(radius x)⁻¹ * ⟪u x, S.angular u x⟫ +
          (radius x)⁻¹ * (⟪fderiv ℝ u x x, S.angular u x⟫ +
            ⟪u x, fderiv ℝ (S.angular u) x x⟫) := by
        rw [hgd.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
          Function.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, sum_apply,
          ContinuousLinearMap.proj_apply]
        have hR : ∑ b, x b / radius x * x b = radius x := by
          rw [eq_comm, ← sub_eq_zero]
          have := radius_sq x
          simp only [Fin.sum_univ_three] at this ⊢
          field_simp [(radius_pos hxu).ne']
          linear_combination this
        rw [hR]
        field_simp [(radius_pos hxu).ne']
        ring
      rw [S.angular_euler hxu hu2.contDiffAt, Finset.sum_congr rfl fun b _ => hb b,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := fderiv_self_eq_sum (fderiv ℝ g x) x
      simp only [smul_eq_mul] at this
      rw [← this, hx']
      simp only [euler, inner_add_left, inner_add_right, g]
      push_cast
      ring
    · obtain ⟨h1, h2⟩ := hz x hx
      have hf : ∀ b, fderiv ℝ (fun y => y b * g y) x = 0 := fun b =>
        fderiv_of_notMem_tsupport ℝ fun hb => hx
          (closure_mono (fun y (hy : y b * g y ≠ 0) (hy' : u y = 0) => hy (by simp [g, hy'])) hb)
      simp [hf, euler, h1, h2]
  have hint : ∀ b, Integrable fun x => fderiv ℝ (fun y => y b * g y) x (Pi.single b 1) := fun b =>
    (((hφ b).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hφs b).fderiv_apply ℝ _)
  have hRc : ∀ x ∈ upperThree, ContinuousAt (fun y => (radius y)⁻¹) x := fun x hx =>
    (hinv x hx).continuousAt
  have i1 : Integrable fun x => (radius x)⁻¹ * ⟪euler u x, S.angular u x⟫ :=
    NahmPole.integrable_of_support (t := t) huc hus (fun x hx => (hRc x hx).mul
      (he.continuous.continuousAt.inner (hTu x hx).continuousAt))
      fun x hx => by simp [euler, hz x hx]
  have i2 : Integrable fun x => (radius x)⁻¹ * ⟪u x, S.angular (euler u) x⟫ :=
    NahmPole.integrable_of_support (t := t) huc hus (fun x hx => (hRc x hx).mul
      (hu1.continuous.continuousAt.inner ((S.continuousOn_angular he.contDiffOn).continuousAt
        (isOpen_upperThree.mem_nhds hx)))) fun x hx => by simp [hz x hx]
  have h := integral_finsetSum Finset.univ fun b (_ : b ∈ (Finset.univ : Finset (Fin 3))) => hint b
  simp only [key, hdiv, Finset.sum_const_zero] at h
  rw [integral_add i1 i2, S.integral_angular_symm hu1.contDiffOn he
    (HasCompactSupport.of_support_subset_isCompact huc
      ((subset_tsupport _).trans hes)) (hes.trans hus) |>.symm] at h
  simp only [fun x => real_inner_comm (euler u x) (S.angular u x)] at h ⊢
  linarith

/-- **The adjoint system in the unknown `σᵀ v / R`.** -/
theorem radius_smul_opThreeAdj {v : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hx : x ∈ upperThree)
    (hv : DifferentiableAt ℝ v x) :
    radius x • S.opThreeAdj v x =
      -euler (fun y => (radius y)⁻¹ • S.radialAdj y (v y)) x +
        S.angular (fun y => (radius y)⁻¹ • S.radialAdj y (v y)) x := by
  set w := fun y => (radius y)⁻¹ • S.radialAdj y (v y)
  set π : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ b : Fin 3, (x b / radius x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b
  have hR := (radius_pos hx).ne'
  have hσ : HasFDerivAt S.radialAdj (∑ a,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight (S.spatialAdj a))
      x := by
    refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    ext p
    simp [radialAdj, sum_apply]
  have hw : HasFDerivAt w _ x :=
    ((hasDerivAt_inv hR).comp_hasFDerivAt x (hasFDerivAt_radius hx)).smul
      (hσ.clm_apply hv.hasFDerivAt)
  have hd : ∀ b, fderiv ℝ w x (Pi.single b 1) =
      (radius x)⁻¹ • (S.spatialAdj b (v x) + S.radialAdj x (fderiv ℝ v x (Pi.single b 1))) -
        (x b / radius x ^ 3) • S.radialAdj x (v x) := fun b => by
    have hP : (∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
        (S.spatialAdj a)) (Pi.single b 1) = S.spatialAdj b := by
      simp [sum_apply, Pi.single_apply, ite_smul]
    rw [hw.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hP, Function.comp_apply]
    simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_add]
    match_scalars <;> field_simp
  have hzero : ∀ p, S.radialAdj x (S.zero x (S.radialAdj x p)) =
      radius x ^ 2 • S.zero x p := fun p => by
    rw [radius_sq]
    refine ext_inner_right ℝ fun q => ?_
    rw [S.inner_radialAdj_zero hx, S.inner_radialAdj, S.radialSymbol_radialAdj,
      real_inner_smul_right, real_inner_smul_left, S.symm x hx]
  have hsp : ∀ (b : Fin 3) (p : F), S.radialAdj x (S.spatial b (S.radialAdj x p)) =
      (2 * x b) • S.radialAdj x p - radius x ^ 2 • S.spatialAdj b p := fun b p => by
    rw [radius_sq, ← S.radialAdj_radialSymbol, ← map_smul, ← map_sub,
      ← S.spatial_radialAdj_add x b p, add_sub_cancel_right]
  have hsa : ∀ b p, S.spatial b (S.spatialAdj b p) = p := fun b p => by
    have h := S.spatial_spatialAdj b b p
    rw [if_pos rfl, ← two_smul ℝ] at h
    exact smul_right_injective F (two_ne_zero (α := ℝ)) h
  simp only [euler, angular, opThreeAdj, angularSymbol, sub_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    fderiv_self_eq_sum (fderiv ℝ w x) x, hd, map_add, map_sub, map_smul, hsp, hsa, w, hzero]
  simp only [radialAdj, smul_apply, add_apply, Fin.sum_univ_three]
  match_scalars <;> field_simp <;> ring

end KapustinWitten.KnotEstimate.System

end
