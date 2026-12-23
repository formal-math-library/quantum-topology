import Canon.Other.Proofs.Lemmas.Knot.LinkingEmbedding
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotMeridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# A shell seen in zero surgery on the unknot

The shell between the radii `2` and `2 exp (2π)` less its south ray is a window of the product of
circle and sphere: in zero surgery on the flat unknot it is the complement of the unknot less a
piece of a surface. Two charts of all of space, one onto the window in the shell and one into the
complement of the unknot, agree there and have diagonal positive differentials at the origin, so
loops in the window keep their linking numbers when they are carried into the complement.

## Main definitions

* `Canon.CircleSurgery.shellProj`: the projection of space less the origin, the flat shell being
  turned and scaled so that it fits zero surgery on the unknot.
* `Canon.CircleSurgery.boxShell`, `Canon.CircleSurgery.boxSpace`: the two charts of the window.

## Main results

* `Canon.CircleSurgery.shellProj_eq_iff`
* `Canon.CircleSurgery.flatExterior_boxSpace`
* `Canon.CircleSurgery.preservesOrientationAt_shellProj`
* `Canon.CircleSurgery.gaussLinkingIntegral_window`
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix
open Set Filter Metric Real Function Canon.SphereThree

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The projection of the shell -/

/-- The reflection in the horizontal plane followed by a quarter of the period of the dilation. -/
def shellEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  zReflectionEquiv.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
    (Units.mk0 (exp (π / 2) / 2) (by positivity)))

lemma shellEquiv_apply (v : EuclideanSpace ℝ (Fin 3)) :
    shellEquiv v = (exp (π / 2) / 2) • Link.zReflection v := rfl

/-- The projection of space less the origin onto the product of circle and sphere, the point
`v` going to the class of the turned and scaled point. -/
def shellProj (v : EuclideanSpace ℝ (Fin 3)) : CircleTimesSphere :=
  CircleProdSphere.quotientMap (shellEquiv v)

/-- The projection forgets the powers of `exp (2π)` only. -/
theorem shellProj_eq_iff {v w : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (hw : w ≠ 0) :
    shellProj v = shellProj w ↔ ∃ k : ℤ, w = exp (k * (2 * π)) • v := by
  have hv' : shellEquiv v ≠ 0 := (map_ne_zero_iff _ shellEquiv.injective).2 hv
  have hw' : shellEquiv w ≠ 0 := (map_ne_zero_iff _ shellEquiv.injective).2 hw
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := CircleProdSphere.exists_int_smul hw' hv' h.symm
    exact ⟨k, shellEquiv.injective (by rw [map_smul]; exact hk)⟩
  · rintro ⟨k, rfl⟩
    have h := dilationProj_dilate k ⟨shellEquiv v, hv'⟩
    refine (Eq.trans ?_ h).symm
    exact congrArg CircleProdSphere.quotientMap (map_smul shellEquiv _ v)

/-- Scaling by `exp (2π)` is forgotten. -/
theorem shellProj_exp_smul (v : EuclideanSpace ℝ (Fin 3)) :
    shellProj (exp (2 * π) • v) = shellProj v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [smul_zero]
  · exact ((shellProj_eq_iff hv (smul_ne_zero (exp_pos _).ne' hv)).2 ⟨1, by simp⟩).symm

theorem surjective_shellProj (p : CircleTimesSphere) :
    ∃ v : EuclideanSpace ℝ (Fin 3), (2 ≤ ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π)) ∧ shellProj v = p := by
  obtain ⟨x, rfl⟩ := surjective_dilationProj p
  set v := shellEquiv.symm x.1
  have hv : v ≠ 0 := (map_ne_zero_iff _ shellEquiv.symm.injective).2 x.2
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set k : ℤ := ⌊(log ‖v‖ - log 2) / (2 * π)⌋
  refine ⟨exp (-(k : ℝ) * (2 * π)) • v, ?_, ?_⟩
  · have hpos : 0 < 2 * π := two_pi_pos
    have h1 : (k : ℝ) * (2 * π) ≤ log ‖v‖ - log 2 := (le_div_iff₀ hpos).1 (Int.floor_le _)
    have h2 : log ‖v‖ - log 2 < ((k : ℝ) + 1) * (2 * π) :=
      (div_lt_iff₀ hpos).1 (Int.lt_floor_add_one _)
    rw [norm_smul, norm_of_nonneg (exp_pos _).le, ← exp_log hn, ← exp_add]
    refine ⟨(exp_log two_pos).symm.trans_le (exp_le_exp.2 (by linarith)), ?_⟩
    calc exp (-(k : ℝ) * (2 * π) + log ‖v‖) < exp (log 2 + 2 * π) :=
          exp_lt_exp.2 (by linarith)
      _ = 2 * exp (2 * π) := by rw [exp_add, exp_log two_pos]
  · have h := (shellProj_eq_iff (smul_ne_zero (exp_pos (-(k : ℝ) * (2 * π))).ne' hv) hv).2
      ⟨k, by rw [smul_smul, ← exp_add]; simp⟩
    rw [h]
    exact congrArg CircleProdSphere.quotientMap (shellEquiv.apply_symm_apply x.1)

/-- The projection is a local diffeomorphism off the origin. -/
theorem isLocalDiffeomorphAt_shellProj {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ shellProj v := by
  have hv' : shellEquiv v ≠ 0 := (map_ne_zero_iff _ shellEquiv.injective).2 hv
  have hq : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x : E3 => (show CircleTimesSphere from CircleProdSphere.quotientMap x))
      (shellEquiv v) :=
    IsLocalDiffeomorphAt.of_comp_right (f := (Subtype.val : puncturedSpace → E3))
      (x := ⟨shellEquiv v, hv'⟩)
      (puncturedSpace.isLocalDiffeomorph_val (⟨shellEquiv v, hv'⟩ : puncturedSpace))
      (isLocalDiffeomorph_dilationProj ⟨shellEquiv v, hv'⟩)
  exact (shellEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (hg := hq)

/-! ### The charts of the window -/

/-- The third coordinate squeezed into the unit interval. -/
def windowTime (t : ℝ) : ℝ := 1 / 2 + arctan t / π

lemma windowTime_mem (t : ℝ) : windowTime t ∈ Ioo (0 : ℝ) 1 := by
  have h := arctan_mem_Ioo t
  have h1 : -(1 / 2) < arctan t / π := by rw [lt_div_iff₀ pi_pos]; linarith [h.1]
  have h2 : arctan t / π < 1 / 2 := by rw [div_lt_iff₀ pi_pos]; linarith [h.2]
  exact ⟨by rw [windowTime]; linarith, by rw [windowTime]; linarith⟩

lemma windowTime_zero : windowTime 0 = 1 / 2 := by simp [windowTime]

/-- The coordinates of space as a time in the unit interval and a point of the plane. -/
def windowPoint (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (windowTime (x 2), (x 0 : ℂ) + (x 1 : ℂ) * Complex.I)

lemma isLocalDiffeomorphAt_windowPoint (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ windowPoint x := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hco : ∀ j : Fin 3, ContDiff ℝ ∞ fun y : E3 => (y j : ℂ) := fun j =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  refine ⟨{ toFun := windowPoint
            invFun := fun p => !₂[p.2.re, p.2.im, tan (π * (p.1 - 1 / 2))]
            source := univ
            target := Ioo 0 1 ×ˢ univ
            map_source' := fun y _ => ⟨windowTime_mem _, mem_univ _⟩
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun y _ => ?_
            right_inv' := fun p hp => ?_
            open_source := isOpen_univ
            open_target := isOpen_Ioo.prod isOpen_univ
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, mem_univ _, fun _ _ => rfl⟩
  · have h : π * (windowTime (y 2) - 1 / 2) = arctan (y 2) := by
      rw [windowTime]
      field_simp
      ring
    ext i
    fin_cases i
    · simp [windowPoint]
    · simp [windowPoint]
    · simpa [windowPoint] using (congrArg tan h).trans (tan_arctan _)
  · obtain ⟨⟨h0, h1⟩, -⟩ := hp
    have h : arctan (tan (π * (p.1 - 1 / 2))) = π * (p.1 - 1 / 2) :=
      arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp only [windowPoint, windowTime, Matrix.cons_val]
      rw [h]
      field_simp
      ring
    · simp [windowPoint]
    · simp [windowPoint]
  · exact ((contDiff_const.add ((contDiff_arctan.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).div_const π)).prodMk
        ((hco 0).add ((hco 1).mul contDiff_const))).contMDiff.contMDiffOn
  · refine ContDiffOn.contMDiffOn ?_
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · exact hre.contDiffOn
    · exact him.contDiffOn
    · intro p hp
      obtain ⟨⟨h0, h1⟩, -⟩ := hp
      have hc : 0 < cos (π * (p.1 - 1 / 2)) :=
        cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
      exact ((contDiffAt_tan.2 hc.ne').comp p
        (contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_const))).contDiffWithinAt

/-- The chart of all of space onto the window in the shell. -/
def boxShell (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • polarVec 1 (windowPoint x)

lemma isLocalDiffeomorphAt_boxShell (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ boxShell x :=
  ((isLocalDiffeomorphAt_windowPoint x).comp (K := 𝓡 3) (P := E3)
    (isLocalDiffeomorphAt_polarVec 1 _)).comp (K := 𝓡 3) (P := E3)
      (hg := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
        (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph.isLocalDiffeomorph _)

lemma contDiff_boxShell : ContDiff ℝ ∞ boxShell :=
  contMDiff_iff_contDiff.1 fun x => (isLocalDiffeomorphAt_boxShell x).contMDiffAt

lemma norm_boxShell (x : EuclideanSpace ℝ (Fin 3)) :
    ‖boxShell x‖ = 2 * exp (2 * π * windowTime (x 2)) := by
  rw [boxShell, norm_smul, norm_polarVec]
  simp [windowPoint]

lemma boxShell_ne_zero (x : EuclideanSpace ℝ (Fin 3)) : boxShell x ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_boxShell]; positivity)

lemma windowPoint_injective : Injective windowPoint := fun x y h => by
  have h0 := congrArg (fun p : ℝ × ℂ => p.2.re) h
  have h1 := congrArg (fun p : ℝ × ℂ => p.2.im) h
  have h2 := congrArg Prod.fst h
  simp [windowPoint] at h0 h1
  simp only [windowPoint, windowTime, add_right_inj, div_left_inj' pi_ne_zero] at h2
  ext i
  fin_cases i
  exacts [h0, h1, arctan_injective h2]

lemma boxShell_injective : Injective boxShell := fun x y h => windowPoint_injective (by
  simpa [polarVecInv_polarVec] using
    congrArg (polarVecInv 1) (smul_right_injective E3 two_ne_zero h))

/-- The window: the open shell less its south ray. -/
lemma mem_range_boxShell {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ range boxShell ↔ 2 < ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π) ∧ 0 < ‖v‖ + v 2 := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := windowTime_mem (x 2)
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_boxShell]
      have := one_lt_exp_iff.2 (mul_pos two_pi_pos h.1)
      linarith
    · rw [norm_boxShell]
      have := exp_lt_exp.2 (mul_lt_of_lt_one_right two_pi_pos h.2)
      linarith
    · have hd := polarVec_denom_pos 1 (windowPoint x)
      simp only [boxShell, norm_smul, PiLp.smul_apply, smul_eq_mul, Real.norm_ofNat]
      simp at hd
      linarith
  · rintro ⟨h2, h3, hz⟩
    set w : E3 := (2 : ℝ)⁻¹ • v with hw
    have hwn : ‖w‖ = ‖v‖ / 2 := by rw [hw, norm_smul]; simp; ring
    have hd : 0 < ‖w‖ + ((1 : ℤˣ) : ℤ) * w 2 := by
      rw [hwn]
      simp [hw]
      linarith
    have ht : (polarVecInv 1 w).1 ∈ Ioo (0 : ℝ) 1 := by
      have hl0 : 0 < log ‖w‖ := log_pos (by rw [hwn]; linarith)
      have hl1 : log ‖w‖ < 2 * π := (log_lt_iff_lt_exp (by rw [hwn]; linarith)).2 (by
        rw [hwn]; linarith)
      exact ⟨div_pos hl0 two_pi_pos, (div_lt_one two_pi_pos).2 hl1⟩
    set p := polarVecInv 1 w
    refine ⟨!₂[p.2.re, p.2.im, tan (π * (p.1 - 1 / 2))], ?_⟩
    have hwp : windowPoint !₂[p.2.re, p.2.im, tan (π * (p.1 - 1 / 2))] = p := by
      refine Prod.ext ?_ (Complex.ext ?_ ?_)
      · simp only [windowPoint, windowTime, Matrix.cons_val]
        rw [arctan_tan (by nlinarith [ht.1, pi_pos]) (by nlinarith [ht.2, pi_pos])]
        field_simp
        ring
      · simp [windowPoint]
      · simp [windowPoint]
    rw [boxShell, hwp, polarVec_polarVecInv 1 hd, hw, smul_smul, mul_inv_cancel₀ two_ne_zero,
      one_smul]

/-- The window as seen in the complement of the unknot. -/
def windowSpace (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (√(1 + Complex.normSq p.2) - cos (2 * π * p.1))⁻¹ •
    !₂[p.2.re, p.2.im, -sin (2 * π * p.1)]

/-- The chart of all of space into the complement of the unknot. -/
def boxSpace (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  windowSpace (windowPoint x)

lemma windowSpace_denom_pos {p : ℝ × ℂ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    0 < √(1 + Complex.normSq p.2) - cos (2 * π * p.1) := by
  have h1 : (1 : ℝ) ≤ √(1 + Complex.normSq p.2) :=
    one_le_sqrt.2 (by linarith [Complex.normSq_nonneg p.2])
  have h2 : cos (2 * π * p.1) ≠ 1 := fun h => by
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h
    have hkp : (k : ℝ) = p.1 := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
    have h0 : (0 : ℝ) < k := hkp ▸ hp.1
    have h1 : (k : ℝ) < 1 := hkp ▸ hp.2
    norm_cast at h0 h1
    omega
  linarith [(cos_le_one (2 * π * p.1)).lt_of_ne h2]

lemma sqLength_windowSpace {p : ℝ × ℂ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    sqLength (windowSpace p) = (√(1 + Complex.normSq p.2) + cos (2 * π * p.1)) /
      (√(1 + Complex.normSq p.2) - cos (2 * π * p.1)) := by
  have hd := windowSpace_denom_pos hp
  have hA : √(1 + Complex.normSq p.2) ^ 2 = 1 + Complex.normSq p.2 :=
    sq_sqrt (by linarith [Complex.normSq_nonneg p.2])
  have hs := sin_sq_add_cos_sq (2 * π * p.1)
  simp only [sqLength, windowSpace, PiLp.smul_apply, Matrix.cons_val, smul_eq_mul]
  field_simp
  rw [Complex.normSq_apply] at hA
  rw [Complex.normSq_apply] at hd ⊢
  linear_combination hs - hA

/-- The two charts of the window agree in zero surgery. -/
theorem flatExterior_boxSpace (x : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree (boxSpace x)).wCoord ≠ 0 ∧
      flatExterior (toSphereThree (boxSpace x)) = shellProj (boxShell x) := by
  set p := windowPoint x with hp
  have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := windowTime_mem _
  have hd := windowSpace_denom_pos hp1
  set A := √(1 + Complex.normSq p.2) with hA
  have hA0 : 0 < A := sqrt_pos.2 (by linarith [Complex.normSq_nonneg p.2])
  set c := cos (2 * π * p.1) with hc
  have hq : sqLength (windowSpace p) + 1 = 2 * A / (A - c) := by
    rw [sqLength_windowSpace hp1, ← hA, ← hc]
    field_simp
    ring
  have hz : (toSphereThree (boxSpace x)).zCoord = A⁻¹ • p.2 := by
    apply Complex.ext <;>
      simp [SphereThree.zCoord, toSphereThree, SphereThree.mk', boxSpace, ← hp, hq] <;>
      simp [windowSpace, ← hA, ← hc] <;> field_simp
  have hw : (toSphereThree (boxSpace x)).wCoord =
      (A⁻¹ : ℝ) * Circle.exp (2 * π * (p.1 + 1 / 4)) := by
    have h1 : cos (2 * π * (p.1 + 1 / 4)) = -sin (2 * π * p.1) := by
      rw [show 2 * π * (p.1 + 1 / 4) = 2 * π * p.1 + π / 2 by ring, cos_add_pi_div_two]
    have h2 : sin (2 * π * (p.1 + 1 / 4)) = c := by
      rw [show 2 * π * (p.1 + 1 / 4) = 2 * π * p.1 + π / 2 by ring, sin_add_pi_div_two]
    have hsq : sqLength (windowSpace p) - 1 = 2 * c / (A - c) := by
      rw [sqLength_windowSpace hp1, ← hA, ← hc]
      field_simp
      ring
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2]
    generalize hS : sin (2 * π * p.1) = S
    apply Complex.ext
    · simp [SphereThree.wCoord, toSphereThree, SphereThree.mk', boxSpace, ← hp, hq]
      simp [windowSpace, ← hA, ← hc, hS]
      field_simp
    · simp [SphereThree.wCoord, toSphereThree, SphereThree.mk', boxSpace, ← hp, hq, hsq]
      field_simp
  refine ⟨?_, ?_⟩
  · rw [hw]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hA0.ne')) (Circle.coe_ne_zero _)
  rw [flatExterior_of_coords (inv_pos.2 hA0) hz hw, inv_inv, smul_smul,
    mul_inv_cancel₀ hA0.ne', one_smul]
  refine (stereoProd_eq (-1) (p.1 + 1 / 4, p.2)).symm.trans ?_
  refine congrArg CircleProdSphere.quotientMap ?_
  show polarVec (-1) (p.1 + 1 / 4, p.2) = shellEquiv (boxShell x)
  rw [shellEquiv_apply, boxShell, polarVec, polarVec, ← hp,
    show 2 * π * (p.1 + 1 / 4) = 2 * π * p.1 + π / 2 by ring, exp_add]
  ext i
  fin_cases i <;> simp [Link.zReflection, sphereVec] <;> ring

lemma isLocalDiffeomorphAt_boxSpace (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ boxSpace x := by
  have hw : ContinuousAt boxSpace x := by
    have h : ContinuousAt windowSpace (windowPoint x) := by
      have hd := windowSpace_denom_pos (p := windowPoint x) (windowTime_mem _)
      refine ((continuous_sqrt.comp (continuous_const.add
        (Complex.continuous_normSq.comp continuous_snd))).continuousAt.sub
          (by fun_prop)).inv₀ hd.ne' |>.smul ?_
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp ?_
      fun_prop
    exact h.comp (isLocalDiffeomorphAt_windowPoint x).contMDiffAt.continuousAt
  have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (flatExterior ∘ toSphereThree ∘ boxSpace) x :=
    ((isLocalDiffeomorphAt_boxShell x).comp (K := 𝓡 3) (P := CircleTimesSphere)
      (isLocalDiffeomorphAt_shellProj (boxShell_ne_zero x))).congr_of_eventuallyEq
        (.of_forall fun y => (flatExterior_boxSpace y).2)
  exact (isLocalDiffeomorphAt_toSphereThree _).of_comp hw
    (IsLocalDiffeomorphAt.of_comp (g := toSphereThree ∘ boxSpace) (z := x)
      (isLocalDiffeomorphAt_flatExterior (flatExterior_boxSpace x).1)
      (ContinuousAt.comp (f := boxSpace) (g := toSphereThree)
        contMDiff_toSphereThree.continuous.continuousAt hw) hc)

lemma contDiff_boxSpace : ContDiff ℝ ∞ boxSpace :=
  contMDiff_iff_contDiff.1 fun x => (isLocalDiffeomorphAt_boxSpace x).contMDiffAt

lemma boxSpace_injective : Injective boxSpace := fun x y h => by
  have e : shellProj (boxShell x) = shellProj (boxShell y) := by
    rw [← (flatExterior_boxSpace x).2, ← (flatExterior_boxSpace y).2, h]
  obtain ⟨k, hk⟩ := (shellProj_eq_iff (boxShell_ne_zero x) (boxShell_ne_zero y)).1 e
  have hx := windowTime_mem (x 2)
  have hy := windowTime_mem (y 2)
  have hn : 2 * exp (2 * π * windowTime (y 2)) =
      2 * exp (2 * π * (windowTime (x 2) + k)) := by
    rw [← norm_boxShell y, hk, norm_smul, norm_boxShell, norm_of_nonneg (exp_pos _).le,
      mul_left_comm, ← exp_add]
    ring_nf
  have he := mul_left_cancel₀ two_pi_pos.ne' (exp_injective (mul_left_cancel₀ two_ne_zero hn))
  obtain rfl : k = 0 := by
    have h1 : (-1 : ℝ) < k := by linarith [hx.2, hy.1]
    have h2 : (k : ℝ) < 1 := by linarith [hx.1, hy.2]
    norm_cast at h1 h2
    omega
  exact boxShell_injective (by simp [hk])

/-! ### Differentials at the origin -/

private lemma matrix_apply_of_line {φ : E3 → E3} (hφ : DifferentiableAt ℝ φ 0) {d : ℝ}
    {i j : Fin 3}
    (h : HasDerivAt (fun t : ℝ => φ (t • EuclideanSpace.single j 1) i) d 0) :
    fderiv ℝ φ 0 (EuclideanSpace.single j 1) i = d := by
  have h1 : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single j 1 : E3))
      (EuclideanSpace.single j 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasFDerivAt.comp_hasDerivAt (l := φ) (0 : ℝ) (by simpa using hφ.hasFDerivAt) h1)
  exact (h2.unique h).symm ▸ rfl

private lemma hasDerivAt_windowTime : HasDerivAt windowTime (1 / π) 0 := by
  have h := ((hasDerivAt_arctan (0 : ℝ)).div_const π).const_add (1 / 2)
  exact h.congr_deriv (by simp)

private lemma hasDerivAt_cos_windowTime :
    HasDerivAt (fun t => cos (2 * π * windowTime t)) 0 0 := by
  have h := (hasDerivAt_windowTime.const_mul (2 * π)).cos
  simpa [windowTime_zero, show 2 * π * (1 / 2) = π by ring, show 2 * π * 2⁻¹ = π by ring] using h

private lemma hasDerivAt_exp_windowTime :
    HasDerivAt (fun t => exp (2 * π * windowTime t)) (2 * exp π) 0 := by
  have h := (hasDerivAt_windowTime.const_mul (2 * π)).exp
  simp only [windowTime_zero, show 2 * π * (1 / 2) = π by ring] at h
  convert h using 1
  field_simp

private lemma det_fderiv_boxShell :
    0 < (Matrix.of fun i j => fderiv ℝ boxShell 0 (EuclideanSpace.single j 1) i).det := by
  have hd : DifferentiableAt ℝ boxShell 0 := contDiff_boxShell.differentiable (by simp) 0
  have hq : ∀ c : ℝ, HasDerivAt (fun t : ℝ => (1 + t * t)⁻¹ * (c * t)) c 0 := fun c => by
    have h := (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).const_add 1).inv (by simp)
    exact (h.mul ((hasDerivAt_id (0 : ℝ)).const_mul c)).congr_deriv (by simp)
  have hr : HasDerivAt (fun t : ℝ => (1 + t * t)⁻¹ * (1 - t * t)) 0 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).const_add 1).inv (by simp)
    exact (h.mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).const_sub 1)).congr_deriv
      (by simp)
  have hM : (Matrix.of fun i j => fderiv ℝ boxShell 0 (EuclideanSpace.single j 1) i) =
      Matrix.diagonal fun _ : Fin 3 => 4 * exp π := by
    ext i j
    rw [Matrix.of_apply]
    apply matrix_apply_of_line hd
    have hcong : ∀ {f : ℝ → ℝ} {d d' : ℝ}, HasDerivAt f d 0 → d = d' → HasDerivAt f d' 0 :=
      fun h e => e ▸ h
    fin_cases i <;> fin_cases j <;>
      simp [boxShell, polarVec, sphereVec, windowPoint, windowTime_zero, Complex.normSq_apply,
        show 2 * π * 2⁻¹ = π by ring]
    all_goals first
      | exact hasDerivAt_const _ _
      | exact hcong (((hq 2).const_mul (exp π)).const_mul 2) (by ring)
      | exact hcong ((hr.const_mul (exp π)).const_mul 2) (by ring)
      | exact hcong (hasDerivAt_exp_windowTime.const_mul 2) (by ring)
  rw [hM, Matrix.det_diagonal]
  positivity

/-- The chart beside the unit circle preserves the orientation at the origin. -/
lemma det_fderiv_boxSpace :
    0 < (Matrix.of fun i j => fderiv ℝ boxSpace 0 (EuclideanSpace.single j 1) i).det := by
  have hd : DifferentiableAt ℝ boxSpace 0 := contDiff_boxSpace.differentiable (by simp) 0
  have hsqrt : HasDerivAt (fun t : ℝ => √(1 + t * t)) 0 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).const_add 1).sqrt (by simp)
    simpa using h
  have hq : HasDerivAt (fun t : ℝ => (√(1 + t * t) + 1)⁻¹ * t) (1 / 2) 0 := by
    have h := (hsqrt.add_const 1).inv (by simp)
    exact (h.mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp [one_add_one_eq_two])
  have hz : HasDerivAt (fun t => (1 - cos (2 * π * windowTime t))⁻¹ *
      -sin (2 * π * windowTime t)) 1 0 := by
    have hs := ((hasDerivAt_windowTime.const_mul (2 * π)).sin).neg
    have hπ : 2 * π * windowTime 0 = π := by rw [windowTime_zero]; ring
    have hi := (hasDerivAt_cos_windowTime.const_sub 1).inv (by rw [hπ]; norm_num)
    exact (hi.mul hs).congr_deriv (by
      simp [hπ, pi_ne_zero]
      norm_num)
  have hM : (Matrix.of fun i j => fderiv ℝ boxSpace 0 (EuclideanSpace.single j 1) i) =
      Matrix.diagonal ![1 / 2, 1 / 2, 1] := by
    ext i j
    rw [Matrix.of_apply]
    apply matrix_apply_of_line hd
    fin_cases i <;> fin_cases j <;>
      simp [boxSpace, windowSpace, windowPoint, windowTime_zero, Complex.normSq_apply,
        show 2 * π * 2⁻¹ = π by ring]
    all_goals first
      | exact hasDerivAt_const _ _
      | simpa using hq
      | exact (hz.congr_of_eventuallyEq (.of_forall fun t => (mul_neg _ _).symm))
  rw [hM, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

/-- Loops in the window have the same linking integral in the shell and beside the unknot. -/
theorem gaussLinkingIntegral_window {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : AreDisjointLoops γ δ) :
    gaussLinkingIntegral (fun t => boxSpace (γ t)) (fun t => boxSpace (δ t)) =
      gaussLinkingIntegral (fun t => boxShell (γ t)) (fun t => boxShell (δ t)) := by
  rw [gaussLinkingIntegral_comp_embedding h contDiff_boxSpace boxSpace_injective
      det_fderiv_boxSpace,
    gaussLinkingIntegral_comp_embedding h contDiff_boxShell boxShell_injective det_fderiv_boxShell]

/-- The projection carries the standard orientation to that of zero surgery. -/
theorem preservesOrientationAt_shellProj {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    PreservesOrientationAt (standardOrientation 3) flatOrientation shellProj v := by
  have hpos : ∀ {φ : E3 → E3}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ 0 →
      0 < (Matrix.of fun i j => fderiv ℝ φ 0 (EuclideanSpace.single j 1) i).det →
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) φ 0 := by
    intro φ _ hdet
    show PreservesOrientation _ _ _
    rw [differential, mfderiv_eq_fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    convert hdet using 2
    ext i j
    simp [LinearMap.toMatrix_apply]
  have hS := isLocalDiffeomorphAt_boxShell 0
  have hB := isLocalDiffeomorphAt_boxSpace 0
  have hT := isLocalDiffeomorphAt_toSphereThree (boxSpace 0)
  have hF := isLocalDiffeomorphAt_flatExterior (flatExterior_boxSpace 0).1
  have h : PreservesOrientationAt (standardOrientation 3) flatOrientation shellProj
      (boxShell 0) := by
    refine PreservesOrientationAt.of_comp_right (f := boxShell) (hpos hS det_fderiv_boxShell) ?_
      ((isLocalDiffeomorphAt_shellProj (boxShell_ne_zero 0)).mdifferentiableAt (by simp))
      (hS.mdifferentiableAt (by simp))
    refine PreservesOrientationAt.congr ?_
      (f := (flatExterior ∘ toSphereThree) ∘ boxSpace)
      (.of_forall fun y => (flatExterior_boxSpace y).2.symm)
    refine PreservesOrientationAt.comp (o' := standardOrientation 3) ?_
      (hpos hB det_fderiv_boxSpace)
      ((hT.comp (hg := hF)).mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
    exact (preservesOrientationAt_flatExterior (flatExterior_boxSpace 0).1).comp
      (preservesOrientationAt_toSphereThree _) (hF.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))
  exact h.of_isPreconnected (s := {0}ᶜ)
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
    (fun y hy => (isLocalDiffeomorphAt_shellProj hy).contMDiffAt.of_le (by simp))
    (fun y hy => bijective_differential (isLocalDiffeomorphAt_shellProj hy) (by simp))
    (boxShell_ne_zero 0) hv

end Canon.CircleSurgery

end
