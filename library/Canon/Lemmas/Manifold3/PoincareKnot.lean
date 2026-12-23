/-
A knot in the Poincaré homology sphere whose loop is not null-homotopic.
-/
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# An essential knot in the Poincaré homology sphere

The quarter great circle `t ↦ cos (t / 4) + sin (t / 4) i`, for `t` from `0` to `2 π`, joins the
unit quaternions `1` and `i`.  As `i` lies in the binary icosahedral group, and no other point of
the open arc does, its image in the Poincaré homology sphere is a knot.  The loop of this knot
lifts to the arc, which is not closed, so the loop is not null-homotopic, although the first
homology of the Poincaré sphere vanishes.

## Main definitions and results

* `Manifold3.PoincareSphere.quarterPt`: the point `cos (t / 4) + sin (t / 4) i` of the sphere of
  unit quaternions.
* `Manifold3.PoincareSphere.knot`: the knot `t ↦ mk (quarterPt t)` in the Poincaré sphere.
* `Manifold3.PoincareSphere.not_homotopic_refl_of_knot`: a loop that runs once along the knot is
  not homotopic to the constant loop.
-/

open Metric Set
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace Manifold3.PoincareSphere

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The quaternion `i`. -/
def iQuatB : ℍ[ℝ] :=
  ⟨0, 1, 0, 0⟩

/-- The real part of `i`. -/
theorem iQuat_re : iQuatB.re = 0 := rfl

/-- The `i` part of `i`. -/
theorem iQuat_imI : iQuatB.imI = 1 := rfl

/-- The `j` part of `i`. -/
theorem iQuat_imJ : iQuatB.imJ = 0 := rfl

/-- The `k` part of `i`. -/
theorem iQuat_imK : iQuatB.imK = 0 := rfl

/-- The quaternion `cos (t / 4) + sin (t / 4) i`. -/
def quarterQuat (t : ℝ) : ℍ[ℝ] :=
  ⟨Real.cos (t / 4), Real.sin (t / 4), 0, 0⟩

/-- The quaternion `cos (t / 4) + sin (t / 4) i` as a combination of `1` and `i`. -/
theorem quarterQuat_eq (t : ℝ) : quarterQuat t =
    Real.cos (t / 4) • (1 : ℍ[ℝ]) + Real.sin (t / 4) • iQuatB := by
  ext <;> simp [quarterQuat, iQuat_re, iQuat_imI, iQuat_imJ, iQuat_imK]

/-- The quaternion `cos (t / 4) + sin (t / 4) i` has norm one. -/
theorem norm_quarterQuat (t : ℝ) : ‖quarterQuat t‖ = 1 := by
  have h : ‖quarterQuat t‖ * ‖quarterQuat t‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [quarterQuat]
    nlinarith [Real.sin_sq_add_cos_sq (t / 4)]
  nlinarith [norm_nonneg (quarterQuat t)]

/-- The map `t ↦ cos (t / 4) + sin (t / 4) i` turns sums into products. -/
theorem quarterQuat_add (s t : ℝ) : quarterQuat (s + t) = quarterQuat s * quarterQuat t := by
  ext
  · rw [Quaternion.re_mul]
    simp only [quarterQuat, add_div, Real.cos_add]
    ring
  · rw [Quaternion.imI_mul]
    simp only [quarterQuat, add_div, Real.sin_add]
    ring
  · rw [Quaternion.imJ_mul]
    simp [quarterQuat]
  · rw [Quaternion.imK_mul]
    simp [quarterQuat]

/-- The quaternion at the parameter `2 π` is `i`. -/
theorem quarterQuat_two_pi : quarterQuat (2 * Real.pi) = iQuatB := by
  have h : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  ext <;> simp [quarterQuat, iQuat_re, iQuat_imI, iQuat_imJ, iQuat_imK, h]

/-- The curve `t ↦ cos (t / 4) + sin (t / 4) i` is smooth. -/
theorem contDiff_quarterQuat : ContDiff ℝ ∞ quarterQuat := by
  rw [show quarterQuat = fun t : ℝ => Real.cos (t / 4) • (1 : ℍ[ℝ]) +
    Real.sin (t / 4) • iQuatB from funext quarterQuat_eq]
  fun_prop

/-- The velocity of the curve `t ↦ cos (t / 4) + sin (t / 4) i` vanishes nowhere. -/
theorem deriv_quarterQuat_ne_zero (t : ℝ) : deriv quarterQuat t ≠ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => Real.cos (s / 4)) (-Real.sin (t / 4) * (1 / 4)) t := by
    simpa using ((hasDerivAt_id t).div_const 4).cos
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (s / 4)) (Real.cos (t / 4) * (1 / 4)) t := by
    simpa using ((hasDerivAt_id t).div_const 4).sin
  have h3 : HasDerivAt quarterQuat ((-Real.sin (t / 4) * (1 / 4)) • (1 : ℍ[ℝ]) +
      (Real.cos (t / 4) * (1 / 4)) • iQuatB) t := by
    rw [show quarterQuat = fun t : ℝ => Real.cos (t / 4) • (1 : ℍ[ℝ]) +
      Real.sin (t / 4) • iQuatB from funext quarterQuat_eq]
    exact (h1.smul_const _).add (h2.smul_const _)
  rw [h3.deriv]
  intro h0
  have hre := congrArg (fun q : ℍ[ℝ] => q.re) h0
  have him := congrArg (fun q : ℍ[ℝ] => q.imI) h0
  simp [iQuat_re, iQuat_imI] at hre him
  nlinarith [Real.sin_sq_add_cos_sq (t / 4)]

/-- The point `cos (t / 4) + sin (t / 4) i` of the sphere of unit quaternions. -/
def quarterPt (t : ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨quarterQuat t, mem_sphere_zero_iff_norm.2 (norm_quarterQuat t)⟩

/-- The curve `quarterPt` is continuous. -/
theorem continuous_quarterPt : Continuous quarterPt :=
  contDiff_quarterQuat.continuous.subtype_mk _

/-- The unit quaternion `i` lies in the binary icosahedral group. -/
theorem exists_mem_binaryIcosahedral_coe_eq_i :
    ∃ g ∈ Quaternion.binaryIcosahedral, ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = iQuatB := by
  obtain ⟨g, hg, h⟩ := Quaternion.exists_mem_binaryIcosahedral_of_mem_elems
    (Z := BinaryIcosahedral.c8 0 0 4 0 0 0 0 0) (by decide +kernel)
  refine ⟨g, hg, h.trans ?_⟩
  ext <;> simp [BinaryIcosahedral.toQuat, BinaryIcosahedral.c8, iQuat_re, iQuat_imI, iQuat_imJ, iQuat_imK]

/-- An element of the list of the binary icosahedral group without `j` and `k` parts has
vanishing real part or vanishing `i` part. -/
theorem elems_fst_eq_zero_or : ∀ Z ∈ BinaryIcosahedral.elems,
    Z.2.2.1 = (0, 0) → Z.2.2.2 = (0, 0) → Z.1 = (0, 0) ∨ Z.2.1 = (0, 0) := by
  decide +kernel

/-- The images of two points of the curve in the Poincaré sphere agree exactly when the
parameters differ by a multiple of `2 π`. -/
theorem mk_quarterPt_eq_iff (s t : ℝ) :
    mk (quarterPt s) = mk (quarterPt t) ↔ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  constructor
  · intro h
    obtain ⟨g, hg, hgt⟩ := mk_eq_mk_iff.1 h
    have h1 : ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = quarterQuat (t - s) := by
      have h2 : quarterQuat t = (g : ℍ[ℝ]) * quarterQuat s := congrArg Subtype.val hgt
      have h3 : quarterQuat t = quarterQuat (t - s) * quarterQuat s := by
        rw [← quarterQuat_add, sub_add_cancel]
      have h4 : quarterQuat s ≠ 0 := by
        intro h0
        have := norm_quarterQuat s
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      exact mul_right_cancel₀ h4 (h2.symm.trans h3)
    obtain ⟨Z, hZ, hgZ⟩ := Quaternion.exists_mem_elems_of_mem_binaryIcosahedral hg
    rw [h1] at hgZ
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := Z
    have hre := congrArg (fun q : ℍ[ℝ] => q.re) hgZ
    have hi := congrArg (fun q : ℍ[ℝ] => q.imI) hgZ
    have hj := congrArg (fun q : ℍ[ℝ] => q.imJ) hgZ
    have hk := congrArg (fun q : ℍ[ℝ] => q.imK) hgZ
    simp only [quarterQuat, BinaryIcosahedral.toQuat] at hre hi hj hk
    have hj' : a2 = 0 ∧ b2 = 0 := by
      refine BinaryIcosahedral.int_add_mul_sqrt_five_inj ?_
      push_cast
      linarith
    have hk' : a3 = 0 ∧ b3 = 0 := by
      refine BinaryIcosahedral.int_add_mul_sqrt_five_inj ?_
      push_cast
      linarith
    have h5 : Real.cos ((t - s) / 4) = 0 ∨ Real.sin ((t - s) / 4) = 0 := by
      rcases elems_fst_eq_zero_or _ hZ (by simp [hj'.1, hj'.2]) (by simp [hk'.1, hk'.2]) with
        h6 | h6
      · left
        simp only [Prod.mk.injEq] at h6
        rw [hre, h6.1, h6.2]
        simp
      · right
        simp only [Prod.mk.injEq] at h6
        rw [hi, h6.1, h6.2]
        simp
    have h6 : Real.sin ((t - s) / 2) = 0 := by
      have h7 : (t - s) / 2 = 2 * ((t - s) / 4) := by ring
      rw [h7, Real.sin_two_mul]
      rcases h5 with h5 | h5 <;> simp [h5]
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h6
    refine ⟨-n, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    have key : ∀ n : ℕ, ∀ u : ℝ, mk (quarterPt (u + n * (2 * Real.pi))) = mk (quarterPt u) := by
      intro n
      induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        rw [← ih u]
        obtain ⟨g, hg, hgi⟩ := exists_mem_binaryIcosahedral_coe_eq_i
        refine (mk_eq_mk_iff.2 ⟨g, hg, Subtype.ext ?_⟩).symm
        change quarterQuat (u + (n + 1 : ℕ) * (2 * Real.pi)) =
          (g : ℍ[ℝ]) * quarterQuat (u + n * (2 * Real.pi))
        rw [hgi, ← quarterQuat_two_pi, ← quarterQuat_add]
        congr 1
        push_cast
        ring
    have hs : s = t + k * (2 * Real.pi) := by linarith
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [hs]
      exact_mod_cast key n t
    · have ht : t = s + n * (2 * Real.pi) := by
        rw [hs]
        push_cast
        ring
      rw [ht]
      exact (key n s).symm

/-- The knot in the Poincaré homology sphere covered by the quarter great circle
`t ↦ cos (t / 4) + sin (t / 4) i` of the unit quaternions, which joins `1` to the element `i` of
the binary icosahedral group. -/
def knot : Knot.Link (𝓡 3) PoincareSphere 1 where
  toFun _ t := mk (quarterPt t)
  contMDiff' _ :=
    ((SphereQuotient.isLocalDiffeomorph_mk Quaternion.binaryIcosahedral).contMDiff.of_le
      le_top).comp (Manifold.contMDiff_sphere_of_contDiff contDiff_quarterQuat fun t =>
        mem_sphere_zero_iff_norm.2 (norm_quarterQuat t))
  periodic' _ t := (mk_quarterPt_eq_iff _ _).2 ⟨1, by push_cast; ring⟩
  mfderiv_ne_zero' _ t := by
    have hmk : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω mk :=
      SphereQuotient.isLocalDiffeomorph_mk Quaternion.binaryIcosahedral
    have hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ quarterPt :=
      Manifold.contMDiff_sphere_of_contDiff contDiff_quarterQuat fun t =>
        mem_sphere_zero_iff_norm.2 (norm_quarterQuat t)
    have hq' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) quarterPt t :=
      hq.mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) quarterPt t ≠ 0 :=
      Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero hq' (deriv_quarterQuat_ne_zero t)
    intro h0
    apply h1
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (mk ∘ quarterPt) t =
        (mfderiv (𝓡 3) (𝓡 3) mk (quarterPt t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) quarterPt t) :=
      mfderiv_comp t ((hmk.mdifferentiable (by simp)) _) hq'
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (mk ∘ quarterPt) t = 0 := h0
    rw [h2] at h3
    refine ContinuousLinearMap.ext fun v => ?_
    have h4 := DFunLike.congr_fun h3 v
    have h5 := hmk.mfderivToContinuousLinearEquiv_coe (by simp) (quarterPt t)
    rw [ContinuousLinearMap.comp_apply, ← h5] at h4
    simpa using h4
  injective' i j s t h := ⟨Subsingleton.elim _ _, (mk_quarterPt_eq_iff s t).1 h⟩

/-- The point of the knot at the parameter `t`. -/
theorem knot_apply (i : Fin 1) (t : ℝ) : knot i t = mk (quarterPt t) := rfl

/-- A loop that runs once along the knot of the Poincaré sphere is not homotopic to the constant
loop: it lifts to the quarter great circle from `1` to `i`, which is not closed. -/
theorem not_homotopic_refl_of_knot (p : Path (knot 0 0) (knot 0 0))
    (hp : ∀ t : unitInterval, p t = knot 0 (2 * Real.pi * t)) :
    ¬ p.Homotopic (Path.refl (knot 0 0)) := by
  intro h
  have cov : IsCoveringMap mk := isCoveringMap_mk
  have h0 : p.toContinuousMap 0 = mk (quarterPt 0) := p.source
  have h1 : (Path.refl (knot 0 0)).toContinuousMap 0 = mk (quarterPt 0) := rfl
  have key := cov.liftPath_apply_one_eq_of_homotopicRel h (quarterPt 0) h0 h1
  have e0 : (⟨fun t : unitInterval => quarterPt (2 * Real.pi * t),
      continuous_quarterPt.comp (by fun_prop)⟩ : C(unitInterval, sphere (0 : ℍ[ℝ]) 1)) =
      cov.liftPath p.toContinuousMap (quarterPt 0) h0 := by
    refine (cov.eq_liftPath_iff' h0).2 ⟨funext fun t => (hp t).symm, ?_⟩
    change quarterPt (2 * Real.pi * ((0 : unitInterval) : ℝ)) = quarterPt 0
    simp
  have e1 : (ContinuousMap.const unitInterval (quarterPt 0) :
      C(unitInterval, sphere (0 : ℍ[ℝ]) 1)) =
      cov.liftPath (Path.refl (knot 0 0)).toContinuousMap (quarterPt 0) h1 :=
    (cov.eq_liftPath_iff' h1).2 ⟨funext fun t => rfl, rfl⟩
  rw [← e0, ← e1] at key
  have key' : quarterQuat (2 * Real.pi * ((1 : unitInterval) : ℝ)) = quarterQuat 0 :=
    congrArg Subtype.val key
  have hre := congrArg (fun q : ℍ[ℝ] => q.re) key'
  simp only [quarterQuat, Set.Icc.coe_one, mul_one, zero_div, Real.cos_zero] at hre
  have h2 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  rw [h2, Real.cos_pi_div_two] at hre
  exact zero_ne_one hre

end Manifold3.PoincareSphere

end
