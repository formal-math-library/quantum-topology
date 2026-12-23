import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# Twisting space about the unit circle

The rotation about the third axis by a power of the direction around the unit circle is a
diffeomorphism of the complement of the circle which preserves orientation.
-/

noncomputable section

namespace Canon.UnknotTube

open Topology Module Set
open scoped _root_.Manifold ContDiff

open scoped Classical in
/-- The unit complex number in the direction of the disc coordinate. -/
def dir (p : V) : ℂ := if disc p = 0 then 1 else ‖disc p‖⁻¹ • disc p

theorem norm_dir (p : V) : ‖dir p‖ = 1 := by
  unfold dir
  split_ifs with h
  · simp
  · exact norm_smul_inv_norm h

theorem dir_ne_zero (p : V) : dir p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_dir]; exact one_ne_zero

theorem contDiffAt_dir {p : V} (hp : p ∉ knot) : ContDiffAt ℝ ∞ dir p := by
  rw [mem_knot_iff] at hp
  refine (((((contDiffAt_norm ℝ hp).comp _ contDiff_disc.contDiffAt).inv
    (norm_ne_zero_iff.2 hp)).smul contDiff_disc.contDiffAt).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_ne.preimage contDiff_disc.continuous).mem_nhds hp] with q hq
  have hq' : disc q ≠ 0 := hq
  simp [dir, hq']

/-- Rotation about the axis by a power of the direction. -/
def twist (n : ℤ) (p : V) : V := point (dir p ^ n * horiz p) (p 2)

theorem norm_twist (n : ℤ) (p : V) : ‖twist n p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq p]
  simp [twist, norm_dir]

theorem disc_twist (n : ℤ) (p : V) : disc (twist n p) = disc p := by
  rw [disc, disc, norm_twist]
  simp [twist]

theorem dir_twist (n : ℤ) (p : V) : dir (twist n p) = dir p := by
  rw [dir, dir, disc_twist]

theorem twist_neg_twist (n : ℤ) (p : V) : twist (-n) (twist n p) = p := by
  conv_rhs => rw [← point_horiz p]
  rw [twist, dir_twist, twist, horiz_point, point_two, ← mul_assoc,
    ← zpow_add₀ (dir_ne_zero p), neg_add_cancel, zpow_zero, one_mul]

theorem twist_mem_knot_iff (n : ℤ) (p : V) : twist n p ∈ knot ↔ p ∈ knot := by
  simp [mem_knot_iff, disc_twist]

theorem contDiffAt_twist (n : ℤ) {p : V} (hp : p ∉ knot) : ContDiffAt ℝ ∞ (twist n) p := by
  have hd : ContDiffAt ℝ ∞ (fun q => dir q ^ n) p := by
    cases n with
    | ofNat k => simpa using (contDiffAt_dir hp).pow k
    | negSucc k =>
      simp only [zpow_negSucc]
      exact ((contDiffAt_dir hp).pow (k + 1)).inv (pow_ne_zero _ (dir_ne_zero p))
  exact contDiff_point.contDiffAt.comp p
    ((hd.mul contDiff_horiz.contDiffAt).prodMk
      (coord 2).contDiff.contDiffAt)

theorem isPreconnected_compl_knot : IsPreconnected knotᶜ := by
  have key : ∀ a : ℝ, (a = 1 ∨ a = -1) → IsPreconnected ({p : V | 0 ≤ a * p 2} ∩ knotᶜ) := by
    intro a ha
    have hc : Convex ℝ {p : V | 0 < a * p 2} := by
      apply convex_halfSpace_gt
      exact (a • (coord 2)).toLinearMap.isLinear
    refine hc.isPreconnected.subset_closure ?_ ?_
    · intro p hp
      simp only [mem_ofPred_eq] at hp
      exact ⟨hp.le, fun hk => hp.ne' (by simp [hk.1])⟩
    · rintro p ⟨hp, -⟩
      simp only [mem_ofPred_eq] at hp
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (f := fun t => p + t • point 0 a) ?_ ?_
      · have : Continuous fun t : ℝ => p + t • point 0 a := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hsq : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
        simp only [PiLp.add_apply, PiLp.smul_apply, point_two, smul_eq_mul]
        nlinarith [mem_Ioi.1 ht]
  have h0 : (0 : V) ∈ knotᶜ := fun h => by simpa using h.2
  convert IsPreconnected.union 0 (show (0 : V) ∈ {p : V | 0 ≤ (1 : ℝ) * p 2} ∩ knotᶜ
      from ⟨by simp, h0⟩)
    (show (0 : V) ∈ {p : V | 0 ≤ (-1 : ℝ) * p 2} ∩ knotᶜ from ⟨by simp, h0⟩)
    (key 1 (Or.inl rfl)) (key (-1) (Or.inr rfl)) using 1
  ext p
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, one_mul, neg_one_mul, neg_nonneg]
  exact ⟨fun h => (le_total 0 (p 2)).imp (fun h' => ⟨h', h⟩) (fun h' => ⟨h', h⟩),
    fun h => h.elim And.right And.right⟩

theorem bijective_differential_twist (n : ℤ) {p : V} (hp : p ∉ knot) :
    Function.Bijective (differential (𝓡 3) (𝓡 3) (twist n) p) :=
  bijective_differential_of_leftInverse
    ((contDiffAt_twist n hp).differentiableAt (by simp)).mdifferentiableAt
    ((contDiffAt_twist (-n) (mt (twist_mem_knot_iff n p).1 hp)).differentiableAt
      (by simp)).mdifferentiableAt
    (twist_neg_twist n)

theorem preserves_twist (n : ℤ) {p : V} (hp : p ∉ knot) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (twist n) p := by
  have h0 : (0 : V) ∈ knotᶜ := fun h => by simpa using h.2
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_compl_knot
    (fun y hy => ((contDiffAt_twist n hy).contMDiffAt).of_le (by simp))
    (fun y hy => bijective_differential_twist n hy) h0 ?_ hp
  -- at the origin the derivative is a rotation of the plane
  have hh0 : horiz 0 = 0 := by apply Complex.ext <;> simp [horiz]
  set q := dir (0 : V) ^ n with hq
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => point (q * horiz v) (v 2)
      map_add' := fun v w => by
        ext i; fin_cases i <;> simp [point, horiz, Complex.mul_re, Complex.mul_im] <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [point, horiz, Complex.mul_re, Complex.mul_im] <;> ring }
  have hd : HasFDerivAt (fun v : V => dir v ^ n * horiz v)
      (q • ((Complex.ofRealCLM.comp (coord 0)) +
        Complex.I • Complex.ofRealCLM.comp (coord 1))) 0 := by
    have hu : DifferentiableAt ℝ (fun v => dir v ^ n) (0 : V) := by
      cases n with
      | ofNat k => simpa using ((contDiffAt_dir h0).pow k).differentiableAt (by simp)
      | negSucc k =>
        simp only [zpow_negSucc]
        exact (((contDiffAt_dir h0).pow (k + 1)).inv
          (pow_ne_zero _ (dir_ne_zero 0))).differentiableAt (by simp)
    have hz : HasFDerivAt horiz ((Complex.ofRealCLM.comp (coord 0)) +
        Complex.I • Complex.ofRealCLM.comp (coord 1)) (0 : V) := by
      convert ((Complex.ofRealCLM.comp (coord 0)) +
        Complex.I • Complex.ofRealCLM.comp (coord 1)).hasFDerivAt using 1
      funext v
      apply Complex.ext <;> simp [horiz]
    exact (hu.hasFDerivAt.mul hz).congr_fderiv (by rw [hh0]; ext v; simp [hq])
  have hL : HasFDerivAt (twist n) L 0 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · have := Complex.reCLM.hasFDerivAt.comp (0 : V) hd
      simp [twist, point]
      refine this.congr_fderiv ?_
      ext v; simp [L, point, horiz, Complex.mul_re]; ring
    · have := Complex.imCLM.hasFDerivAt.comp (0 : V) hd
      simp [twist, point]
      refine this.congr_fderiv ?_
      ext v; simp [L, point, horiz, Complex.mul_im]; ring
    · simp [twist, point]
      refine ((coord 2).hasFDerivAt (x := (0 : V))).congr_fderiv ?_
      ext v; simp [L]
  have e : differential (𝓡 3) (𝓡 3) (twist n) 0 = L := hL.hasMFDerivAt.mfderiv
  unfold PreservesOrientationAt
  rw [e]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [L, LinearMap.toMatrix_apply, point, horiz, Complex.mul_re, Complex.mul_im]
  have h1 : ‖q‖ = 1 := by rw [hq, norm_zpow, norm_dir, one_zpow]
  have h2 : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
  nlinarith

theorem dir_tube (z : Circle) {w : ℂ} (hw : w ≠ 0) : dir (tube (z, w)) = Circle.exp w.arg := by
  have hD := den_pos w
  have h : disc (tube (z, w)) ≠ 0 := by
    rw [disc_tube]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hw
  rw [dir, if_neg h, disc_tube, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
  have hn : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have hD' : ((2 / den w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  field_simp
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

end Canon.UnknotTube
