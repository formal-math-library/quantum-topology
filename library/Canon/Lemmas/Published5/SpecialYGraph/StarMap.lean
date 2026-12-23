/-
An embedding of `ℝ × ℂ` into itself which carries a round circle to a graph over its angle.
-/
import Canon.Lemmas.Clasper.TwistedYLeaf
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# An embedding that makes a closed curve round

A closed curve over the unit circle, at the height `b(e)` and the distance `ρ(e)` from the axis in
the direction `e`, is the image of the round circle of radius `2` under an orientation preserving
smooth embedding of `ℝ × ℂ` into itself.

* `Published5.SpecialLeaf.starMap`: the embedding.
* `Published5.SpecialLeaf.starMap_of_one_le`: its values at distance at least `1` from the axis.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SpecialLeaf

open Clasper

/-- A smooth function of the distance from the origin which is `0` up to `1/2` and `1` from `1`
on. -/
def cutOff (r : ℝ) : ℝ := Real.smoothTransition (2 * r - 1)

/-- The function that is the value of `a` at the direction of `ζ`, cut off near the origin. -/
def radial (a : ℂ → ℝ) (ζ : ℂ) : ℝ := cutOff ‖ζ‖ * a (planeDirection ζ)

/-- The cut-off function vanishes up to `1/2`. -/
theorem cutOff_of_le {r : ℝ} (h : r ≤ 1 / 2) : cutOff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off function is `1` from `1` on. -/
theorem cutOff_of_ge {r : ℝ} (h : 1 ≤ r) : cutOff r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off function is monotone. -/
theorem monotone_cutOff : Monotone cutOff := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The cut-off function has its values between `0` and `1`. -/
theorem cutOff_mem (r : ℝ) : 0 ≤ cutOff r ∧ cutOff r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The direction of a point other than the origin depends smoothly on the point. -/
theorem contDiffAt_planeDirection {ζ : ℂ} (hζ : ζ ≠ 0) : ContDiffAt ℝ ∞ planeDirection ζ := by
  have h : planeDirection = fun z : ℂ => (‖z‖⁻¹ : ℝ) • z := by
    funext z
    rw [planeDirection, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [h]
  exact ((contDiffAt_norm ℝ hζ).inv (norm_ne_zero_iff.2 hζ)).smul contDiffAt_id

/-- The cut-off function of the direction vanishes near the origin. -/
theorem radial_eventually_eq_zero (a : ℂ → ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1 / 2) :
    radial a =ᶠ[𝓝 ζ] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hζ] with z hz
  rw [radial, cutOff_of_le (le_of_lt hz), zero_mul]

/-- The cut-off function of the direction is smooth. -/
theorem contDiff_radial {a : ℂ → ℝ} (ha : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ a e) :
    ContDiff ℝ ∞ (radial a) := by
  refine contDiff_iff_contDiffAt.2 fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | hζ
  · exact contDiffAt_const.congr_of_eventuallyEq (radial_eventually_eq_zero a (by simp))
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => cutOff ‖z‖) ζ :=
      (Real.smoothTransition.contDiff.contDiffAt).comp ζ
        ((contDiffAt_const.mul (contDiffAt_norm ℝ hζ)).sub contDiffAt_const)
    exact h1.mul ((ha _ (norm_planeDirection hζ)).comp ζ (contDiffAt_planeDirection hζ))

/-- The factor by which `starMap` stretches the plane at `ζ`: half the value of `ρ` at the direction
of `ζ`, and `c / 2` near the origin. -/
def starFactor (c : ℝ) (ρ : ℂ → ℝ) (ζ : ℂ) : ℝ := (c + radial (fun e => ρ e - c) ζ) / 2

/-- The map of `ℝ × ℂ` which raises the points by the value of `b` at their direction and stretches
the plane by half the value of `ρ`, both cut off near the axis. -/
def starMap (c : ℝ) (b ρ : ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + radial b p.2, (starFactor c ρ p.2 : ℂ) * p.2)

variable {c : ℝ} {b ρ : ℂ → ℝ}

/-- The stretching factor is smooth. -/
theorem contDiff_starFactor (hρ : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ ρ e) :
    ContDiff ℝ ∞ (starFactor c ρ) :=
  (contDiff_const.add (contDiff_radial fun e he => (hρ e he).sub contDiffAt_const)).div_const 2

/-- The map `starMap` is smooth. -/
theorem contDiff_starMap (hb : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ b e)
    (hρ : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ ρ e) : ContDiff ℝ ∞ (starMap c b ρ) :=
  (contDiff_fst.add ((contDiff_radial hb).comp contDiff_snd)).prodMk
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_starFactor hρ).comp contDiff_snd)).mul
      contDiff_snd)

/-- The stretching factor grows along the half lines from the origin. -/
theorem starFactor_real_mul (hc : ∀ e : ℂ, ‖e‖ = 1 → c ≤ ρ e) {ζ : ℂ} (hζ : ζ ≠ 0) :
    MonotoneOn (fun s : ℝ => starFactor c ρ ((s : ℂ) * ζ)) (Ioi 0) := by
  intro s hs s' hs' hss
  have hd : ∀ r : ℝ, 0 < r → planeDirection ((r : ℂ) * ζ) = planeDirection ζ := fun r hr => by
    have h1 := planeDirection_mul (norm_planeDirection hζ) (mul_pos hr (norm_pos_iff.2 hζ))
    rwa [Complex.ofReal_mul, mul_assoc, norm_mul_planeDirection hζ] at h1
  have hn : ∀ r : ℝ, 0 < r → ‖(r : ℂ) * ζ‖ = r * ‖ζ‖ := fun r hr => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h1 := monotone_cutOff (mul_le_mul_of_nonneg_right hss (norm_nonneg ζ))
  have h2 := hc _ (norm_planeDirection hζ)
  simp only [starFactor, radial, hd s hs, hd s' hs', hn s hs, hn s' hs']
  nlinarith

/-- The stretching factor is positive. -/
theorem starFactor_pos (hc0 : 0 < c) (hc : ∀ e : ℂ, ‖e‖ = 1 → c ≤ ρ e) (ζ : ℂ) :
    0 < starFactor c ρ ζ := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [starFactor, radial, norm_zero, cutOff_of_le (by norm_num)]
    linarith
  · have h1 := cutOff_mem ‖ζ‖
    have h2 := hc _ (norm_planeDirection hζ)
    rw [starFactor, radial]
    nlinarith

/-- The derivative of the stretching factor along a half line is not negative. -/
theorem fderiv_starFactor_nonneg (hρ : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ ρ e)
    (hc : ∀ e : ℂ, ‖e‖ = 1 → c ≤ ρ e) {ζ : ℂ} (hζ : ζ ≠ 0) :
    0 ≤ fderiv ℝ (starFactor c ρ) ζ ζ := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ 1 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const ζ
  have h2 : HasFDerivAt (starFactor c ρ) (fderiv ℝ (starFactor c ρ) ζ) (((1 : ℝ) : ℂ) * ζ) := by
    rw [Complex.ofReal_one, one_mul]
    exact ((contDiff_starFactor hρ).differentiable (by simp) ζ).hasFDerivAt
  have h3 : HasDerivAt (starFactor c ρ ∘ fun s : ℝ => (s : ℂ) * ζ)
    (fderiv ℝ (starFactor c ρ) ζ ζ) 1 := h2.comp_hasDerivAt (1 : ℝ) h1
  have h4 : 0 ≤ derivWithin (starFactor c ρ ∘ fun s : ℝ => (s : ℂ) * ζ) (Ioi 0) 1 :=
    (starFactor_real_mul hc hζ).derivWithin_nonneg (x := 1)
  rwa [derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 one_pos), h3.deriv] at h4

/-- The map `starMap` is an immersion. -/
theorem injective_fderiv_starMap (hb : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ b e)
    (hρ : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ ρ e) (hc0 : 0 < c)
    (hc : ∀ e : ℂ, ‖e‖ = 1 → c ≤ ρ e) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (starMap c b ρ) p) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hB : HasFDerivAt (radial b) (fderiv ℝ (radial b) p.2) p.2 :=
    ((contDiff_radial hb).differentiable (by simp) p.2).hasFDerivAt
  have hG : HasFDerivAt (starFactor c ρ) (fderiv ℝ (starFactor c ρ) p.2) p.2 :=
    ((contDiff_starFactor hρ).differentiable (by simp) p.2).hasFDerivAt
  have h := (h1.add (hB.comp p h2)).prodMk
    ((Complex.ofRealCLM.hasFDerivAt.comp p (hG.comp p h2)).mul h2)
  have hst : HasFDerivAt (starMap c b ρ) _ p := h
  rw [hst.fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, u⟩ hau
  obtain ⟨ha, hu⟩ := Prod.ext_iff.1 hau
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at ha hu
  have hg := starFactor_pos hc0 hc p.2
  have hg0 : (starFactor c ρ p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
  set r : ℝ := -(fderiv ℝ (starFactor c ρ) p.2 u / starFactor c ρ p.2) with hr
  have hur : u = r • p.2 := by
    rw [hr, Complex.real_smul]
    push_cast
    field_simp
    linear_combination hu
  have hu0 : u = 0 := by
    rcases eq_or_ne p.2 0 with hp | hp
    · rw [hur, hp, smul_zero]
    · have h3 := fderiv_starFactor_nonneg hρ hc hp
      have h4 : fderiv ℝ (starFactor c ρ) p.2 u = r * fderiv ℝ (starFactor c ρ) p.2 p.2 := by
        rw [← smul_eq_mul, ← map_smul, ← hur]
      have h5 : r * (starFactor c ρ p.2 + fderiv ℝ (starFactor c ρ) p.2 p.2) = 0 := by
        rw [mul_add, ← h4, hr]
        field_simp
        ring
      rcases mul_eq_zero.1 h5 with h6 | h6
      · rw [hur, h6, zero_smul]
      · linarith
  rw [hu0, map_zero, add_zero] at ha
  rw [ha, hu0]
  rfl

/-- The map `starMap` is injective. -/
theorem injective_starMap (hc0 : 0 < c) (hc : ∀ e : ℂ, ‖e‖ = 1 → c ≤ ρ e) :
    Function.Injective (starMap c b ρ) := by
  have key : ∀ ζ ζ' : ℂ, (starFactor c ρ ζ : ℂ) * ζ = (starFactor c ρ ζ' : ℂ) * ζ' →
      ‖ζ‖ ≤ ‖ζ'‖ → ζ = ζ' := by
    intro ζ ζ' h hle
    have hg := starFactor_pos hc0 hc ζ
    have hg' := starFactor_pos hc0 hc ζ'
    have hg0 : (starFactor c ρ ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
    have hg0' : (starFactor c ρ ζ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg'.ne'
    rcases eq_or_ne ζ 0 with rfl | hζ
    · rw [mul_zero, eq_comm, mul_eq_zero, or_iff_right hg0'] at h
      exact h.symm
    set s : ℝ := starFactor c ρ ζ / starFactor c ρ ζ' with hs
    have hs0 : 0 < s := div_pos hg hg'
    have h1 : ζ' = (s : ℂ) * ζ := by
      rw [hs]
      push_cast
      field_simp
      linear_combination -h
    have h2 : 1 ≤ s := by
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le] at hle
      exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hζ)
    have h3 := starFactor_real_mul hc hζ (mem_Ioi.2 one_pos) (mem_Ioi.2 hs0) h2
    simp only [Complex.ofReal_one, one_mul, ← h1] at h3
    have h4 : s ≤ 1 := (div_le_one hg').2 h3
    rw [h1, le_antisymm h4 h2, Complex.ofReal_one, one_mul]
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 : p.2 = q.2 := by
    rcases le_total ‖p.2‖ ‖q.2‖ with hle | hle
    · exact key _ _ h2 hle
    · exact (key _ _ h2.symm hle).symm
  have h1' : p.1 + radial b p.2 = q.1 + radial b q.2 := h1
  rw [h3] at h1'
  exact Prod.ext (add_right_cancel h1') h3

/-- The map `starMap` preserves orientation. -/
theorem preservesAt_starMap (hb : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ b e)
    (hρ : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ ρ e) (hc0 : 0 < c)
    (hc : ∀ e : ℂ, ‖e‖ = 1 → c ≤ ρ e) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (starMap c b ρ) p := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun x _ => ((contDiff_starMap hb hρ).contMDiff.of_le (by simp)).contMDiffAt)
    (fun x _ => ?_) (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ p)
  · rw [mfderiv_eq_fderiv]
    have h := injective_fderiv_starMap hb hρ hc0 hc x
    exact ⟨h, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (starMap c b ρ) x).toLinearMap)).1 h⟩
  · -- near the origin the map is linear
    set A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((c / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ) with hA
    have hev : starMap c b ρ =ᶠ[𝓝 0] A := by
      have h1 : {q : ℝ × ℂ | ‖q.2‖ < 1 / 2} ∈ 𝓝 (0 : ℝ × ℂ) :=
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds (by simp)
      filter_upwards [h1] with q hq
      rw [starMap, starFactor, radial, radial, cutOff_of_le (le_of_lt hq)]
      refine Prod.ext ?_ ?_
      · simp [hA]
      · simp [hA]
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hev.fderiv_eq, ContinuousLinearMap.fderiv, ContinuousLinearMap.det,
      Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    simp [hA, Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
      Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, hc0]

/-- At distance at least `1` from the axis the embedding is affine on every half plane about it. -/
theorem starMap_of_one_le (c : ℝ) (b ρ : ℂ → ℝ) (h : ℝ) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ}
    (hr : 1 ≤ r) : starMap c b ρ (h, (r : ℂ) * e) = (h + b e, ((ρ e / 2 * r : ℝ) : ℂ) * e) := by
  have hr0 : 0 < r := by linarith
  have h1 : ‖(r : ℂ) * e‖ = r := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h2 : planeDirection ((r : ℂ) * e) = e := planeDirection_mul he hr0
  simp only [starMap, starFactor, radial, h1, h2, cutOff_of_ge hr, one_mul]
  refine Prod.ext rfl ?_
  push_cast
  ring

end Published5.SpecialLeaf
