/-
Round tubes about straight lines and the model pictures of the two-strand twist in them.
-/
import Canon.Lemmas.Skein.StripPictureTurn
import Canon.Lemmas.Skein.TwoStrand.ModelBasic

/-!
# Round tubes and the model pictures of the two-strand twist

The two-strand twist lemma is stated in a chart in which the two strips lie in the plane
through the first axis, at the distances `h` and `-h` from it, inside the solid cylinder
`Skein.TwoStrand.cylinder δ ρ`.  This file moves the model pictures by the maps
`Skein.StripTube.aff y₀ z₀ ε` with `ε` a unit complex number: the cylinder becomes the closed
round tube of radius `ρ` about the line through `z₀` over the heights within `δ` of `y₀`
(`Skein.StripTube.ctube`), the straight pair becomes the two strips with the centres `z₀ + ε h`
and `z₀ - ε h` and the half-width vector `ε w`.

## Main results

* `Skein.StripTube.aff_image_cylinder`, `Skein.StripTube.aff_image_straightPair`,
  `Skein.StripTube.aff_image_twistedPair`: the model cylinder, the straight pair and the
  twisted pair in cylinder coordinates.
* `Skein.StripTube.mem_aff_image_turnBacks`: the turn-backs lie in the plane of the pair,
  within the distance `h + w` of the line through `z₀` and away from the middle of the tube.
* `Skein.StripTube.det_fderiv_aff`: the Jacobian determinant of the maps `aff y₀ z₀ ε`.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

/-! ### Closed round tubes about a straight line -/

/-- The closed round tube of radius `ρ` over the set `J` of heights about the line through the
point `m` of the cross-section. -/
def ctube (J : Set ℝ) (m : ℂ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ J ∧ ‖cx p - m‖ ≤ ρ}

/-- A point lies in the closed round tube exactly when its height lies in `J` and its cross-section
coordinate lies within `ρ` of `m`. -/
theorem mem_ctube {J : Set ℝ} {m : ℂ} {ρ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ ctube J m ρ ↔ p 0 ∈ J ∧ ‖cx p - m‖ ≤ ρ := Iff.rfl

/-- A closed round tube over the heights `J` lies in the slab over `J`. -/
theorem ctube_subset_slab (J : Set ℝ) (m : ℂ) (ρ : ℝ) : ctube J m ρ ⊆ slab J :=
  fun _ hp => hp.1

/-- A closed round tube grows with its set of heights and with its radius. -/
theorem ctube_mono {J J' : Set ℝ} (hJ : J ⊆ J') (m : ℂ) {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') :
    ctube J m ρ ⊆ ctube J' m ρ' :=
  fun _ hp => ⟨hJ hp.1, hp.2.trans hρ⟩

/-- A round tube about a line lies in the cylinder about the axis of radius the distance of
the line from the axis plus the radius of the tube. -/
theorem ctube_subset_cyl {J J' : Set ℝ} (hJ : J ⊆ J') {m : ℂ} {ρ R : ℝ} (h : ‖m‖ + ρ ≤ R) :
    ctube J m ρ ⊆ cyl J' R := by
  rintro p ⟨hp, hpm⟩
  refine ⟨hJ hp, ?_⟩
  have h1 : ‖cx p‖ ≤ ‖cx p - m‖ + ‖m‖ := by
    have := norm_add_le (cx p - m) m
    rwa [sub_add_cancel] at this
  linarith

/-! ### The model pictures in cylinder coordinates -/

/-- The cylinder of the two-strand model is the solid cylinder of radius `ρ` about the first axis
over the heights `[-δ, δ]`. -/
theorem cylinder_eq_cyl (δ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    TwoStrand.cylinder δ ρ = cyl (Icc (-δ) δ) ρ := by
  ext p
  have h1 : ‖cx p‖ ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
    rw [Complex.sq_norm, cx, Complex.normSq_mk]
    ring
  simp only [TwoStrand.cylinder, cyl, mem_ofPred_eq, mem_Icc, abs_le]
  rw [← h1, sq_le_sq₀ (norm_nonneg _) hρ]

/-- The strip parametrisation of the two-strand model in cylinder coordinates: the point at the
height `q.1` with the cross-section coordinate `h + q.2 w`. -/
theorem twoStrand_strip_eq (h w : ℝ) (q : ℝ × ℝ) :
    TwoStrand.strip h w q = pt q.1 ((h : ℂ) + q.2 * w) := by
  ext i
  fin_cases i <;> simp [TwoStrand.strip, pt, mul_comm]

/-- The image of the part of a set over the heights `[-δ, δ]` under the map `aff y₀ z₀ ε`. -/
theorem aff_image_inter_slab (y₀ : ℝ) (z₀ ε : ℂ) (S : Set (EuclideanSpace ℝ (Fin 3))) (δ : ℝ) :
    aff y₀ z₀ ε '' (S ∩ slab (Icc (-δ) δ)) =
      aff y₀ z₀ ε '' S ∩ slab (Icc (y₀ - δ) (y₀ + δ)) := by
  ext p
  constructor
  · rintro ⟨p', ⟨hp', hJ⟩, rfl⟩
    refine ⟨⟨p', hp', rfl⟩, ?_⟩
    have hJ' : p' 0 ∈ Icc (-δ) δ := hJ
    rw [mem_slab, aff_apply_zero]
    exact ⟨by linarith [hJ'.1], by linarith [hJ'.2]⟩
  · rintro ⟨⟨p', hp', rfl⟩, hJ⟩
    rw [mem_slab, aff_apply_zero] at hJ
    exact ⟨p', ⟨hp', ⟨by linarith [hJ.1], by linarith [hJ.2]⟩⟩, rfl⟩

/-- The image of the model cylinder under the map `aff y₀ z₀ ε` with `ε` a unit complex number
is the closed round tube about the line through `z₀`. -/
theorem aff_image_cylinder (y₀ : ℝ) (z₀ : ℂ) {ε : ℂ} (hε : ‖ε‖ = 1) (δ : ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    aff y₀ z₀ ε '' TwoStrand.cylinder δ ρ = ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ := by
  have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
  rw [cylinder_eq_cyl δ hρ]
  ext p
  constructor
  · rintro ⟨p', ⟨hJ, hp'⟩, rfl⟩
    have hJ' : p' 0 ∈ Icc (-δ) δ := hJ
    refine ⟨?_, ?_⟩
    · rw [aff_apply_zero]
      exact ⟨by linarith [hJ'.1], by linarith [hJ'.2]⟩
    · rw [cx_aff, add_sub_cancel_left, norm_mul, hε, one_mul]
      exact hp'
  · rintro ⟨hJ, hp⟩
    refine ⟨aff (-y₀) (-(ε⁻¹ * z₀)) ε⁻¹ p, ⟨?_, ?_⟩, aff_aff_inv hε0 p⟩
    · rw [aff_apply_zero]
      exact ⟨by linarith [hJ.1], by linarith [hJ.2]⟩
    · rw [cx_aff, show -(ε⁻¹ * z₀) + ε⁻¹ * cx p = ε⁻¹ * (cx p - z₀) by ring, norm_mul, norm_inv,
        hε, inv_one, one_mul]
      exact hp

/-- The straight pair is the union of two straight strips over the heights `[-δ, δ]`. -/
theorem straightPair_eq {h w : ℝ} (hw : 0 < w) (hwh : w < h) (δ : ℝ) :
    TwoStrand.straightPair h w δ =
      (strip (fun _ => (h : ℂ)) (fun _ => (w : ℂ)) ∪
        strip (fun _ => -(h : ℂ)) fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ) := by
  ext p
  have hcx : cx p = ⟨p 1, p 2⟩ := rfl
  simp only [TwoStrand.straightPair, mem_ofPred_eq, mem_inter_iff, mem_union, mem_strip, mem_slab,
    mem_Icc]
  constructor
  · rintro ⟨h0, h2, h1⟩
    refine ⟨?_, abs_le.1 h0⟩
    rcases le_or_gt 0 (p 1) with hp | hp
    · rw [abs_of_nonneg hp] at h1
      refine Or.inl ⟨(p 1 - h) / w, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hw, div_le_one hw]
        exact h1
      · apply Complex.ext
        · simp only [hcx, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            mul_zero, sub_zero]
          field_simp
          ring
        · simp [hcx, h2]
    · rw [abs_of_neg hp] at h1
      refine Or.inr ⟨(p 1 + h) / w, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hw, div_le_one hw]
        rw [abs_le] at h1 ⊢
        constructor <;> linarith [h1.1, h1.2]
      · apply Complex.ext
        · simp only [hcx, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          field_simp
          ring
        · simp [hcx, h2]
  · rintro ⟨⟨t, ht, htp⟩ | ⟨t, ht, htp⟩, hJ⟩
    · have h1 : p 1 = h + t * w := by
        have := congrArg Complex.re htp
        simpa [hcx] using this
      have h2 : p 2 = 0 := by
        have := congrArg Complex.im htp
        simpa [hcx] using this
      have h3 : |t * w| ≤ w := by
        rw [abs_mul, abs_of_pos hw]
        exact mul_le_of_le_one_left hw.le ht
      refine ⟨abs_le.2 hJ, h2, ?_⟩
      rw [h1, abs_of_pos (show 0 < h + t * w by linarith [(abs_le.1 h3).1]), add_sub_cancel_left]
      exact h3
    · have h1 : p 1 = -h + t * w := by
        have := congrArg Complex.re htp
        simpa [hcx] using this
      have h2 : p 2 = 0 := by
        have := congrArg Complex.im htp
        simpa [hcx] using this
      have h3 : |t * w| ≤ w := by
        rw [abs_mul, abs_of_pos hw]
        exact mul_le_of_le_one_left hw.le ht
      refine ⟨abs_le.2 hJ, h2, ?_⟩
      rw [h1, abs_of_neg (show -h + t * w < 0 by linarith [(abs_le.1 h3).2])]
      rw [abs_le] at h3 ⊢
      constructor <;> linarith [h3.1, h3.2]

/-- The image of the part of a set over a set of heights under a twist about the axis. -/
theorem axisTwist_image_inter_slab (θ : ℝ → ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (J : Set ℝ) : Surface.axisTwist θ '' (S ∩ slab J) = Surface.axisTwist θ '' S ∩ slab J := by
  ext p
  constructor
  · rintro ⟨p', ⟨hp', hJ⟩, rfl⟩
    refine ⟨⟨p', hp', rfl⟩, ?_⟩
    rw [mem_slab, Surface.axisTwist_apply_zero]
    exact hJ
  · rintro ⟨⟨p', hp', rfl⟩, hJ⟩
    rw [mem_slab, Surface.axisTwist_apply_zero] at hJ
    exact ⟨p', ⟨hp', hJ⟩, rfl⟩

/-- The image of the straight pair under the map `aff y₀ z₀ ε`: two straight strips with the
centres `z₀ + ε h` and `z₀ - ε h` and the half-width vector `ε w`. -/
theorem aff_image_straightPair (y₀ : ℝ) (z₀ : ℂ) {ε : ℂ} (hε : ε ≠ 0) {h w : ℝ} (hw : 0 < w)
    (hwh : w < h) (δ : ℝ) :
    aff y₀ z₀ ε '' TwoStrand.straightPair h w δ =
      (strip (fun _ => z₀ + ε * h) (fun _ => ε * w) ∪
        strip (fun _ => z₀ - ε * h) fun _ => ε * w) ∩ slab (Icc (y₀ - δ) (y₀ + δ)) := by
  rw [straightPair_eq hw hwh, aff_image_inter_slab, image_union, aff_image_strip hε,
    aff_image_strip hε]
  simp only [mul_neg, ← sub_eq_add_neg]

/-- The image of the twisted pair under the map `aff y₀ z₀ ε`: the two strips of the straight
pair turned about the line through `z₀`, at the height `y` by the angle of the twist at
`y - y₀`. -/
theorem aff_image_twistedPair (y₀ : ℝ) (z₀ : ℂ) {ε : ℂ} (hε : ε ≠ 0) {h w : ℝ} (hw : 0 < w)
    (hwh : w < h) (a δ : ℝ) :
    aff y₀ z₀ ε '' TwoStrand.twistedPair h w a δ =
      (strip (fun y => z₀ + ε * (exp (Surface.twistAngle a (y - y₀) * I) * h))
          (fun y => ε * (exp (Surface.twistAngle a (y - y₀) * I) * w)) ∪
        strip (fun y => z₀ - ε * (exp (Surface.twistAngle a (y - y₀) * I) * h))
          fun y => ε * (exp (Surface.twistAngle a (y - y₀) * I) * w)) ∩
        slab (Icc (y₀ - δ) (y₀ + δ)) := by
  rw [TwoStrand.twistedPair, straightPair_eq hw hwh, axisTwist_image_inter_slab, image_union,
    axisTwist_image_strip, axisTwist_image_strip, aff_image_inter_slab, image_union,
    aff_image_strip hε, aff_image_strip hε]
  simp only [mul_neg, ← sub_eq_add_neg]

/-- The points of the image of the turn-backs under the map `aff y₀ z₀ ε`: they lie on the
line through `z₀` in the direction `ε`, within `h + w` of `z₀`, over heights whose distance from
`y₀` is at least `8 μ + μ / 2` and at most `δ`. -/
theorem mem_aff_image_turnBacks {y₀ : ℝ} {z₀ ε : ℂ} {h w μ δ : ℝ} (hμ : 0 < μ)
    (hμw : μ ≤ 2 * w) (hμh : 9 * μ ≤ h) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ) :
    (∃ r : ℝ, |r| ≤ h + w ∧ cx p = z₀ + ε * r) ∧ 8 * μ + μ / 2 ≤ |p 0 - y₀| ∧
      |p 0 - y₀| ≤ δ := by
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨h2, hμ0, h0, h1⟩ := TwoStrand.turnBacks_subset hμ hμw hμh hp'
  have hcx : cx p' = (p' 1 : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [cx] using h2
  refine ⟨⟨p' 1, h1, by rw [cx_aff, hcx]⟩, ?_, ?_⟩
  · rwa [aff_apply_zero, add_sub_cancel_left]
  · rwa [aff_apply_zero, add_sub_cancel_left]

/-- The image of the turn-backs under the map `aff y₀ z₀ ε` lies in the closed round tube about
the line through `z₀`. -/
theorem aff_image_turnBacks_subset {y₀ : ℝ} {z₀ ε : ℂ} (hε : ‖ε‖ = 1) {h w μ δ ρ : ℝ}
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 9 * μ ≤ h) (hρ : h + w ≤ ρ) :
    aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ ⊆ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ := by
  intro p hp
  obtain ⟨⟨r, hr, hpr⟩, -, h0⟩ := mem_aff_image_turnBacks hμ hμw hμh hp
  have h1 := abs_le.1 h0
  refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
  rw [hpr, add_sub_cancel_left, norm_mul, hε, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-! ### The maps `aff` as charts -/

/-- The map `aff y₀ z₀ ε` is smooth. -/
theorem contDiff_aff (y₀ : ℝ) (z₀ ε : ℂ) : ContDiff ℝ ∞ (aff y₀ z₀ ε) := by
  have h : aff y₀ z₀ ε =
      (fun p : ℝ × ℂ => pt p.1 p.2) ∘ fun p => (y₀ + p 0, z₀ + ε * cx p) := rfl
  rw [h]
  exact contDiff_pt.comp ((contDiff_const.add contDiff_apply_zero).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_cx)))

/-- A function of the line which is affine has its slope as derivative at `0`. -/
theorem hasDerivAt_of_forall_eq {f : ℝ → ℝ} (α β : ℝ) (h : ∀ r, f r = α + β * r) :
    HasDerivAt f β 0 := by
  rw [show f = fun r => α + β * r from funext h]
  exact StripTurn.hasDerivAt_affine α β

/-- The Jacobian determinant of the map `aff y₀ z₀ ε`. -/
theorem det_fderiv_aff (y₀ : ℝ) (z₀ ε : ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ (aff y₀ z₀ ε) p (EuclideanSpace.single j (1 : ℝ))) = ‖ε‖ ^ 2 := by
  rw [basisFun_det_fderiv_eq ((contDiff_aff y₀ z₀ ε).differentiable (by simp) p)
    !![1, 0, 0; 0, ε.re, -ε.im; 0, ε.im, ε.re]]
  · rw [Matrix.det_fin_three, Complex.sq_norm, Complex.normSq_apply]
    simp
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hasDerivAt_of_forall_eq (y₀ + p 0) 1 fun r => by simp [aff, pt]; ring
    · exact hasDerivAt_of_forall_eq (y₀ + p 0) 0 fun r => by simp [aff, pt]
    · exact hasDerivAt_of_forall_eq (y₀ + p 0) 0 fun r => by simp [aff, pt]
    · exact hasDerivAt_of_forall_eq (z₀.re + (ε.re * p 1 - ε.im * p 2)) 0 fun r => by
        simp [aff, pt, cx]
    · exact hasDerivAt_of_forall_eq (z₀.re + (ε.re * p 1 - ε.im * p 2)) ε.re fun r => by
        simp [aff, pt, cx]
        ring
    · exact hasDerivAt_of_forall_eq (z₀.re + (ε.re * p 1 - ε.im * p 2)) (-ε.im) fun r => by
        simp [aff, pt, cx]
        ring
    · exact hasDerivAt_of_forall_eq (z₀.im + (ε.re * p 2 + ε.im * p 1)) 0 fun r => by
        simp [aff, pt, cx]
    · exact hasDerivAt_of_forall_eq (z₀.im + (ε.re * p 2 + ε.im * p 1)) ε.im fun r => by
        simp [aff, pt, cx]
        ring
    · exact hasDerivAt_of_forall_eq (z₀.im + (ε.re * p 2 + ε.im * p 1)) ε.re fun r => by
        simp [aff, pt, cx]
        ring

end Skein.StripTube
