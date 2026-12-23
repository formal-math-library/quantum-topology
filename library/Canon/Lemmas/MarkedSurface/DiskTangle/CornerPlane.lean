/-
The plane pictures of the chain of star moves at a marked corner of a sweep.
-/
import Canon.Lemmas.MarkedSurface.TriangleSector
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut

/-!
# Slope coordinates in a cone

At a marked corner of a sweep the lens is, in a suitable chart, the cone `|re z| ≤ im z`.  The
rays from the origin into the open upper half-plane are parametrised by their slopes
`x = re z / im z`, and everything that the chain of star moves at the corner does in this chart
is given by linear conditions on real and imaginary parts.  This file collects the plane
geometry.

* `MarkedSurface.CornerChain.slopeRay`, `slopeStar`, `slopeSeg`, `top`, `triangle`, `cone`: rays,
  their initial pieces, the horizontal side and the triangle between two rays, the cone.
* `MarkedSurface.CornerChain.mem_star_iff_mem_slopeStar`: a star in the upper half-plane, by
  slopes.
* `MarkedSurface.CornerChain.affineHomeo`, `bendLeft`, `bendRight`: the chart maps that
  straighten a line, and a broken line at its bend.
* `MarkedSurface.CornerChain.isDisk_triangle`, `isArc_slopeSeg`, `isArc_top`, `isArc_bend`: the
  triangle is a disc bounded by three arcs.
-/

open Set Topology Complex

namespace MarkedSurface

namespace CornerChain

/-- A map into the plane with continuous real and imaginary parts is continuous. -/
theorem continuous_mk {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (⟨f z, g z⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- The affine homeomorphism `z ↦ (a X + b Y) + (c X + d Y) i` of the plane, where
`X + Y i = z - z₀`. -/
noncomputable def affineHomeo (z₀ : ℂ) (a b c d : ℝ) (h : a * d - b * c ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := ⟨a * (z.re - z₀.re) + b * (z.im - z₀.im), c * (z.re - z₀.re) + d * (z.im - z₀.im)⟩
  invFun w := ⟨z₀.re + (d * w.re - b * w.im) / (a * d - b * c),
    z₀.im + (a * w.im - c * w.re) / (a * d - b * c)⟩
  left_inv z := by
    apply Complex.ext
    · change z₀.re + (d * (a * (z.re - z₀.re) + b * (z.im - z₀.im)) -
        b * (c * (z.re - z₀.re) + d * (z.im - z₀.im))) / (a * d - b * c) = z.re
      rw [show d * (a * (z.re - z₀.re) + b * (z.im - z₀.im)) -
        b * (c * (z.re - z₀.re) + d * (z.im - z₀.im)) = (a * d - b * c) * (z.re - z₀.re) by ring,
        mul_div_cancel_left₀ _ h]
      ring
    · change z₀.im + (a * (c * (z.re - z₀.re) + d * (z.im - z₀.im)) -
        c * (a * (z.re - z₀.re) + b * (z.im - z₀.im))) / (a * d - b * c) = z.im
      rw [show a * (c * (z.re - z₀.re) + d * (z.im - z₀.im)) -
        c * (a * (z.re - z₀.re) + b * (z.im - z₀.im)) = (a * d - b * c) * (z.im - z₀.im) by ring,
        mul_div_cancel_left₀ _ h]
      ring
  right_inv w := by
    apply Complex.ext
    · change a * (z₀.re + (d * w.re - b * w.im) / (a * d - b * c) - z₀.re) +
        b * (z₀.im + (a * w.im - c * w.re) / (a * d - b * c) - z₀.im) = w.re
      rw [add_sub_cancel_left, add_sub_cancel_left, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
        div_eq_iff h]
      ring
    · change c * (z₀.re + (d * w.re - b * w.im) / (a * d - b * c) - z₀.re) +
        d * (z₀.im + (a * w.im - c * w.re) / (a * d - b * c) - z₀.im) = w.im
      rw [add_sub_cancel_left, add_sub_cancel_left, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
        div_eq_iff h]
      ring
  continuous_toFun := continuous_mk (by fun_prop) (by fun_prop)
  continuous_invFun := continuous_mk (by fun_prop) (by fun_prop)

theorem affineHomeo_re (z₀ : ℂ) (a b c d : ℝ) (h : a * d - b * c ≠ 0) (z : ℂ) :
    (affineHomeo z₀ a b c d h z).re = a * (z.re - z₀.re) + b * (z.im - z₀.im) := rfl

theorem affineHomeo_im (z₀ : ℂ) (a b c d : ℝ) (h : a * d - b * c ≠ 0) (z : ℂ) :
    (affineHomeo z₀ a b c d h z).im = c * (z.re - z₀.re) + d * (z.im - z₀.im) := rfl

theorem affineHomeo_self (z₀ : ℂ) (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    affineHomeo z₀ a b c d h z₀ = 0 := by
  apply Complex.ext
  · rw [affineHomeo_re]
    simp
  · rw [affineHomeo_im]
    simp

/-- The chart map at a point `z₀` of the ray of slope `x`: the ray goes to the real axis, the
horizontal line through `z₀` to the imaginary axis. -/
noncomputable def slopeChart (z₀ : ℂ) (x : ℝ) : ℂ ≃ₜ ℂ :=
  affineHomeo z₀ 0 1 1 (-x) (by norm_num)

theorem slopeChart_self (z₀ : ℂ) (x : ℝ) : slopeChart z₀ x z₀ = 0 :=
  affineHomeo_self _ _ _ _ _ _

theorem slopeChart_re (z₀ : ℂ) (x : ℝ) (z : ℂ) : (slopeChart z₀ x z).re = z.im - z₀.im := by
  rw [slopeChart, affineHomeo_re]
  ring

theorem slopeChart_im {z₀ : ℂ} {x : ℝ} (h : z₀.re = x * z₀.im) (z : ℂ) :
    (slopeChart z₀ x z).im = z.re - x * z.im := by
  rw [slopeChart, affineHomeo_im, h]
  ring

/-- The chart map at a point `z₀` of a horizontal line: the translation by `-z₀`. -/
noncomputable def levelChart (z₀ : ℂ) : ℂ ≃ₜ ℂ :=
  affineHomeo z₀ 1 0 0 1 (by norm_num)

theorem levelChart_self (z₀ : ℂ) : levelChart z₀ z₀ = 0 :=
  affineHomeo_self _ _ _ _ _ _

theorem levelChart_im (z₀ z : ℂ) : (levelChart z₀ z).im = z.im - z₀.im := by
  rw [levelChart, affineHomeo_im]
  ring

/-- The homeomorphism `z ↦ z + |re z| i` of the plane. -/
noncomputable def absShear : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + |z.re|⟩
  invFun w := ⟨w.re, w.im - |w.re|⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv w := by apply Complex.ext <;> simp
  continuous_toFun := continuous_mk (by fun_prop) (by fun_prop)
  continuous_invFun := continuous_mk (by fun_prop) (by fun_prop)

theorem absShear_im (z : ℂ) : (absShear z).im = z.im + |z.re| := rfl

theorem absShear_zero : absShear 0 = 0 := by
  apply Complex.ext <;> simp [absShear]

/-- The chart map at the bend `ξ' s + s i` of the broken line that comes up the ray of slope
`ξ'` and goes on to the right at height `s`. -/
noncomputable def bendLeft (ξ' s : ℝ) : ℂ ≃ₜ ℂ :=
  (affineHomeo ⟨ξ' * s, s⟩ 1 (1 - ξ') (-1) (1 + ξ') (by ring_nf; norm_num)).trans absShear

theorem bendLeft_self (ξ' s : ℝ) : bendLeft ξ' s ⟨ξ' * s, s⟩ = 0 := by
  rw [bendLeft, Homeomorph.trans_apply, affineHomeo_self, absShear_zero]

theorem bendLeft_im_eq_zero_iff (ξ' s : ℝ) (z : ℂ) :
    (bendLeft ξ' s z).im = 0 ↔
      (z.im ≤ s ∧ z.re = ξ' * z.im) ∨ (z.im = s ∧ ξ' * s ≤ z.re) := by
  rw [bendLeft, Homeomorph.trans_apply, absShear_im, affineHomeo_re, affineHomeo_im]
  simp only
  rcases le_total 0 (1 * (z.re - ξ' * s) + (1 - ξ') * (z.im - s)) with hp | hp
  · rw [abs_of_nonneg hp]
    constructor
    · intro h
      have him : z.im = s := by linarith
      rw [him] at hp
      exact Or.inr ⟨him, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h2] at hp ⊢
        have : z.im = s := by nlinarith
        rw [this]
        ring
      · rw [h1]
        ring
  · rw [abs_of_nonpos hp]
    constructor
    · intro h
      have hre : z.re = ξ' * z.im := by linarith
      rw [hre] at hp
      exact Or.inl ⟨by nlinarith, hre⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h2]
        ring
      · rw [h1] at hp ⊢
        have : z.re = ξ' * s := by linarith
        rw [this]
        ring

/-- The chart map at the bend `ξ s + s i` of the broken line that comes from the left at height
`s` and goes on up the ray of slope `ξ`. -/
noncomputable def bendRight (ξ s : ℝ) : ℂ ≃ₜ ℂ :=
  (affineHomeo ⟨ξ * s, s⟩ 1 (1 - ξ) 1 (-(1 + ξ)) (by ring_nf; norm_num)).trans absShear

theorem bendRight_self (ξ s : ℝ) : bendRight ξ s ⟨ξ * s, s⟩ = 0 := by
  rw [bendRight, Homeomorph.trans_apply, affineHomeo_self, absShear_zero]

theorem bendRight_im_eq_zero_iff (ξ s : ℝ) (z : ℂ) :
    (bendRight ξ s z).im = 0 ↔
      (z.im = s ∧ z.re ≤ ξ * s) ∨ (s ≤ z.im ∧ z.re = ξ * z.im) := by
  rw [bendRight, Homeomorph.trans_apply, absShear_im, affineHomeo_re, affineHomeo_im]
  simp only
  rcases le_total 0 (1 * (z.re - ξ * s) + (1 - ξ) * (z.im - s)) with hp | hp
  · rw [abs_of_nonneg hp]
    constructor
    · intro h
      have hre : z.re = ξ * z.im := by linarith
      rw [hre] at hp
      exact Or.inr ⟨by nlinarith, hre⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1] at hp ⊢
        have : z.re = ξ * s := by linarith
        rw [this]
        ring
      · rw [h2]
        ring
  · rw [abs_of_nonpos hp]
    constructor
    · intro h
      have him : z.im = s := by linarith
      rw [him] at hp
      exact Or.inl ⟨him, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1]
        ring
      · rw [h2] at hp ⊢
        have : z.im = s := by nlinarith
        rw [this]
        ring

/-! ### Slopes -/

/-- The ray of slope `x` in the closed upper half-plane: the points `x t + t i` with `t ≥ 0`. -/
def slopeRay (x : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.re = x * z.im}

/-- The rays whose slopes belong to the finite set `X`. -/
def slopeStar (X : Finset ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ∃ x ∈ X, z.re = x * z.im}

/-- The initial piece of the ray of slope `x`, up to the height `s`. -/
def slopeSeg (x s : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ s ∧ z.re = x * z.im}

/-- The horizontal segment at the height `s` between the rays of slopes `ξ'` and `ξ`. -/
def top (ξ ξ' s : ℝ) : Set ℂ := {z | z.im = s ∧ ξ' * s ≤ z.re ∧ z.re ≤ ξ * s}

/-- The closed triangle cut off from the sector between the rays of slopes `ξ'` and `ξ` by the
horizontal line at the height `s`. -/
def triangle (ξ ξ' s : ℝ) : Set ℂ := {z | z.im ≤ s ∧ ξ' * z.im ≤ z.re ∧ z.re ≤ ξ * z.im}

/-- The closed cone `|re z| ≤ im z`, cut off at the height `s₀`. -/
def cone (s₀ : ℝ) : Set ℂ := {z | |z.re| ≤ z.im ∧ z.im ≤ s₀}

/-- The slopes `re w / im w` of the directions `w` pointing into the open upper half-plane. -/
noncomputable def slopes (dirs : Finset ℂ) : Finset ℝ :=
  (dirs.filter fun w => 0 < w.im).image fun w => w.re / w.im

/-- The direction of norm one of the ray of slope `x`. -/
noncomputable def slopeDir (x : ℝ) : ℂ := ((‖(⟨x, 1⟩ : ℂ)‖⁻¹ : ℝ) : ℂ) * ⟨x, 1⟩

theorem isClosed_slopeRay (x : ℝ) : IsClosed (slopeRay x) :=
  (isClosed_le continuous_const continuous_im).inter
    (isClosed_eq continuous_re (continuous_const.mul continuous_im))

theorem isClosed_slopeStar (X : Finset ℝ) : IsClosed (slopeStar X) := by
  have h : slopeStar X = ⋃ x ∈ X, slopeRay x := by
    ext z
    simp only [slopeStar, slopeRay, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h0, x, hx, h⟩
      exact ⟨x, hx, h0, h⟩
    · rintro ⟨x, hx, h0, h⟩
      exact ⟨h0, x, hx, h⟩
  rw [h]
  exact X.finite_toSet.isClosed_biUnion fun x _ => isClosed_slopeRay x

theorem norm_slopeDir_aux (x : ℝ) : (⟨x, 1⟩ : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this

theorem norm_slopeDir (x : ℝ) : ‖slopeDir x‖ = 1 := by
  have h := norm_pos_iff.2 (norm_slopeDir_aux x)
  rw [slopeDir, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h),
    inv_mul_cancel₀ h.ne']

theorem slopeDir_im (x : ℝ) : (slopeDir x).im = ‖(⟨x, 1⟩ : ℂ)‖⁻¹ := by
  rw [slopeDir, Complex.im_ofReal_mul, mul_one]

theorem slopeDir_re (x : ℝ) : (slopeDir x).re = ‖(⟨x, 1⟩ : ℂ)‖⁻¹ * x := by
  rw [slopeDir, Complex.re_ofReal_mul]

theorem slopeDir_im_pos (x : ℝ) : 0 < (slopeDir x).im := by
  rw [slopeDir_im]
  exact inv_pos.2 (norm_pos_iff.2 (norm_slopeDir_aux x))

/-- The ray in the direction of slope `x` is the ray of slope `x`. -/
theorem star_slopeDir (x : ℝ) : star {slopeDir x} = slopeRay x := by
  have h := norm_pos_iff.2 (norm_slopeDir_aux x)
  ext z
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    refine ⟨?_, ?_⟩
    · rw [Complex.im_ofReal_mul]
      exact mul_nonneg ht (slopeDir_im_pos x).le
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, slopeDir_re, slopeDir_im]
      ring
  · rintro ⟨h0, hre⟩
    refine ⟨slopeDir x, Finset.mem_singleton_self _, z.im * ‖(⟨x, 1⟩ : ℂ)‖, mul_nonneg h0 h.le, ?_⟩
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, slopeDir_re, hre]
      field_simp
    · rw [Complex.im_ofReal_mul, slopeDir_im]
      field_simp

/-- In the open upper half-plane a star is the union of the rays of its slopes. -/
theorem mem_star_iff_mem_slopeStar {dirs : Finset ℂ} {z : ℂ} (hz : 0 < z.im) :
    z ∈ star dirs ↔ z ∈ slopeStar (slopes dirs) := by
  constructor
  · rintro ⟨w, hw, t, ht, rfl⟩
    rw [Complex.im_ofReal_mul] at hz
    have ht0 : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · rw [← h, zero_mul] at hz
        exact absurd hz (lt_irrefl 0)
      · exact h
    have hw0 : 0 < w.im := (mul_pos_iff_of_pos_left ht0).1 hz
    refine ⟨?_, w.re / w.im, Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hw0⟩, rfl⟩, ?_⟩
    · rw [Complex.im_ofReal_mul]
      exact hz.le
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      field_simp
  · rintro ⟨-, x, hx, hre⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hw, hw0⟩ := Finset.mem_filter.1 hw
    refine ⟨w, hw, z.im / w.im, (div_pos hz hw0).le, ?_⟩
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, hre]
      field_simp
    · rw [Complex.im_ofReal_mul]
      field_simp

/-- The slopes of directions off the two rays `|re z| = im z` are not `1` or `-1`. -/
theorem notMem_slopes {dirs : Finset ℂ} (hdirs : ∀ w ∈ dirs, |w.re| ≠ w.im) {x : ℝ}
    (hx : |x| = 1) : x ∉ slopes dirs := by
  intro h
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨hw, hw0⟩ := Finset.mem_filter.1 hw
  rw [abs_div, abs_of_pos hw0, div_eq_one_iff_eq hw0.ne'] at hx
  exact hdirs w hw hx

/-- The origin lies on a star with at least one direction. -/
theorem zero_mem_star_of_mem_slopes {dirs : Finset ℂ} {x : ℝ} (hx : x ∈ slopes dirs) :
    (0 : ℂ) ∈ star dirs := by
  obtain ⟨w, hw, -⟩ := Finset.mem_image.1 hx
  exact ⟨w, (Finset.mem_filter.1 hw).1, 0, le_rfl, by simp⟩

/-- The part of the horizontal line at the height `s` to the left of the ray of slope `ξ'`. -/
def farLeft (ξ' s : ℝ) : Set ℂ := {z | z.im = s ∧ z.re ≤ ξ' * s}

/-- The part of the horizontal line at the height `s` to the right of the ray of slope `ξ`. -/
def farRight (ξ s : ℝ) : Set ℂ := {z | z.im = s ∧ ξ * s ≤ z.re}

/-- The closed set which the chart at the crossing of the ray of slope `x₁` with the horizontal
segment at the height `s` avoids: the other rays, and the horizontal line outside the
segment. -/
def crossAvoid (X : Finset ℝ) (ξ ξ' x₁ s : ℝ) : Set ℂ :=
  slopeStar (X.erase x₁) ∪ slopeRay ξ ∪ slopeRay ξ' ∪ slopeRay (-1) ∪ farLeft ξ' s ∪ farRight ξ s

theorem isClosed_farLeft (ξ' s : ℝ) : IsClosed (farLeft ξ' s) :=
  (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_re continuous_const)

theorem isClosed_farRight (ξ s : ℝ) : IsClosed (farRight ξ s) :=
  (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)

theorem isClosed_crossAvoid (X : Finset ℝ) (ξ ξ' x₁ s : ℝ) :
    IsClosed (crossAvoid X ξ ξ' x₁ s) :=
  (((((isClosed_slopeStar _).union (isClosed_slopeRay _)).union (isClosed_slopeRay _)).union
    (isClosed_slopeRay _)).union (isClosed_farLeft _ _)).union (isClosed_farRight _ _)

/-- The crossing point itself is off the set `crossAvoid`. -/
theorem notMem_crossAvoid (X : Finset ℝ) {ξ ξ' x₁ s : ℝ} (h1 : x₁ < ξ) (h2 : ξ' < x₁)
    (h3 : -1 < ξ') (hs : 0 < s) : (⟨x₁ * s, s⟩ : ℂ) ∉ crossAvoid X ξ ξ' x₁ s := by
  simp only [crossAvoid, mem_union, not_or]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨-, x, hx, hre⟩
    exact (Finset.mem_erase.1 hx).1 (mul_right_cancel₀ hs.ne' hre).symm
  · rintro ⟨-, hre⟩
    exact h1.ne (mul_right_cancel₀ hs.ne' hre)
  · rintro ⟨-, hre⟩
    exact h2.ne' (mul_right_cancel₀ hs.ne' hre)
  · rintro ⟨-, hre⟩
    have : x₁ = -1 := mul_right_cancel₀ hs.ne' hre
    linarith
  · rintro ⟨-, hre⟩
    have : x₁ * s ≤ ξ' * s := hre
    nlinarith
  · rintro ⟨-, hre⟩
    have : ξ * s ≤ x₁ * s := hre
    nlinarith

/-- Off the set `crossAvoid` the rays are the ray of slope `x₁`, and the horizontal segment is
the horizontal line. -/
theorem picture_of_notMem_crossAvoid {X : Finset ℝ} {ξ ξ' x₁ s : ℝ} (hx₁ : x₁ ∈ X) {z : ℂ}
    (hz : z ∉ crossAvoid X ξ ξ' x₁ s) (h0 : 0 ≤ z.im) :
    (z ∈ slopeStar X ↔ z.re = x₁ * z.im) ∧ z ∉ slopeRay ξ ∧ z ∉ slopeRay ξ' ∧
      z ∉ slopeRay (-1) ∧ (z ∈ top ξ ξ' s ↔ z.im = s) := by
  simp only [crossAvoid, mem_union, not_or] at hz
  obtain ⟨⟨⟨⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩, hz5⟩, hz6⟩ := hz
  refine ⟨⟨?_, fun h => ⟨h0, x₁, hx₁, h⟩⟩, hz2, hz3, hz4, ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩⟩
  · rintro ⟨-, x, hx, hre⟩
    by_cases hxx : x = x₁
    · rwa [hxx] at hre
    · exact absurd ⟨h0, x, Finset.mem_erase.2 ⟨hxx, hx⟩, hre⟩ hz1
  · exact (not_le.1 fun h' => hz5 ⟨h, h'⟩).le
  · exact (not_le.1 fun h' => hz6 ⟨h, h'⟩).le

/-! ### The triangle -/

/-- The linear map of the plane that carries the triangle with corners `0`, `1`, `i` onto the
triangle cut off at the height `s` between the rays of slopes `ξ'` and `ξ`. -/
def triMap (ξ ξ' s : ℝ) (z : ℂ) : ℂ := ⟨s * (ξ * z.re + ξ' * z.im), s * (z.re + z.im)⟩

/-- The inverse of `triMap`. -/
noncomputable def triInv (ξ ξ' s : ℝ) (w : ℂ) : ℂ :=
  ⟨(w.re - ξ' * w.im) / (s * (ξ - ξ')), (ξ * w.im - w.re) / (s * (ξ - ξ'))⟩

theorem continuous_triMap (ξ ξ' s : ℝ) : Continuous (triMap ξ ξ' s) :=
  continuous_mk (by fun_prop) (by fun_prop)

theorem triMap_triInv {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) (w : ℂ) :
    triMap ξ ξ' s (triInv ξ ξ' s w) = w := by
  have h1 : s ≠ 0 := hs.ne'
  have h2 : ξ - ξ' ≠ 0 := (sub_pos.2 hξ).ne'
  apply Complex.ext
  · change s * (ξ * ((w.re - ξ' * w.im) / (s * (ξ - ξ'))) +
      ξ' * ((ξ * w.im - w.re) / (s * (ξ - ξ')))) = w.re
    field_simp
    ring
  · change s * ((w.re - ξ' * w.im) / (s * (ξ - ξ')) + (ξ * w.im - w.re) / (s * (ξ - ξ'))) = w.im
    field_simp
    ring

theorem injective_triMap {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    Function.Injective (triMap ξ ξ' s) := by
  intro z w h
  have h1 : s * (ξ * z.re + ξ' * z.im) = s * (ξ * w.re + ξ' * w.im) := congrArg Complex.re h
  have h2 : s * (z.re + z.im) = s * (w.re + w.im) := congrArg Complex.im h
  have h3 : z.re + z.im = w.re + w.im := mul_left_cancel₀ hs.ne' h2
  have h4 : ξ * z.re + ξ' * z.im = ξ * w.re + ξ' * w.im := mul_left_cancel₀ hs.ne' h1
  have h5 : (ξ - ξ') * (z.re - w.re) = 0 := by linear_combination h4 - ξ' * h3
  have h6 : z.re = w.re := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd (sub_eq_zero.1 h) hξ.ne'
    · exact sub_eq_zero.1 h
  exact Complex.ext h6 (by linarith)

theorem triMap_image_sector {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    triMap ξ ξ' s '' sector = triangle ξ ξ' s := by
  have hD : 0 < s * (ξ - ξ') := mul_pos hs (sub_pos.2 hξ)
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · change s * (z.re + z.im) ≤ s
      nlinarith
    · change ξ' * (s * (z.re + z.im)) ≤ s * (ξ * z.re + ξ' * z.im)
      nlinarith [mul_nonneg hD.le h1]
    · change s * (ξ * z.re + ξ' * z.im) ≤ ξ * (s * (z.re + z.im))
      nlinarith [mul_nonneg hD.le h2]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨triInv ξ ξ' s w, ⟨?_, ?_, ?_⟩, triMap_triInv hs hξ w⟩
    · exact div_nonneg (by linarith) hD.le
    · exact div_nonneg (by linarith) hD.le
    · change (w.re - ξ' * w.im) / (s * (ξ - ξ')) + (ξ * w.im - w.re) / (s * (ξ - ξ')) ≤ 1
      rw [← add_div, div_le_one hD]
      nlinarith

theorem triMap_image_segment_zero_one {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    triMap ξ ξ' s '' segment ℝ 0 1 = slopeSeg ξ s := by
  have hD : 0 < s * (ξ - ξ') := mul_pos hs (sub_pos.2 hξ)
  rw [segment_zero_one_eq]
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ s * (z.re + z.im)
      rw [h1, add_zero]
      exact mul_nonneg hs.le h2
    · change s * (z.re + z.im) ≤ s
      rw [h1, add_zero]
      nlinarith
    · change s * (ξ * z.re + ξ' * z.im) = ξ * (s * (z.re + z.im))
      rw [h1]
      ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨triInv ξ ξ' s w, ⟨?_, ?_, ?_⟩, triMap_triInv hs hξ w⟩
    · change (ξ * w.im - w.re) / (s * (ξ - ξ')) = 0
      rw [h3, sub_self, zero_div]
    · exact div_nonneg (by rw [h3]; nlinarith) hD.le
    · change (w.re - ξ' * w.im) / (s * (ξ - ξ')) ≤ 1
      rw [div_le_one hD, h3]
      nlinarith

theorem triMap_image_segment_zero_I {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    triMap ξ ξ' s '' segment ℝ 0 I = slopeSeg ξ' s := by
  have hD : 0 < s * (ξ - ξ') := mul_pos hs (sub_pos.2 hξ)
  rw [segment_zero_I_eq]
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ s * (z.re + z.im)
      rw [h1, zero_add]
      exact mul_nonneg hs.le h2
    · change s * (z.re + z.im) ≤ s
      rw [h1, zero_add]
      nlinarith
    · change s * (ξ * z.re + ξ' * z.im) = ξ' * (s * (z.re + z.im))
      rw [h1]
      ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨triInv ξ ξ' s w, ⟨?_, ?_, ?_⟩, triMap_triInv hs hξ w⟩
    · change (w.re - ξ' * w.im) / (s * (ξ - ξ')) = 0
      rw [h3, sub_self, zero_div]
    · exact div_nonneg (by rw [h3]; nlinarith) hD.le
    · change (ξ * w.im - w.re) / (s * (ξ - ξ')) ≤ 1
      rw [div_le_one hD, h3]
      nlinarith

theorem triMap_image_segment_one_I {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    triMap ξ ξ' s '' segment ℝ 1 I = top ξ ξ' s := by
  have hD : 0 < s * (ξ - ξ') := mul_pos hs (sub_pos.2 hξ)
  rw [segment_one_I_eq]
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · change s * (z.re + z.im) = s
      rw [h1, mul_one]
    · change ξ' * s ≤ s * (ξ * z.re + ξ' * z.im)
      have h4 : z.im = 1 - z.re := by linarith
      rw [h4]
      nlinarith [mul_nonneg hD.le h2]
    · change s * (ξ * z.re + ξ' * z.im) ≤ ξ * s
      have h4 : z.re = 1 - z.im := by linarith
      rw [h4]
      nlinarith [mul_nonneg hD.le h3]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨triInv ξ ξ' s w, ⟨?_, ?_, ?_⟩, triMap_triInv hs hξ w⟩
    · change (w.re - ξ' * w.im) / (s * (ξ - ξ')) + (ξ * w.im - w.re) / (s * (ξ - ξ')) = 1
      rw [← add_div, div_eq_one_iff_eq hD.ne', h1]
      ring
    · exact div_nonneg (by rw [h1]; linarith) hD.le
    · exact div_nonneg (by rw [h1]; linarith) hD.le

/-- The triangle is a closed disc bounded by its three sides. -/
theorem isDisk_triangle {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    IsDisk (triangle ξ ξ' s) (slopeSeg ξ s ∪ (slopeSeg ξ' s ∪ top ξ ξ' s)) := by
  have h := (isDisk_cell isJordanCurve_sectorBoundary).image_of_injOn
    (continuous_triMap ξ ξ' s).continuousOn (injective_triMap hs hξ).injOn
  rw [cell_sectorBoundary, triMap_image_sector hs hξ, sectorBoundary, image_union, image_union,
    triMap_image_segment_zero_one hs hξ, triMap_image_segment_one_I hs hξ,
    triMap_image_segment_zero_I hs hξ, union_assoc, union_comm (top ξ ξ' s)] at h
  exact h

/-- The initial piece of a ray is an arc. -/
theorem isArc_slopeSeg (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Jordan.IsArc (slopeSeg x s) 0 ⟨x * s, s⟩ := by
  have hξ : x - 1 < x := by linarith
  have h := (Jordan.isArc_segment (zero_ne_one (α := ℂ))).image
    (continuous_triMap x (x - 1) s).continuousOn (injective_triMap hs hξ).injOn
  rw [triMap_image_segment_zero_one hs hξ] at h
  convert h using 1
  · apply Complex.ext <;> simp [triMap]
  · apply Complex.ext <;> simp [triMap, mul_comm]

/-- The horizontal side of the triangle is an arc. -/
theorem isArc_top {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    Jordan.IsArc (top ξ ξ' s) ⟨ξ' * s, s⟩ ⟨ξ * s, s⟩ := by
  have hI1 : (I : ℂ) ≠ 1 := fun h => by simpa using congrArg Complex.im h
  have h := (Jordan.isArc_segment hI1).image
    (continuous_triMap ξ ξ' s).continuousOn (injective_triMap hs hξ).injOn
  rw [segment_symm, triMap_image_segment_one_I hs hξ] at h
  convert h using 1
  · apply Complex.ext <;> simp [triMap, mul_comm]
  · apply Complex.ext <;> simp [triMap, mul_comm]

theorem slopeSeg_inter_top (ξ ξ' s : ℝ) (hs : 0 ≤ s) (hξ : ξ' ≤ ξ) :
    slopeSeg ξ' s ∩ top ξ ξ' s = {⟨ξ' * s, s⟩} := by
  ext z
  constructor
  · rintro ⟨⟨-, -, h3⟩, h4, -, -⟩
    exact Complex.ext (by rw [h3, h4]) h4
  · rintro rfl
    exact ⟨⟨hs, le_rfl, rfl⟩, rfl, le_rfl, mul_le_mul_of_nonneg_right hξ hs⟩

/-- The broken line up the ray of slope `ξ'` to the height `s` and on to the ray of slope `ξ`
is an arc. -/
theorem isArc_bend {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    Jordan.IsArc (slopeSeg ξ' s ∪ top ξ ξ' s) 0 ⟨ξ * s, s⟩ :=
  (isArc_slopeSeg ξ' hs).union (isArc_top hs hξ) (slopeSeg_inter_top ξ ξ' s hs.le hξ.le)

theorem slopeSeg_inter_bend {ξ ξ' s : ℝ} (hs : 0 < s) (hξ : ξ' < ξ) :
    slopeSeg ξ s ∩ (slopeSeg ξ' s ∪ top ξ ξ' s) = {0, ⟨ξ * s, s⟩} := by
  ext z
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨-, -, h6⟩ | ⟨h4, -, -⟩⟩
    · have h7 : z.im = 0 := by
        have : (ξ - ξ') * z.im = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      exact Or.inl (Complex.ext (by rw [h3, h7]; simp) h7)
    · exact Or.inr (Complex.ext (by rw [h3, h4]) h4)
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hs.le, by simp⟩, Or.inl ⟨le_rfl, hs.le, by simp⟩⟩
    · exact ⟨⟨hs.le, le_rfl, rfl⟩, Or.inr ⟨rfl, mul_le_mul_of_nonneg_right hξ.le hs.le, le_rfl⟩⟩

theorem slopeSeg_inter_boundary {ξ ξ' x s : ℝ} (hs : 0 < s) (h1 : ξ' < x) (h2 : x < ξ) :
    slopeSeg x s ∩ (slopeSeg ξ s ∪ (slopeSeg ξ' s ∪ top ξ ξ' s)) = {0, ⟨x * s, s⟩} := by
  ext z
  constructor
  · rintro ⟨⟨h3, h4, h5⟩, ⟨-, -, h6⟩ | ⟨-, -, h6⟩ | ⟨h6, -, -⟩⟩
    · have h7 : z.im = 0 := by
        have : (ξ - x) * z.im = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      exact Or.inl (Complex.ext (by rw [h5, h7]; simp) h7)
    · have h7 : z.im = 0 := by
        have : (x - ξ') * z.im = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      exact Or.inl (Complex.ext (by rw [h5, h7]; simp) h7)
    · exact Or.inr (Complex.ext (by rw [h5, h6]) h6)
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hs.le, by simp⟩, Or.inl ⟨le_rfl, hs.le, by simp⟩⟩
    · exact ⟨⟨hs.le, le_rfl, rfl⟩, Or.inr (Or.inr ⟨rfl,
        mul_le_mul_of_nonneg_right h1.le hs.le, mul_le_mul_of_nonneg_right h2.le hs.le⟩)⟩

theorem triangle_subset_cone {ξ ξ' s s₀ : ℝ} (h1 : -1 ≤ ξ') (h2 : ξ' < ξ) (h3 : ξ ≤ 1)
    (hs : s ≤ s₀) : triangle ξ ξ' s ⊆ cone s₀ := by
  rintro z ⟨h4, h5, h6⟩
  have h7 : 0 ≤ z.im := by nlinarith
  exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, h4.trans hs⟩

theorem slopeSeg_subset_triangle {ξ ξ' x s : ℝ} (h1 : ξ' ≤ x) (h2 : x ≤ ξ) :
    slopeSeg x s ⊆ triangle ξ ξ' s := by
  rintro z ⟨h3, h4, h5⟩
  exact ⟨h4, by rw [h5]; exact mul_le_mul_of_nonneg_right h1 h3,
    by rw [h5]; exact mul_le_mul_of_nonneg_right h2 h3⟩

theorem top_subset_triangle {ξ ξ' s : ℝ} : top ξ ξ' s ⊆ triangle ξ ξ' s := by
  rintro z ⟨h3, h4, h5⟩
  exact ⟨h3.le, by rw [h3]; exact h4, by rw [h3]; exact h5⟩

end CornerChain

end MarkedSurface
