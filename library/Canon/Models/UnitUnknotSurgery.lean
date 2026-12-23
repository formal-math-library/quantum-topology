import Canon.Models.RoundSphereHomology
import Canon.Topology.ThreeManifold.HomologySphere.FiniteType

open Set Topology unitInterval ComplexConjugate

noncomputable section

namespace UnitUnknotSurgery

/-- The first complex coordinate `z₁ = x₀ + x₁ i` of a point of `ℝ⁴`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def c₁ (v : ThreeSphere.E4) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- The second complex coordinate `z₂ = x₂ + x₃ i` of a point of `ℝ⁴`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def c₂ (v : ThreeSphere.E4) : ℂ := (v 2 : ℂ) + (v 3 : ℂ) * Complex.I

/-- The point `(z₁, z₂)` of `ℂ² = ℝ⁴`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def pack (a b : ℂ) : ThreeSphere.E4 := !₂[a.re, a.im, b.re, b.im]

/-- The first coordinate of `(a, b)` is `a`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
@[simp] theorem c₁_pack (a b : ℂ) : c₁ (pack a b) = a := by
  apply Complex.ext <;> simp [c₁, pack]

/-- The second coordinate of `(a, b)` is `b`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
@[simp] theorem c₂_pack (a b : ℂ) : c₂ (pack a b) = b := by
  apply Complex.ext <;> simp [c₂, pack]

/-- A point of `ℝ⁴` is determined by its two complex coordinates.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem ext_c {v w : ThreeSphere.E4} (h1 : c₁ v = c₁ w) (h2 : c₂ v = c₂ w) : v = w := by
  have a0 : v 0 = w 0 := by simpa [c₁] using congrArg Complex.re h1
  have a1 : v 1 = w 1 := by simpa [c₁] using congrArg Complex.im h1
  have a2 : v 2 = w 2 := by simpa [c₂] using congrArg Complex.re h2
  have a3 : v 3 = w 3 := by simpa [c₂] using congrArg Complex.im h2
  ext i; fin_cases i <;> assumption

/-- The complex coordinates are real-linear: `c₁ (t v) = t c₁ v`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
@[simp] theorem c₁_smul (t : ℝ) (v : ThreeSphere.E4) : c₁ (t • v) = t * c₁ v := by
  apply Complex.ext <;> simp [c₁]

/-- The complex coordinates are real-linear: `c₂ (t v) = t c₂ v`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
@[simp] theorem c₂_smul (t : ℝ) (v : ThreeSphere.E4) : c₂ (t • v) = t * c₂ v := by
  apply Complex.ext <;> simp [c₂]

/-- `‖v‖² = |z₁|² + |z₂|²`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem norm_sq_eq (v : ThreeSphere.E4) : ‖v‖ ^ 2 = ‖c₁ v‖ ^ 2 + ‖c₂ v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [c₁, c₂, Real.norm_eq_abs, sq_abs]
  ring

/-- The complex coordinates are continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_c₁ : Continuous c₁ := by unfold c₁; fun_prop

/-- The complex coordinates are continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_c₂ : Continuous c₂ := by unfold c₂; fun_prop

/-- `(a, b) ↦ (a, b) ∈ ℝ⁴` is continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_pack : Continuous fun p : ℂ × ℂ => pack p.1 p.2 := by unfold pack; fun_prop

/-- A point of the unit sphere that is a positive multiple of `v` is `v / ‖v‖`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem normalize_eq_of_smul {x v : ThreeSphere.E4} (hx : ‖x‖ = 1) {t : ℝ} (ht : 0 < t)
    (h : x = t • v) : ‖v‖⁻¹ • v = x := by
  have hn : t * ‖v‖ = 1 := by
    rw [← hx, h, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hv : ‖v‖⁻¹ = t := inv_eq_of_mul_eq_one_left hn
  rw [hv, h]

/-- A point of `S³` is `(z₁, z₂)` with `|z₁|² + |z₂|² = 1`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem sq_add_sq_of_mem (x : ThreeSphere.S3) : ‖c₁ x‖ ^ 2 + ‖c₂ x‖ ^ 2 = 1 := by
  rw [← norm_sq_eq, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- The sup norm `‖w‖_∞ = max |Re w| |Im w|` of a complex number.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def boxNorm (w : ℂ) : ℝ := max |w.re| |w.im|

/-- The sup norm is continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_boxNorm : Continuous boxNorm := by unfold boxNorm; fun_prop

/-- The sup norm is homogeneous for non-negative real scalars.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem boxNorm_ofReal_mul {t : ℝ} (ht : 0 ≤ t) (w : ℂ) : boxNorm (t * w) = t * boxNorm w := by
  simp only [boxNorm, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ht]
  exact (mul_max_of_nonneg _ _ ht).symm

/-- The sup norm of the conjugate.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem boxNorm_conj (w : ℂ) : boxNorm (conj w) = boxNorm w := by
  simp [boxNorm]

/-- The sup norm of a non-zero complex number is positive.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem boxNorm_pos {w : ℂ} (hw : w ≠ 0) : 0 < boxNorm w := by
  by_contra h
  replace h := not_lt.1 h
  have h1 : |w.re| ≤ 0 := (le_max_left _ _).trans h
  have h2 : |w.im| ≤ 0 := (le_max_right _ _).trans h
  exact hw (Complex.ext (by simpa using h1) (by simpa using h2))

/-- The sup norm of `0`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem boxNorm_zero : boxNorm 0 = 0 := by simp [boxNorm]

/-- The square coordinate `w = (2s - 1) + (2u - 1) i` of the thickness `(s, u) ∈ [0,1]²`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def sqCoord (q : I × I) : ℂ :=
  ((2 * (q.1 : ℝ) - 1 : ℝ) : ℂ) + ((2 * (q.2 : ℝ) - 1 : ℝ) : ℂ) * Complex.I

/-- The unnormalised thickened unknot `(θ, s, u) ↦ (θ, θ w)`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def fatVec (p : Circle × I × I) : ThreeSphere.E4 := pack p.1 (p.1 * sqCoord p.2)

/-- The unnormalised thickening has first coordinate on the unit circle.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fatVec_sq (p : Circle × I × I) : fatVec p 0 ^ 2 + fatVec p 1 ^ 2 = 1 := by
  have h := Circle.normSq_coe p.1
  rw [Complex.normSq_apply] at h
  simp only [fatVec, pack]
  simp
  nlinarith [h]

/-- The unnormalised thickening does not vanish.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fatVec_ne_zero (p : Circle × I × I) : fatVec p ≠ 0 := by
  intro h
  have := fatVec_sq p
  rw [h] at this
  simp at this

/-- The unnormalised thickening is continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_fatVec : Continuous fatVec := by
  have hq : Continuous sqCoord := by unfold sqCoord; fun_prop
  have hθ : Continuous fun p : Circle × I × I => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_pack.comp (hθ.prodMk (hθ.mul (hq.comp continuous_snd)))

/-- The thickened unknot of `S³`: `(θ, s, u) ↦ (θ, θ w) / ‖(θ, θ w)‖`, `w = (2s-1) + (2u-1) i`.
Its image is the solid torus `{‖z₂/z₁‖_∞ ≤ 1}` about the great circle `z₂ = 0`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def fatMap (p : Circle × I × I) : ThreeSphere.S3 :=
  ⟨‖fatVec p‖⁻¹ • fatVec p, ThreeSphere.normalize_mem _ (fatVec_ne_zero p)⟩

/-- The thickened unknot is continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_fatMap : Continuous fatMap :=
  ((continuous_fatVec.norm.inv₀ fun p => norm_ne_zero_iff.2 (fatVec_ne_zero p)).smul
    continuous_fatVec).subtype_mk _

/-- The square coordinate is injective.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem sqCoord_injective : Function.Injective sqCoord := by
  rintro ⟨s, u⟩ ⟨s', u'⟩ h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [sqCoord] at h1 h2
  have hs : (s : ℝ) = s' := by linarith
  have hu : (u : ℝ) = u' := by linarith
  rw [Subtype.ext hs, Subtype.ext hu]

/-- The thickened unknot is injective.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fatMap_injective : Function.Injective fatMap := by
  rintro ⟨θ, q⟩ ⟨θ', q'⟩ h
  have hN := ThreeSphere.normalize_inj _ _ (fatVec_ne_zero _) (fatVec_ne_zero _)
    (fatVec_sq _) (fatVec_sq _) (congrArg Subtype.val h)
  have h1 := congrArg c₁ hN
  have h2 := congrArg c₂ hN
  simp only [fatVec, c₁_pack, c₂_pack] at h1 h2
  have hθ : θ = θ' := Subtype.ext h1
  subst hθ
  have hq : sqCoord q = sqCoord q' := mul_left_cancel₀ (Circle.coe_ne_zero θ) h2
  rw [sqCoord_injective hq]

/-- The unknot in the 3-sphere with the fat thickening `fatMap`: one component, core the great
circle `z₂ = 0`, push-off turning once about it (framing `±1`).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def unitUnknot : FramedLink RoundSphereHomology.threeSphere where
  ι := Unit
  toFun _ := ⟨fatMap, continuous_fatMap⟩
  injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, p'⟩ h
    exact congrArg _ (fatMap_injective h)

/-- The unit-framed unknot as its own sublink of all components, the form in which the
alternating sum surgers it.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
abbrev fatLink : FramedLink RoundSphereHomology.threeSphere := unitUnknot.sublink univ

/-- The one component of `fatLink`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def pt0 : fatLink.ι := ⟨(), mem_univ _⟩

/-- `z z̄ = |z|²`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem mul_conj_eq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A point of the circle times its conjugate is `1`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem circle_mul_conj (θ : Circle) : (θ : ℂ) * conj (θ : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe]; simp

/-- The complex coordinates of the thickened unknot: `t (θ, θ w)` with `t = 1 / ‖(θ, θ w)‖`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem c_fatMap (p : Circle × I × I) :
    c₁ (fatMap p) = (‖fatVec p‖⁻¹ : ℝ) * p.1 ∧
      c₂ (fatMap p) = (‖fatVec p‖⁻¹ : ℝ) * (p.1 * sqCoord p.2) := by
  simp [fatMap, fatVec]

/-- The sup norm of the square coordinate is below `1` exactly off the boundary of the square.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem boxNorm_sqCoord_lt_iff (q : I × I) :
    boxNorm (sqCoord q) < 1 ↔ (q.1 : ℝ) ∈ Ioo 0 1 ∧ (q.2 : ℝ) ∈ Ioo 0 1 := by
  simp only [boxNorm, sqCoord, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, max_lt_iff, abs_lt, mem_Ioo]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- On the thickened unknot, `z₂ z̄₁ = t² w` and `|z₁|² = t²`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fatMap_ratio (p : Circle × I × I) :
    c₂ (fatMap p) * conj (c₁ (fatMap p)) = ((‖fatVec p‖⁻¹ ^ 2 : ℝ) : ℂ) * sqCoord p.2 ∧
      ‖c₁ (fatMap p)‖ ^ 2 = ‖fatVec p‖⁻¹ ^ 2 := by
  obtain ⟨h1, h2⟩ := c_fatMap p
  refine ⟨?_, ?_⟩
  · rw [h1, h2, map_mul, Complex.conj_ofReal]
    have := circle_mul_conj p.1
    push_cast
    linear_combination ((‖fatVec p‖⁻¹ : ℂ) ^ 2 * sqCoord p.2) * this
  · rw [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The exterior of the thickened unknot is `{|z₁|² ≤ ‖z₂ z̄₁‖_∞}`: the points off the open tube
`{‖z₂ / z₁‖_∞ < 1}`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem mem_tubeComplement_iff (x : ThreeSphere.S3) :
    x ∈ fatLink.tubeComplement ↔ ‖c₁ x‖ ^ 2 ≤ boxNorm (c₂ x * conj (c₁ x)) := by
  have e : x ∈ fatLink.tubeComplement ↔ ∀ p : Circle × I × I,
      ((p.2.1 : ℝ) ∈ Ioo 0 1 ∧ (p.2.2 : ℝ) ∈ Ioo 0 1) → fatMap p ≠ x := by
    constructor
    · intro h p hp hpx
      exact h (Set.mem_iUnion.2 ⟨pt0, p, hp, hpx⟩)
    · intro h hx
      obtain ⟨k, p, hp, hpx⟩ := Set.mem_iUnion.1 hx
      exact h p hp hpx
  rw [e]
  constructor
  · intro h
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hc : c₁ x ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero, boxNorm_zero, norm_zero] at hlt
      norm_num at hlt
    set n := ‖c₁ x‖ with hn
    have hn0 : 0 < n := norm_pos_iff.2 hc
    let θ : Circle := ⟨c₁ x / n, by
      simp [Submonoid.unitSphere, hn, hc]⟩
    set w : ℂ := c₂ x * conj (c₁ x) / ((n ^ 2 : ℝ) : ℂ) with hw
    have hwb : boxNorm w < 1 := by
      have e : w = ((n ^ 2)⁻¹ : ℝ) * (c₂ x * conj (c₁ x)) := by
        rw [hw]; push_cast; ring
      rw [e, boxNorm_ofReal_mul (by positivity)]
      rw [inv_mul_lt_iff₀ (by positivity), mul_one]
      exact hlt
    have hre : |w.re| < 1 := (le_max_left _ _).trans_lt hwb
    have him : |w.im| < 1 := (le_max_right _ _).trans_lt hwb
    obtain ⟨hre1, hre2⟩ := abs_lt.1 hre
    obtain ⟨him1, him2⟩ := abs_lt.1 him
    let s : I := ⟨(w.re + 1) / 2, by linarith, by linarith⟩
    let u : I := ⟨(w.im + 1) / 2, by linarith, by linarith⟩
    have hsq : sqCoord (s, u) = w := by
      apply Complex.ext <;> simp [sqCoord, s, u] <;> ring
    apply h (θ, s, u) ⟨⟨by simp [s]; linarith, by simp [s]; linarith⟩,
      ⟨by simp [u]; linarith, by simp [u]; linarith⟩⟩
    apply Subtype.ext
    show ‖fatVec (θ, s, u)‖⁻¹ • fatVec (θ, s, u) = (x : ThreeSphere.E4)
    refine normalize_eq_of_smul (mem_sphere_zero_iff_norm.1 x.2) hn0 (ext_c ?_ ?_)
    · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      simp only [c₁_smul, fatVec, c₁_pack, θ]
      field_simp
    · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      have hn2C : ((n ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hn0 2).ne'
      simp only [c₂_smul, fatVec, c₂_pack, θ, hsq, hw]
      have e := mul_conj_eq (c₁ x)
      rw [← hn] at e
      have e2 : (n : ℂ) * (c₁ x / n * (c₂ x * conj (c₁ x) / ((n ^ 2 : ℝ) : ℂ))) =
          c₂ x * (c₁ x * conj (c₁ x)) / ((n ^ 2 : ℝ) : ℂ) := by
        field_simp
      rw [e2, e, mul_div_assoc, div_self hn2C, mul_one]
  · intro h p hp hpx
    subst hpx
    obtain ⟨e1, e2⟩ := fatMap_ratio p
    rw [e1, e2, boxNorm_ofReal_mul (by positivity)] at h
    have hb := (boxNorm_sqCoord_lt_iff p.2).2 hp
    have ht : 0 < ‖fatVec p‖⁻¹ ^ 2 := by
      have := norm_pos_iff.2 (fatVec_ne_zero p)
      positivity
    nlinarith

/-- Off the tube the second coordinate does not vanish.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem c₂_ne_zero_of_le {x : ThreeSphere.S3} (hx : ‖c₁ x‖ ^ 2 ≤ boxNorm (c₂ x * conj (c₁ x))) :
    c₂ x ≠ 0 := by
  intro h0
  rw [h0, zero_mul, boxNorm_zero] at hx
  have h1 : ‖c₁ x‖ = 0 := by nlinarith [norm_nonneg (c₁ x)]
  have := sq_add_sq_of_mem x
  rw [h1, h0, norm_zero] at this
  norm_num at this

/-- A vector of `ℝ⁴` with `‖v‖² = 1` lies on the unit sphere.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem mem_sphere_of_sq {v : ThreeSphere.E4} (h : ‖c₁ v‖ ^ 2 + ‖c₂ v‖ ^ 2 = 1) :
    v ∈ Metric.sphere (0 : ThreeSphere.E4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  rw [← norm_sq_eq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The twist `(z₁, z₂) ↦ (z₁ z̄₂ / |z₂|, z₂)` of `ℂ²` (meant where `z₂ ≠ 0`).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def twistVec (v : ThreeSphere.E4) : ThreeSphere.E4 :=
  pack (c₁ v * conj (c₂ v) / ((‖c₂ v‖ : ℝ) : ℂ)) (c₂ v)

/-- The twist keeps `|z₁|` where `z₂ ≠ 0`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem norm_twist_c₁ {v : ThreeSphere.E4} (h : c₂ v ≠ 0) :
    ‖c₁ v * conj (c₂ v) / ((‖c₂ v‖ : ℝ) : ℂ)‖ = ‖c₁ v‖ := by
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), mul_div_assoc, div_self (norm_ne_zero_iff.2 h), mul_one]

/-- A point of the exterior as a point of `S³`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def toS3 (x : fatLink.tubeComplement) : ThreeSphere.S3 := x.1

/-- A point of the exterior satisfies `|z₁|² ≤ ‖z₂ z̄₁‖_∞`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem toS3_le (x : fatLink.tubeComplement) :
    ‖c₁ (toS3 x)‖ ^ 2 ≤ boxNorm (c₂ (toS3 x) * conj (c₁ (toS3 x))) :=
  (mem_tubeComplement_iff (toS3 x)).1 x.2

/-- The twist of the exterior, a map into `S³`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def twist (x : fatLink.tubeComplement) : ThreeSphere.S3 :=
  ⟨twistVec (toS3 x), mem_sphere_of_sq (by
    have h := c₂_ne_zero_of_le (toS3_le x)
    simp only [twistVec, c₁_pack, c₂_pack]
    rw [norm_twist_c₁ h]
    exact sq_add_sq_of_mem (toS3 x))⟩

/-- The twist is continuous on the exterior.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_twist : Continuous twist := by
  have hv : Continuous fun x : fatLink.tubeComplement => ((toS3 x : ThreeSphere.S3) :
      ThreeSphere.E4) := continuous_subtype_val.comp continuous_subtype_val
  have h1 := continuous_c₁.comp hv
  have h2 := continuous_c₂.comp hv
  have hd : Continuous fun x : fatLink.tubeComplement =>
      ((‖c₂ (toS3 x)‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp h2.norm
  have hq : Continuous fun x : fatLink.tubeComplement =>
      c₁ (toS3 x) * conj (c₂ (toS3 x)) / ((‖c₂ (toS3 x)‖ : ℝ) : ℂ) := by
    refine (h1.mul (Complex.continuous_conj.comp h2)).div hd fun x => ?_
    have h := c₂_ne_zero_of_le (toS3_le x)
    exact_mod_cast norm_ne_zero_iff.2 h
  exact (continuous_pack.comp (hq.prodMk h2)).subtype_mk _

/-- The unnormalised filling `(ζ, θ) ↦ (θ̄, ζ θ / ‖θ‖_∞)` of the new solid torus `D² × S¹`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def fillVec (b : Metric.closedBall (0 : ℂ) 1 × Circle) : ThreeSphere.E4 :=
  pack (conj (b.2 : ℂ)) (b.1 * b.2 / ((boxNorm b.2 : ℝ) : ℂ))

/-- The unnormalised filling has first coordinate on the unit circle.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fillVec_sq (b : Metric.closedBall (0 : ℂ) 1 × Circle) :
    fillVec b 0 ^ 2 + fillVec b 1 ^ 2 = 1 := by
  have h := Circle.normSq_coe b.2
  rw [Complex.normSq_apply] at h
  simp only [fillVec, pack]
  simp
  nlinarith [h]

/-- The unnormalised filling does not vanish.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fillVec_ne_zero (b : Metric.closedBall (0 : ℂ) 1 × Circle) : fillVec b ≠ 0 := by
  intro h
  have := fillVec_sq b
  rw [h] at this
  simp at this

/-- The filling of the new solid torus, `(ζ, θ) ↦ (θ̄, ζ θ / ‖θ‖_∞) / ‖·‖`, a map into `S³`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def fill (b : Metric.closedBall (0 : ℂ) 1 × Circle) : ThreeSphere.S3 :=
  ⟨‖fillVec b‖⁻¹ • fillVec b, ThreeSphere.normalize_mem _ (fillVec_ne_zero b)⟩

/-- The sup norm of a point of the circle is positive.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem boxNorm_circle_pos (θ : Circle) : 0 < boxNorm θ := boxNorm_pos (Circle.coe_ne_zero θ)

/-- The filling is continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_fill : Continuous fill := by
  have hθ : Continuous fun b : Metric.closedBall (0 : ℂ) 1 × Circle => (b.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hζ : Continuous fun b : Metric.closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hm : Continuous fun b : Metric.closedBall (0 : ℂ) 1 × Circle =>
      ((boxNorm b.2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_boxNorm.comp hθ)
  have hv : Continuous fillVec :=
    continuous_pack.comp ((Complex.continuous_conj.comp hθ).prodMk
      ((hζ.mul hθ).div hm fun b => by exact_mod_cast (boxNorm_circle_pos b.2).ne'))
  exact ((hv.norm.inv₀ fun b => norm_ne_zero_iff.2 (fillVec_ne_zero b)).smul hv).subtype_mk _

/-- The complex coordinates of the filling: `s (θ̄, ζ θ / m)`, `s = 1 / ‖(θ̄, ζθ/m)‖`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem c_fill (b : Metric.closedBall (0 : ℂ) 1 × Circle) :
    c₁ (fill b) = (‖fillVec b‖⁻¹ : ℝ) * conj (b.2 : ℂ) ∧
      c₂ (fill b) = (‖fillVec b‖⁻¹ : ℝ) * (b.1 * b.2 / ((boxNorm b.2 : ℝ) : ℂ)) := by
  simp [fill, fillVec]

/-- The boundary of the unit square, read through the square coordinate, is the circle divided
by its sup norm: `w (□θ) = θ / ‖θ‖_∞`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem sqCoord_toUnitSquare (θ : Circle) :
    sqCoord θ.toUnitSquare = (θ : ℂ) / ((boxNorm θ : ℝ) : ℂ) := by
  have hm := boxNorm_circle_pos θ
  have hre : |(θ : ℂ).re| ≤ boxNorm θ := le_max_left _ _
  have him : |(θ : ℂ).im| ≤ boxNorm θ := le_max_right _ _
  obtain ⟨r1, r2⟩ := abs_le.1 hre
  obtain ⟨i1, i2⟩ := abs_le.1 him
  have a1 : (1 / 2 + (θ : ℂ).re / (2 * boxNorm θ)) ∈ Icc (0 : ℝ) 1 := by
    have e : (θ : ℂ).re / (2 * boxNorm θ) = (θ : ℂ).re / boxNorm θ / 2 := by
      field_simp
    have b1 : -1 ≤ (θ : ℂ).re / boxNorm θ := by rw [le_div_iff₀ hm]; linarith
    have b2 : (θ : ℂ).re / boxNorm θ ≤ 1 := by rw [div_le_iff₀ hm]; linarith
    rw [e]; constructor <;> linarith
  have a2 : (1 / 2 + (θ : ℂ).im / (2 * boxNorm θ)) ∈ Icc (0 : ℝ) 1 := by
    have e : (θ : ℂ).im / (2 * boxNorm θ) = (θ : ℂ).im / boxNorm θ / 2 := by
      field_simp
    have b1 : -1 ≤ (θ : ℂ).im / boxNorm θ := by rw [le_div_iff₀ hm]; linarith
    have b2 : (θ : ℂ).im / boxNorm θ ≤ 1 := by rw [div_le_iff₀ hm]; linarith
    rw [e]; constructor <;> linarith
  have hsq : θ.toUnitSquare = (⟨_, a1⟩, ⟨_, a2⟩) := by
    simp only [Circle.toUnitSquare]
    exact Prod.ext (projIcc_of_mem zero_le_one a1) (projIcc_of_mem zero_le_one a2)
  rw [hsq]
  apply Complex.ext
  · simp only [sqCoord, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.div_ofReal_re]
    field_simp
    ring
  · simp only [sqCoord, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, Complex.div_ofReal_im]
    field_simp
    ring

/-- The twist and the filling agree on the glued boundary: the point `(ζ, θ)` of `∂D² × S¹` and
the tube point `L(ζ, □θ)` go to the same point of `S³`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twist_glue (ζ θ : Circle)
    (h : fatMap (ζ, θ.toUnitSquare) ∈ fatLink.tubeComplement) :
    twist ⟨fatMap (ζ, θ.toUnitSquare), h⟩ =
      fill (⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, θ) := by
  obtain ⟨e1, e2⟩ := c_fatMap (ζ, θ.toUnitSquare)
  rw [sqCoord_toUnitSquare] at e2
  set t := ‖fatVec (ζ, θ.toUnitSquare)‖⁻¹ with ht_def
  have ht : 0 < t := inv_pos.2 (norm_pos_iff.2 (fatVec_ne_zero _))
  have hm := boxNorm_circle_pos θ
  set m := boxNorm θ with hm_def
  have hζ : conj (ζ : ℂ) = (ζ : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right (circle_mul_conj ζ)
  have hζ0 : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn : ‖c₂ (fatMap (ζ, θ.toUnitSquare))‖ = t / m := by
    rw [e2, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Circle.norm_coe, Circle.norm_coe, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hm.le]
    ring
  apply Subtype.ext
  symm
  refine normalize_eq_of_smul (mem_sphere_zero_iff_norm.1 (twist _).2) ht (ext_c ?_ ?_)
  · show c₁ (twistVec (fatMap (ζ, θ.toUnitSquare))) = _
    simp only [twistVec, c₁_pack, c₁_smul, fillVec]
    rw [hn, e1, e2]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, hζ]
    push_cast
    field_simp
  · show c₂ (twistVec (fatMap (ζ, θ.toUnitSquare))) = _
    simp only [twistVec, c₂_pack, c₂_smul, fillVec]
    rw [e2]
    ring

/-- The map of the disjoint union onto `S³`: the twist on the exterior, the filling on the new
solid torus.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def glueMap : fatLink.tubeComplement ⊕
    (Σ _ : fatLink.ι, Metric.closedBall (0 : ℂ) 1 × Circle) → ThreeSphere.S3 :=
  Sum.elim twist fun b => fill b.2

/-- The glued map is continuous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem continuous_glueMap : Continuous glueMap :=
  continuous_sum_dom.2 ⟨continuous_twist, continuous_sigma fun _ => continuous_fill⟩

/-- The glued map respects the surgery gluing by the framing.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem glueMap_compat (a b : fatLink.tubeComplement ⊕
    (Σ _ : fatLink.ι, Metric.closedBall (0 : ℂ) 1 × Circle))
    (h : fatLink.SurgeryGlueIn (fun _ => id) a b) : glueMap a = glueMap b := by
  obtain ⟨k, ζ, θ, hk, rfl, rfl⟩ := h
  exact twist_glue ζ θ hk

/-- The complex coordinates of the twist.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem c_twist (x : fatLink.tubeComplement) :
    c₁ (twist x) = c₁ (toS3 x) * conj (c₂ (toS3 x)) / ((‖c₂ (toS3 x)‖ : ℝ) : ℂ) ∧
      c₂ (twist x) = c₂ (toS3 x) := by
  simp [twist, twistVec]

/-- The twist lands in `{|z₁|² ≤ |z₂| ‖z₁‖_∞}`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twist_region (x : fatLink.tubeComplement) :
    ‖c₁ (twist x)‖ ^ 2 ≤ ‖c₂ (twist x)‖ * boxNorm (c₁ (twist x)) := by
  obtain ⟨e1, e2⟩ := c_twist x
  have hb := c₂_ne_zero_of_le (toS3_le x)
  have hx := toS3_le x
  set a := c₁ (toS3 x)
  set b := c₂ (toS3 x)
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e3 : a * conj b / ((‖b‖ : ℝ) : ℂ) = ((‖b‖⁻¹ : ℝ) : ℂ) * conj (b * conj a) := by
    simp only [map_mul, Complex.conj_conj]
    push_cast
    ring
  rw [e1, e2, norm_twist_c₁ hb, e3, boxNorm_ofReal_mul (inv_nonneg.2 hnb.le), boxNorm_conj,
    ← mul_assoc, mul_inv_cancel₀ hnb.ne', one_mul]
  exact hx

/-- The norms on the filling: `|z₂| ‖z₁‖_∞ = |ζ| |z₁|²` at `fill (ζ, θ)`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fill_region (b : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ‖c₂ (fill b)‖ * boxNorm (c₁ (fill b)) = ‖(b.1 : ℂ)‖ * ‖c₁ (fill b)‖ ^ 2 := by
  obtain ⟨e1, e2⟩ := c_fill b
  have hs : 0 < ‖fillVec b‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (fillVec_ne_zero b))
  have hm := boxNorm_circle_pos b.2
  rw [e1, e2, boxNorm_ofReal_mul hs.le, boxNorm_conj, norm_mul, norm_mul, norm_div, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_conj, Circle.norm_coe,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hm.le]
  field_simp

/-- The first coordinate of the filling does not vanish.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem c₁_fill_ne_zero (b : Metric.closedBall (0 : ℂ) 1 × Circle) : c₁ (fill b) ≠ 0 := by
  rw [(c_fill b).1]
  have hs : 0 < ‖fillVec b‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (fillVec_ne_zero b))
  have hθ : conj (b.2 : ℂ) ≠ 0 := by
    rw [map_ne_zero]; exact Circle.coe_ne_zero _
  exact mul_ne_zero (by exact_mod_cast hs.ne') hθ

/-- The twist is injective on the exterior.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twist_injective : Function.Injective twist := by
  intro x x' h
  obtain ⟨e1, e2⟩ := c_twist x
  obtain ⟨e1', e2'⟩ := c_twist x'
  have h2 : c₂ (toS3 x) = c₂ (toS3 x') := by rw [← e2, ← e2', h]
  have hb := c₂_ne_zero_of_le (toS3_le x)
  have h1 := congrArg c₁ (congrArg Subtype.val h)
  change c₁ (twist x) = c₁ (twist x') at h1
  rw [e1, e1', ← h2] at h1
  have hk : conj (c₂ (toS3 x)) / ((‖c₂ (toS3 x)‖ : ℝ) : ℂ) ≠ 0 := by
    refine div_ne_zero ((map_ne_zero _).2 hb) ?_
    exact_mod_cast norm_ne_zero_iff.2 hb
  have h1' : c₁ (toS3 x) = c₁ (toS3 x') := by
    rw [mul_div_assoc, mul_div_assoc] at h1
    exact mul_right_cancel₀ hk h1
  exact Subtype.ext (Subtype.ext (ext_c h1' h2))

/-- The filling is injective.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fill_injective : Function.Injective fill := by
  rintro ⟨ζ, θ⟩ ⟨ζ', θ'⟩ h
  have hN := ThreeSphere.normalize_inj _ _ (fillVec_ne_zero _) (fillVec_ne_zero _)
    (fillVec_sq _) (fillVec_sq _) (congrArg Subtype.val h)
  have h1 := congrArg c₁ hN
  have h2 := congrArg c₂ hN
  simp only [fillVec, c₁_pack, c₂_pack] at h1 h2
  have hθ : θ = θ' := Subtype.ext (by simpa using congrArg conj h1)
  subst hθ
  have hk : (θ : ℂ) / ((boxNorm θ : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (Circle.coe_ne_zero θ) (by exact_mod_cast (boxNorm_circle_pos θ).ne')
  have hζ : (ζ : ℂ) = ζ' := by
    rw [mul_div_assoc, mul_div_assoc] at h2
    exact mul_right_cancel₀ hk h2
  rw [Subtype.ext hζ]

/-- A boundary point of the tube lies in the exterior.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fatMap_boundary_mem (ζ θ : Circle) :
    fatMap (ζ, θ.toUnitSquare) ∈ fatLink.tubeComplement := by
  rw [mem_tubeComplement_iff]
  obtain ⟨e1, e2⟩ := fatMap_ratio (ζ, θ.toUnitSquare)
  rw [e1, e2, sqCoord_toUnitSquare]
  have hm := boxNorm_circle_pos θ
  have e3 : (θ : ℂ) / ((boxNorm θ : ℝ) : ℂ) = (((boxNorm θ)⁻¹ : ℝ) : ℂ) * θ := by
    push_cast; ring
  rw [e3, boxNorm_ofReal_mul (by positivity), boxNorm_ofReal_mul (by positivity),
    inv_mul_cancel₀ hm.ne', mul_one]

/-- A point of the exterior and a point of the filling with the same image are glued.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem glued_of_twist_eq_fill (x : fatLink.tubeComplement) (k : fatLink.ι)
    (b : Metric.closedBall (0 : ℂ) 1 × Circle) (h : twist x = fill b) :
    (Quot.mk (fatLink.SurgeryGlueIn fun _ => id) (.inl x) :
      Quot (fatLink.SurgeryGlueIn fun _ => id)) = Quot.mk _ (.inr ⟨k, b⟩) := by
  obtain ⟨⟨ζ, hζ⟩, θ⟩ := b
  have hr := twist_region x
  rw [h, fill_region] at hr
  have hc := norm_pos_iff.2 (c₁_fill_ne_zero (⟨ζ, hζ⟩, θ))
  have h1 : 1 ≤ ‖ζ‖ := by
    have hc2 : 0 < ‖c₁ (fill (⟨ζ, hζ⟩, θ))‖ ^ 2 := by positivity
    nlinarith
  have h2 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
  have hz : ‖ζ‖ = 1 := le_antisymm h2 h1
  let ζ₀ : Circle := ⟨ζ, by simpa [Submonoid.unitSphere] using hz⟩
  have hb : twist ⟨fatMap (ζ₀, θ.toUnitSquare), fatMap_boundary_mem ζ₀ θ⟩ = twist x := by
    rw [twist_glue, h]
  rw [← twist_injective hb]
  exact Quot.sound ⟨k, ζ₀, θ, fatMap_boundary_mem ζ₀ θ, rfl, rfl⟩

/-- The map of the glued space onto `S³`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def gluedMap : Quot (fatLink.SurgeryGlueIn fun _ => id) → ThreeSphere.S3 :=
  Quot.lift glueMap glueMap_compat

/-- The map of the glued space is injective.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem gluedMap_injective : Function.Injective gluedMap := by
  intro p q
  induction p using Quot.ind with | mk a => ?_
  induction q using Quot.ind with | mk b => ?_
  intro h
  change glueMap a = glueMap b at h
  rcases a with x | ⟨k, c⟩ <;> rcases b with x' | ⟨k', c'⟩
  · exact congrArg _ (congrArg Sum.inl (twist_injective h))
  · exact glued_of_twist_eq_fill x k' c' h
  · exact (glued_of_twist_eq_fill x' k c h.symm).symm
  · obtain rfl : k = k' := Subtype.ext (Subsingleton.elim (α := Unit) _ _)
    exact congrArg _ (congrArg Sum.inr (congrArg (Sigma.mk k) (fill_injective h)))

/-- Every point of `{|z₁|² ≤ |z₂| ‖z₁‖_∞}` is a twisted point of the exterior.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem exists_twist_eq (y : ThreeSphere.S3) (hA : ‖c₁ y‖ ^ 2 ≤ ‖c₂ y‖ * boxNorm (c₁ y)) :
    ∃ x, twist x = y := by
  have hy := sq_add_sq_of_mem y
  have hb : c₂ y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hA
    have h1 : ‖c₁ y‖ = 0 := by nlinarith [norm_nonneg (c₁ y)]
    rw [h1, h0, norm_zero] at hy
    norm_num at hy
  set a := c₁ (y : ThreeSphere.E4)
  set b := c₂ (y : ThreeSphere.E4)
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hnbC : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnb.ne'
  have eb := mul_conj_eq b
  have hcb : conj b = ((‖b‖ : ℝ) : ℂ) ^ 2 / b := by
    rw [eq_div_iff hb, mul_comm, eb]; push_cast; ring
  have ha : ‖a * b / ((‖b‖ : ℝ) : ℂ)‖ = ‖a‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnb.le, mul_div_assoc,
      div_self hnb.ne', mul_one]
  have hmem : pack (a * b / ((‖b‖ : ℝ) : ℂ)) b ∈ Metric.sphere (0 : ThreeSphere.E4) 1 :=
    mem_sphere_of_sq (by rw [c₁_pack, c₂_pack, ha]; exact hy)
  let x0 : ThreeSphere.S3 := ⟨_, hmem⟩
  have hx0 : x0 ∈ fatLink.tubeComplement := by
    rw [mem_tubeComplement_iff]
    show ‖c₁ (pack (a * b / ((‖b‖ : ℝ) : ℂ)) b)‖ ^ 2 ≤
      boxNorm (c₂ (pack (a * b / ((‖b‖ : ℝ) : ℂ)) b) *
        conj (c₁ (pack (a * b / ((‖b‖ : ℝ) : ℂ)) b)))
    rw [c₁_pack, c₂_pack, ha]
    have e : b * conj (a * b / ((‖b‖ : ℝ) : ℂ)) = ((‖b‖ : ℝ) : ℂ) * conj a := by
      simp only [map_mul, map_div₀, Complex.conj_ofReal]
      rw [hcb]
      field_simp
    rw [e, boxNorm_ofReal_mul hnb.le, boxNorm_conj]
    exact hA
  refine ⟨⟨x0, hx0⟩, Subtype.ext (ext_c ?_ ?_)⟩
  · show c₁ (twistVec (pack (a * b / ((‖b‖ : ℝ) : ℂ)) b)) = a
    simp only [twistVec, c₁_pack, c₂_pack]
    rw [hcb]
    field_simp
  · show c₂ (twistVec (pack (a * b / ((‖b‖ : ℝ) : ℂ)) b)) = b
    simp only [twistVec, c₂_pack]

/-- Every point of `{|z₂| ‖z₁‖_∞ < |z₁|²}` is a point of the filling.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem exists_fill_eq (y : ThreeSphere.S3) (hB : ‖c₂ y‖ * boxNorm (c₁ y) < ‖c₁ y‖ ^ 2) :
    ∃ b, fill b = y := by
  have hc : c₁ (y : ThreeSphere.E4) ≠ 0 := by
    intro h0
    rw [h0, boxNorm_zero, norm_zero] at hB
    norm_num at hB
  set a := c₁ (y : ThreeSphere.E4)
  set b := c₂ (y : ThreeSphere.E4)
  set n := ‖a‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 hc
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hN := boxNorm_pos hc
  set N := boxNorm a with hN_def
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let θ : Circle := ⟨conj a / n, by
    simp [Submonoid.unitSphere, hn, hc]⟩
  have hθm : boxNorm θ = N / n := by
    have e : (θ : ℂ) = ((n⁻¹ : ℝ) : ℂ) * conj a := by
      show conj a / (n : ℂ) = _
      push_cast; ring
    rw [e, boxNorm_ofReal_mul (inv_nonneg.2 hn0.le), boxNorm_conj, ← hN_def, inv_mul_eq_div]
  set ζ : ℂ := b * a * (N : ℂ) / (n : ℂ) ^ 3 with hζ
  have hζb : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hζ, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hN.le, Real.norm_of_nonneg hn0.le, ← hn,
      div_le_one (by positivity)]
    nlinarith
  refine ⟨(⟨ζ, hζb⟩, θ), Subtype.ext ?_⟩
  refine normalize_eq_of_smul (mem_sphere_zero_iff_norm.1 y.2) hn0 (ext_c ?_ ?_)
  · simp only [c₁_smul, fillVec, c₁_pack, θ]
    simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp
    rfl
  · simp only [c₂_smul, fillVec, c₂_pack, hθm]
    have ea := mul_conj_eq a
    rw [← hn] at ea
    have hca : conj a = (n : ℂ) ^ 2 / a := by
      rw [eq_div_iff hc, mul_comm, ea]; push_cast; ring
    show b = (n : ℂ) * (ζ * (conj a / (n : ℂ)) / ((N / n : ℝ) : ℂ))
    rw [hζ, hca]
    push_cast
    field_simp

/-- The map of the glued space is surjective.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem gluedMap_surjective : Function.Surjective gluedMap := by
  intro y
  by_cases hA : ‖c₁ y‖ ^ 2 ≤ ‖c₂ y‖ * boxNorm (c₁ y)
  · obtain ⟨x, hx⟩ := exists_twist_eq y hA
    exact ⟨Quot.mk _ (.inl x), hx⟩
  · obtain ⟨b, hb⟩ := exists_fill_eq y (not_le.1 hA)
    exact ⟨Quot.mk _ (.inr ⟨pt0, b⟩), hb⟩

/-- The exterior of the tube is closed in `S³`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem isClosed_tubeComplement : IsClosed (fatLink.tubeComplement) := by
  have e : fatLink.tubeComplement =
      {x : ThreeSphere.S3 | ‖c₁ x‖ ^ 2 ≤ boxNorm (c₂ x * conj (c₁ x))} :=
    Set.ext fun x => mem_tubeComplement_iff x
  rw [e]
  have hv : Continuous fun x : ThreeSphere.S3 => (x : ThreeSphere.E4) := continuous_subtype_val
  exact isClosed_le ((continuous_c₁.comp hv).norm.pow 2) (continuous_boxNorm.comp
    ((continuous_c₂.comp hv).mul (Complex.continuous_conj.comp (continuous_c₁.comp hv))))

/-- The disjoint union of the exterior and the new solid torus is compact.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem compactSpace_dom : CompactSpace (fatLink.tubeComplement ⊕
    (Σ _ : fatLink.ι, Metric.closedBall (0 : ℂ) 1 × Circle)) := by
  have : CompactSpace fatLink.tubeComplement :=
    isCompact_iff_compactSpace.1 isClosed_tubeComplement.isCompact
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  infer_instance

/-- Surgery on `S³` along the unit-framed unknot, gluing by the framing, is homeomorphic to `S³`:
the glued map is a continuous bijection from a compact space onto a Hausdorff one.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def gluedHomeo : Quot (fatLink.SurgeryGlueIn fun _ => id) ≃ₜ RoundSphereHomology.threeSphere :=
  haveI := compactSpace_dom
  Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.ofBijective gluedMap ⟨gluedMap_injective, gluedMap_surjective⟩ :
      Quot (fatLink.SurgeryGlueIn fun _ => id) ≃ RoundSphereHomology.threeSphere))
    (continuous_quot_lift _ continuous_glueMap)

/-- The homeomorphism is the twist on the exterior.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem gluedHomeo_inl (x : fatLink.tubeComplement) :
    gluedHomeo (Quot.mk _ (.inl x)) = twist x := rfl

/-- The homeomorphism is the filling on the new solid torus.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem gluedHomeo_inr (k : fatLink.ι) (b : Metric.closedBall (0 : ℂ) 1 × Circle) :
    gluedHomeo (Quot.mk _ (.inr ⟨k, b⟩)) = fill b := rfl

/-- A ball of `S³` lying off the tube, carried by the twist.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def twistChart (β : C(SkeinCube, RoundSphereHomology.threeSphere))
    (hβ : range β ⊆ fatLink.tubeComplement) : C(SkeinCube, RoundSphereHomology.threeSphere) :=
  ⟨fun p => twist ⟨β p, hβ (mem_range_self p)⟩,
    continuous_twist.comp (β.continuous.subtype_mk _)⟩

/-- The chart clause of the surgery for the twist: each oriented cube chart of `S³` lying off the
tube is carried by the twist to a ball joined, through tame balls, to an oriented cube chart of
`S³`. (The twist is a smooth orientation-preserving map near the exterior, so the carried ball is
itself expected to be an oriented cube chart.)

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def TwistCarriesCharts : Prop :=
  ∀ β ∈ SkeinCube.orientedCharts RoundSphereHomology.threeSphere.orientation,
    ∀ hβ : range β ⊆ fatLink.tubeComplement,
      ∃ β'' ∈ SkeinCube.orientedCharts RoundSphereHomology.threeSphere.orientation,
        twistChart β hβ ∈ isotopicBalls RoundSphereHomology.threeSphere β''

/-- Granted the chart clause for the twist, `S³` is the result of surgery on `S³` along the
unit-framed unknot, gluing by the framing, orientations matched.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem isSurgeryResult_of_twistCarriesCharts (hC : TwistCarriesCharts) :
    fatLink.IsSurgeryResult RoundSphereHomology.threeSphere.orientation (fun _ => id)
      RoundSphereHomology.threeSphere.orientation := by
  refine ⟨gluedHomeo, fun β hβ hβsub β' hβ' => ?_⟩
  obtain ⟨β'', h1, h2⟩ := hC β hβ hβsub
  have e : β' = twistChart β hβsub := by
    ext p
    exact (hβ' p).symm
  exact ⟨β'', h1, e ▸ h2⟩

end UnitUnknotSurgery
