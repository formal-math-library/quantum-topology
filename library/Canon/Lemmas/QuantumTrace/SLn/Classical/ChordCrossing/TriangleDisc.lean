/-
A map of the triangle to the closed unit disc which is an immersion inside the triangle.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The triangle as a disc

With `z` an affine coordinate of the plane of the triangle which vanishes at its centre and `P`
the product of the three barycentric coordinates, the map `z / √(|z|² + P)` sends the boundary to
the unit circle, the inside to the open disc, is injective and an immersion inside.

## Main statements

* `Surface.norm_triangleDisc_eq_one`, `norm_triangleDisc_lt_one`, `triangleDisc_injOn`.
* `Surface.hasDerivAt_triangleDisc`, `im_conj_triangleDiscDeriv_mul`.
* `Surface.im_conj_triangleDisc_sub_pos`: three points in turn round the boundary turn positively.
-/

open Set Complex
open scoped ComplexConjugate

noncomputable section

namespace Surface

/-- The affine coordinate of the triangle, zero at the centre; it is also used for directions. -/
def planeCoord (x : Fin 3 → ℝ) : ℂ := ⟨x 0 - x 2, x 1 - x 2⟩

/-- The square of the radius used for the rescaling. -/
def discRadicand (x : Fin 3 → ℝ) : ℝ :=
  (x 0 - x 2) * (x 0 - x 2) + (x 1 - x 2) * (x 1 - x 2) + x 0 * x 1 * x 2

/-- The map of the triangle to the disc. -/
def triangleDisc (x : Fin 3 → ℝ) : ℂ :=
  (Real.sqrt (discRadicand x))⁻¹ • planeCoord x

/-- The derivative of `discRadicand`. -/
def discRadicandDeriv (x w : Fin 3 → ℝ) : ℝ :=
  2 * (x 0 - x 2) * (w 0 - w 2) + 2 * (x 1 - x 2) * (w 1 - w 2) +
    (w 0 * x 1 * x 2 + x 0 * w 1 * x 2 + x 0 * x 1 * w 2)

/-- The derivative of `triangleDisc` at `x` in the direction `w`. -/
def triangleDiscDeriv (x w : Fin 3 → ℝ) : ℂ :=
  (Real.sqrt (discRadicand x))⁻¹ •
    (planeCoord w - (discRadicandDeriv x w / (2 * discRadicand x)) • planeCoord x)

variable {x y : Fin 3 → ℝ}

/-- The coordinates of a point of the triangle, spelled out. -/
theorem idealTriangle_coords (hx : x ∈ idealTriangle) :
    (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1 := by
  obtain ⟨h1, h2, -⟩ := mem_idealTriangle_iff.1 hx
  exact ⟨h1, by simpa [Fin.sum_univ_three] using h2⟩

/-- The square of the radius is positive. -/
theorem discRadicand_pos (hx : x ∈ idealTriangle) : 0 < discRadicand x := by
  obtain ⟨h, hs⟩ := idealTriangle_coords hx
  have hP : 0 ≤ x 0 * x 1 * x 2 := mul_nonneg (mul_nonneg (h 0) (h 1)) (h 2)
  rw [discRadicand]
  by_contra hle
  have h0 : x 0 - x 2 = 0 := by nlinarith [mul_self_nonneg (x 1 - x 2)]
  have h1 : x 1 - x 2 = 0 := by nlinarith [mul_self_nonneg (x 0 - x 2)]
  have h2 : x 2 = 1 / 3 := by linarith
  rw [show x 0 = 1 / 3 by linarith, show x 1 = 1 / 3 by linarith, h2] at hle
  norm_num at hle

/-- The square of the norm of the image. -/
theorem normSq_triangleDisc (hx : x ∈ idealTriangle) :
    normSq (triangleDisc x) = 1 - x 0 * x 1 * x 2 / discRadicand x := by
  have hN := discRadicand_pos hx
  rw [triangleDisc, Complex.real_smul, map_mul, normSq_ofReal, ← mul_inv,
    Real.mul_self_sqrt hN.le, normSq_apply, planeCoord]
  field_simp
  rw [discRadicand]
  ring

/-- The boundary goes to the circle. -/
theorem norm_triangleDisc_eq_one (hx : x ∈ idealTriangle) {i : Fin 3} (hi : x i = 0) :
    ‖triangleDisc x‖ = 1 := by
  have hP : x 0 * x 1 * x 2 = 0 := by fin_cases i <;> simp_all
  rw [← Real.sqrt_one, Complex.norm_def, normSq_triangleDisc hx, hP, zero_div, sub_zero]

/-- The inside goes to the open disc. -/
theorem norm_triangleDisc_lt_one (hx : x ∈ idealTriangle) (hp : ∀ i, 0 < x i) :
    ‖triangleDisc x‖ < 1 := by
  rw [Complex.norm_def, normSq_triangleDisc hx]
  refine lt_of_lt_of_eq (Real.sqrt_lt_sqrt ?_ (sub_lt_self _ (div_pos
    (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)) (discRadicand_pos hx)))) Real.sqrt_one
  rw [← normSq_triangleDisc hx]
  exact normSq_nonneg _

/-- A point of the triangle on the ray through another is that point. -/
private theorem ray_unique (hx : x ∈ idealTriangle) (hy : y ∈ idealTriangle) {k : ℝ} (hk : 0 < k)
    (h0 : y 0 - y 2 = k * (x 0 - x 2)) (h1 : y 1 - y 2 = k * (x 1 - x 2))
    (hP : y 0 * y 1 * y 2 = k * k * (x 0 * x 1 * x 2)) : k = 1 := by
  obtain ⟨hx0, hxs⟩ := idealTriangle_coords hx
  obtain ⟨hy0, hys⟩ := idealTriangle_coords hy
  by_contra hne
  set u := x 0 - 1 / 3 with hu
  set v := x 1 - 1 / 3 with hv
  have e0 : x 0 = 1 / 3 + u := by linarith
  have e1 : x 1 = 1 / 3 + v := by linarith
  have e2 : x 2 = 1 / 3 - u - v := by linarith
  have f0 : y 0 = 1 / 3 + k * u := by nlinarith
  have f1 : y 1 = 1 / 3 + k * v := by nlinarith
  have f2 : y 2 = 1 / 3 - k * u - k * v := by nlinarith
  rw [e0, e1, e2, f0, f1, f2] at hP
  set e := -(u * v * (u + v)) with he
  -- the product of the three deviations of `x` and of those of `y` are at most `2 / 27`
  have bound : ∀ p q r : ℝ, -(1 / 3) ≤ p → -(1 / 3) ≤ q → -(1 / 3) ≤ r → p + q + r = 0 →
      p * q * r ≤ 2 / 27 := by
    intro p q r hp hq hr hsum
    have aux : ∀ {p q r : ℝ}, -(1 / 3) ≤ p → -(1 / 3) ≤ q → p ≤ 0 → q ≤ 0 → p + q + r = 0 →
        p * q * r ≤ 2 / 27 := by
      intro p q r hp hq hp' hq' hsum
      have h1 : -p * -q ≤ 1 / 3 * (1 / 3) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      calc p * q * r = -p * -q * r := by ring
        _ ≤ 1 / 3 * (1 / 3) * (2 / 3) :=
          mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
        _ = 2 / 27 := by norm_num
    rcases le_total 0 p with h | h <;> rcases le_total 0 q with h' | h' <;>
      rcases le_total 0 r with h'' | h''
    · rw [show p = 0 by linarith]; norm_num
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h h') h'']
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h h') h'']
    · linarith [aux hq hr h' h'' (r := p) (by linarith), show q * r * p = p * q * r by ring]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h h') h'']
    · linarith [aux hp hr h h'' (r := q) (by linarith), show p * r * q = p * q * r by ring]
    · exact aux hp hq h h' hsum
    · exact aux hp hq h h' hsum
  have b1 : e ≤ 2 / 27 := by
    have := bound u v (-u - v) (by linarith [hx0 0]) (by linarith [hx0 1]) (by linarith [hx0 2])
      (by ring)
    linarith [show u * v * (-u - v) = e by rw [he]; ring]
  have b2 : k * k * k * e ≤ 2 / 27 := by
    have := bound (k * u) (k * v) (-(k * u) - k * v) (by linarith [hy0 0]) (by linarith [hy0 1])
      (by linarith [hy0 2]) (by ring)
    linarith [show k * u * (k * v) * (-(k * u) - k * v) = k * k * k * e by rw [he]; ring]
  have key : (1 - k) * ((1 + k) / 27 - k * k * e) = 0 := by rw [he]; linear_combination hP
  have h27 : (1 + k) / 27 = k * k * e := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd (by linarith) hne
    · linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := mul_le_mul_of_nonneg_left b1 (mul_self_nonneg k)
    have h2 := mul_lt_mul_of_pos_left hlt hk
    linarith
  · have h1 : k * ((1 + k) / 27) = k * k * k * e := by rw [h27]; ring
    have h2 := mul_lt_mul_of_pos_left hgt hk
    linarith

/-- The map to the disc is injective. -/
theorem triangleDisc_injOn : InjOn triangleDisc idealTriangle := by
  intro x hx y hy he
  have hNx := discRadicand_pos hx
  have hNy := discRadicand_pos hy
  set a := Real.sqrt (discRadicand x) with ha'
  set b := Real.sqrt (discRadicand y) with hb'
  have ha : 0 < a := Real.sqrt_pos.2 hNx
  have hb : 0 < b := Real.sqrt_pos.2 hNy
  have h0 := congrArg Complex.re he
  have h1 := congrArg Complex.im he
  simp only [triangleDisc, planeCoord, Complex.smul_re, Complex.smul_im, smul_eq_mul, ← ha',
    ← hb'] at h0 h1
  field_simp at h0 h1
  have e0 : y 0 - y 2 = b / a * (x 0 - x 2) := by field_simp; linarith
  have e1 : y 1 - y 2 = b / a * (x 1 - x 2) := by field_simp; linarith
  have hP : y 0 * y 1 * y 2 = b / a * (b / a) * (x 0 * x 1 * x 2) := by
    have hb2 : b * b = discRadicand y := Real.mul_self_sqrt hNy.le
    have ha2 : a * a = discRadicand x := Real.mul_self_sqrt hNx.le
    rw [discRadicand, e0, e1] at hb2
    rw [discRadicand] at ha2
    have hkk : b / a * (b / a) * (a * a) = b * b := by field_simp
    linear_combination (b / a * (b / a)) * ha2 - hb2 - hkk
  have hk := ray_unique hx hy (div_pos hb ha) e0 e1 hP
  rw [hk, one_mul] at e0 e1
  obtain ⟨-, hxs⟩ := idealTriangle_coords hx
  obtain ⟨-, hys⟩ := idealTriangle_coords hy
  ext i
  fin_cases i <;> simp <;> linarith

/-- The derivative along a path. -/
theorem hasDerivAt_triangleDisc {u : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {s : ℝ}
    (hu : HasDerivAt u w s) (hm : u s ∈ idealTriangle) :
    HasDerivAt (fun t => triangleDisc (u t)) (triangleDiscDeriv (u s) w) s := by
  have hN := discRadicand_pos hm
  have hc : ∀ i, HasDerivAt (fun t => u t i) (w i) s := hasDerivAt_pi.1 hu
  have d02 : HasDerivAt (fun t => u t 0 - u t 2) (w 0 - w 2) s := HasDerivAt.sub (hc 0) (hc 2)
  have d12 : HasDerivAt (fun t => u t 1 - u t 2) (w 1 - w 2) s := HasDerivAt.sub (hc 1) (hc 2)
  have hR : HasDerivAt (fun t => discRadicand (u t)) (discRadicandDeriv (u s) w) s :=
    HasDerivAt.congr_deriv (HasDerivAt.add (HasDerivAt.add (HasDerivAt.mul d02 d02)
      (HasDerivAt.mul d12 d12)) (HasDerivAt.mul (HasDerivAt.mul (hc 0) (hc 1)) (hc 2)))
      (by simp only [discRadicandDeriv]; ring)
  have hZ : HasDerivAt (fun t => planeCoord (u t)) (planeCoord w) s := by
    have h1 : ∀ z : Fin 3 → ℝ, planeCoord z =
        ((z 0 - z 2 : ℝ) : ℂ) + ((z 1 - z 2 : ℝ) : ℂ) * Complex.I :=
      fun z => Complex.ext (by simp [planeCoord]) (by simp [planeCoord])
    simp only [h1]
    exact HasDerivAt.add (HasDerivAt.ofReal_comp d02)
      (HasDerivAt.mul_const (HasDerivAt.ofReal_comp d12) _)
  refine HasDerivAt.congr_deriv (HasDerivAt.smul
    (HasDerivAt.inv (HasDerivAt.sqrt hR hN.ne') (Real.sqrt_pos.2 hN).ne') hZ) ?_
  rw [triangleDiscDeriv, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [Real.sq_sqrt hN.le]
  field_simp

/-- The map to the disc multiplies areas by a positive factor inside the triangle. -/
theorem im_conj_triangleDiscDeriv_mul {a b : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) :
    (conj (triangleDiscDeriv x a) * triangleDiscDeriv x b).im =
      (a 0 * b 1 - a 1 * b 0) * (x 1 * x 2 + x 0 * x 2 + x 0 * x 1 - 3 * (x 0 * x 1 * x 2)) /
        (2 * discRadicand x * discRadicand x) := by
  have hN := discRadicand_pos hx
  obtain ⟨-, hs⟩ := idealTriangle_coords hx
  rw [triangleDiscDeriv, triangleDiscDeriv]
  simp only [Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal, Complex.mul_im,
    Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, planeCoord, discRadicandDeriv]
  have hs' : (Real.sqrt (discRadicand x))⁻¹ * (Real.sqrt (discRadicand x))⁻¹ =
      (discRadicand x)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hN.le]
  generalize (Real.sqrt (discRadicand x))⁻¹ = r at hs'
  have h2 : x 2 = 1 - x 0 - x 1 := by linarith
  rw [show a 2 = -a 0 - a 1 by linarith, show b 2 = -b 0 - b 1 by linarith]
  field_simp at hs' ⊢
  rw [discRadicand, h2] at hs' ⊢
  grind

/-- The areal factor is positive inside. -/
theorem im_conj_triangleDiscDeriv_mul_ne_zero {a b : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (hp : ∀ i, 0 < x i) (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0)
    (hind : LinearIndependent ℝ ![a, b]) :
    (conj (triangleDiscDeriv x a) * triangleDiscDeriv x b).im ≠ 0 := by
  have hN := discRadicand_pos hx
  obtain ⟨-, hs⟩ := idealTriangle_coords hx
  have hdet : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro hd
    have h := LinearIndependent.pair_iff.1 hind
    by_cases ha0 : a 0 = 0
    · by_cases ha1 : a 1 = 0
      · exact one_ne_zero (h 1 0 (by ext i; fin_cases i <;> simp [ha0, ha1] <;> linarith)).1
      · have hb0 : b 0 = 0 := by simpa [ha0, ha1] using hd
        have := h (b 1) (-a 1) (by
          ext i; fin_cases i <;> simp [ha0, hb0]
          · ring
          · rw [show a 2 = -a 1 by linarith, show b 2 = -b 1 by linarith]; ring)
        exact ha1 (neg_eq_zero.1 this.2)
    · have := h (b 0) (-a 0) (by
        ext i; fin_cases i <;> simp
        · ring
        · linear_combination -hd
        · rw [show a 2 = -a 0 - a 1 by linarith, show b 2 = -b 0 - b 1 by linarith]
          linear_combination hd)
      exact ha0 (neg_eq_zero.1 this.2)
  rw [im_conj_triangleDiscDeriv_mul hx ha hb]
  refine div_ne_zero (mul_ne_zero hdet ?_) (by positivity)
  have h12 := mul_pos (hp 1) (hp 2)
  have h02 := mul_pos (hp 0) (hp 2)
  have h01 := mul_pos (hp 0) (hp 1)
  have h2 := mul_lt_of_lt_one_right h01 (show x 2 < 1 by linarith [hp 0, hp 1])
  have h0 := mul_lt_of_lt_one_right h12 (show x 0 < 1 by linarith [hp 2, hp 1])
  have h1 := mul_lt_of_lt_one_right h02 (show x 1 < 1 by linarith [hp 0, hp 2])
  nlinarith

/-- The boundary is ordered side after side. -/
def BoundaryLT (p q : Fin 3 × ℝ) : Prop :=
  p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

/-- The cross product of two affine coordinates. -/
private def coordCross (x y : Fin 3 → ℝ) : ℝ :=
  (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2)

/-- Three points in turn round the boundary of the triangle turn positively, unless they lie on
one side. -/
private theorem coordCross_sum_pos_or {p q r : Fin 3 × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1)
    (hq : q.2 ∈ Ioo (0 : ℝ) 1) (hr : r.2 ∈ Ioo (0 : ℝ) 1) (hpq : BoundaryLT p q)
    (hqr : BoundaryLT q r) :
    let X := sideAt p.1 p.2
    let Y := sideAt q.1 q.2
    let Z := sideAt r.1 r.2
    0 < coordCross Y Z + coordCross Z X + coordCross X Y ∨
      0 < coordCross Y Z ∧ coordCross Z X < 0 ∧ 0 < coordCross X Y := by
  obtain ⟨a, t⟩ := p
  obtain ⟨b, u⟩ := q
  obtain ⟨c, v⟩ := r
  obtain ⟨ht, ht'⟩ := hp
  obtain ⟨hu, hu'⟩ := hq
  obtain ⟨hv, hv'⟩ := hr
  rcases hpq with h | ⟨h, htu⟩ <;> rcases hqr with h' | ⟨h', huv⟩ <;>
    simp only at h h'
  · left
    fin_cases a <;> fin_cases b <;> simp at h <;> fin_cases c <;> simp at h' <;>
      simp [coordCross, sideAt] <;>
      nlinarith [mul_pos (mul_pos ht hu) hv,
        mul_pos (mul_pos (sub_pos.2 ht') (sub_pos.2 hu')) (sub_pos.2 hv')]
  · subst h'
    left
    fin_cases a <;> fin_cases b <;> simp at h <;> simp [coordCross, sideAt] <;>
      nlinarith [mul_pos ht (sub_pos.2 huv), mul_pos (sub_pos.2 ht') (sub_pos.2 huv)]
  · subst h
    left
    fin_cases a <;> fin_cases c <;> simp at h' <;> simp [coordCross, sideAt] <;>
      nlinarith [mul_pos hv (sub_pos.2 htu), mul_pos (sub_pos.2 hv') (sub_pos.2 htu)]
  · subst h h'
    right
    simp only at htu huv
    fin_cases a <;> simp [coordCross, sideAt] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The weighted sum of the cross products of three boundary points in turn is positive. -/
private theorem weighted_pos {X Y Z : Fin 3 → ℝ} (hX : X ∈ idealTriangle)
    (hY : Y ∈ idealTriangle) (hZ : Z ∈ idealTriangle) {i j k : Fin 3} (hXi : X i = 0)
    (hYj : Y j = 0) (hZk : Z k = 0) {n₁ n₂ n₃ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (h₁ : n₁ * n₁ = normSq (planeCoord X)) (h₂ : n₂ * n₂ = normSq (planeCoord Y))
    (h₃ : n₃ * n₃ = normSq (planeCoord Z))
    (h : 0 < coordCross Y Z + coordCross Z X + coordCross X Y ∨
      0 < coordCross Y Z ∧ coordCross Z X < 0 ∧ 0 < coordCross X Y) :
    0 < coordCross Y Z * n₁ + coordCross Z X * n₂ + coordCross X Y * n₃ := by
  -- a negative term is outweighed by two positive ones
  have one : ∀ {A B C : Fin 3 → ℝ} {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      a * a = normSq (planeCoord A) → b * b = normSq (planeCoord B) →
      c * c = normSq (planeCoord C) → 0 < coordCross B C → coordCross C A < 0 →
      0 < coordCross A B → 0 < coordCross B C * a + coordCross C A * b + coordCross A B * c := by
    intro A B C a b c ha hb hc e1 e2 e3 p1 p2 p3
    rw [normSq_apply] at e1 e2 e3
    simp only [planeCoord] at e1 e2 e3
    simp only [coordCross] at *
    set A0 := A 0 - A 2
    set A1 := A 1 - A 2
    set B0 := B 0 - B 2
    set B1 := B 1 - B 2
    set C0 := C 0 - C 2
    set C1 := C 1 - C 2
    set p := B0 * C1 - B1 * C0
    set q := C0 * A1 - C1 * A0
    set r := A0 * B1 - A1 * B0
    have hq0 : (q * b) * (q * b) < (p * a + r * c) * (p * a + r * c) := by
      have hv0 : q * B0 = -(p * A0 + r * C0) := by ring
      have hv1 : q * B1 = -(p * A1 + r * C1) := by ring
      have hdot : (A0 * C0 + A1 * C1) * (A0 * C0 + A1 * C1) < (a * c) * (a * c) := by
        rw [show (a * c) * (a * c) = (a * a) * (c * c) by ring, e1, e3]
        have h1 : 0 < q * q := mul_self_pos.2 p2.ne
        have h2 : (A0 * A0 + A1 * A1) * (C0 * C0 + C1 * C1) =
            (A0 * C0 + A1 * C1) * (A0 * C0 + A1 * C1) + q * q := by ring
        linarith
      have hdot' : A0 * C0 + A1 * C1 < a * c := lt_of_not_ge fun h =>
        hdot.not_ge (mul_self_le_mul_self (mul_pos ha hc).le h)
      have hsq : (q * b) * (q * b) = (q * B0) * (q * B0) + (q * B1) * (q * B1) := by
        rw [show (q * b) * (q * b) = q * q * (b * b) by ring, e2]; ring
      rw [hsq, hv0, hv1]
      have h1 := mul_lt_mul_of_pos_left hdot' (mul_pos p1 p3)
      have h2 : p * a * (p * a) = p * p * (A0 * A0 + A1 * A1) := by rw [← e1]; ring
      have h3 : r * c * (r * c) = r * r * (C0 * C0 + C1 * C1) := by rw [← e3]; ring
      linarith
    by_contra hle
    have h1 := mul_self_le_mul_self (add_pos (mul_pos p1 ha) (mul_pos p3 hc)).le
      (show p * a + r * c ≤ -(q * b) by linarith)
    rw [neg_mul_neg] at h1
    linarith
  rcases h with hsum | ⟨h1, h2, h3⟩
  swap
  · exact one hn₁ hn₂ hn₃ h₁ h₂ h₃ h1 h2 h3
  -- two terms are not both non-positive
  have two : ∀ {A B C : Fin 3 → ℝ} {l : Fin 3}, A ∈ idealTriangle → B ∈ idealTriangle →
      C ∈ idealTriangle → C l = 0 →
      0 < coordCross B C + coordCross C A + coordCross A B →
      coordCross B C ≤ 0 → coordCross C A ≤ 0 → False := by
    intro A B C l hA hB hC hl hs p1 p2
    obtain ⟨hA0, hAs⟩ := idealTriangle_coords hA
    obtain ⟨hB0, hBs⟩ := idealTriangle_coords hB
    obtain ⟨hC0, hCs⟩ := idealTriangle_coords hC
    have hrel : ∀ l : Fin 3, coordCross B C * (A l - 1 / 3) + coordCross C A * (B l - 1 / 3) +
        coordCross A B * (C l - 1 / 3) = 0 := by
      intro l
      simp only [coordCross]
      rw [show A 2 = 1 - A 0 - A 1 by linarith, show B 2 = 1 - B 0 - B 1 by linarith,
        show C 2 = 1 - C 0 - C 1 by linarith]
      fin_cases l <;> simp <;> grind
    have h1 := hrel l
    rw [hl] at h1
    nlinarith [mul_nonneg (neg_nonneg.2 p1) (hA0 l), mul_nonneg (neg_nonneg.2 p2) (hB0 l)]
  rcases le_or_gt (coordCross Y Z) 0 with h1 | h1 <;> rcases le_or_gt (coordCross Z X) 0 with h2 | h2
  · exact (two hX hY hZ hZk hsum h1 h2).elim
  · rcases le_or_gt (coordCross X Y) 0 with h3 | h3
    · exact (two hZ hX hY hYj (by linarith) h3 h1).elim
    · rcases h1.eq_or_lt with h1 | h1
      · rw [h1]; nlinarith [mul_pos h2 hn₂, mul_pos h3 hn₃]
      · have := one hn₃ hn₁ hn₂ h₃ h₁ h₂ h3 h1 h2
        linarith
  · rcases le_or_gt (coordCross X Y) 0 with h3 | h3
    · exact (two hY hZ hX hXi (by linarith) h2 h3).elim
    · rcases h2.eq_or_lt with h2 | h2
      · rw [h2]; nlinarith [mul_pos h1 hn₁, mul_pos h3 hn₃]
      · exact one hn₁ hn₂ hn₃ h₁ h₂ h₃ h1 h2 h3
  · rcases le_or_gt 0 (coordCross X Y) with h3 | h3
    · nlinarith [mul_pos h1 hn₁, mul_pos h2 hn₂, mul_nonneg h3 hn₃.le]
    · have := one hn₂ hn₃ hn₁ h₂ h₃ h₁ h2 h3 h1
      linarith

/-- **The order of the boundary.**  The images of three points in turn round the boundary turn
anticlockwise. -/
theorem im_conj_triangleDisc_sub_pos {p q r : Fin 3 × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1)
    (hq : q.2 ∈ Ioo (0 : ℝ) 1) (hr : r.2 ∈ Ioo (0 : ℝ) 1) (hpq : BoundaryLT p q)
    (hqr : BoundaryLT q r) :
    0 < (conj (triangleDisc (sideAt q.1 q.2) - triangleDisc (sideAt p.1 p.2)) *
      (triangleDisc (sideAt r.1 r.2) - triangleDisc (sideAt p.1 p.2))).im := by
  set X := sideAt p.1 p.2
  set Y := sideAt q.1 q.2
  set Z := sideAt r.1 r.2
  have hX : X ∈ idealTriangle := sideAt_mem _ hp.1 hp.2
  have hY : Y ∈ idealTriangle := sideAt_mem _ hq.1 hq.2
  have hZ : Z ∈ idealTriangle := sideAt_mem _ hr.1 hr.2
  have hP : ∀ {A : Fin 3 → ℝ} {l : Fin 3}, A l = 0 → discRadicand A = normSq (planeCoord A) := by
    intro A l hl
    rw [normSq_apply, discRadicand, planeCoord]
    have : A 0 * A 1 * A 2 = 0 := by fin_cases l <;> simp_all
    simp [this]
  have hw := weighted_pos hX hY hZ (sideAt_add_two _ _) (sideAt_add_two _ _) (sideAt_add_two _ _)
    (Real.sqrt_pos.2 (discRadicand_pos hX)) (Real.sqrt_pos.2 (discRadicand_pos hY))
    (Real.sqrt_pos.2 (discRadicand_pos hZ))
    ((Real.mul_self_sqrt (discRadicand_pos hX).le).trans (hP (sideAt_add_two _ _)))
    ((Real.mul_self_sqrt (discRadicand_pos hY).le).trans (hP (sideAt_add_two _ _)))
    ((Real.mul_self_sqrt (discRadicand_pos hZ).le).trans (hP (sideAt_add_two _ _)))
    (coordCross_sum_pos_or hp hq hr hpq hqr)
  have ha := Real.sqrt_pos.2 (discRadicand_pos hX)
  have hb := Real.sqrt_pos.2 (discRadicand_pos hY)
  have hc := Real.sqrt_pos.2 (discRadicand_pos hZ)
  have key : (conj (triangleDisc Y - triangleDisc X) * (triangleDisc Z - triangleDisc X)).im =
      (coordCross Y Z * Real.sqrt (discRadicand X) + coordCross Z X * Real.sqrt (discRadicand Y) +
        coordCross X Y * Real.sqrt (discRadicand Z)) /
        (Real.sqrt (discRadicand X) * Real.sqrt (discRadicand Y) * Real.sqrt (discRadicand Z)) := by
    simp only [triangleDisc, Complex.real_smul, map_sub, map_mul, Complex.conj_ofReal,
      Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, planeCoord, coordCross]
    field_simp
    ring
  rw [key]
  positivity

end Surface
