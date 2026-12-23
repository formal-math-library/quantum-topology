/-
The collared normal form of the relative links of the cylinder with the standard framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedClass
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Deepen
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The collared normal form of relative links of the cylinder

Let the framed points of the cylinder be the standard ones: short horizontal arcs at mid-height
of the lateral surface.  Every relative link is isotopic to a coned one, and a coned link is
isotopic to its shell of ratio `1/2` along the constant motion of the framed points: the link made
smaller by the homothety of ratio `1/2` about the centre, together with the radial strips between
the radii `1/2` and `1` over the framed points.  This file parametrises the shell: each rectangle
of the coned link becomes the radial collar of its first framed point from the radius `1` down to
`1/2`, then the rectangle made smaller, run through at a pace that is linear near both ends, then
the radial collar of its second framed point from `1/2` up to `1`.

## Main definitions

* `Skein.RelKauffmanCylinder.NormalForm.collared θ₀ θ₁ w Γ a`: the collared rectangle.
* `Skein.RelKauffmanCylinder.NormalForm.IsCollaring θ₀ θ₁ w ε δ Γ a`: the hypotheses on the
  rectangle `a` and the pace `Γ`.

## Main results

* `Skein.RelKauffmanCylinder.NormalForm.collar_inj`: points of the radial collars over the
  standard framed points determine the framed point, the radius and the parameter.
* `Skein.RelKauffmanCylinder.NormalForm.isFramedPoints_stdPts`: the standard framed points are
  framed points of the cylinder.
* `Skein.RelKauffmanCylinder.NormalForm.isRelLinkParam_collared`: the annuli made smaller and the
  collared rectangles parametrise a relative link.
* `Skein.RelKauffmanCylinder.NormalForm.shellSet_eq`: this link is the shell of ratio `1/2`.
* `Skein.RelKauffmanCylinder.exists_normal_form`: the collared normal form.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

namespace NormalForm

/-- The first coordinate of a point of a collar. -/
theorem collar_apply_zero (θ w r t : ℝ) : collar θ w r t 0 = r * Real.cos (θ + w * t) := by
  simp [collar]

/-- The second coordinate of a point of a collar. -/
theorem collar_apply_one (θ w r t : ℝ) : collar θ w r t 1 = r * Real.sin (θ + w * t) := by
  simp [collar]

/-- The height of a point of a collar. -/
theorem collar_apply_two (θ w r t : ℝ) : collar θ w r t 2 = 1 / 2 := by
  simp [collar]

/-- A point of Euclidean 3-space is given by its three coordinates. -/
theorem ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A homothety maps the collar of radius `r` to the collar of radius `ρ r`. -/
theorem homothety_collar (ρ θ w r t : ℝ) :
    homothety ρ (collar θ w r t) = collar θ w (ρ * r) t := by
  obtain ⟨h0, h1, h2⟩ := homothety_apply ρ (collar θ w r t)
  apply ext3
  · rw [h0, collar_apply_zero, collar_apply_zero]; ring
  · rw [h1, collar_apply_one, collar_apply_one]; ring
  · rw [h2, collar_apply_two, collar_apply_two]; ring

/-- Collars are smooth in the radius and the parameter. -/
theorem contDiff_collar (θ w : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => collar θ w q.1 q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, collar_apply_zero]
    fun_prop
  · simp only [Fin.mk_one, collar_apply_one]
    fun_prop
  · simp only [Fin.reduceFinMk, collar_apply_two]
    fun_prop


/-- The derivative along the radius of the first two coordinates of a collar. -/
theorem hasDerivAt_collar_fst (θ w c d t s : ℝ) :
    HasDerivAt (fun σ : ℝ => (collar θ w (c + d * σ) t 0, collar θ w (c + d * σ) t 1))
      (d * Real.cos (θ + w * t), d * Real.sin (θ + w * t)) s := by
  have h : HasDerivAt (fun σ : ℝ => c + d * σ) d s := by
    simpa using ((hasDerivAt_id s).const_mul d).const_add c
  simp only [collar_apply_zero, collar_apply_one]
  exact (h.mul_const _).prodMk (h.mul_const _)

/-- The derivative along the parameter of the first two coordinates of a collar. -/
theorem hasDerivAt_collar_snd (θ w r e t : ℝ) :
    HasDerivAt (fun τ : ℝ => (collar θ w r (e * τ) 0, collar θ w r (e * τ) 1))
      (r * (-Real.sin (θ + w * (e * t)) * (w * e)), r * (Real.cos (θ + w * (e * t)) * (w * e)))
      t := by
  have h : HasDerivAt (fun τ : ℝ => θ + w * (e * τ)) (w * e) t := by
    simpa using (((hasDerivAt_id t).const_mul e).const_mul w).const_add θ
  simp only [collar_apply_zero, collar_apply_one]
  exact (((Real.hasDerivAt_cos _).comp t h).const_mul r).prodMk
    (((Real.hasDerivAt_sin _).comp t h).const_mul r)

/-- A rectangle of a collar that is run through at nonzero speeds is immersed. -/
theorem injective_fderiv_collar {θ w c d e s t : ℝ} (hw : w ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hR : c + d * s ≠ 0) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => collar θ w (c + d * p.1) (e * p.2)) (s, t)) := by
  have hgs : ContDiff ℝ ∞ fun p : ℝ × ℝ => collar θ w (c + d * p.1) (e * p.2) :=
    (contDiff_collar θ w).comp (f := fun p : ℝ × ℝ => (c + d * p.1, e * p.2)) (by fun_prop)
  have hgd : DifferentiableAt ℝ (fun p : ℝ × ℝ => collar θ w (c + d * p.1) (e * p.2)) (s, t) :=
    hgs.differentiable (by simp) _
  have hP : Differentiable ℝ (fun x : E3 => (x 0, x 1)) := by fun_prop
  refine injective_fderiv_of_comp (P := fun x : E3 => (x 0, x 1)) (hP _) hgd ?_
  refine injective_fderiv_of_partials ((hP _).comp _ hgd) (hasDerivAt_collar_fst θ w c d (e * t) s)
    (hasDerivAt_collar_snd θ w (c + d * s) e t) ?_
  have h1 := Real.cos_sq_add_sin_sq (θ + w * (e * t))
  have h2 : d * Real.cos (θ + w * (e * t)) *
      ((c + d * s) * (Real.cos (θ + w * (e * t)) * (w * e))) -
      d * Real.sin (θ + w * (e * t)) *
      ((c + d * s) * (-Real.sin (θ + w * (e * t)) * (w * e))) = d * (c + d * s) * (w * e) := by
    linear_combination d * (c + d * s) * (w * e) * h1
  rw [h2]
  exact mul_ne_zero (mul_ne_zero hd hR) (mul_ne_zero hw he)

/-- A point of the cylinder lies on the boundary of the cylinder if it lies on the lateral
surface. -/
theorem mem_regionBoundary_cyl {p : E3} (hp : p ∈ cyl) (h : p 0 ^ 2 + p 1 ^ 2 = 1) :
    p ∈ regionBoundary 𝓘(ℝ, E3) cyl :=
  (mem_regionBoundary_cyl_iff_frontier p).2
    ⟨subset_closure hp, fun hi => (sq_add_sq_lt_one_of_mem_interior_cyl hi).ne h⟩

/-- The sum of the squares of the first two coordinates of a point of a collar. -/
theorem collar_sq (θ w r t : ℝ) : collar θ w r t 0 ^ 2 + collar θ w r t 1 ^ 2 = r ^ 2 := by
  rw [collar_apply_zero, collar_apply_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (θ + w * t)

/-- The collars of radius at most `1` lie in the cylinder. -/
theorem collar_mem_cyl (θ w t : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : collar θ w r t ∈ cyl := by
  refine ⟨?_, ?_, ?_⟩
  · rw [collar_sq]; nlinarith
  · rw [collar_apply_two]; norm_num
  · rw [collar_apply_two]; norm_num

/-- A point of a collar of radius at most `1` lies on the boundary of the cylinder exactly when
the radius is `1`. -/
theorem collar_mem_regionBoundary_iff (θ w t : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    collar θ w r t ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔ r = 1 := by
  constructor
  · intro h
    by_contra hr
    refine notMem_regionBoundary_of_mem_interior (mem_interior_cyl_of_lt ?_ ?_ ?_) h
    · rw [collar_sq]
      have : r < 1 := lt_of_le_of_ne h1 hr
      nlinarith
    · rw [collar_apply_two]; norm_num
    · rw [collar_apply_two]; norm_num
  · rintro rfl
    exact mem_regionBoundary_cyl (collar_mem_cyl θ w t h0 le_rfl) (by rw [collar_sq]; norm_num)

/-- The homothety of ratio `1/2` maps the cylinder into the cylinder of half the size. -/
theorem homothety_half_mem {q : E3} (hq : q ∈ cyl) :
    homothety (1 / 2) q 0 ^ 2 + homothety (1 / 2) q 1 ^ 2 ≤ 1 / 4 ∧
      |homothety (1 / 2) q 2 - 1 / 2| ≤ 1 / 4 := by
  obtain ⟨h, h0, h1⟩ := hq
  obtain ⟨e0, e1, e2⟩ := homothety_apply (1 / 2) q
  rw [e0, e1, e2]
  refine ⟨by nlinarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- The image of a point of the cylinder under the homothety of ratio `1/2` lies on no collar
of radius greater than `1/2`. -/
theorem homothety_half_ne_collar {q : E3} (hq : q ∈ cyl) (θ w t : ℝ) {r : ℝ} (hr : 1 / 2 < r) :
    homothety (1 / 2) q ≠ collar θ w r t := by
  intro h
  have h1 := (homothety_half_mem hq).1
  rw [h, collar_sq] at h1
  nlinarith


/-- Points of collars over the standard framed points determine the framed point, the radius
and the parameter. -/
theorem collar_inj {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (hθ : IsStdAngles θ w)
    {i i' : Fin (2 * n)} {r r' t t' : ℝ} (hr : 0 < r) (hr' : 0 < r') (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (h : collar (θ i) w r t = collar (θ i') w r' t') :
    i = i' ∧ r = r' ∧ t = t' := by
  have hw := hθ.pos
  rw [abs_le] at ht ht'
  have h0 : r * Real.cos (θ i + w * t) = r' * Real.cos (θ i' + w * t') := by
    rw [← collar_apply_zero, ← collar_apply_zero, h]
  have h1 : r * Real.sin (θ i + w * t) = r' * Real.sin (θ i' + w * t') := by
    rw [← collar_apply_one, ← collar_apply_one, h]
  have hrr : r = r' := by
    have hsq : r ^ 2 = r' ^ 2 := by rw [← collar_sq (θ i) w r t, ← collar_sq (θ i') w r' t', h]
    nlinarith
  subst hrr
  have hc : Real.cos (θ i + w * t) = Real.cos (θ i' + w * t') := mul_left_cancel₀ hr.ne' h0
  have hs : Real.sin (θ i + w * t) = Real.sin (θ i' + w * t') := mul_left_cancel₀ hr.ne' h1
  have hcos : Real.cos (θ i + w * t - (θ i' + w * t')) = 1 := by
    rw [Real.cos_sub, hc, hs]
    linear_combination Real.cos_sq_add_sin_sq (θ i' + w * t')
  obtain ⟨N, hN⟩ := (Real.cos_eq_one_iff _).1 hcos
  have e1 : w * t ≤ w := by nlinarith
  have e2 : -w ≤ w * t := by nlinarith
  have e3 : w * t' ≤ w := by nlinarith
  have e4 : -w ≤ w * t' := by nlinarith
  have hπ := Real.pi_pos
  have w1 := hθ.wrap i i'
  have w2 := hθ.wrap i' i
  have hN1 : (N : ℝ) < 1 := by nlinarith
  have hN2 : (-1 : ℝ) < N := by nlinarith
  have hN0 : N = 0 := by
    have a1 : N < 1 := by exact_mod_cast hN1
    have a2 : -1 < N := by exact_mod_cast hN2
    omega
  rw [hN0, Int.cast_zero, zero_mul] at hN
  have hii : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · have := hθ.gap i i' hlt
      linarith
    · exact heq
    · have := hθ.gap i' i hgt
      linarith
  subst hii
  refine ⟨rfl, rfl, ?_⟩
  have : w * t = w * t' := by linarith
  exact mul_left_cancel₀ hw.ne' this

/-- The standard framed points lie on the lateral surface of the cylinder. -/
theorem stdPts_side {n : ℕ} (θ : Fin (2 * n) → ℝ) (w : ℝ) (i : Fin (2 * n)) (t : ℝ) :
    stdPts θ w i t 0 ^ 2 + stdPts θ w i t 1 ^ 2 = 1 := by
  rw [stdPts, collar_sq]
  norm_num

/-- The standard framed points are framed points of the cylinder. -/
theorem isFramedPoints_stdPts {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (hθ : IsStdAngles θ w) :
    IsFramedPoints 𝓘(ℝ, E3) cyl (stdPts θ w) := by
  have hsm : ∀ i, ContDiff ℝ ∞ (stdPts θ w i) := fun i =>
    (contDiff_collar (θ i) w).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun i => (contMDiff_iff_contDiff.2 (hsm i)).contMDiffOn, ?_, ?_, ?_⟩
  · intro i t ht
    have hd : DifferentiableAt ℝ (stdPts θ w i) t := (hsm i).differentiable (by simp) t
    rw [mfderivWithin_eq_fderivWithin, hd.fderivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    intro h
    have h' : fderiv ℝ (stdPts θ w i) t = (0 : ℝ →L[ℝ] E3) := h
    have h0 : HasFDerivAt (stdPts θ w i) (0 : ℝ →L[ℝ] E3) t := by
      rw [← h']
      exact hd.hasFDerivAt
    have hP : Differentiable ℝ (fun x : E3 => (x 0, x 1)) := by fun_prop
    have h1 := ((hP _).hasFDerivAt.comp t h0).hasDerivAt
    rw [ContinuousLinearMap.comp_zero, zero_apply] at h1
    have h2 := hasDerivAt_collar_snd (θ i) w 1 1 t
    simp only [one_mul, mul_one] at h2
    have h3 := Prod.ext_iff.1 (h1.unique h2)
    have hw := hθ.pos
    have h4 := Real.cos_sq_add_sin_sq (θ i + w * t)
    have n0 : Real.sin (θ i + w * t) = 0 := by
      rcases mul_eq_zero.1 h3.1.symm with h | h
      · exact neg_eq_zero.1 h
      · exact absurd h hw.ne'
    have n1 : Real.cos (θ i + w * t) = 0 := by
      rcases mul_eq_zero.1 h3.2.symm with h | h
      · exact h
      · exact absurd h hw.ne'
    rw [n0, n1] at h4
    norm_num at h4
  · intro i j t ht t' ht' h
    obtain ⟨h1, -, h3⟩ := collar_inj hθ one_pos one_pos (abs_le.2 ht) (abs_le.2 ht') h
    exact ⟨h1, h3⟩
  · intro i t _
    exact mem_regionBoundary_cyl (collar_mem_cyl _ _ _ zero_le_one le_rfl) (stdPts_side θ w i t)


/-- The collared rectangle: the radial collar of a framed point from the radius `1` down to the
radius `1/2`, then the rectangle `a` made smaller by the homothety of ratio `1/2` and run through
at the pace `Γ`, then the radial collar of a framed point from the radius `1/2` up to `1`. -/
def collared (θ₀ θ₁ w : ℝ) (Γ : ℝ → ℝ) (a : ℝ × ℝ → E3) (p : ℝ × ℝ) : E3 :=
  if p.1 ≤ 1 / 4 then collar θ₀ w (1 - 2 * p.1) (-p.2)
  else if p.1 < 3 / 4 then homothety (1 / 2) (a (Γ p.1, p.2))
  else collar θ₁ w (2 * p.1 - 1) p.2

/-- The hypotheses of the collaring of a rectangle `a`: the rectangle is, to the depth `ε`, the
radial collar of the framed point at the angle `θ₀` at its first end and of the framed point at
the angle `θ₁` at its second end, and the pace `Γ` is smooth and increasing, equal to `4 s - 1`
up to `1/4 + δ` and to `4 s - 2` from `3/4 - δ` on, for a margin `δ` with `4 δ ≤ ε`. -/
structure IsCollaring (θ₀ θ₁ w ε δ : ℝ) (Γ : ℝ → ℝ) (a : ℝ × ℝ → E3) : Prop where
  /-- The margin is positive. -/
  pos : 0 < δ
  /-- The margin is small. -/
  le : δ ≤ 1 / 16
  /-- On the margins the pace stays within the depth of the collars. -/
  le_depth : 4 * δ ≤ ε
  /-- The pace is smooth. -/
  contDiff : ContDiff ℝ ∞ Γ
  /-- The pace is increasing. -/
  deriv_pos : ∀ s, 0 < deriv Γ s
  /-- The pace up to the first margin. -/
  low : ∀ s, s ≤ 1 / 4 + δ → Γ s = 4 * s - 1
  /-- The pace from the second margin on. -/
  high : ∀ s, 3 / 4 - δ ≤ s → Γ s = 4 * s - 2
  /-- The rectangle is a radial collar near its first end. -/
  cone₀ : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1, a (s, t) = collar θ₀ w (1 - s) (-t)
  /-- The rectangle is a radial collar near its second end. -/
  cone₁ : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1, a (1 - s, t) = collar θ₁ w (1 - s) t

section Collaring

variable {θ₀ θ₁ w ε δ : ℝ} {Γ : ℝ → ℝ} {a : ℝ × ℝ → E3}

/-- The pace of a collaring is strictly increasing. -/
theorem IsCollaring.strictMono (h : IsCollaring θ₀ θ₁ w ε δ Γ a) : StrictMono Γ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- The pace of a collaring maps `[1/4, 3/4]` into `[0, 1]`. -/
theorem IsCollaring.pace_mem (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {s : ℝ} (hs : 1 / 4 ≤ s)
    (hs' : s ≤ 3 / 4) : Γ s ∈ Icc (0 : ℝ) 1 := by
  have h0 : Γ (1 / 4) = 0 := by rw [h.low _ (by linarith [h.pos])]; norm_num
  have h1 : Γ (3 / 4) = 1 := by rw [h.high _ (by linarith [h.pos])]; norm_num
  exact ⟨h0 ▸ h.strictMono.monotone hs, h1 ▸ h.strictMono.monotone hs'⟩

/-- On the first margin the middle part of a collared rectangle continues the first collar. -/
theorem IsCollaring.homothety_of_le (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {s t : ℝ}
    (hs : 1 / 4 ≤ s) (hs' : s ≤ 1 / 4 + δ) (ht : |t| ≤ 1) :
    homothety (1 / 2) (a (Γ s, t)) = collar θ₀ w (1 - 2 * s) (-t) := by
  rw [h.low s hs', h.cone₀ (4 * s - 1) ⟨by linarith, by linarith [h.le_depth]⟩ t (abs_le.1 ht),
    homothety_collar]
  congr 1
  ring

/-- On the second margin the middle part of a collared rectangle continues the second collar. -/
theorem IsCollaring.homothety_of_ge (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {s t : ℝ}
    (hs : 3 / 4 - δ ≤ s) (hs' : s ≤ 3 / 4) (ht : |t| ≤ 1) :
    homothety (1 / 2) (a (Γ s, t)) = collar θ₁ w (2 * s - 1) t := by
  have e : Γ s = 1 - (3 - 4 * s) := by rw [h.high s hs]; ring
  rw [e, h.cone₁ (3 - 4 * s) ⟨by linarith, by linarith [h.le_depth]⟩ t (abs_le.1 ht),
    homothety_collar]
  congr 1
  ring

/-- A collared rectangle is the first collar up to the first margin. -/
theorem IsCollaring.collared_of_le (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {s t : ℝ}
    (hs : s ≤ 1 / 4 + δ) (ht : |t| ≤ 1) :
    collared θ₀ θ₁ w Γ a (s, t) = collar θ₀ w (1 - 2 * s) (-t) := by
  unfold collared
  by_cases h1 : s ≤ 1 / 4
  · rw [if_pos h1]
  · rw [if_neg h1, if_pos (by linarith [h.le] : s < 3 / 4)]
    exact h.homothety_of_le (not_le.1 h1).le hs ht

/-- A collared rectangle is the second collar from the second margin on. -/
theorem IsCollaring.collared_of_ge (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {s t : ℝ}
    (hs : 3 / 4 - δ ≤ s) (ht : |t| ≤ 1) :
    collared θ₀ θ₁ w Γ a (s, t) = collar θ₁ w (2 * s - 1) t := by
  unfold collared
  rw [if_neg (by linarith [h.le] : ¬ s ≤ 1 / 4)]
  by_cases h1 : s < 3 / 4
  · rw [if_pos h1]
    exact h.homothety_of_ge hs h1.le ht
  · rw [if_neg h1]

/-- A collared rectangle is the rectangle made smaller and run through at the pace of the
collaring in the middle. -/
theorem IsCollaring.collared_of_mem (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {s t : ℝ}
    (hs : 1 / 4 ≤ s) (hs' : s ≤ 3 / 4) (ht : |t| ≤ 1) :
    collared θ₀ θ₁ w Γ a (s, t) = homothety (1 / 2) (a (Γ s, t)) := by
  rcases le_or_gt s (1 / 4 + δ) with h1 | h1
  · rw [h.collared_of_le h1 ht, h.homothety_of_le hs h1 ht]
  · rcases le_or_gt (3 / 4 - δ) s with h2 | h2
    · rw [h.collared_of_ge h2 ht, h.homothety_of_ge h2 hs' ht]
    · unfold collared
      rw [if_neg (by linarith [h.pos] : ¬ s ≤ 1 / 4), if_pos (by linarith [h.pos] : s < 3 / 4)]

/-- The three parts of a collared rectangle. -/
theorem IsCollaring.collared_cases (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {s t : ℝ} (ht : |t| ≤ 1) :
    (s < 1 / 4 ∧ collared θ₀ θ₁ w Γ a (s, t) = collar θ₀ w (1 - 2 * s) (-t)) ∨
    (1 / 4 ≤ s ∧ s ≤ 3 / 4 ∧ collared θ₀ θ₁ w Γ a (s, t) = homothety (1 / 2) (a (Γ s, t))) ∨
    (3 / 4 < s ∧ collared θ₀ θ₁ w Γ a (s, t) = collar θ₁ w (2 * s - 1) t) := by
  rcases lt_or_ge s (1 / 4) with h1 | h1
  · exact Or.inl ⟨h1, h.collared_of_le (by linarith [h.pos]) ht⟩
  · rcases le_or_gt s (3 / 4) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2, h.collared_of_mem h1 h2 ht⟩)
    · exact Or.inr (Or.inr ⟨h2, h.collared_of_ge (by linarith [h.pos]) ht⟩)

/-- The first end of a collared rectangle's rectangle is a framed point run through
backwards. -/
theorem IsCollaring.end₀ (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    a (0, t) = collar θ₀ w 1 (-t) := by
  simpa using h.cone₀ 0 ⟨le_rfl, by linarith [h.pos, h.le_depth]⟩ t ht

/-- The second end of a collared rectangle's rectangle is a framed point. -/
theorem IsCollaring.end₁ (h : IsCollaring θ₀ θ₁ w ε δ Γ a) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    a (1, t) = collar θ₁ w 1 t := by
  simpa using h.cone₁ 0 ⟨le_rfl, by linarith [h.pos, h.le_depth]⟩ t ht

/-- A collared rectangle is smooth. -/
theorem IsCollaring.contDiffOn_collared (h : IsCollaring θ₀ θ₁ w ε δ Γ a)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ContDiffOn ℝ ∞ (collared θ₀ θ₁ w Γ a) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have c0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => collar θ₀ w (1 - 2 * p.1) (-p.2) :=
    (contDiff_collar θ₀ w).comp (f := fun p : ℝ × ℝ => (1 - 2 * p.1, -p.2)) (by fun_prop)
  have c1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => collar θ₁ w (2 * p.1 - 1) p.2 :=
    (contDiff_collar θ₁ w).comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop)
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Γ p.1, p.2) :=
    (h.contDiff.comp contDiff_fst).prodMk contDiff_snd
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
  rcases lt_or_ge s (1 / 4 + δ) with h1 | h1
  · refine ⟨{p | p.1 < 1 / 4 + δ}, isOpen_lt continuous_fst continuous_const, h1, ?_⟩
    refine c0.contDiffOn.congr ?_
    rintro ⟨s', t'⟩ ⟨⟨-, ht'⟩, hs'⟩
    exact h.collared_of_le (le_of_lt hs') (abs_le.2 ht')
  · rcases lt_or_ge (3 / 4 - δ) s with h2 | h2
    · refine ⟨{p | 3 / 4 - δ < p.1}, isOpen_lt continuous_const continuous_fst, h2, ?_⟩
      refine c1.contDiffOn.congr ?_
      rintro ⟨s', t'⟩ ⟨⟨-, ht'⟩, hs'⟩
      exact h.collared_of_ge (le_of_lt hs') (abs_le.2 ht')
    · refine ⟨{p | 1 / 4 < p.1 ∧ p.1 < 3 / 4},
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const),
        ⟨by linarith [h.pos], by linarith [h.pos]⟩, ?_⟩
      have hmaps : MapsTo (fun p : ℝ × ℝ => (Γ p.1, p.2))
          ((Icc 0 1 ×ˢ Icc (-1) 1) ∩ {p | 1 / 4 < p.1 ∧ p.1 < 3 / 4})
          (Icc 0 1 ×ˢ Icc (-1) 1) := by
        rintro ⟨s', t'⟩ ⟨⟨-, ht'⟩, hs'⟩
        exact ⟨h.pace_mem hs'.1.le hs'.2.le, ht'⟩
      have hM : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => homothety (1 / 2) (a (Γ p.1, p.2)))
          ((Icc 0 1 ×ˢ Icc (-1) 1) ∩ {p | 1 / 4 < p.1 ∧ p.1 < 3 / 4}) :=
        (contDiff_homothety (1 / 2)).comp_contDiffOn (ha.comp hG.contDiffOn hmaps)
      refine hM.congr ?_
      rintro ⟨s', t'⟩ ⟨⟨-, ht'⟩, hs'⟩
      exact h.collared_of_mem hs'.1.le hs'.2.le (abs_le.2 ht')

/-- A collared rectangle is immersed. -/
theorem IsCollaring.injective_fderivWithin_collared (h : IsCollaring θ₀ θ₁ w ε δ Γ a)
    (hw : w ≠ 0) (ha : ContDiffOn ℝ ∞ a (Icc 0 1 ×ˢ Icc (-1) 1))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) p))
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective
      (fderivWithin ℝ (collared θ₀ θ₁ w Γ a) (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
  obtain ⟨s, t⟩ := p
  have hmem := hp
  obtain ⟨⟨hs0, hs1⟩, ht⟩ := hp
  rcases lt_or_ge s (1 / 4 + δ) with h1 | h1
  · have hev : collared θ₀ θ₁ w Γ a =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] (s, t)]
        fun p : ℝ × ℝ => collar θ₀ w (1 + (-2) * p.1) ((-1) * p.2) := by
      have hU : {p : ℝ × ℝ | p.1 < 1 / 4 + δ} ∈ 𝓝 (s, t) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds h1
      filter_upwards [inter_mem_nhdsWithin _ hU] with q hq
      rw [h.collared_of_le (le_of_lt hq.2) (abs_le.2 hq.1.2)]
      congr 1 <;> ring
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => collar θ₀ w (1 + (-2) * p.1) ((-1) * p.2) :=
      (contDiff_collar θ₀ w).comp (f := fun p : ℝ × ℝ => (1 + (-2) * p.1, (-1) * p.2))
        (by fun_prop)
    rw [hev.fderivWithin_eq (hev.eq_of_nhdsWithin hmem),
      (hc.differentiable (by simp) _).fderivWithin (uniqueDiffOn_rect _ hmem)]
    exact injective_fderiv_collar hw (by norm_num) (by norm_num) (by linarith [h.le])
  · rcases lt_or_ge (3 / 4 - δ) s with h2 | h2
    · have hev : collared θ₀ θ₁ w Γ a =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] (s, t)]
          fun p : ℝ × ℝ => collar θ₁ w (-1 + 2 * p.1) (1 * p.2) := by
        have hU : {p : ℝ × ℝ | 3 / 4 - δ < p.1} ∈ 𝓝 (s, t) :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds h2
        filter_upwards [inter_mem_nhdsWithin _ hU] with q hq
        rw [h.collared_of_ge (le_of_lt hq.2) (abs_le.2 hq.1.2)]
        congr 1 <;> ring
      have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => collar θ₁ w (-1 + 2 * p.1) (1 * p.2) :=
        (contDiff_collar θ₁ w).comp (f := fun p : ℝ × ℝ => (-1 + 2 * p.1, 1 * p.2))
          (by fun_prop)
      rw [hev.fderivWithin_eq (hev.eq_of_nhdsWithin hmem),
        (hc.differentiable (by simp) _).fderivWithin (uniqueDiffOn_rect _ hmem)]
      exact injective_fderiv_collar hw (by norm_num) (by norm_num) (by linarith [h.le])
    · have hU : {p : ℝ × ℝ | 1 / 4 < p.1 ∧ p.1 < 3 / 4} ∈ 𝓝 (s, t) :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)).mem_nhds
          (show 1 / 4 < s ∧ s < 3 / 4 from ⟨by linarith [h.pos], by linarith [h.pos]⟩)
      have hev : collared θ₀ θ₁ w Γ a =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] (s, t)]
          homothety (1 / 2) ∘ a ∘ fun p : ℝ × ℝ => (Γ p.1, p.2) := by
        filter_upwards [inter_mem_nhdsWithin _ hU] with q hq
        exact h.collared_of_mem hq.2.1.le hq.2.2.le (abs_le.2 hq.1.2)
      have hΓ : HasDerivAt Γ (deriv Γ s) s :=
        (h.contDiff.differentiable (by simp) s).hasDerivAt
      have hGd : DifferentiableAt ℝ (fun p : ℝ × ℝ => (Γ p.1, p.2)) (s, t) :=
        (((h.contDiff.comp contDiff_fst).prodMk contDiff_snd).differentiable (by simp)) _
      have hGinj : Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => (Γ p.1, p.2)) (s, t)) := by
        refine injective_fderiv_of_partials hGd (A := (deriv Γ s, 0)) (B := (0, 1))
          (hΓ.prodMk (hasDerivAt_const s t)) ((hasDerivAt_const t (Γ s)).prodMk (hasDerivAt_id t))
          ?_
        simpa using (h.deriv_pos s).ne'
      have hGR : (Γ s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨h.pace_mem (by linarith [h.pos]) (by linarith [h.pos]), ht⟩
      have hmaps : MapsTo (fun p : ℝ × ℝ => (Γ p.1, p.2))
          ((Icc 0 1 ×ˢ Icc (-1) 1) ∩ {p | 1 / 4 < p.1 ∧ p.1 < 3 / 4})
          (Icc 0 1 ×ˢ Icc (-1) 1) := by
        rintro ⟨s', t'⟩ ⟨⟨-, ht'⟩, hs'⟩
        exact ⟨h.pace_mem hs'.1.le hs'.2.le, ht'⟩
      have hA : HasFDerivWithinAt a (fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) (Γ s, t))
          (Icc 0 1 ×ˢ Icc (-1) 1) (Γ s, t) :=
        ((ha.differentiableOn (by simp)) _ hGR).hasFDerivWithinAt
      have hcomp := (hasFDerivAt_homothety (1 / 2) (a (Γ s, t))).comp_hasFDerivWithinAt (s, t)
        (hA.comp (s, t) hGd.hasFDerivAt.hasFDerivWithinAt hmaps)
      rw [hev.fderivWithin_eq (hev.eq_of_nhdsWithin hmem), ← fderivWithin_inter hU,
        hcomp.fderivWithin ((uniqueDiffOn_rect _ hmem).inter hU)]
      intro v v' hv
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hv
      exact hGinj (hinj _ hGR (smul_right_injective E3 (by norm_num : (1 / 2 : ℝ) ≠ 0) hv))

end Collaring


/-- A pace for a collaring to the depth `ε`. -/
theorem exists_pace {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (Γ : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 / 16 ∧ 4 * δ ≤ ε ∧ ContDiff ℝ ∞ Γ ∧
      (∀ s, 0 < deriv Γ s) ∧ (∀ s, s ≤ 1 / 4 + δ → Γ s = 4 * s - 1) ∧
      ∀ s, 3 / 4 - δ ≤ s → Γ s = 4 * s - 2 := by
  have hδ0 : 0 < min (ε / 4) (1 / 16) := lt_min (by linarith) (by norm_num)
  have hδ1 : min (ε / 4) (1 / 16) ≤ 1 / 16 := min_le_right _ _
  have hδ2 : 4 * min (ε / 4) (1 / 16) ≤ ε := by
    have := min_le_left (ε / 4) (1 / 16)
    linarith
  have hf : ContDiff ℝ ∞ fun s : ℝ => 4 * s - 1 := by fun_prop
  have hg : ContDiff ℝ ∞ fun s : ℝ => 4 * s - 2 := by fun_prop
  have hf' : ∀ t, 0 < deriv (fun s : ℝ => 4 * s - 1) t := fun t => by
    have : HasDerivAt (fun s : ℝ => 4 * s - 1) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).sub_const 1
    rw [this.deriv]
    norm_num
  have hg' : ∀ t, 0 < deriv (fun s : ℝ => 4 * s - 2) t := fun t => by
    have : HasDerivAt (fun s : ℝ => 4 * s - 2) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).sub_const 2
    rw [this.deriv]
    norm_num
  obtain ⟨Γ, h1, h2, h3, h4⟩ := RibbonGraphB.exists_smooth_increasing_glue hf hg hf' hg'
    (a := 1 / 4 + min (ε / 4) (1 / 16)) (b := 3 / 4 - min (ε / 4) (1 / 16)) (by linarith)
    (by linarith)
  exact ⟨_, Γ, hδ0, hδ1, hδ2, h1, h2, h3, h4⟩

section Family

variable {n k m : ℕ} {θ : Fin (2 * n) → ℝ} {w ε δ : ℝ} {Γ : ℝ → ℝ} {b : Fin k → ℝ × ℝ → E3}
  {a : Fin m → ℝ × ℝ → E3} {e₀ e₁ : Fin m → Fin (2 * n)}

/-- The ends of the rectangles of a relative link are distinct framed points. -/
theorem end_labels (hpar : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hc : ∀ j, IsCollaring (θ (e₀ j)) (θ (e₁ j)) w ε δ Γ (a j)) :
    Function.Injective e₀ ∧ Function.Injective e₁ ∧ ∀ j j', e₀ j ≠ e₁ j' := by
  have hainj := hpar.2.2.2.2.1
  have z : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have o : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  have h0 : ∀ j, a j (0, 0) = collar (θ (e₀ j)) w 1 0 := fun j => by
    simpa using (hc j).end₀ (t := 0) ⟨by norm_num, by norm_num⟩
  have h1 : ∀ j, a j (1, 0) = collar (θ (e₁ j)) w 1 0 := fun j =>
    (hc j).end₁ (t := 0) ⟨by norm_num, by norm_num⟩
  refine ⟨fun j j' h => (hainj j j' _ z _ z (by rw [h0, h0, h])).1,
    fun j j' h => (hainj j j' _ o _ o (by rw [h1, h1, h])).1, fun j j' h => ?_⟩
  have h2 := (hainj j j' _ z _ o (by rw [h0, h1, h])).2
  simp at h2

/-- The collared rectangles of a relative link are embedded and pairwise disjoint. -/
theorem collared_inj (hθ : IsStdAngles θ w)
    (hpar : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hc : ∀ j, IsCollaring (θ (e₀ j)) (θ (e₁ j)) w ε δ Γ (a j)) {j j' : Fin m} {p p' : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : collared (θ (e₀ j)) (θ (e₁ j)) w Γ (a j) p =
      collared (θ (e₀ j')) (θ (e₁ j')) w Γ (a j') p') : j = j' ∧ p = p' := by
  obtain ⟨s, t⟩ := p
  obtain ⟨s', t'⟩ := p'
  obtain ⟨⟨hs0, hs1⟩, ht⟩ := hp
  obtain ⟨⟨hs0', hs1'⟩, ht'⟩ := hp'
  replace hs0 : 0 ≤ s := hs0
  replace hs1 : s ≤ 1 := hs1
  replace hs0' : 0 ≤ s' := hs0'
  replace hs1' : s' ≤ 1 := hs1'
  replace ht : t ∈ Icc (-1 : ℝ) 1 := ht
  replace ht' : t' ∈ Icc (-1 : ℝ) 1 := ht'
  have hta : |t| ≤ 1 := abs_le.2 ht
  have hta' : |t'| ≤ 1 := abs_le.2 ht'
  have htn : |-t| ≤ 1 := by rwa [abs_neg]
  have htn' : |-t'| ≤ 1 := by rwa [abs_neg]
  have hainj := hpar.2.2.2.2.1
  have hacyl := fun j p hp => (hpar.2.2.2.2.2.2.1 j p hp).1
  obtain ⟨i0, i1, i01⟩ := end_labels hpar hc
  rcases (hc j).collared_cases (s := s) hta with ⟨c1, e1⟩ | ⟨c1, c2, e1⟩ | ⟨c1, e1⟩ <;>
    rcases (hc j').collared_cases (s := s') hta' with ⟨d1, f1⟩ | ⟨d1, d2, f1⟩ | ⟨d1, f1⟩ <;>
    rw [e1, f1] at h
  · obtain ⟨h1, h2, h3⟩ := collar_inj hθ (by linarith) (by linarith) htn htn' h
    exact ⟨i0 h1, Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  · exact absurd h.symm (homothety_half_ne_collar
      (hacyl j' _ ⟨(hc j').pace_mem d1 d2, ht'⟩) _ _ _ (by linarith))
  · obtain ⟨h1, -, -⟩ := collar_inj hθ (by linarith) (by linarith) htn hta' h
    exact absurd h1 (i01 j j')
  · exact absurd h (homothety_half_ne_collar
      (hacyl j _ ⟨(hc j).pace_mem c1 c2, ht⟩) _ _ _ (by linarith))
  · obtain ⟨hj, hpp⟩ := hainj j j' _ ⟨(hc j).pace_mem c1 c2, ht⟩ _ ⟨(hc j').pace_mem d1 d2, ht'⟩
      (homothety_injective (by norm_num) h)
    have hpp' := Prod.ext_iff.1 hpp
    exact ⟨hj, Prod.ext ((hc j).strictMono.injective hpp'.1) hpp'.2⟩
  · exact absurd h (homothety_half_ne_collar
      (hacyl j _ ⟨(hc j).pace_mem c1 c2, ht⟩) _ _ _ (by linarith))
  · obtain ⟨h1, -, -⟩ := collar_inj hθ (by linarith) (by linarith) hta htn' h
    exact absurd h1.symm (i01 j' j)
  · exact absurd h.symm (homothety_half_ne_collar
      (hacyl j' _ ⟨(hc j').pace_mem d1 d2, ht'⟩) _ _ _ (by linarith))
  · obtain ⟨h1, h2, h3⟩ := collar_inj hθ (by linarith) (by linarith) hta hta' h
    exact ⟨i1 h1, Prod.ext (by simp only; linarith) h3⟩

/-- The annuli made smaller are disjoint from the collared rectangles. -/
theorem homothety_ne_collared (hpar : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hc : ∀ j, IsCollaring (θ (e₀ j)) (θ (e₁ j)) w ε δ Γ (a j)) (i : Fin k) (j : Fin m)
    (s t : ℝ) (ht : |t| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    homothety (1 / 2) (b i (s, t)) ≠ collared (θ (e₀ j)) (θ (e₁ j)) w Γ (a j) p := by
  obtain ⟨s', t'⟩ := p
  obtain ⟨⟨hs0, hs1⟩, ht'⟩ := hp
  replace ht' : t' ∈ Icc (-1 : ℝ) 1 := ht'
  have hb : b i (s, t) ∈ cyl := interior_subset (hpar.2.1 i s t ht)
  rcases (hc j).collared_cases (s := s') (abs_le.2 ht') with ⟨c1, e1⟩ | ⟨c1, c2, e1⟩ | ⟨c1, e1⟩ <;>
    rw [e1]
  · exact homothety_half_ne_collar hb _ _ _ (by linarith)
  · intro h
    exact hpar.2.2.2.2.2.1 i j s t ht _ ⟨(hc j).pace_mem c1 c2, ht'⟩
      (homothety_injective (by norm_num) h)
  · exact homothety_half_ne_collar hb _ _ _ (by linarith)

/-- The collared rectangles lie in the cylinder and meet its boundary exactly in their ends. -/
theorem collared_mem (hpar : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hc : ∀ j, IsCollaring (θ (e₀ j)) (θ (e₁ j)) w ε δ Γ (a j)) (j : Fin m) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : |t| ≤ 1) :
    collared (θ (e₀ j)) (θ (e₁ j)) w Γ (a j) (s, t) ∈ cyl ∧
      (collared (θ (e₀ j)) (θ (e₁ j)) w Γ (a j) (s, t) ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔
        s = 0 ∨ s = 1) := by
  rcases (hc j).collared_cases (s := s) ht with ⟨c1, e1⟩ | ⟨c1, c2, e1⟩ | ⟨c1, e1⟩ <;> rw [e1]
  · refine ⟨collar_mem_cyl _ _ _ (by linarith) (by linarith), ?_⟩
    rw [collar_mem_regionBoundary_iff _ _ _ (by linarith) (by linarith)]
    constructor
    · intro h
      exact Or.inl (by linarith)
    · rintro (h | h) <;> linarith
  · have hq : a j (Γ s, t) ∈ cyl :=
      (hpar.2.2.2.2.2.2.1 j _ ⟨(hc j).pace_mem c1 c2, abs_le.1 ht⟩).1
    refine ⟨interior_subset (homothety_mem_interior_cyl (by norm_num) (by norm_num) hq), ?_⟩
    constructor
    · intro h
      exact absurd h (notMem_regionBoundary_of_mem_interior
        (homothety_mem_interior_cyl (by norm_num) (by norm_num) hq))
    · rintro (h | h) <;> linarith
  · refine ⟨collar_mem_cyl _ _ _ (by linarith) (by linarith), ?_⟩
    rw [collar_mem_regionBoundary_iff _ _ _ (by linarith) (by linarith)]
    constructor
    · intro h
      exact Or.inr (by linarith)
    · rintro (h | h) <;> linarith

/-- The shell of a coned relative link along the constant motion of the standard framed points
is swept out by the annuli made smaller and the collared rectangles. -/
theorem shellSet_eq (hθ : IsStdAngles θ w)
    (hpar : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hc : ∀ j, IsCollaring (θ (e₀ j)) (θ (e₁ j)) w ε δ Γ (a j)) (g : ℝ → ℝ) :
    shellSet (fun _ => stdPts θ w) (1 / 2) g (bandSet b ∪ arcSet a) =
      bandSet (fun i p => homothety (1 / 2) (b i p)) ∪
        arcSet fun j => collared (θ (e₀ j)) (θ (e₁ j)) w Γ (a j) := by
  ext x
  constructor
  · rintro (⟨q, hq | hq, rfl⟩ | ⟨i, r, hr, t, ht, rfl⟩)
    · obtain ⟨i, s, t, ht, rfl⟩ := hq
      exact Or.inl ⟨i, s, t, ht, rfl⟩
    · obtain ⟨j, σ, t, hσ0, hσ1, ht, rfl⟩ := hq
      obtain ⟨s, hs, hΓs⟩ : ∃ s ∈ Icc (1 / 4 : ℝ) (3 / 4), Γ s = σ := by
        have hcont : ContinuousOn Γ (Icc (1 / 4) (3 / 4)) :=
          (hc j).contDiff.continuous.continuousOn
        have hivt := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hcont
        have h0 : Γ (1 / 4) = 0 := by rw [(hc j).low _ (by linarith [(hc j).pos])]; norm_num
        have h1 : Γ (3 / 4) = 1 := by rw [(hc j).high _ (by linarith [(hc j).pos])]; norm_num
        rw [h0, h1] at hivt
        exact hivt ⟨hσ0, hσ1⟩
      refine Or.inr ⟨j, s, t, by linarith [hs.1], by linarith [hs.2], ht, ?_⟩
      beta_reduce
      rw [(hc j).collared_of_mem hs.1 hs.2 ht, hΓs]
    · have hx : homothety r (stdPts θ w i t) = collar (θ i) w r t := by
        rw [stdPts, homothety_collar, mul_one]
      have htn : |-t| ≤ 1 := by rw [abs_neg]; exact abs_le.2 ht
      have z : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨j, hj | hj⟩ := hpar.2.2.2.2.2.2.2.2 i
      · have hi : e₀ j = i := by
          rw [(hc j).end₀ z, stdPts, neg_zero] at hj
          exact (collar_inj hθ one_pos one_pos (by simp) (by simp) hj).1
        refine Or.inr ⟨j, (1 - r) / 2, -t, by linarith [hr.2], by linarith [hr.1], htn, ?_⟩
        beta_reduce
        rw [(hc j).collared_of_le (by linarith [hr.1, (hc j).pos]) htn, hx, hi]
        congr 1 <;> ring
      · have hi : e₁ j = i := by
          rw [(hc j).end₁ z, stdPts] at hj
          exact (collar_inj hθ one_pos one_pos (by simp) (by simp) hj).1
        refine Or.inr ⟨j, (1 + r) / 2, t, by linarith [hr.1], by linarith [hr.2], abs_le.2 ht, ?_⟩
        beta_reduce
        rw [(hc j).collared_of_ge (by linarith [hr.1, (hc j).pos]) (abs_le.2 ht), hx, hi]
        congr 1
        ring
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · exact Or.inl ⟨b i (s, t), Or.inl ⟨i, s, t, ht, rfl⟩, rfl⟩
    · rcases (hc j).collared_cases (s := s) ht with ⟨c1, e1⟩ | ⟨c1, c2, e1⟩ | ⟨c1, e1⟩
      · refine Or.inr ⟨e₀ j, 1 - 2 * s, ⟨by linarith, by linarith⟩, -t, ?_, ?_⟩
        · have := abs_le.1 ht
          exact ⟨by linarith [this.2], by linarith [this.1]⟩
        · beta_reduce
          rw [e1, stdPts, homothety_collar, mul_one]
      · exact Or.inl ⟨a j (Γ s, t), Or.inr ⟨j, Γ s, t, ((hc j).pace_mem c1 c2).1,
          ((hc j).pace_mem c1 c2).2, ht, rfl⟩, e1.symm⟩
      · refine Or.inr ⟨e₁ j, 2 * s - 1, ⟨by linarith, by linarith⟩, t, abs_le.1 ht, ?_⟩
        beta_reduce
        rw [e1, stdPts, homothety_collar, mul_one]

/-- The annuli made smaller and the collared rectangles parametrise a relative link. -/
theorem isRelLinkParam_collared (hθ : IsStdAngles θ w)
    (hpar : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hc : ∀ j, IsCollaring (θ (e₀ j)) (θ (e₁ j)) w ε δ Γ (a j)) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) (fun i p => homothety (1 / 2) (b i p))
      fun j => collared (θ (e₀ j)) (θ (e₁ j)) w Γ (a j) := by
  have hw : w ≠ 0 := hθ.pos.ne'
  have z : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hpar.1.comp_of_injOn (contDiff_homothety (1 / 2)).contMDiff
      (homothety_injective (by norm_num)).injOn (fun x _ => ?_)
      (fun x _ => BoundarylessManifold.isInteriorPoint),
    fun i s t ht => homothety_mem_interior_cyl (by norm_num) (by norm_num)
      (interior_subset (hpar.2.1 i s t ht)),
    fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' h => collared_inj hθ hpar hc hp hp' h,
    fun i j s t ht p hp => homothety_ne_collared hpar hc i j s t ht hp, ?_,
    fun j => ⟨e₀ j, e₁ j, fun t ht => ⟨?_, ?_⟩⟩, fun i => ?_⟩
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_homothety (1 / 2) x).fderiv]
    exact fun v v' h => smul_right_injective E3 (by norm_num : (1 / 2 : ℝ) ≠ 0) h
  · exact contMDiffOn_iff_contDiffOn.2
      ((hc j).contDiffOn_collared (contMDiffOn_iff_contDiffOn.1 (hpar.2.2.1 j)))
  · rw [mfderivWithin_eq_fderivWithin]
    refine (hc j).injective_fderivWithin_collared hw
      (contMDiffOn_iff_contDiffOn.1 (hpar.2.2.1 j)) (fun q hq => ?_) hp
    have hq' := hpar.2.2.2.1 j q hq
    rwa [mfderivWithin_eq_fderivWithin] at hq'
  · rintro j ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    exact collared_mem hpar hc j hs0 hs1 (abs_le.2 ht)
  · beta_reduce
    rw [(hc j).collared_of_le (by linarith [(hc j).pos]) (abs_le.2 ht), stdPts]
    norm_num
  · beta_reduce
    rw [(hc j).collared_of_ge (by linarith [(hc j).pos]) (abs_le.2 ht), stdPts]
    norm_num
  · obtain ⟨j, hj | hj⟩ := hpar.2.2.2.2.2.2.2.2 i
    · refine ⟨j, Or.inl ?_⟩
      beta_reduce
      rw [← hj, (hc j).end₀ z, (hc j).collared_of_le (by linarith [(hc j).pos]) (by simp)]
      norm_num
    · refine ⟨j, Or.inr ?_⟩
      beta_reduce
      rw [← hj, (hc j).end₁ z, (hc j).collared_of_ge (by linarith [(hc j).pos]) (by simp)]
      norm_num

end Family

end NormalForm

/-- **The collared normal form** for the standard framed points: every relative link is
isotopic, in two steps, to one whose rectangles are the radial collars of the framed points down
to the radius `1/2` on the first and the last quarter of their length, and which otherwise lies
in the cylinder of half the size: a relative link is isotopic to a coned one, and a coned link to
its shell of ratio `1/2`, which the collared rectangles parametrise. -/
theorem exists_normal_form {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (hθ : IsStdAngles θ w)
    (L : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w)) :
    ∃ (k m : ℕ) (b : Fin k → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3) (L₁ : Set E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w) L.1 L₁ ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w) L₁ (bandSet b ∪ arcSet a) ∧
      (∀ j, ∃ i i', (∀ s t, 0 ≤ s → s ≤ 1 / 4 → |t| ≤ 1 →
          a j (s, t) = collar (θ i) w (1 - 2 * s) (-t)) ∧
        ∀ s t, 3 / 4 ≤ s → s ≤ 1 → |t| ≤ 1 → a j (s, t) = collar (θ i') w (2 * s - 1) t) ∧
      (∀ j s t, 1 / 4 ≤ s → s ≤ 3 / 4 → |t| ≤ 1 →
        a j (s, t) 0 ^ 2 + a j (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |a j (s, t) 2 - 1 / 2| ≤ 1 / 4) ∧
      ∀ i s t, |t| ≤ 1 →
        b i (s, t) 0 ^ 2 + b i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |b i (s, t) 2 - 1 / 2| ≤ 1 / 4 := by
  have hξ := NormalForm.isFramedPoints_stdPts hθ
  have hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, stdPts θ w i t 0 ^ 2 + stdPts θ w i t 1 ^ 2 = 1 :=
    fun i t _ => NormalForm.stdPts_side θ w i t
  obtain ⟨ε, L', hε, hL', hiso⟩ := exists_isConedLink (stdPts θ w) hξ hside L.2
  have hdeep := relIsotopic_shellSet_const (stdPts θ w) hξ hside (ρ := 1 / 2) (by norm_num)
    (by norm_num) hε hL' fun _ => 0
  obtain ⟨k, m, b, a, hpar, hconed, rfl⟩ := hL'
  obtain ⟨δ, Γ, hδ0, hδ1, hδ2, hΓ1, hΓ2, hΓ3, hΓ4⟩ := NormalForm.exists_pace hε
  choose e₀ e₁ he using hpar.2.2.2.2.2.2.2.1
  have hc : ∀ j, NormalForm.IsCollaring (θ (e₀ j)) (θ (e₁ j)) w ε δ Γ (a j) := fun j =>
    { pos := hδ0
      le := hδ1
      le_depth := hδ2
      contDiff := hΓ1
      deriv_pos := hΓ2
      low := hΓ3
      high := hΓ4
      cone₀ := fun s hs t ht => by
        rw [(hconed j s hs t ht).1, (he j t ht).1, stdPts, coneArc_eq_homothety,
          NormalForm.homothety_collar, mul_one]
      cone₁ := fun s hs t ht => by
        rw [(hconed j s hs t ht).2, (he j t ht).2, stdPts, coneArc_eq_homothety,
          NormalForm.homothety_collar, mul_one] }
  refine ⟨k, m, fun i p => homothety (1 / 2) (b i p),
    fun j => NormalForm.collared (θ (e₀ j)) (θ (e₁ j)) w Γ (a j), bandSet b ∪ arcSet a,
    NormalForm.isRelLinkParam_collared hθ hpar hc, hiso, ?_, fun j => ⟨e₀ j, e₁ j, ?_, ?_⟩, ?_, ?_⟩
  · rw [← NormalForm.shellSet_eq hθ hpar hc fun _ => 0]
    exact hdeep
  · intro s t _ hs ht
    exact (hc j).collared_of_le (by linarith) ht
  · intro s t hs _ ht
    exact (hc j).collared_of_ge (by linarith) ht
  · intro j s t hs hs' ht
    beta_reduce
    rw [(hc j).collared_of_mem hs hs' ht]
    exact NormalForm.homothety_half_mem
      (hpar.2.2.2.2.2.2.1 j _ ⟨(hc j).pace_mem hs hs', abs_le.1 ht⟩).1
  · intro i s t ht
    exact NormalForm.homothety_half_mem (interior_subset (hpar.2.1 i s t ht))

end RelKauffmanCylinder

end Skein
