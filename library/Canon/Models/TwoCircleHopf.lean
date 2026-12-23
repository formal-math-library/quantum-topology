import Canon.Models.TwoCircleLinking
import Canon.Models.LinkingNumber.Hopf

noncomputable section

namespace TwoCircleHopf

open Set PlaneDiskLeafClasper TwoCircleLinking
open scoped unitInterval Real

/-- The offset `δ = (s - ½)/5 ∈ [-1/10, 1/10]` across a tube.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def off (s : I) : ℝ := ((s : ℝ) - 1 / 2) / 5

/-- The radius `r = 1 + (u - ½)/5 ∈ [9/10, 11/10]` across a tube.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def rad (u : I) : ℝ := 1 + ((u : ℝ) - 1 / 2) / 5

/-- The tube about the first circle: `(ζ, s, u) ↦ (r Im ζ, δ, r Re ζ)` in `(Re w, Im w, h)`.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def tubeA (x : Circle × I × I) : ℂ × ℝ :=
  (((rad x.2.2 * (x.1 : ℂ).im : ℝ) : ℂ) + ((off x.2.1 : ℝ) : ℂ) * Complex.I,
    rad x.2.2 * (x.1 : ℂ).re)

/-- The tube about the second circle: `(ζ, s, u) ↦ (δ, r Im ζ, 1 + r Re ζ)` in `(Re w, Im w, h)`.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def tubeB (x : Circle × I × I) : ℂ × ℝ :=
  (((off x.2.1 : ℝ) : ℂ) + ((rad x.2.2 * (x.1 : ℂ).im : ℝ) : ℂ) * Complex.I,
    1 + rad x.2.2 * (x.1 : ℂ).re)

/-- Both tubes: the first for `false`, the second for `true`.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def tube (x : Bool × Circle × I × I) : ℂ × ℝ := bif x.1 then tubeB x.2 else tubeA x.2

/-- The tubes are continuous.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem continuous_tube : Continuous tube :=
  continuous_prod_of_discrete_left.2 fun b => by
    cases b
    · exact (by unfold tubeA rad off; fun_prop : Continuous tubeA)
    · exact (by unfold tubeB rad off; fun_prop : Continuous tubeB)

/-- Bounds on the offset.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem off_sq_le (s : I) : off s ^ 2 ≤ 1 / 100 := by
  have h1 := s.2.1; have h2 := s.2.2
  unfold off
  nlinarith

/-- Bounds on the radius.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem rad_mem (u : I) : 9 / 10 ≤ rad u ∧ rad u ≤ 11 / 10 := by
  have h1 := u.2.1; have h2 := u.2.2
  unfold rad
  constructor <;> linarith

/-- A point `(r Re ζ, r Im ζ)` at radius `r > 0` determines `r` and `ζ`.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem polar_inj {r r' : ℝ} {ζ ζ' : Circle} (hr : 0 < r) (hr' : 0 < r')
    (h1 : r * (ζ : ℂ).re = r' * (ζ' : ℂ).re) (h2 : r * (ζ : ℂ).im = r' * (ζ' : ℂ).im) :
    r = r' ∧ ζ = ζ' := by
  have e : (r - r') * (r + r') = 0 := by
    linear_combination (r * (ζ : ℂ).re + r' * (ζ' : ℂ).re) * h1 +
      (r * (ζ : ℂ).im + r' * (ζ' : ℂ).im) * h2 -
      r ^ 2 * PlaneClasper.circle_re_sq_add_im_sq ζ +
      r' ^ 2 * PlaneClasper.circle_re_sq_add_im_sq ζ'
  have hrr : r = r' := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · linarith
  subst hrr
  exact ⟨rfl, Circle.coe_inj.1 (Complex.ext (mul_left_cancel₀ hr.ne' h1)
    (mul_left_cancel₀ hr.ne' h2))⟩

/-- The two tubes are disjoint: a common height `c` would lie at distance about `1` from both `0`
and `1`.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem tubes_disjoint {c d d' r r' : ℝ} (e1 : c ^ 2 + d' ^ 2 = r ^ 2)
    (e2 : (c - 1) ^ 2 + d ^ 2 = r' ^ 2) (hr : 9 / 10 ≤ r ∧ r ≤ 11 / 10)
    (hr' : 9 / 10 ≤ r' ∧ r' ≤ 11 / 10) (hd : d ^ 2 ≤ 1 / 100) (hd' : d' ^ 2 ≤ 1 / 100) :
    False := by
  have hA : c ^ 2 ≤ 121 / 100 := by nlinarith [sq_nonneg d']
  have hB : 80 / 100 ≤ (c - 1) ^ 2 := by nlinarith
  have hC : (c - 1) ^ 2 ≤ 121 / 100 := by nlinarith [sq_nonneg d]
  have hD : 80 / 100 ≤ c ^ 2 := by nlinarith
  rcases le_or_gt (1 / 2) c with hc2 | hc2
  · have h1 : c ≤ 11 / 10 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hc2) (sub_nonneg.2 h1)]
  · have h1 : -1 / 10 ≤ c := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hc2.le) (sub_nonneg.2 h1)]

/-- The tubes are injective and disjoint.
See more: habiro-claspers, §1.1, unnumbered, prose (a tame link).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem tube_injective : Function.Injective tube := by
  rintro ⟨b, ζ, s, u⟩ ⟨b', ζ', s', u'⟩ h
  have hu := rad_mem u
  have hu' := rad_mem u'
  have hs := off_sq_le s
  have hs' := off_sq_le s'
  have hc := PlaneClasper.circle_re_sq_add_im_sq ζ
  have hc' := PlaneClasper.circle_re_sq_add_im_sq ζ'
  cases b <;> cases b' <;>
    simp only [tube, cond_false, cond_true, tubeA, tubeB, Prod.mk.injEq] at h <;>
    obtain ⟨hw, hz⟩ := h <;>
    have hre := congrArg Complex.re hw <;>
    have him := congrArg Complex.im hw <;>
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.mul_re,
      Complex.mul_im, sub_zero] at hre him
  · obtain ⟨h1, h2⟩ := polar_inj (by linarith) (by linarith) hz hre
    have hs2 : s = s' := Subtype.ext (by unfold off at him; linarith)
    have hu2 : u = u' := Subtype.ext (by unfold rad at h1; linarith)
    rw [h2, hs2, hu2]
  · exfalso
    set c := rad u * (ζ : ℂ).re
    have e1 : c ^ 2 + off s' ^ 2 = rad u ^ 2 := by
      rw [← hre]; simp only [c]; linear_combination rad u ^ 2 * hc
    have e2 : (c - 1) ^ 2 + off s ^ 2 = rad u' ^ 2 := by
      rw [hz, him]; linear_combination rad u' ^ 2 * hc'
    exact tubes_disjoint e1 e2 hu hu' hs hs'
  · exfalso
    set c := rad u' * (ζ' : ℂ).re
    have e1 : c ^ 2 + off s ^ 2 = rad u' ^ 2 := by
      rw [hre]; simp only [c]; linear_combination rad u' ^ 2 * hc'
    have e2 : (c - 1) ^ 2 + off s' ^ 2 = rad u ^ 2 := by
      rw [← hz, ← him]; linear_combination rad u ^ 2 * hc
    exact tubes_disjoint e1 e2 hu' hu hs' hs
  · have hz' : rad u * (ζ : ℂ).re = rad u' * (ζ' : ℂ).re := by linarith
    obtain ⟨h1, h2⟩ := polar_inj (by linarith) (by linarith) hz' him
    have hs2 : s = s' := Subtype.ext (by unfold off at hre; linarith)
    have hu2 : u = u' := Subtype.ext (by unfold rad at h1; linarith)
    rw [h2, hs2, hu2]

/-- The Hopf link's circles: `(sin θ, 0, cos θ)` and `(0, sin θ, 1 + cos θ)` in `(Re w, Im w, h)`,
`ζ = e^{iθ}`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def core (p : Bool × Circle) : ℂ × ℝ :=
  tube (p.1, p.2, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The Hopf link of `twoPattern`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def hopfLink : twoPattern.Link where
  toFun := ⟨fun x => core (proj x), continuous_tube.comp (by fun_prop)⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => tube ((proj q.1).1, (proj q.1).2, q.2), continuous_tube.comp (by fun_prop)⟩,
    fun q q' hq => by
      have h' := tube_injective hq
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (proj_injective (Prod.ext h'.1 h'.2.1)) h'.2.2,
    fun _ => rfl, fun e => e.1.elim⟩

/-- The real part of `e^{it}` is `cos t`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem exp_re (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `e^{it}` is `sin t`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem exp_im (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The first component of the Hopf link is the loop `hopfA`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem loop_hopfLink_false : loop hopfLink false = Linking.Hopf.hopfA := by
  ext u
  · change (core (false, Circle.exp (2 * π * u))).1.re = _
    simp [core, tube, tubeA, rad, off, exp_im, Linking.Hopf.hopfA_apply, -Circle.coe_exp]
    rw [show (2 * (π : ℂ) * ((u : ℝ) : ℂ)) = ((2 * π * u : ℝ) : ℂ) by push_cast; ring,
      Complex.sin_ofReal_re]
  · change (core (false, Circle.exp (2 * π * u))).1.im = _
    simp [core, tube, tubeA, off, Linking.Hopf.hopfA_apply]
  · change (core (false, Circle.exp (2 * π * u))).2 = _
    simp [core, tube, tubeA, rad, exp_re, Linking.Hopf.hopfA_apply, -Circle.coe_exp]

/-- The second component of the Hopf link is the loop `hopfB`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem loop_hopfLink_true : loop hopfLink true = Linking.Hopf.hopfB := by
  ext u
  · change (core (true, Circle.exp (2 * π * u))).1.re = _
    simp [core, tube, tubeB, off, Linking.Hopf.hopfB_apply]
  · change (core (true, Circle.exp (2 * π * u))).1.im = _
    simp [core, tube, tubeB, rad, exp_im, Linking.Hopf.hopfB_apply, -Circle.coe_exp]
    rw [show (2 * (π : ℂ) * ((u : ℝ) : ℂ)) = ((2 * π * u : ℝ) : ℂ) by push_cast; ring,
      Complex.sin_ofReal_re]
  · change (core (true, Circle.exp (2 * π * u))).2 = _
    simp [core, tube, tubeB, rad, exp_re, Linking.Hopf.hopfB_apply, -Circle.coe_exp]

/-- The Hopf link has linking number `-1`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem lk₂_hopfLink : lk₂ hopfLink = -1 := by
  rw [lk₂, loop_hopfLink_false, loop_hopfLink_true]
  exact Linking.Hopf.pass_hopf Linking.isCount_theCount

/-- The Hopf link is not isotopic to the unlinked pair `twoLink`: their linking numbers are `-1`
and `0`.
See more: cdm-vassiliev-book, Proposition 2.2.1 (the linking number).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem hopfLink_isotopyClass_ne : hopfLink.isotopyClass ≠ twoLink.isotopyClass := by
  intro h
  have := congrArg lkClass h
  rw [lkClass_isotopyClass, lkClass_isotopyClass, lk₂_hopfLink, lk₂_twoLink] at this
  exact absurd this (by norm_num)

end TwoCircleHopf
