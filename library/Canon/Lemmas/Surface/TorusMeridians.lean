/-
The two circles `Circle × {1}` and `Circle × {-1}` of the torus and the two annuli they bound.
-/
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two parallel circles of the torus

The circles `Circle × {1}` and `Circle × {-1}` cut the torus `Circle × Circle` into two open
annuli, the points `(z, w)` with `0 < Im w` and those with `Im w < 0`.  This file contains
lemmas only:

* `Surface.TorusMeridian.subset_or_disjoint_of_disjoint_frontier`: a preconnected set that
  misses the frontier of a set lies inside the set or misses it;
* `Surface.TorusMeridian.isOfType_upper`, `Surface.TorusMeridian.isOfType_lower`: the two
  closed halves of the torus are surfaces of genus zero with two boundary circles;
* `Surface.TorusMeridian.eq_upper_or_eq_lower_of_frontier_eq`: a closed connected subset of
  the torus whose frontier is the union of the two circles is one of the two closed halves.
-/

open Set Topology

noncomputable section

namespace Surface.TorusMeridian

/-- A preconnected set that misses the frontier of a set `R` lies in `R` or misses `R`. -/
theorem subset_or_disjoint_of_disjoint_frontier {X : Type*} [TopologicalSpace X] {U R : Set X}
    (hU : IsPreconnected U) (h : Disjoint U (frontier R)) : U ⊆ R ∨ Disjoint U R := by
  have hcov : U ⊆ interior R ∪ (closure R)ᶜ := by
    intro x hx
    by_cases h1 : x ∈ interior R
    · exact Or.inl h1
    · exact Or.inr fun h2 => disjoint_left.1 h hx ⟨h2, h1⟩
  rcases hU.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_left.2 fun x h1 h2 => h2 (subset_closure (interior_subset h1))) hcov with h1 | h1
  · exact Or.inl (h1.trans interior_subset)
  · exact Or.inr (disjoint_left.2 fun x hx hxR => h1 hx (subset_closure hxR))

/-- A point of the circle is real exactly when it is `1` or `-1`. -/
theorem im_eq_zero_iff (w : Circle) : (w : ℂ).im = 0 ↔ w = 1 ∨ w = -1 := by
  constructor
  · intro h
    have h1 := circle_re_sq_add_im_sq w
    rw [h] at h1
    have h2 : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · left
      apply Circle.ext
      apply Complex.ext
      · rw [Circle.coe_one, Complex.one_re]
        linarith
      · rw [Circle.coe_one, Complex.one_im, h]
    · right
      apply Circle.ext
      apply Complex.ext
      · rw [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
        linarith
      · rw [Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, h, neg_zero]
  · rintro (rfl | rfl)
    · simp
    · simp

/-- The open upper half of the circle is the image of the interval `(0, π)`. -/
theorem setOf_im_pos_eq : {w : Circle | 0 < (w : ℂ).im} = Circle.exp '' Ioo 0 Real.pi := by
  ext w
  constructor
  · intro hw
    have hw' : 0 < (w : ℂ).im := hw
    refine ⟨Complex.arg (w : ℂ), ⟨?_, ?_⟩, Circle.exp_arg w⟩
    · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw'.le) fun h0 => ?_
      have h1 := (Complex.arg_eq_zero_iff.1 h0.symm).2
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    · refine lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi => ?_
      have h1 := (Complex.arg_eq_pi_iff.1 hpi).2
      rw [h1] at hw'
      exact lt_irrefl _ hw'
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    change 0 < ((Circle.exp t : Circle) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi h0 h1

/-- The open upper half of the torus is preconnected. -/
theorem isPreconnected_upper : IsPreconnected {p : Circle × Circle | 0 < (p.2 : ℂ).im} := by
  have h : {p : Circle × Circle | 0 < (p.2 : ℂ).im} =
      univ ×ˢ {w : Circle | 0 < (w : ℂ).im} := by
    ext ⟨a, b⟩
    simp
  rw [h, setOf_im_pos_eq]
  exact isPreconnected_univ.prod
    (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn)

/-- The imaginary part of the inverse of a point of the circle. -/
theorem inv_im (w : Circle) : ((w⁻¹ : Circle) : ℂ).im = -(w : ℂ).im := by
  rw [Circle.coe_inv_eq_conj, Complex.conj_im]

/-- The open lower half of the torus is preconnected. -/
theorem isPreconnected_lower : IsPreconnected {p : Circle × Circle | (p.2 : ℂ).im < 0} := by
  have h : {p : Circle × Circle | (p.2 : ℂ).im < 0} =
      (fun p : Circle × Circle => (p.1, p.2⁻¹)) '' {p : Circle × Circle | 0 < (p.2 : ℂ).im} := by
    ext ⟨a, b⟩
    constructor
    · intro hb
      have hb' : (b : ℂ).im < 0 := hb
      refine ⟨(a, b⁻¹), ?_, by simp⟩
      change 0 < ((b⁻¹ : Circle) : ℂ).im
      rw [inv_im]
      linarith
    · rintro ⟨⟨a', b'⟩, hb', h⟩
      have hb'' : 0 < (b' : ℂ).im := hb'
      have h2 : b = b'⁻¹ := (congrArg Prod.snd h).symm
      change (b : ℂ).im < 0
      rw [h2, inv_im]
      linarith
  rw [h]
  exact isPreconnected_upper.image _
    (continuous_fst.prodMk (continuous_inv.comp continuous_snd)).continuousOn

/-- The cylinder `Circle × [0, 1]` as the closed upper half of the torus, by
`(z, t) ↦ (z, exp (π i t))`. -/
def cylinderEquivUpper :
    Circle × unitInterval ≃ {p : Circle × Circle | 0 ≤ (p.2 : ℂ).im} where
  toFun q := ⟨(q.1, Circle.exp (Real.pi * q.2)), by
    change 0 ≤ ((Circle.exp (Real.pi * q.2) : Circle) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    have h1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
      (by nlinarith [Real.pi_pos])⟩
  invFun p := (p.1.1, ⟨Complex.arg (p.1.2 : ℂ) / Real.pi,
    div_nonneg (Complex.arg_nonneg_iff.2 p.2) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩)
  left_inv q := by
    have h0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    have h1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
    have h2 : Complex.arg ((Circle.exp (Real.pi * q.2) : Circle) : ℂ) = Real.pi * q.2 :=
      Circle.arg_exp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    refine Prod.ext rfl (Subtype.ext ?_)
    change Complex.arg ((Circle.exp (Real.pi * q.2) : Circle) : ℂ) / Real.pi = q.2
    rw [h2, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change Circle.exp (Real.pi * (Complex.arg (p.1.2 : ℂ) / Real.pi)) = p.1.2
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]

/-- The closed upper half of the torus is homeomorphic to the cylinder. -/
def cylinderHomeomorphUpper :
    Circle × unitInterval ≃ₜ {p : Circle × Circle | 0 ≤ (p.2 : ℂ).im} :=
  Continuous.homeoOfEquivCompactToT2 (f := cylinderEquivUpper)
    ((continuous_fst.prodMk (Circle.exp.continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)

/-- The closed upper half of the torus is a surface of genus zero with two boundary circles. -/
theorem isOfType_upper : IsOfType ↥{p : Circle × Circle | 0 ≤ (p.2 : ℂ).im} 0 2 0 :=
  isOfType_cylinder.of_homeomorph cylinderHomeomorphUpper

/-- The closed lower half of the torus is a surface of genus zero with two boundary circles. -/
theorem isOfType_lower : IsOfType ↥{p : Circle × Circle | (p.2 : ℂ).im ≤ 0} 0 2 0 := by
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)
  have h : e '' {p : Circle × Circle | 0 ≤ (p.2 : ℂ).im} =
      {p : Circle × Circle | (p.2 : ℂ).im ≤ 0} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨a', b'⟩, hb', h⟩
      have hb'' : 0 ≤ (b' : ℂ).im := hb'
      have h2 : b = b'⁻¹ := (congrArg Prod.snd h).symm
      change (b : ℂ).im ≤ 0
      rw [h2, inv_im]
      linarith
    · intro hb
      have hb' : (b : ℂ).im ≤ 0 := hb
      refine ⟨(a, b⁻¹), ?_, ?_⟩
      · change 0 ≤ ((b⁻¹ : Circle) : ℂ).im
        rw [inv_im]
        linarith
      · change (a, (b⁻¹)⁻¹) = (a, b)
        rw [inv_inv]
  have h1 := isOfType_upper.of_homeomorph (e.image _)
  rwa [h] at h1

/-- A closed connected subset of the torus whose frontier is the union of the circles
`Circle × {1}` and `Circle × {-1}` is one of the two closed annuli that they bound: the whole
torus has empty frontier, and the two circles alone are not connected. -/
theorem eq_upper_or_eq_lower_of_frontier_eq {R : Set (Circle × Circle)} (hR : IsClosed R)
    (hf : frontier R = {p | p.2 = 1} ∪ {p | p.2 = -1}) (hc : IsPreconnected R) :
    R = {p : Circle × Circle | 0 ≤ (p.2 : ℂ).im} ∨
      R = {p : Circle × Circle | (p.2 : ℂ).im ≤ 0} := by
  have hfr : ∀ p : Circle × Circle, p ∈ frontier R ↔ (p.2 : ℂ).im = 0 := by
    intro p
    rw [hf, im_eq_zero_iff]
    rfl
  have hsub : ∀ p : Circle × Circle, (p.2 : ℂ).im = 0 → p ∈ R := fun p hp =>
    hR.frontier_subset ((hfr p).2 hp)
  have hup : Disjoint {p : Circle × Circle | 0 < (p.2 : ℂ).im} (frontier R) :=
    disjoint_left.2 fun p hp hp' => by
      have h1 : 0 < (p.2 : ℂ).im := hp
      rw [(hfr p).1 hp'] at h1
      exact lt_irrefl _ h1
  have hlo : Disjoint {p : Circle × Circle | (p.2 : ℂ).im < 0} (frontier R) :=
    disjoint_left.2 fun p hp hp' => by
      have h1 : (p.2 : ℂ).im < 0 := hp
      rw [(hfr p).1 hp'] at h1
      exact lt_irrefl _ h1
  rcases subset_or_disjoint_of_disjoint_frontier isPreconnected_upper hup with h1 | h1 <;>
    rcases subset_or_disjoint_of_disjoint_frontier isPreconnected_lower hlo with h2 | h2
  · -- the whole torus has empty frontier
    exfalso
    have huniv : R = univ := by
      refine eq_univ_of_forall fun p => ?_
      rcases lt_trichotomy (p.2 : ℂ).im 0 with h | h | h
      · exact h2 h
      · exact hsub p h
      · exact h1 h
    have h3 : ((1 : Circle), (1 : Circle)) ∈ frontier R := (hfr _).2 (by simp)
    rw [huniv, frontier_univ] at h3
    exact h3
  · -- the closed upper annulus
    left
    ext p
    constructor
    · intro hp
      by_contra hn
      have hn' : (p.2 : ℂ).im < 0 := not_le.1 hn
      exact disjoint_left.1 h2 hn' hp
    · intro hp
      rcases (show 0 ≤ (p.2 : ℂ).im from hp).lt_or_eq with h | h
      · exact h1 h
      · exact hsub p h.symm
  · -- the closed lower annulus
    right
    ext p
    constructor
    · intro hp
      by_contra hn
      have hn' : 0 < (p.2 : ℂ).im := not_le.1 hn
      exact disjoint_left.1 h1 hn' hp
    · intro hp
      rcases (show (p.2 : ℂ).im ≤ 0 from hp).lt_or_eq with h | h
      · exact h2 h
      · exact hsub p h
  · -- the two circles alone are not connected
    exfalso
    have hR' : ∀ p : Circle × Circle, p ∈ R → (p.2 : ℂ).im = 0 := by
      intro p hp
      rcases lt_trichotomy (p.2 : ℂ).im 0 with h | h | h
      · exact absurd hp (disjoint_left.1 h2 h)
      · exact h
      · exact absurd hp (disjoint_left.1 h1 h)
    have hcont : Continuous fun p : Circle × Circle => (p.2 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    have himg := hc.image _ hcont.continuousOn
    have ha : (1 : ℝ) ∈ (fun p : Circle × Circle => (p.2 : ℂ).re) '' R :=
      ⟨((1 : Circle), (1 : Circle)), hsub _ (by simp), by simp⟩
    have hb : (-1 : ℝ) ∈ (fun p : Circle × Circle => (p.2 : ℂ).re) '' R :=
      ⟨((1 : Circle), (-1 : Circle)), hsub _ (by simp), by simp⟩
    obtain ⟨p, hpR, hp⟩ := himg.Icc_subset hb ha (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp)
    have h3 := circle_re_sq_add_im_sq p.2
    have hp' : (p.2 : ℂ).re = 0 := hp
    rw [hR' p hpR, hp'] at h3
    norm_num at h3

end Surface.TorusMeridian
