/-
An oval on the torus which is isotopic to a small circle and which the cut along a parallel
carries to a round circle of the sphere.
-/
import Canon.Lemmas.Virtual.TorusCut
import Canon.Lemmas.Virtual.ExampleIsotopies
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# An oval on the torus and its cut

A simple closed curve on the torus which bounds a disc becomes, after the torus is cut along a
parallel of the meridian and capped, a simple closed curve on the sphere, and every such curve is
isotopic to the equator.  This file makes the steps explicit for the small circle
`t ↦ (e^{i cos t}, e^{i sin t})`.

* The small circle is isotopic, through the ovals `t ↦ (e^{i a(cos t)}, e^{i k sin t})` with
  `a(c) = (1 - s) c + s arctan (3 c / 4)` and `k = 1 + 7 s / 5`, to the oval
  `t ↦ (e^{i arctan (3 cos t / 4)}, e^{12 i sin t / 5})`
  (`Virtual.Witnesses.isotopic_smallCircleLink_ovalLink`).
* The cut `Virtual.Witnesses.torusCut ε` carries this oval to the round circle
  `t ↦ (4/5, 3/5 cos t, 3ε/5 sin t)` around the point `(1, 0, 0)` of the sphere
  (`Virtual.Witnesses.cutFun_ovalShadow`, `Virtual.Witnesses.roundKnot_apply`).
* The rotation `(a, b, c) ↦ (b, ε c, ε a)` of the sphere carries the round circle to the circle
  of latitude at the height `4ε/5` (`Virtual.Witnesses.latitudeKnot_apply_eq`), and preserves
  the orientation (`Virtual.Witnesses.preserves_sphereSignTurn`).
* Every circle of latitude is isotopic to the equator
  (`Virtual.Witnesses.isotopic_latitudeKnot_equatorKnot`), and an isotopy of the thickened sphere
  carries it onto the equator (`Virtual.Witnesses.sphereBoost_image_latitudeKnot`).
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] fact_finrank_three

/-! ### Ovals on the torus -/

/-- The angle `(1 - s) c + s arctan (3 c / 4)`: for `s = 0` it is `c`, for `s = 1` it is the
argument of the complex number `4 + 3 c i`. -/
def ovalAngle (s c : ℝ) : ℝ := (1 - s) * c + s * Real.arctan (3 * c / 4)

/-- The factor `1 + 7 s / 5`: it is `1` for `s = 0` and `12 / 5` for `s = 1`. -/
def ovalScale (s : ℝ) : ℝ := 1 + s * (7 / 5)

/-- The oval `t ↦ (e^{i a(cos t)}, e^{i k sin t})` of the torus, where `a = ovalAngle s` and
`k = ovalScale s`: the image under the covering map `(x, y) ↦ (e^{ix}, e^{iy})` of a closed convex
curve of the plane around the origin. -/
def ovalShadow (s t : ℝ) : Circle × Circle :=
  (Circle.exp (ovalAngle s (Real.cos t)), Circle.exp (ovalScale s * Real.sin t))

/-- For `s = 0` the oval is the small circle `torusSmallCircle`. -/
theorem ovalShadow_zero (t : ℝ) : ovalShadow 0 t = torusSmallCircle t := by
  simp [ovalShadow, ovalAngle, ovalScale, torusSmallCircle]

/-- The ovals have period `2 π`. -/
theorem periodic_ovalShadow (s : ℝ) : Function.Periodic (ovalShadow s) (2 * Real.pi) := by
  intro t
  simp [ovalShadow]

/-- The angle `ovalAngle s c` is a smooth function of `(s, c)`. -/
theorem contDiff_ovalAngle : ContDiff ℝ ∞ fun p : ℝ × ℝ => ovalAngle p.1 p.2 := by
  unfold ovalAngle
  exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (Real.contDiff_arctan.comp
      ((contDiff_const.mul contDiff_snd).div_const _)))

/-- The factor `ovalScale` is smooth. -/
theorem contDiff_ovalScale : ContDiff ℝ ∞ ovalScale := by
  unfold ovalScale
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

/-- The factor `ovalScale s` is positive for `0 ≤ s`. -/
theorem ovalScale_pos {s : ℝ} (hs : 0 ≤ s) : 0 < ovalScale s := by
  unfold ovalScale
  positivity

/-- The factor `ovalScale s` is at most `12 / 5` for `s ≤ 1`. -/
theorem ovalScale_le {s : ℝ} (hs : s ≤ 1) : ovalScale s ≤ 12 / 5 := by
  unfold ovalScale
  linarith

/-- The oval angle is less than `π / 2` in absolute value on `[-1, 1]`. -/
theorem abs_ovalAngle_lt {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : |c| ≤ 1) :
    |ovalAngle s c| < Real.pi / 2 := by
  have h1 := Real.arctan_lt_pi_div_two (3 * c / 4)
  have h2 := Real.neg_pi_div_two_lt_arctan (3 * c / 4)
  have h3 := abs_le.1 hc
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  obtain ⟨hs0, hs1⟩ := hs
  unfold ovalAngle
  rw [abs_lt]
  constructor
  · have e1 : (1 - s) * c ≥ (1 - s) * (-1) := mul_le_mul_of_nonneg_left h3.1 (by linarith)
    have e2 : s * Real.arctan (3 * c / 4) ≥ s * (-(Real.pi / 2)) :=
      mul_le_mul_of_nonneg_left h2.le hs0
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · subst h0
      linarith
    · have e3 : s * Real.arctan (3 * c / 4) > s * (-(Real.pi / 2)) :=
        mul_lt_mul_of_pos_left h2 h0
      nlinarith
  · have e1 : (1 - s) * c ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left h3.2 (by linarith)
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · subst h0
      linarith
    · have e3 : s * Real.arctan (3 * c / 4) < s * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left h1 h0
      nlinarith

/-- The oval angle is strictly increasing. -/
theorem ovalAngle_injective {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective (ovalAngle s) := by
  have hmono : StrictMono (ovalAngle s) := by
    intro c d hcd
    have h1 : Real.arctan (3 * c / 4) < Real.arctan (3 * d / 4) :=
      Real.arctan_strictMono (by linarith)
    obtain ⟨hs0, hs1⟩ := hs
    unfold ovalAngle
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · subst h0
      linarith
    · have e1 : s * Real.arctan (3 * c / 4) < s * Real.arctan (3 * d / 4) :=
        mul_lt_mul_of_pos_left h1 h0
      have e2 : (1 - s) * c ≤ (1 - s) * d := mul_le_mul_of_nonneg_left hcd.le (by linarith)
      linarith
  exact hmono.injective

/-- The derivative of the oval angle in its second variable is positive. -/
theorem hasDerivAt_ovalAngle (s c : ℝ) :
    HasDerivAt (ovalAngle s) ((1 - s) + s * (1 / (1 + (3 * c / 4) ^ 2) * (3 / 4))) c := by
  have h1 : HasDerivAt (fun c : ℝ => 3 * c / 4) (3 / 4) c := by
    have := ((hasDerivAt_id c).const_mul (3 : ℝ)).div_const 4
    simpa using this
  have h2 := h1.arctan
  have h3 : HasDerivAt (fun c : ℝ => (1 - s) * c) (1 - s) c := by
    simpa using (hasDerivAt_id c).const_mul (1 - s)
  exact h3.add (h2.const_mul s)

/-- For `s` in `[0, 1]` the derivative at `c` of the angle `ovalAngle s` is positive. -/
theorem ovalAngle_deriv_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    0 < (1 - s) + s * (1 / (1 + (3 * c / 4) ^ 2) * (3 / 4)) := by
  obtain ⟨hs0, hs1⟩ := hs
  have h1 : 0 < 1 / (1 + (3 * c / 4) ^ 2) * (3 / 4) := by positivity
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · subst h0
    simp
  · have : 0 < s * (1 / (1 + (3 * c / 4) ^ 2) * (3 / 4)) := mul_pos h0 h1
    linarith

/-- Each oval is a smooth curve of the torus. -/
theorem contMDiff_ovalShadow (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (ovalShadow s) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => ovalAngle s (Real.cos t) :=
    contDiff_ovalAngle.comp (contDiff_const.prodMk Real.contDiff_cos)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => ovalScale s * Real.sin t :=
    contDiff_const.mul Real.contDiff_sin
  exact (contMDiff_circleExp.comp h1.contMDiff).prodMk (contMDiff_circleExp.comp h2.contMDiff)

/-- The velocity of an oval of the torus. -/
theorem mfderiv_ovalShadow_apply_one (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (ovalShadow s) t (1 : ℝ)
      = ((((1 - s) + s * (1 / (1 + (3 * Real.cos t / 4) ^ 2) * (3 / 4))) * (-Real.sin t)) •
          Manifold.circleExpVelocity (ovalAngle s (Real.cos t)),
        (ovalScale s * Real.cos t) •
          Manifold.circleExpVelocity (ovalScale s * Real.sin t)) := by
  have hd1 : HasDerivAt (fun t : ℝ => ovalAngle s (Real.cos t))
      (((1 - s) + s * (1 / (1 + (3 * Real.cos t / 4) ^ 2) * (3 / 4))) * (-Real.sin t)) t :=
    (hasDerivAt_ovalAngle s (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have hd2 : HasDerivAt (fun t : ℝ => ovalScale s * Real.sin t) (ovalScale s * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul _
  have h1 := mfderiv_comp_apply_one (I := 𝓡 1) (f := Circle.exp)
    (θ := fun t : ℝ => ovalAngle s (Real.cos t))
    (Manifold.mdifferentiableAt_circleExp (ovalAngle s (Real.cos t))) hd1
  have h2 := mfderiv_comp_apply_one (I := 𝓡 1) (f := Circle.exp)
    (θ := fun t : ℝ => ovalScale s * Real.sin t)
    (Manifold.mdifferentiableAt_circleExp (ovalScale s * Real.sin t)) hd2
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc1 : ContDiff ℝ ∞ fun t : ℝ => ovalAngle s (Real.cos t) :=
    contDiff_ovalAngle.comp (contDiff_const.prodMk Real.contDiff_cos)
  have hc2 : ContDiff ℝ ∞ fun t : ℝ => ovalScale s * Real.sin t :=
    contDiff_const.mul Real.contDiff_sin
  have h := mfderiv_prodMk_apply_one (I := 𝓡 1) (I' := 𝓡 1)
    (f := Circle.exp ∘ fun t : ℝ => ovalAngle s (Real.cos t))
    (g := Circle.exp ∘ fun t : ℝ => ovalScale s * Real.sin t) (t := t)
    (((contMDiff_circleExp.comp hc1.contMDiff).mdifferentiable hn) t)
    (((contMDiff_circleExp.comp hc2.contMDiff).mdifferentiable hn) t)
  rw [h1, h2] at h
  exact h

/-- The differential of an oval of the torus vanishes nowhere. -/
theorem mfderiv_ovalShadow_ne_zero {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (ovalShadow s) t ≠ 0 := by
  intro h
  have h1 := mfderiv_ovalShadow_apply_one s t
  rw [h] at h1
  have h2 := (congrArg Prod.fst h1).symm
  have h3 := (congrArg Prod.snd h1).symm
  have hc : Real.cos t = 0 := by
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact (mul_eq_zero.1 h4).resolve_left (ovalScale_pos hs.1).ne'
    · exact absurd h4 (Manifold.circleExpVelocity_ne_zero _)
  have hsin : Real.sin t = 0 := by
    rcases smul_eq_zero.1 h2 with h4 | h4
    · exact neg_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (ovalAngle_deriv_pos hs _).ne')
    · exact absurd h4 (Manifold.circleExpVelocity_ne_zero _)
  have := Real.sin_sq_add_cos_sq t
  rw [hsin, hc] at this
  norm_num at this

/-- Two real numbers at distance less than `2π` with the same image under `t ↦ e^{it}` are
equal. -/
theorem eq_of_circleExp_eq_of_abs_sub_lt {x y : ℝ} (hxy : |x - y| < 2 * Real.pi)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨k, hk⟩ := circleExp_inj h
  have hk0 : k = 0 := by
    by_contra hne
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    have h3 : |x - y| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := Real.pi_pos
    nlinarith
  rw [hk0] at hk
  simp at hk
  linarith

/-- An oval of the torus is a simple closed curve. -/
theorem ovalShadow_inj {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : ovalShadow s t = ovalShadow s t') : ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have hpi := Real.pi_gt_three
  have ha := abs_lt.1 (abs_ovalAngle_lt hs (Real.abs_cos_le_one t))
  have ha' := abs_lt.1 (abs_ovalAngle_lt hs (Real.abs_cos_le_one t'))
  have h1 : ovalAngle s (Real.cos t) = ovalAngle s (Real.cos t') :=
    eq_of_circleExp_eq_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (congrArg Prod.fst h)
  have hk0 := ovalScale_pos hs.1
  have hk1 := ovalScale_le hs.2
  have hb : ∀ x : ℝ, |ovalScale s * Real.sin x| ≤ 12 / 5 := fun x => by
    rw [abs_mul, abs_of_pos hk0]
    have := Real.abs_sin_le_one x
    nlinarith [abs_nonneg (Real.sin x)]
  have hbt := abs_le.1 (hb t)
  have hbt' := abs_le.1 (hb t')
  have h2 : ovalScale s * Real.sin t = ovalScale s * Real.sin t' :=
    eq_of_circleExp_eq_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (congrArg Prod.snd h)
  exact exists_int_of_cos_eq_of_sin_eq (ovalAngle_injective hs h1)
    (mul_left_cancel₀ hk0.ne' h2)

/-- The values of the smooth transition function lie in `[0, 1]`. -/
theorem smoothTransition_mem (u : ℝ) : Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

/-- The family of ovals of the torus, at the level one half of the thickened torus: the member at
`u ≤ 0` is the small circle `t ↦ (e^{i cos t}, e^{i sin t})` and the member at `u ≥ 1` is the oval
`t ↦ (e^{i arctan (3 cos t / 4)}, e^{12 i sin t / 5})`. -/
def ovalLink (u : ℝ) :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 :=
  shadowLink (fun _ => ovalShadow (Real.smoothTransition u)) (fun _ _ => half)
    (fun _ => contMDiff_ovalShadow _) (fun _ => contMDiff_const)
    (fun _ => periodic_ovalShadow _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_ovalShadow_ne_zero (smoothTransition_mem u) t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, ovalShadow_inj (smoothTransition_mem u) h⟩)

/-- The points of the member `ovalLink u`: the oval of the parameter `smoothTransition u`, at the
level one half. -/
theorem ovalLink_apply (u : ℝ) (i : Fin 1) (t : ℝ) :
    ovalLink u i t = (ovalShadow (Real.smoothTransition u) t, half) := rfl

/-- The member at `u = 0` of the family of ovals is the small circle `smallCircleLink`. -/
theorem ovalLink_zero : ovalLink 0 = smallCircleLink := by
  apply Knot.Link.ext
  intro i t
  refine Prod.ext ?_ rfl
  show ovalShadow (Real.smoothTransition 0) t = torusSmallCircle t
  rw [Real.smoothTransition.zero, ovalShadow_zero]

/-- The ovals lie strictly between the two boundary tori of the thickened torus. -/
theorem ovalLink_mem_interior (u : ℝ) (i : Fin 1) (t : ℝ) :
    0 < ((ovalLink u i t).2 : ℝ) ∧ ((ovalLink u i t).2 : ℝ) < 1 :=
  half_mem_Ioo

/-- The ovals form a smooth family of knots. -/
theorem isSmoothFamily_ovalLink : Knot.Link.IsSmoothFamily ovalLink := by
  intro i
  have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ovalAngle (Real.smoothTransition p.1) (Real.cos p.2) :=
    contDiff_ovalAngle.comp (hst.prodMk (Real.contDiff_cos.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ovalScale (Real.smoothTransition p.1) * Real.sin p.2 :=
    (contDiff_ovalScale.comp hst).mul (Real.contDiff_sin.comp contDiff_snd)
  have h1' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ =>
      ovalAngle (Real.smoothTransition p.1) (Real.cos p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 h1
  have h2' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ =>
      ovalScale (Real.smoothTransition p.1) * Real.sin p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 h2
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ fun p : ℝ × ℝ =>
      ovalShadow (Real.smoothTransition p.1) p.2 :=
    (contMDiff_circleExp.comp h1').prodMk (contMDiff_circleExp.comp h2')
  exact h3.prodMk contMDiff_const

/-- The small circle of the thickened torus is isotopic to the oval
`t ↦ (e^{i arctan (3 cos t / 4)}, e^{12 i sin t / 5})`. -/
theorem isotopic_smallCircleLink_ovalLink : smallCircleLink.IsotopicB (ovalLink 1) := by
  have h := Knot.Link.isotopic_of_isSmoothFamily isSmoothFamily_ovalLink 0 1
  rwa [ovalLink_zero] at h

/-- For `s = 1` the oval is `t ↦ (e^{i arctan (3 cos t / 4)}, e^{12 i sin t / 5})`. -/
theorem ovalShadow_one (t : ℝ) :
    ovalShadow 1 t =
      (Circle.exp (Real.arctan (3 * Real.cos t / 4)), Circle.exp (12 / 5 * Real.sin t)) := by
  simp only [ovalShadow, ovalAngle, ovalScale]
  norm_num

/-- The points of the member at `u = 1` of the family of ovals. -/
theorem ovalLink_one_apply (i : Fin 1) (t : ℝ) :
    ovalLink 1 i t =
      ((Circle.exp (Real.arctan (3 * Real.cos t / 4)), Circle.exp (12 / 5 * Real.sin t)),
        half) := by
  rw [ovalLink_apply, Real.smoothTransition.one, ovalShadow_one]

/-- The curve `t ↦ (e^{i arctan (3 cos t / 4)}, e^{12 i sin t / 5})` at the level one half is the
curve of the member at `u = 1` of the family of ovals. -/
theorem ovalCurve_eq :
    (fun (_ : Fin 1) (t : ℝ) =>
      (((Circle.exp (Real.arctan (3 * Real.cos t / 4)), Circle.exp (12 / 5 * Real.sin t)) :
        Circle × Circle), half)) = (ovalLink 1).toFun := by
  funext i t
  exact (ovalLink_one_apply i t).symm

/-- The oval `t ↦ (e^{i arctan (3 cos t / 4)}, e^{12 i sin t / 5})` at the level one half of the
thickened torus, as a knot: the member `ovalLink 1` of the family of ovals, with its curve
written out. -/
def ovalKnot :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 where
  toFun _ t :=
    ((Circle.exp (Real.arctan (3 * Real.cos t / 4)), Circle.exp (12 / 5 * Real.sin t)), half)
  contMDiff' i := by
    have h := (ovalLink 1).contMDiff' i
    rw [← ovalCurve_eq] at h
    exact h
  periodic' i := by
    have h := (ovalLink 1).periodic' i
    rw [← ovalCurve_eq] at h
    exact h
  mfderiv_ne_zero' i := by
    have h := (ovalLink 1).mfderiv_ne_zero' i
    rw [← ovalCurve_eq] at h
    exact h
  injective' := by
    have h := (ovalLink 1).injective'
    rw [← ovalCurve_eq] at h
    exact h

/-- The knot `ovalKnot` is the member at `u = 1` of the family of ovals. -/
theorem ovalKnot_eq : ovalKnot = ovalLink 1 :=
  Knot.Link.ext fun i t => (ovalLink_one_apply i t).symm

/-- The number `12 / 5 * sin t` lies strictly between `-π` and `π`. -/
theorem abs_twelve_fifths_sin_lt (t : ℝ) : |12 / 5 * Real.sin t| < Real.pi := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12 / 5)]
  have := Real.abs_sin_le_one t
  have := Real.pi_gt_three
  nlinarith [abs_nonneg (Real.sin t)]

/-- The oval does not meet the parallel `w = -1` of the torus. -/
theorem ovalLink_notMem_carrier (i : Fin 1) (t : ℝ) :
    (ovalLink 1 i t).1 ∉ torusParallelLink.carrier := by
  rw [carrier_torusParallelLink, ovalLink_one_apply]
  exact circleExp_ne_neg_one (abs_twelve_fifths_sin_lt t)

/-- The points of the torus under the oval `ovalKnot` do not lie in the carrier of
`torusParallelLink`. -/
theorem ovalKnot_notMem_carrier (i : Fin 1) (t : ℝ) :
    (ovalKnot i t).1 ∉ torusParallelLink.carrier := by
  rw [ovalKnot_eq]
  exact ovalLink_notMem_carrier i t

/-! ### The cut of the oval -/

variable {ε : ℝ}

/-- The cut of the torus along the parallel carries the oval to the round circle
`t ↦ (4/5, 3/5 cos t, 3ε/5 sin t)` around the point `(1, 0, 0)` of the sphere. -/
theorem cutFun_ovalShadow (hε : |ε| = 1) (t : ℝ) :
    cutFun ε (ovalShadow 1 t) = !₂[4 / 5, 3 / 5 * Real.cos t, ε * (3 / 5 * Real.sin t)] := by
  have hεε := mul_self_of_abs_eq_one hε
  have hsc := Real.sin_sq_add_cos_sq t
  set w : ℝ := Real.sqrt (16 + 9 * Real.cos t ^ 2) with hw
  have hw2 : w ^ 2 = 16 + 9 * Real.cos t ^ 2 := Real.sq_sqrt (by positivity)
  have hwpos : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hlt := abs_lt.1 (abs_twelve_fifths_sin_lt t)
  have hh : cutHeight ε (Circle.exp (12 / 5 * Real.sin t)) = ε * (3 / 5 * Real.sin t) := by
    rw [cutHeight, Circle.arg_exp hlt.1 hlt.2.le]
    ring
  have hr : cutRadius ε (Circle.exp (12 / 5 * Real.sin t)) = w / 5 := by
    rw [cutRadius, hh]
    have : 1 - (ε * (3 / 5 * Real.sin t)) ^ 2 = (w / 5) ^ 2 := by
      have h1 : (ε * (3 / 5 * Real.sin t)) ^ 2 = ε * ε * (9 / 25 * Real.sin t ^ 2) := by ring
      rw [h1, hεε, div_pow, hw2]
      nlinarith
    rw [this, Real.sqrt_sq (by positivity)]
  have hq : Real.sqrt (1 + (3 * Real.cos t / 4) ^ 2) = w / 4 := by
    have : 1 + (3 * Real.cos t / 4) ^ 2 = (w / 4) ^ 2 := by
      rw [div_pow w, hw2]
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hre : ((Circle.exp (Real.arctan (3 * Real.cos t / 4)) : Circle) : ℂ).re = 4 / w := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arctan, hq]
    field_simp
  have him : ((Circle.exp (Real.arctan (3 * Real.cos t / 4)) : Circle) : ℂ).im =
      3 * Real.cos t / w := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arctan, hq]
    field_simp
  rw [ovalShadow_one]
  ext i
  fin_cases i
  · have h0 : cutFun ε (Circle.exp (Real.arctan (3 * Real.cos t / 4)),
        Circle.exp (12 / 5 * Real.sin t)) 0 =
        cutRadius ε (Circle.exp (12 / 5 * Real.sin t)) *
          ((Circle.exp (Real.arctan (3 * Real.cos t / 4)) : Circle) : ℂ).re := by
      simp [cutFun, planeIncl_apply_zero]
    show cutFun ε _ 0 = _
    rw [h0, hr, hre]
    simp
    field_simp
  · have h1 : cutFun ε (Circle.exp (Real.arctan (3 * Real.cos t / 4)),
        Circle.exp (12 / 5 * Real.sin t)) 1 =
        cutRadius ε (Circle.exp (12 / 5 * Real.sin t)) *
          ((Circle.exp (Real.arctan (3 * Real.cos t / 4)) : Circle) : ℂ).im := by
      simp [cutFun, planeIncl_apply_one]
    show cutFun ε _ 1 = _
    rw [h1, hr, him]
    simp
    field_simp
  · show cutFun ε _ 2 = _
    rw [cutFun_apply_two, hh]
    simp

/-! ### A rotation of the sphere -/

/-- The linear map `(a, b, c) ↦ (b, ε c, ε a)` of `ℝ³`. -/
def signTurnLinear (ε : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 1, ε * x 2, ε * x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- For `ε = ±1` the linear map `(a, b, c) ↦ (b, ε c, ε a)` preserves the norm. -/
theorem norm_signTurnLinear (hε : |ε| = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖signTurnLinear ε x‖ = ‖x‖ := by
  have h := mul_self_of_abs_eq_one hε
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, signTurnLinear, Real.norm_eq_abs, sq_abs]
  simp
  have h2 : (ε * x 2) ^ 2 = ε * ε * x 2 ^ 2 := by ring
  have h0 : (ε * x 0) ^ 2 = ε * ε * x 0 ^ 2 := by ring
  rw [h2, h0, h]
  ring

/-- The rotation `(a, b, c) ↦ (b, ε c, ε a)` of `ℝ³`, for `ε = ±1`, as a linear isometry. -/
def signTurn (ε : ℝ) (hε : |ε| = 1) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometry.toLinearIsometryEquiv ⟨signTurnLinear ε, norm_signTurnLinear hε⟩ rfl

/-- The values of the rotation `signTurn ε`. -/
theorem signTurn_apply (hε : |ε| = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    signTurn ε hε x = !₂[x 1, ε * x 2, ε * x 0] := rfl

/-- The rotation `signTurn ε` has the determinant `1`. -/
theorem det_signTurn (hε : |ε| = 1) :
    LinearMap.det ((signTurn ε hε).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ((signTurn ε hε).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      !![0, 1, 0; 0, 0, ε; ε, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [signTurn_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  exact mul_self_of_abs_eq_one hε

/-- The rotation `(a, b, c) ↦ (b, ε c, ε a)` of the unit sphere of `ℝ³`, as a diffeomorphism. -/
def sphereSignTurn (ε : ℝ) (hε : |ε| = 1) : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 where
  toEquiv := Manifold.sphereEquiv (signTurn ε hε)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) (signTurn ε hε)).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) (signTurn ε hε).symm).of_le le_top

/-- The rotation preserves the orientation of the sphere: its determinant is `1`. -/
theorem preserves_sphereSignTurn (hε : |ε| = 1) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2)
      (sphereSignTurn ε hε) :=
  (Manifold.preserves_sphereEquiv_iff 2 (signTurn ε hε)).2
    (by rw [det_signTurn hε]; exact one_pos)

/-- The rotation carries the round circle which is the cut of the oval to the circle of latitude
at the height `4ε/5`, parameter by parameter. -/
theorem signTurn_cutFun_ovalShadow (hε : |ε| = 1) (t : ℝ) :
    signTurn ε hε (cutFun ε (ovalShadow 1 t)) = latitudeAux (3 / 5) (ε * (4 / 5)) t := by
  have hεε := mul_self_of_abs_eq_one hε
  rw [cutFun_ovalShadow hε, signTurn_apply]
  ext i
  fin_cases i
  · simp [latitudeAux]
  · simp only [latitudeAux]
    simp
    linear_combination (3 / 5 * Real.sin t) * hεε
  · simp [latitudeAux]

/-! ### Circles of latitude -/

/-- The circle of latitude at the height `u / √(1 + u²)` of the unit sphere, at the level one half
of the thickened sphere. -/
def latitudeKnot (u : ℝ) : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 1 :=
  shadowLink (fun _ => latitude (spreadRadius u) (spreadHeight 0 u) (spread_sq 0 u))
    (fun _ _ => half)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ (spreadRadius_pos u).ne' t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, latitude_inj _ _ _ (spreadRadius_pos u).ne' h⟩)

/-- The circles of latitude lie strictly between the two boundary spheres of the thickened sphere.
-/
theorem latitudeKnot_mem_interior (u : ℝ) (i : Fin 1) (t : ℝ) :
    0 < ((latitudeKnot u i t).2 : ℝ) ∧ ((latitudeKnot u i t).2 : ℝ) < 1 :=
  half_mem_Ioo

/-- The circle of latitude for `u = 0` is the equator `equatorKnot`. -/
theorem latitudeKnot_zero : latitudeKnot 0 = equatorKnot := by
  apply Knot.Link.ext
  intro i t
  refine Prod.ext (Subtype.ext ?_) rfl
  show latitudeAux (spreadRadius 0) (spreadHeight 0 0) t = !₂[Real.cos t, Real.sin t, 0]
  simp [spreadRadius, spreadHeight, latitudeAux]

/-- The circles of latitude form a smooth family of knots. -/
theorem isSmoothFamily_latitudeKnot : Knot.Link.IsSmoothFamily latitudeKnot := by
  intro i
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      latitudeAux (spreadRadius p.1) (spreadHeight 0 p.1) p.2 := by
    rw [contDiff_euclidean]
    intro k
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => spreadRadius p.1 :=
      contDiff_spreadRadius.comp contDiff_fst
    fin_cases k
    · simpa [latitudeAux] using hr.mul (Real.contDiff_cos.comp contDiff_snd)
    · simpa [latitudeAux] using hr.mul (Real.contDiff_sin.comp contDiff_snd)
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ => spreadHeight 0 p.1
      exact (contDiff_spreadHeight 0).comp contDiff_fst
  exact (Manifold.contMDiff_sphere_prod_of_contDiff hg
    (fun p => latitudeAux_mem (spread_sq 0 p.1) p.2)).prodMk contMDiff_const

/-- Every circle of latitude at the level one half is isotopic to the equator. -/
theorem isotopic_latitudeKnot_equatorKnot (u : ℝ) : (latitudeKnot u).IsotopicB equatorKnot := by
  have h := Knot.Link.isotopic_of_isSmoothFamily isSmoothFamily_latitudeKnot u 0
  rwa [latitudeKnot_zero] at h

/-- The end of the isotopy `u ↦ sphereBoost (u * arsinh w)` of the thickened sphere carries the
circle of latitude at the height `w / √(1 + w²)` onto the equator, at the level one half. -/
theorem sphereBoost_image_latitudeKnot (w : ℝ) :
    sphereBoost (1 * Real.arsinh w) '' (latitudeKnot w).carrier = equatorKnot.carrier := by
  have hw : spreadHeight 0 w / spreadRadius w = w := by
    have h := (sqrt_one_add_sq_pos w).ne'
    simp only [spreadHeight, spreadRadius]
    field_simp
    simp
  rw [← Knot.Link.carrier_mapDiffeo, one_mul]
  congr 1
  refine Knot.Link.ext fun i t => ?_
  rw [Knot.Link.mapDiffeo_apply]
  have h := boost_arsinh_latitudeAux (spreadRadius_pos w) (spread_sq 0 w) t
  rw [hw] at h
  exact Prod.ext (Subtype.ext h) rfl

/-- For `ε = ±1` the radius `spreadRadius (ε * (4 / 3))` is `3 / 5`. -/
theorem spreadRadius_four_thirds (hε : |ε| = 1) : spreadRadius (ε * (4 / 3)) = 3 / 5 := by
  have hεε := mul_self_of_abs_eq_one hε
  have h : 1 + (ε * (4 / 3)) ^ 2 = (5 / 3 : ℝ) ^ 2 := by
    have : (ε * (4 / 3)) ^ 2 = ε * ε * (16 / 9) := by ring
    rw [this, hεε]
    norm_num
  rw [spreadRadius, h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `ε = ±1` the height `spreadHeight 0 (ε * (4 / 3))` is `ε * (4 / 5)`. -/
theorem spreadHeight_four_thirds (hε : |ε| = 1) :
    spreadHeight 0 (ε * (4 / 3)) = ε * (4 / 5) := by
  have h := spreadRadius_four_thirds hε
  rw [spreadRadius] at h
  rw [spreadHeight, h]
  simp
  ring

/-- The round circle `t ↦ (4/5, 3/5 cos t, 3ε/5 sin t)` of the unit sphere at the level one half
of the thickened sphere: the image of the circle of latitude at the height `4ε/5` under the
inverse of the rotation `(a, b, c) ↦ (b, ε c, ε a)`. -/
def roundKnot (ε : ℝ) (hε : |ε| = 1) : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 1 :=
  (latitudeKnot (ε * (4 / 3))).mapDiffeo
    ((sphereSignTurn ε hε).symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))

/-- The round circle `roundKnot ε` lies strictly between the two boundary spheres of the thickened
sphere. -/
theorem roundKnot_mem_interior (hε : |ε| = 1) (i : Fin 1) (t : ℝ) :
    0 < ((roundKnot ε hε i t).2 : ℝ) ∧ ((roundKnot ε hε i t).2 : ℝ) < 1 :=
  half_mem_Ioo

/-- The rotation carries the cut of the oval to the circle of latitude. -/
theorem sphereSignTurn_torusCut_ovalShadow (hε : |ε| = 1) (t : ℝ) :
    sphereSignTurn ε hε (torusCut ε hε (ovalShadow 1 t)) =
      latitude (spreadRadius (ε * (4 / 3))) (spreadHeight 0 (ε * (4 / 3)))
        (spread_sq 0 (ε * (4 / 3))) t := by
  apply Subtype.ext
  show signTurn ε hε (cutFun ε (ovalShadow 1 t)) =
    latitudeAux (spreadRadius (ε * (4 / 3))) (spreadHeight 0 (ε * (4 / 3))) t
  rw [signTurn_cutFun_ovalShadow hε, spreadRadius_four_thirds hε, spreadHeight_four_thirds hε]

/-- The round circle is the cut of the oval, parameter by parameter and at the same level. -/
theorem roundKnot_apply (hε : |ε| = 1) (i : Fin 1) (t : ℝ) :
    roundKnot ε hε i t = (torusCut ε hε (ovalLink 1 i t).1, (ovalLink 1 i t).2) := by
  refine Prod.ext ?_ rfl
  show (sphereSignTurn ε hε).symm (latitude (spreadRadius (ε * (4 / 3)))
    (spreadHeight 0 (ε * (4 / 3))) (spread_sq 0 (ε * (4 / 3))) t) =
      torusCut ε hε (ovalShadow (Real.smoothTransition 1) t)
  rw [Real.smoothTransition.one, ← sphereSignTurn_torusCut_ovalShadow hε t]
  exact (sphereSignTurn ε hε).symm_apply_apply _

/-- The round circle `roundKnot ε` is the image of the oval `ovalKnot` under the map `torusCut ε` of
the first factor. -/
theorem roundKnot_apply_ovalKnot (hε : |ε| = 1) (i : Fin 1) (t : ℝ) :
    roundKnot ε hε i t = (torusCut ε hε (ovalKnot i t).1, (ovalKnot i t).2) := by
  rw [ovalKnot_eq]
  exact roundKnot_apply hε i t

/-- The rotation carries the round circle to the circle of latitude at the height `4ε/5`,
parameter by parameter and at the same level. -/
theorem latitudeKnot_apply_eq (hε : |ε| = 1) (i : Fin 1) (t : ℝ) :
    latitudeKnot (ε * (4 / 3)) i t =
      (sphereSignTurn ε hε (roundKnot ε hε i t).1, (roundKnot ε hε i t).2) := by
  refine Prod.ext ?_ rfl
  exact ((sphereSignTurn ε hε).apply_symm_apply _).symm

end Virtual.Witnesses
