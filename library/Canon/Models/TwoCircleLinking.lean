import Canon.Models.PlaneDiskLeafClasper
import Canon.Models.LinkingNumber.Mirror

noncomputable section

namespace TwoCircleLinking

open Set PlaneDiskLeafClasper
open scoped unitInterval Real

/-- The coordinates `(w, h) ↦ (Re w, Im w, h)` of `ℂ × ℝ` as a point of `ℝ³`.
See more: none.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def toE : C(ℂ × ℝ, Linking.E) := ⟨fun p => (p.1.re, p.1.im, p.2), by fun_prop⟩

/-- The coordinates are injective.
See more: none.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem toE_injective : Function.Injective toE := by
  rintro ⟨w, h⟩ ⟨w', h'⟩ e
  simp only [toE, ContinuousMap.coe_mk, Prod.mk.injEq] at e
  exact Prod.ext (Complex.ext e.1 e.2.1) e.2.2

/-- The parametrisation `u ↦ (b, e^{2πiu})` of the circle `b` of the source of `twoPattern`.
See more: none.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def param (b : Bool) : C(I, twoPattern.Source) :=
  ⟨fun u => Sum.inl ⟨b, Circle.exp (2 * π * u)⟩,
    continuous_inl.comp (continuous_sigmaMk.comp (Circle.exp.continuous.comp (by fun_prop)))⟩

/-- The parametrisation is closed: it takes the same value at `0` and `1`.
See more: none.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem param_zero_eq_one (b : Bool) : param b 0 = param b 1 := by
  simp [param, Circle.exp_zero]

/-- The component `b` of a link `γ` as a loop in `ℝ³`.
See more: cdm-vassiliev-book, Proposition 2.2.1.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def loop (γ : twoPattern.Link) (b : Bool) : C(I, Linking.E) := toE.comp (γ.toFun.comp (param b))

/-- The linking number `lk(γ₀, γ₁)` of the two components of a link of `twoPattern`: `Linking.lk` of
its two loops.
See more: cdm-vassiliev-book, Proposition 2.2.1.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def lk₂ (γ : twoPattern.Link) : ℤ := Linking.lk (loop γ false) (loop γ true)

/-- A link is injective: it is the core of an injective thickening.
See more: none.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem toFun_injective (γ : twoPattern.Link) : Function.Injective γ.toFun := by
  obtain ⟨T, hT, hc, -⟩ := γ.tame
  intro x y h
  exact congrArg Prod.fst (hT ((hc x).trans (h.trans (hc y).symm)))

/-- Ambient isotopy preserves the linking number.
See more: cdm-vassiliev-book, Proposition 2.2.1; habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem lk₂_eq_of_ambientIsotopic {γ γ' : twoPattern.Link} (h : γ.AmbientIsotopic γ') :
    lk₂ γ = lk₂ γ' := by
  obtain ⟨φ, ⟨H⟩, hφ⟩ := h
  have hH : Continuous H := H.continuous
  have hinj : ∀ t : I, Function.Injective fun x => H (t, x) := by
    intro t
    obtain ⟨e, he⟩ := (H.prop t).1
    intro x y hxy
    apply e.injective
    have h1 := congrFun he x
    have h2 := congrFun he y
    exact h1.trans (hxy.trans h2.symm)
  let A : C(I × I, Linking.E) :=
    ⟨fun p => toE (H (p.1, γ.toFun (param false p.2))), by fun_prop⟩
  let B : C(I × I, Linking.E) :=
    ⟨fun p => toE (H (p.1, γ.toFun (param true p.2))), by fun_prop⟩
  have key := Linking.lk_homotopy A B ?_ ?_ ?_
  · have e0 : ∀ b, (⟨fun p => toE (H (p.1, γ.toFun (param b p.2))), by fun_prop⟩ :
        C(I × I, Linking.E)).comp ⟨fun u => (0, u), by fun_prop⟩ = loop γ b := by
      intro b
      ext u : 1
      simp [loop, H.apply_zero]
    have e1 : ∀ b, (⟨fun p => toE (H (p.1, γ.toFun (param b p.2))), by fun_prop⟩ :
        C(I × I, Linking.E)).comp ⟨fun u => (1, u), by fun_prop⟩ = loop γ' b := by
      intro b
      ext u : 1
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, H.apply_one, loop]
      rw [← hφ]
      rfl
    unfold lk₂
    rw [← e0 false, ← e0 true, ← e1 false, ← e1 true]
    exact key
  · intro t u v huv
    have := toFun_injective γ (hinj t (toE_injective huv))
    simp only [param, ContinuousMap.coe_mk, Sum.inl.injEq] at this
    exact Bool.false_ne_true (congrArg Sigma.fst this)
  · intro t
    show toE (H (t, γ.toFun (param false 0))) = toE (H (t, γ.toFun (param false 1)))
    rw [param_zero_eq_one]
  · intro t
    show toE (H (t, γ.toFun (param true 0))) = toE (H (t, γ.toFun (param true 1)))
    rw [param_zero_eq_one]

/-- The linking number as a function on link classes.
See more: cdm-vassiliev-book, Proposition 2.2.1; habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def lkClass : twoPattern.LinkClass → ℤ :=
  Quot.lift lk₂ fun _ _ h => lk₂_eq_of_ambientIsotopic h

/-- The linking number of the class of `γ` is `lk₂ γ`.
See more: cdm-vassiliev-book, Proposition 2.2.1.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem lkClass_isotopyClass (γ : twoPattern.Link) : lkClass γ.isotopyClass = lk₂ γ := rfl

/-- The first circle of `twoLink` lies in `Re w ≤ -2`.
See more: none.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem loop_twoLink_false_le (u : I) : (loop twoLink false u).1 ≤ -2 := by
  change (circ (false, Circle.exp (2 * π * u))).1.re ≤ -2
  generalize Circle.exp (2 * π * (u : ℝ)) = ζ
  have hre := Complex.abs_re_le_norm (ζ : ℂ)
  rw [Circle.norm_coe] at hre
  have := (abs_le.1 hre).2
  simp only [circ, shiftRe, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re]
  linarith

/-- The second circle of `twoLink` lies in `Re w ≥ 2`.
See more: none.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem loop_twoLink_true_ge (u : I) : 2 ≤ (loop twoLink true u).1 := by
  change 2 ≤ (circ (true, Circle.exp (2 * π * u))).1.re
  generalize Circle.exp (2 * π * (u : ℝ)) = ζ
  have hre := Complex.abs_re_le_norm (ζ : ℂ)
  rw [Circle.norm_coe] at hre
  have := (abs_le.1 hre).1
  simp only [circ, shiftRe, ↓reduceIte, Complex.ofReal_re]
  linarith

/-- The two coplanar circles of `twoLink`, side by side, have linking number `0`.
See more: cdm-vassiliev-book, Proposition 2.2.1.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem lk₂_twoLink : lk₂ twoLink = 0 :=
  Linking.Laws.pass_sep Linking.isCount_theCount _ _ fun u v _ h => by
    have h1 := loop_twoLink_false_le u
    have h2 := loop_twoLink_true_ge v
    rw [h] at h1
    linarith

end TwoCircleLinking
