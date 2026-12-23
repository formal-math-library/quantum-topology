/-
Tools for surgery presentations of banded links: the roots of the cyclotomic polynomials, brackets
where a circle has the value zero, labellings of diagrams, the diagrams of the great circle, and
the standard code of the Hopf link.
-/
import Canon.WRT.Bracket
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# Tools for surgery presentations of banded links

The normalised trace of a banded link in a 3-manifold is computed on a surgery presentation: a
diagram of a framed link in the 3-sphere whose components are labelled, coloured, and put into the
Kauffman multi-bracket.  This file collects facts about such brackets that hold for every diagram,
the simplest presentation, and the brackets of the standard code of the Hopf link.

## Main results

* `WRT.isRoot_cyclotomic_root`: the generator of `ℚ[A]/(φ_{2p}(A))`, `p = 2r`, is a root of the
  `4r`-th cyclotomic polynomial.
* `WRT.exists_unit_eq_root`: that generator is a unit.
* `WRT.isRoot_cyclotomic_two_pow_succ_iff`: the roots of the `2 ^ (n + 1)`-th cyclotomic
  polynomial are the elements `a` with `a ^ 2 ^ n + 1 = 0`.
* `WRT.circle_eq_zero_of_isRoot_cyclotomic_eight`: at a root of the eighth cyclotomic polynomial
  a circle has the value `-A ^ 2 - A ^ (-2) = 0`.
* `WRT.twistedColor_range_one`: the Kirby colour of the level `p = 4` is the empty skein.
* `LinkPoly.bracketAt_eq_zero_of_circle_eq_zero`: where a circle has the value `0`, the Kauffman
  state sum of every diagram with a crossing or a loop is `0`.
* `LinkPoly.multiBracketAt_eq_prod_eval_zero_of_circle_eq_zero`: hence the multi-bracket of every
  diagram is the product of the constant terms of the colours.
* `LinkPoly.multiBracketAt_eq_zero_of_eq_zero`: the multi-bracket vanishes when a colour is zero.
* `LinkPoly.multiBracketAt_one`, `LinkPoly.multiBracketAt_C_mul_X`: the multi-bracket with the
  trivial colour on every component is `1`, and with the core of the solid torus on every
  component it is the Kauffman state sum of the diagram.
* `LinkPoly.bracketAt_kinkCode_zero`, `Diagram.writhe_kinkCode_zero`,
  `Diagram.isDiagramOfSphere_kinkCode_zero`: the diagram of the great circle with one positive
  crossing.
* `LinkPoly.HomflyExample.hopf_component`, `LinkPoly.bracketAt_hopf`,
  `LinkPoly.multiBracketAt_hopf_linear`: the standard code of the Hopf link has two components,
  its Kauffman state sum is `(-A² - A⁻²)(-A⁴ - A⁻⁴)`, and its multi-bracket with colours of
  degree at most one is given in closed form.
* `WRT.twistedColor_range_two`: the Kirby colour of level `3` is `1 + (-A² - A⁻²) z`, twists
  apart.
* `Diagram.PD.IsDiagramOfSphere.exists_labelling`: a diagram of a link in the 3-sphere has a
  labelling of its components by the labels of the link.
* `Diagram.PD.isDiagramOfSphere_greatCircle`: a circle without crossings is a diagram of the great
  circle.
-/

open scoped Manifold ContDiff
open Metric Polynomial Finset

namespace Diagram.PD

/-- A cable in which some component is drawn at least once has a crossing or a loop. -/
theorem cable_numCrossings_pos_or_loops_pos (D : PD) (m : D.Component → ℕ) (i : D.Component)
    (hi : 0 < m i) : 0 < (D.cable m).numCrossings ∨ 0 < (D.cable m).loops := by
  by_cases h : ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable m d.1
  · right
    show 0 < ∑ j : D.Component,
      if ∀ d : D.Dart, D.componentOf d = j → ¬ D.InCable m d.1 then m j else 0
    refine lt_of_lt_of_le hi ?_
    have h1 := Finset.single_le_sum (f := fun j : D.Component =>
      if ∀ d : D.Dart, D.componentOf d = j → ¬ D.InCable m d.1 then m j else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa only [if_pos h] using h1
  · left
    obtain ⟨d, hd⟩ := not_forall.1 h
    have hd' : D.InCable m d.1 := not_not.1 (Classical.not_imp.1 hd).2
    show 0 < ∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)
    refine lt_of_lt_of_le (Nat.mul_pos hd'.2 hd'.1) ?_
    exact Finset.single_le_sum (f := fun c : D.Crossing =>
      D.strandMult m (c, 1) * D.strandMult m (c, 0)) (fun c _ => Nat.zero_le _)
      (Finset.mem_univ d.1)

end Diagram.PD

namespace LinkPoly

open Diagram

/-- **The Kauffman state sum where a circle has the value `0`.**  If `-A ^ 2 - A ^ (-2) = 0`, the
state sum of a diagram with a crossing or a loop vanishes: every state has a circle. -/
theorem bracketAt_eq_zero_of_circle_eq_zero {R : Type*} [CommRing R] (A : Rˣ)
    (hA : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 0) (D : PD)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) : bracketAt A D = 0 := by
  unfold bracketAt
  refine Finset.sum_eq_zero fun s _ => ?_
  have h1 := one_le_numCircles D h s
  rw [hA, zero_pow (by omega), mul_zero]

/-- Where a circle has the value `0`, the Kauffman multi-bracket of every diagram is the product
of the constant terms of the colours: only the cable in which every component is removed
counts. -/
theorem multiBracketAt_eq_prod_eval_zero_of_circle_eq_zero {R : Type*} [CommRing R] (A : Rˣ)
    (hA : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 0) (D : PD) (p : D.Component → R[X]) :
    multiBracketAt A D p = ∏ i, (p i).eval 0 := by
  unfold multiBracketAt
  rw [← sum_piFinset_prod_coeff_mul_prod_pow p fun _ => (0 : R)]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  by_cases hm : ∀ i, m i = 0
  · have hm' : m = fun _ => 0 := funext hm
    rw [hm', bracketAt_cable_zero]
    simp
  · obtain ⟨i, hi⟩ := not_forall.1 hm
    rw [bracketAt_eq_zero_of_circle_eq_zero A hA _
      (D.cable_numCrossings_pos_or_loops_pos m i (Nat.pos_of_ne_zero hi))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)).symm

/-- The Kauffman multi-bracket vanishes as soon as one colour is the zero polynomial. -/
theorem multiBracketAt_eq_zero_of_eq_zero {R : Type*} [CommRing R] (A : Rˣ) (D : PD)
    (p : D.Component → R[X]) (i : D.Component) (h : p i = 0) : multiBracketAt A D p = 0 := by
  unfold multiBracketAt
  apply Finset.sum_eq_zero
  intro m hm
  have := Fintype.mem_piFinset.1 hm i
  rw [h] at this
  simp at this

section

variable {R : Type*} [CommRing R]

/-- The Kauffman multi-bracket with the trivial colour `1` on every component is `1`: every
component is removed. -/
theorem multiBracketAt_one (A : Rˣ) (D : PD) : multiBracketAt A D (fun _ => 1) = 1 :=
  sum_piFinset_prod_coeff_mul_bracketAt_cable_one A D

/-- The Kauffman multi-bracket with a multiple of the core `z` of the solid torus on every
component is the product of the multipliers times the Kauffman state sum of the diagram. -/
theorem multiBracketAt_C_mul_X (A : Rˣ) (D : PD) (a : D.Component → R) :
    multiBracketAt A D (fun s => C (a s) * X) = (∏ s, a s) * bracketAt A D := by
  rw [← multiBracketAt_of_subset A D (fun s => C (a s) * X) (fun _ => {1}) fun s => by
    rw [C_mul_X_eq_monomial]
    exact support_monomial_subset 1 (a s)]
  rw [Fintype.piFinset_singleton, Finset.sum_singleton, bracketAt_cable_one]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  simp

/-- The Kauffman state sum of the diagram of the unknot with one positive crossing is `-A ^ 3`
times the value of a circle. -/
theorem bracketAt_kinkCode_zero (A : Rˣ) :
    bracketAt A (kinkCode 0) = -(A : R) ^ 3 * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  have h : PD.AddsCurl true (HomflyExample.loops 1) (kinkCode 0) :=
    ⟨((0 : Fin 1), 0), by decide, by decide, fun x => x.elim0, fun _ => 0, by decide,
      fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩
  rw [bracketAt_of_addsCurl_true A h, bracketAt_of_numCrossings_eq_zero A _ rfl]
  have hl : (HomflyExample.loops 1).loops = 1 := rfl
  rw [hl, pow_one]

end

end LinkPoly

namespace WRT

variable {R : Type*} [CommRing R]

/-- The twist factor of the trivial colour `e_0` is `1`. -/
theorem twistFactor_zero (A : Rˣ) : twistFactor A 0 = 1 := by
  simp [twistFactor]

/-- The twist factor of the colour `e_1`, the core of the solid torus, is `-A ^ 3`. -/
theorem coe_twistFactor_one (A : Rˣ) : ((twistFactor A 1 : Rˣ) : R) = -(A : R) ^ 3 := by
  simp [twistFactor]

/-- The generator of `ℚ[A]/(φ_{2p}(A))`, `p = 2r`, is a root of the `4r`-th cyclotomic
polynomial of that ring. -/
theorem isRoot_cyclotomic_root (r : ℕ) :
    (cyclotomic (4 * r) (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))).IsRoot
      (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) := by
  have h4 : 4 * r = 2 * (2 * r) := by ring
  rw [h4, ← map_cyclotomic (2 * (2 * r)) (AdjoinRoot.of (cyclotomic (2 * (2 * r)) ℚ)),
    IsRoot.def, eval_map]
  exact AdjoinRoot.eval₂_root _

/-- The generator of `ℚ[A]/(φ_{2p}(A))`, `p = 2r ≥ 2`, is invertible: it is a root of unity. -/
theorem exists_unit_eq_root {r : ℕ} (hr : 0 < r) :
    ∃ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ := by
  have h1 : AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ (2 * (2 * r)) = 1 := by
    have h2 : AdjoinRoot.mk (cyclotomic (2 * (2 * r)) ℚ) (X ^ (2 * (2 * r)) - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.2 (cyclotomic.dvd_X_pow_sub_one _ ℚ)
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h2
    exact sub_eq_zero.1 h2
  have h3 : AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ (2 * (2 * r) - 1) *
      AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    exact h1
  exact ⟨⟨_, _, (mul_comm _ _).trans h3, h3⟩, rfl⟩

/-- A root of the `2 ^ (n + 1)`-th cyclotomic polynomial is an element `a` with
`a ^ 2 ^ n + 1 = 0`. -/
theorem isRoot_cyclotomic_two_pow_succ_iff (n : ℕ) (a : R) :
    (cyclotomic (2 ^ (n + 1)) R).IsRoot a ↔ a ^ 2 ^ n + 1 = 0 := by
  rw [cyclotomic_prime_pow_eq_geom_sum (R := R) (p := 2) (n := n) Nat.prime_two, IsRoot.def,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, eval_add, eval_one, eval_pow, eval_X]
  rw [add_comm]

/-- At a root of the eighth cyclotomic polynomial `A ^ 4 = -1`, so that a circle has the value
`-A ^ 2 - A ^ (-2) = 0`. -/
theorem circle_eq_zero_of_isRoot_cyclotomic_eight (A : Rˣ)
    (hA : (cyclotomic 8 R).IsRoot (A : R)) : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 0 := by
  have h4 : (A : R) ^ 2 ^ 2 + 1 = 0 := (isRoot_cyclotomic_two_pow_succ_iff 2 (A : R)).1 hA
  have hxy : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * h4 +
    ((A : R) ^ 2 * ((A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * hxy

/-- The Kirby colour of the level `p = 4`, the sum over the one index `0`, is the empty skein
`1`, whatever the twists. -/
theorem twistedColor_range_one (A : Rˣ) (k : ℤ) : twistedColor A (Finset.range 1) k = 1 := by
  unfold twistedColor
  rw [Finset.sum_range_one, twistFactor_zero]
  simp

end WRT

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-- A code that is a diagram of a link in the 3-sphere has a labelling of its components by the
labels of the components of the link: a bijection that sends a component through a dart to the
curve of the plane diagram on which the dart is placed. -/
theorem IsDiagramOfSphere.exists_labelling
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o L) :
    ∃ lab : P.Component → Fin k, Function.Bijective lab ∧
      ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
        L.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧ P.IsMarking o D comp par ∧
          ∀ d, lab (P.componentOf d) = comp d := by
  obtain ⟨K, hK, D, ⟨comp, par, hm⟩, K', hK', hproj⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨e, e.bijective, K', D, comp, par, hK.trans hK'.toSphere, hproj, hm, he⟩

/-- A code without crossings and with `n` circles is a diagram of the trivial link with `n`
components in the 3-sphere. -/
theorem isDiagramOfSphere_unlink_of_loops_eq (P : PD) (o : P.Orientation)
    (hP : P.numCrossings = 0) {n : ℕ} (hn : P.loops = n) :
    P.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  subst hn
  exact isDiagramOfSphere_unlink_of_numCrossings_eq_zero P o hP

/-- A code without crossings and with one circle is a diagram of the great circle of the
3-sphere. -/
theorem isDiagramOfSphere_greatCircle (P : PD) (o : P.Orientation) (hP : P.numCrossings = 0)
    (hl : P.loops = 1) : P.IsDiagramOfSphere o Knot.SphereTube.greatCircle := by
  have hu : Knot.unknot = Knot.unlink 1 := by
    refine Knot.Link.ext fun i t => ?_
    fin_cases i
    exact (congrFun Knot.unlinkCurve_zero t).symm
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere, hu]
  exact isDiagramOfSphere_unlink_of_loops_eq P o hP hl

end Diagram.PD

namespace Diagram

/-- The writhe of the diagram of the unknot with one positive crossing is `1`. -/
theorem writhe_kinkCode_zero : (kinkCode 0).writhe (kinkOrientation 0) = 1 := by
  unfold PD.writhe
  rw [Fintype.sum_eq_single (0 : Fin 1) fun c hc => absurd (Subsingleton.elim c 0) hc]
  exact sign_kinkCode 0

/-- The diagram with one positive crossing is a diagram of the great circle of the 3-sphere. -/
theorem isDiagramOfSphere_kinkCode_zero :
    (kinkCode 0).IsDiagramOfSphere (kinkOrientation 0) Knot.SphereTube.greatCircle := by
  have hu : Knot.unknot = Knot.unlink 1 := by
    refine Knot.Link.ext fun i t => ?_
    fin_cases i
    exact (congrFun Knot.unlinkCurve_zero t).symm
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere, hu]
  exact ⟨Knot.unlink (0 + 1), Knot.Link.IsotopicB.refl _, kinkedUnlinkDiagram 0, presents_kinkCode 0,
    kinkedUnlinkDiagram_isDiagramOf 0⟩

end Diagram

/-! ### The standard code of the Hopf link -/

namespace LinkPoly.HomflyExample

open Diagram

set_option maxRecDepth 100000 in
/-- The standard code of the Hopf link has two components, the one through the dart `0` of the
first crossing and the one through its dart `1`. -/
theorem hopf_component :
    hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ≠ hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) ∧
      ∀ c : hopf.Component, c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ∨
        c = hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by
  decide

set_option maxRecDepth 100000 in
/-- The states of the standard code of the Hopf link, and of its two cables with one component
removed, which are circles without crossings. -/
theorem stateProfile_hopf :
    LinkPoly.stateProfile hopf = {(0, 2), (1, 1), (1, 1), (2, 2)} ∧
      (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0).numCrossings = 0 ∧
      LinkPoly.stateProfile (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0) = {(0, 1)} ∧
      (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1).numCrossings = 0 ∧
      LinkPoly.stateProfile (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1) = {(0, 1)} := by
  decide

end LinkPoly.HomflyExample

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The Kauffman state sum of the standard code of the Hopf link is
`(-A ^ 2 - A ^ (-2)) (-A ^ 4 - A ^ (-4))`. -/
theorem bracketAt_hopf (A : Rˣ) :
    bracketAt A HomflyExample.hopf = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) := by
  have hxy : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  rw [bracketAt_eq_sum_stateProfile, HomflyExample.stateProfile_hopf.1]
  have hn2 : HomflyExample.hopf.numCrossings = 2 := rfl
  rw [hn2]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  linear_combination (-2 * (A : R) * ((A⁻¹ : Rˣ) : R) *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) * hxy

/-- The multi-bracket of the standard code of the Hopf link with its two components `a`, through
the dart `0` of the first crossing, and `b` coloured by `x + y z`:
`x_a x_b + (y_a x_b + x_a y_b) δ + y_a y_b δ (-A ^ 4 - A ^ (-4))` with the value
`δ = -A ^ 2 - A ^ (-2)` of a circle. -/
theorem multiBracketAt_hopf_linear [Nontrivial R] (A : Rˣ)
    (x y : HomflyExample.hopf.Component → R) :
    multiBracketAt A HomflyExample.hopf (fun c => C (x c) + C (y c) * X) =
      x (HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
          x (HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) +
        (y (HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
            x (HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) +
          x (HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
            y (HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))) *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) +
        y (HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
          y (HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) *
          ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4)) := by
  obtain ⟨hXY, hall⟩ := HomflyExample.hopf_component
  obtain ⟨-, hc1, hP1, hc2, hP2⟩ := HomflyExample.stateProfile_hopf
  have b1 : bracketAt A (HomflyExample.hopf.cable fun c =>
      if c = HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0) =
        -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [bracketAt_eq_sum_stateProfile, hP1, hc1]
    simp
  have b2 : bracketAt A (HomflyExample.hopf.cable fun c =>
      if c = HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1) =
        -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [bracketAt_eq_sum_stateProfile, hP2, hc2]
    simp
  rw [multiBracketAt_linear_of_two A HomflyExample.hopf hXY hall x y, b1, b2, bracketAt_hopf]
  ring

end LinkPoly

namespace WRT

variable {R : Type*} [CommRing R]

/-- The colour `∑_{i < 2} ⟨e_i⟩ μ_i^k e_i`, the Kirby colour of level `3` with `k` full twists:
`1 + δ μ_1^k z` with the value `δ = -A ^ 2 - A ^ (-2)` of a circle. -/
theorem twistedColor_range_two (A : Rˣ) (k : ℤ) :
    twistedColor A (Finset.range 2) k =
      C (1 : R) + C ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
        ((twistFactor A 1 ^ k : Rˣ) : R)) * X := by
  unfold twistedColor
  rw [Finset.sum_range_succ, Finset.sum_range_one, neg_sq_sub_inv_sq, twistFactor_zero]
  simp

end WRT
