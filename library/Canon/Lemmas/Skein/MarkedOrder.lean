/-
The product of isotopy classes of links of a marked surface is not commutative: two bands ending
over the same marked point.  Changes of height are isotopies; the stack of two links as the
union of copies in the two halves of `F × (0, 1)`.
-/
import Canon.Skein.MarkedLinkMonoid
import Canon.Lemmas.Skein.HalfTwistBand
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Two bands over one marked point do not commute

In the closed half-plane with the three marked points `(0, -3/4)`, `(0, -3/2)` and `(0, 1)` the
semicircular bands of scales `1` and `3/2` are links of the marked surface which both end over
`(0, 1)`.  The order in which the two bands arrive there, read off the set of points of a link
by `Skein.HalfPlaneBand.ArrivesBelow`, is the same for isotopic links, hence for links with the
same isotopy class.  Stacking the two bands in the two possible orders gives the two orders, so
the two products of their classes are different.

* `Skein.MarkedLink.IsotopicB.arrivesBelow_iff`, `Skein.MarkedLinkClass.arrivesBelow_iff_of_mk_eq`:
  the order of arrival is an invariant of the isotopy class.
* `Skein.MarkedLinkClass.mk_mul_mk_ne_of_arcBand`: the classes of the two bands do not commute.

Apart from the order over a marked point, the heights of a link do not matter:

* `Skein.MarkedLink.isotopic_prodMap_id`: a link is isotopic to its image under a change of
  heights with positive derivative.
* `Skein.MarkedLink.exists_isotopic_stack_halves`: the stack of two links is isotopic to the
  union of a copy of the first in `F × (0, 1/2)` and a copy of the second in `F × (1/2, 1)`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open HalfPlaneBand

/-- Isotopic links of the half-plane with the three marked points have their two pieces
arriving at the marked point `(0, 1)` in the same order. -/
theorem MarkedLink.IsotopicB.arrivesBelow_iff {L L' : MarkedLink (𝓡∂ 2) markedThree}
    (h : L.IsotopicB L') : ArrivesBelow L.1 ↔ ArrivesBelow L'.1 := by
  obtain ⟨n, m, c, a, hsm, hu, h0, h1⟩ := h
  rw [h0, h1]
  exact arrivesBelow_iff_of_deformation hsm (fun u hu' => (hu u hu').1)
    (fun u hu' => (hu u hu').2.1) fun u hu' => (hu u hu').2.2.1

/-- Links of the half-plane with the three marked points which have the same isotopy class have
their two pieces arriving at the marked point `(0, 1)` in the same order. -/
theorem MarkedLinkClass.arrivesBelow_iff_of_mk_eq {L L' : MarkedLink (𝓡∂ 2) markedThree}
    (h : MarkedLinkClass.mk L = MarkedLinkClass.mk L') : ArrivesBelow L.1 ↔ ArrivesBelow L'.1 :=
  iff_of_eq (congrArg (Quot.lift (fun x : MarkedLink (𝓡∂ 2) markedThree => ArrivesBelow x.1)
    fun _ _ hxy => propext hxy.arrivesBelow_iff) h)

/-- The semicircular band of scale `1` at a constant height is a link of the half-plane with
the three marked points: it joins `(0, -3/4)` to `(0, 1)`. -/
theorem isMarkedLink_arcBand_one_markedThree (z : ℝ) :
    IsMarkedLink (𝓡∂ 2) markedThree ((arcBand 1 fun _ => z) '' bandRect) :=
  ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun _ => z,
    ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_one_end_markedThree _ ht,
      fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-- The semicircular band of scale `3/2` at a constant height is a link of the half-plane with
the three marked points: it joins `(0, -3/2)` to `(0, 1)`. -/
theorem isMarkedLink_arcBand_three_halves_markedThree (z : ℝ) :
    IsMarkedLink (𝓡∂ 2) markedThree ((arcBand (3 / 2) fun _ => z) '' bandRect) :=
  ⟨0, 1, Fin.elim0, fun _ => arcBand (3 / 2) fun _ => z,
    ⟨isBandSystem_arcBand (by norm_num) contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_three_halves_end_markedThree _ ht,
      fun _ => exists_flat_deformation_arcBand (by norm_num) contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-- The classes of the semicircular bands of scales `1` and `3/2`, which end over the same
marked point `(0, 1)`, do not commute: the stack of the first above the second and the stack of
the second above the first have different isotopy classes. -/
theorem MarkedLinkClass.mk_mul_mk_ne_of_arcBand {z₁ z₂ : ℝ}
    (L₁ L₂ : MarkedLink (𝓡∂ 2) markedThree) (h₁ : L₁.1 = (arcBand 1 fun _ => z₁) '' bandRect)
    (h₂ : L₂.1 = (arcBand (3 / 2) fun _ => z₂) '' bandRect) :
    MarkedLinkClass.mk L₁ * MarkedLinkClass.mk L₂ ≠
      MarkedLinkClass.mk L₂ * MarkedLinkClass.mk L₁ := by
  intro heq
  have e12 : (L₂.stack L₁).1 = (arcBand 1 fun _ => Real.exp z₁) '' bandRect ∪
      (arcBand (3 / 2) fun _ => -Real.exp (-z₂)) '' bandRect := by
    show Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down '' L₂.1 = _
    rw [h₁, h₂, image_image, image_image]
    rfl
  have e21 : (L₁.stack L₂).1 = (arcBand 1 fun _ => -Real.exp (-z₁)) '' bandRect ∪
      (arcBand (3 / 2) fun _ => Real.exp z₂) '' bandRect := by
    show Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1 = _
    rw [h₁, h₂, image_image, image_image, union_comm]
    rfl
  have key := MarkedLinkClass.arrivesBelow_iff_of_mk_eq
    (show MarkedLinkClass.mk (L₂.stack L₁) = MarkedLinkClass.mk (L₁.stack L₂) from heq.symm)
  rw [e12, e21, arrivesBelow_two_arcs_iff, arrivesBelow_two_arcs_iff] at key
  have h1 := Real.exp_pos z₁
  have h2 := Real.exp_pos (-z₂)
  have h3 := Real.exp_pos (-z₁)
  have h4 := Real.exp_pos z₂
  linarith [key.2 (by linarith)]

/-! ### Only the order of the heights matters -/

section HeightChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- A link of a marked surface and its image under a change of heights with positive derivative
are isotopic: the heights are moved along the segments from `t` to `k t`. -/
theorem MarkedLink.isotopic_prodMap_id (L : MarkedLink I B) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hd : ∀ t, 0 < deriv k t) :
    L.IsotopicB (⟨Prod.map id k '' L.1, L.2.prodMap_id hk hd⟩ : MarkedLink I B) := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * q.2 + q.1 * k q.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hk.comp contDiff_snd))
  have hsm := TangleStack.isSmoothBandDeformation_push
    (TangleStack.isSmoothBandDeformation_const hP.1)
    (Hf := fun u t => (1 - u) * t + u * k t) hH
  refine ⟨n, m, _, _, hsm, fun u hu => ?_, ?_, ?_⟩
  · have hku : ContDiff ℝ ∞ fun t => (1 - u) * t + u * k t :=
      (contDiff_const.mul contDiff_id).add (contDiff_const.mul hk)
    refine hP.prodMap_id hku fun t => ?_
    have hder : HasDerivAt (fun t => (1 - u) * t + u * k t) ((1 - u) * 1 + u * deriv k t) t :=
      ((hasDerivAt_id t).const_mul (1 - u)).add
        (((hk.differentiable (by simp)) t).hasDerivAt.const_mul u)
    rw [hder.deriv]
    rcases hu.2.eq_or_lt with h1 | h1
    · rw [h1]
      simpa using hd t
    · have := mul_nonneg hu.1 (hd t).le
      linarith
  · have e0 : (fun t : ℝ => (1 - (0 : ℝ)) * t + 0 * k t) = id := by
      funext t
      simp
    rw [hL]
    show bandSystemSet c a = bandSystemSet
      (fun i => Prod.map id (fun t : ℝ => (1 - (0 : ℝ)) * t + 0 * k t) ∘ c i)
      (fun j => Prod.map id (fun t : ℝ => (1 - (0 : ℝ)) * t + 0 * k t) ∘ a j)
    rw [TangleStack.bandSystemSet_comp, e0, Prod.map_id, image_id]
  · have e1 : (fun t : ℝ => (1 - (1 : ℝ)) * t + 1 * k t) = k := by
      funext t
      simp
    show Prod.map id k '' L.1 = bandSystemSet
      (fun i => Prod.map id (fun t : ℝ => (1 - (1 : ℝ)) * t + 1 * k t) ∘ c i)
      (fun j => Prod.map id (fun t : ℝ => (1 - (1 : ℝ)) * t + 1 * k t) ∘ a j)
    rw [TangleStack.bandSystemSet_comp, e1, hL]

/-- The stack of two links of a marked surface is isotopic to a link which is the union of a
copy of the first in `F × (0, 1/2)` and a copy of the second in `F × (1/2, 1)`, each copy being
the image of the link under an increasing change of heights. -/
theorem MarkedLink.exists_isotopic_stack_halves (L₁ L₂ : MarkedLink I B) :
    ∃ (L : MarkedLink I B) (k₁ k₂ : ℝ → ℝ), (L₁.stack L₂).IsotopicB L ∧
      L.1 = Prod.map id k₁ '' L₁.1 ∪ Prod.map id k₂ '' L₂.1 ∧ StrictMono k₁ ∧ StrictMono k₂ ∧
      (∀ t, k₁ t ∈ Ioo (0 : ℝ) (1 / 2)) ∧ ∀ t, k₂ t ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hk : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hd : ∀ t, 0 < deriv Real.sigmoid t := fun t => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  have h0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
  refine ⟨_, fun t => Real.sigmoid (-Real.exp (-t)), fun t => Real.sigmoid (Real.exp t),
    (L₁.stack L₂).isotopic_prodMap_id hk hd, ?_,
    Real.sigmoid_strictMono.comp fun a b h => neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg h)),
    Real.sigmoid_strictMono.comp Real.exp_strictMono,
    fun t => ⟨Real.sigmoid_pos _, ?_⟩, fun t => ⟨?_, Real.sigmoid_lt_one _⟩⟩
  · show Prod.map id Real.sigmoid '' (Prod.map id Height.up '' L₂.1 ∪
      Prod.map id Height.down '' L₁.1) = _
    rw [image_union, image_image, image_image, union_comm]
    rfl
  · rw [← h0]
    exact Real.sigmoid_lt (neg_lt_zero.2 (Real.exp_pos _))
  · rw [← h0]
    exact Real.sigmoid_lt (Real.exp_pos t)

end HeightChange

end Skein
