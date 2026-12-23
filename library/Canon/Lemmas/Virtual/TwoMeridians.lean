/-
Two parallel circles over a circle in the thickened torus, run in the same direction or in
opposite directions.  Support for the tests on links in thickened surfaces.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Virtual.Pairs

/-!
# Two parallel meridians over the longitude of the thickened torus

* `Virtual.Witnesses.twoMeridiansLink`, `Virtual.Witnesses.twoMeridiansPair`: the link in the
  thickened torus `Circle × Circle × [0, 1]` with the three components

  * `t ↦ ((1, e^{it}), 1/3)`, the longitude at level one third,
  * `t ↦ ((e^{it}, 1), 2/3)`, the meridian at level two thirds,
  * `t ↦ ((e^{it}, -1), 2/3)`, the parallel circle through `(1, -1)` at level two thirds,

  numbered `0`, `1`, `2`: two parallel circles, run in the same direction, pass over the
  longitude.
* `Virtual.Witnesses.twoMeridiansReversedLink`, `Virtual.Witnesses.twoMeridiansPairReversed`: the
  same link with the last circle run backwards, `t ↦ ((e^{-it}, -1), 2/3)`.  It is the first link
  with its last component reversed (`Virtual.Witnesses.twoMeridiansReversedLink_eq_reorient`),
  so the two links have the same image (`Virtual.Witnesses.carrier_twoMeridiansPairReversed`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual

namespace Witnesses

/-- The points `1` and `-1` of the circle are different. -/
theorem circle_one_ne_neg_one : (1 : Circle) ≠ -1 := by
  intro h
  have h1 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h
  rw [Circle.coe_neg, Circle.coe_one] at h1
  norm_num at h1

/-! ### Two parallel circles run in the same direction -/

/-- The shadows of the three components: the longitude, the meridian, and the circle parallel to
the meridian through the point `(1, -1)`. -/
def twoMeridiansShadow (i : Fin 3) : ℝ → Circle × Circle :=
  if i = 0 then torusLongitude else if i = 1 then meridianAt 1 else meridianAt (-1)

/-- The levels of the three components: one third for the longitude, two thirds for the two
parallel circles. -/
def twoMeridiansLevel (i : Fin 3) : unitInterval := if i = 0 then third else twoThirds

/-- The link with three components in the thickened torus: the longitude at level one third, and
the meridian and the parallel circle through `(1, -1)` at level two thirds, all three run in the
direction of `t ↦ e^{it}`. -/
def twoMeridiansLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 3 :=
  shadowLink twoMeridiansShadow (fun i _ => twoMeridiansLevel i)
    (fun i => by
      fin_cases i
      exacts [contMDiff_torusLongitude, contMDiff_meridianAt _, contMDiff_meridianAt _])
    (fun _ => contMDiff_const)
    (fun i => by
      fin_cases i
      exacts [periodic_torusLongitude, periodic_meridianAt _, periodic_meridianAt _])
    (fun _ _ => rfl)
    (fun i t => by
      fin_cases i
      exacts [Or.inl (mfderiv_torusLongitude_ne_zero t), Or.inl (mfderiv_meridianAt_ne_zero _ t),
        Or.inl (mfderiv_meridianAt_ne_zero _ t)])
    (fun i j s t h hh => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, torusLongitude_inj h⟩
      · exact absurd hh third_ne_twoThirds
      · exact absurd hh third_ne_twoThirds
      · exact absurd hh.symm third_ne_twoThirds
      · exact ⟨rfl, circleExp_inj (congrArg Prod.fst h)⟩
      · exact absurd (congrArg Prod.snd h) circle_one_ne_neg_one
      · exact absurd hh.symm third_ne_twoThirds
      · exact absurd (congrArg Prod.snd h).symm circle_one_ne_neg_one
      · exact ⟨rfl, circleExp_inj (congrArg Prod.fst h)⟩)

/-- The link lies in the interior of the thickened torus. -/
theorem twoMeridiansLink_mem_interior (i : Fin 3) (t : ℝ) :
    0 < ((twoMeridiansLink i t).2 : ℝ) ∧ ((twoMeridiansLink i t).2 : ℝ) < 1 := by
  fin_cases i
  exacts [third_mem_Ioo, twoThirds_mem_Ioo, twoThirds_mem_Ioo]

/-- Two parallel circles over the longitude, in the thickened torus: the pair of the thickened
torus and the link `Virtual.Witnesses.twoMeridiansLink`. -/
def twoMeridiansPair : SurfaceLink := torusPair twoMeridiansLink twoMeridiansLink_mem_interior

/-- The component `0` of `Virtual.Witnesses.twoMeridiansPair` is the longitude at level one
third. -/
theorem twoMeridiansPair_link_zero (t : ℝ) :
    twoMeridiansPair.link (0 : Fin 3) t = ((1, Circle.exp t), third) := rfl

/-- The component `1` of `Virtual.Witnesses.twoMeridiansPair` is the meridian at level two
thirds. -/
theorem twoMeridiansPair_link_one (t : ℝ) :
    twoMeridiansPair.link (1 : Fin 3) t = ((Circle.exp t, 1), twoThirds) := rfl

/-- The component `2` of `Virtual.Witnesses.twoMeridiansPair` is the circle parallel to the meridian
through `(1, -1)`, at level two thirds. -/
theorem twoMeridiansPair_link_two (t : ℝ) :
    twoMeridiansPair.link (2 : Fin 3) t = ((Circle.exp t, -1), twoThirds) := rfl

/-! ### The same circles, the last one run backwards -/

/-- The shadows of the three components, the last one run backwards: the longitude, the meridian,
and the circle parallel to the meridian through the point `(1, -1)` in the direction of
`t ↦ e^{-it}`. -/
def twoMeridiansReversedShadow (i : Fin 3) : ℝ → Circle × Circle :=
  if i = 0 then torusLongitude else if i = 1 then meridianAt 1 else fun t => meridianAt (-1) (-t)

/-- The circle parallel to the meridian through `(1, c)`, run backwards, has period `2π`. -/
theorem periodic_meridianAt_neg (c : Circle) :
    Function.Periodic (fun t => meridianAt c (-t)) (2 * Real.pi) := by
  intro t
  show meridianAt c (-(t + 2 * Real.pi)) = meridianAt c (-t)
  rw [neg_add, ← sub_eq_add_neg]
  exact (periodic_meridianAt c).sub_eq (-t)

/-- The link with three components in the thickened torus: the longitude at level one third and
the meridian at level two thirds, run in the direction of `t ↦ e^{it}`, and the parallel circle
through `(1, -1)` at level two thirds, run in the direction of `t ↦ e^{-it}`. -/
def twoMeridiansReversedLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 3 :=
  shadowLink twoMeridiansReversedShadow (fun i _ => twoMeridiansLevel i)
    (fun i => by
      fin_cases i
      exacts [contMDiff_torusLongitude, contMDiff_meridianAt _,
        (contMDiff_meridianAt _).comp (Knot.Link.contMDiff_flip true)])
    (fun _ => contMDiff_const)
    (fun i => by
      fin_cases i
      exacts [periodic_torusLongitude, periodic_meridianAt _, periodic_meridianAt_neg _])
    (fun _ _ => rfl)
    (fun i t => by
      fin_cases i
      exacts [Or.inl (mfderiv_torusLongitude_ne_zero t), Or.inl (mfderiv_meridianAt_ne_zero _ t),
        Or.inl (Knot.Link.mfderiv_comp_flip (contMDiff_meridianAt _) true t
          (mfderiv_meridianAt_ne_zero _ _))])
    (fun i j s t h hh => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, torusLongitude_inj h⟩
      · exact absurd hh third_ne_twoThirds
      · exact absurd hh third_ne_twoThirds
      · exact absurd hh.symm third_ne_twoThirds
      · exact ⟨rfl, circleExp_inj (congrArg Prod.fst h)⟩
      · exact absurd (congrArg Prod.snd h) circle_one_ne_neg_one
      · exact absurd hh.symm third_ne_twoThirds
      · exact absurd (congrArg Prod.snd h).symm circle_one_ne_neg_one
      · obtain ⟨k, hk⟩ := circleExp_inj (congrArg Prod.fst h)
        exact ⟨rfl, -k, by push_cast; linarith⟩)

/-- The second link is the first one with its last component reversed. -/
theorem twoMeridiansReversedLink_eq_reorient :
    twoMeridiansReversedLink = twoMeridiansLink.reorient fun i => decide (i = 2) := by
  refine Knot.Link.ext fun i t => ?_
  fin_cases i <;> rfl

/-- The link lies in the interior of the thickened torus. -/
theorem twoMeridiansReversedLink_mem_interior (i : Fin 3) (t : ℝ) :
    0 < ((twoMeridiansReversedLink i t).2 : ℝ) ∧ ((twoMeridiansReversedLink i t).2 : ℝ) < 1 := by
  fin_cases i
  exacts [third_mem_Ioo, twoThirds_mem_Ioo, twoThirds_mem_Ioo]

/-- Two parallel circles over the longitude, run in opposite directions, in the thickened torus:
the pair of the thickened torus and the link `Virtual.Witnesses.twoMeridiansReversedLink`. -/
def twoMeridiansPairReversed : SurfaceLink :=
  torusPair twoMeridiansReversedLink twoMeridiansReversedLink_mem_interior

/-- The component `0` of `Virtual.Witnesses.twoMeridiansPairReversed` is the longitude at level one
third. -/
theorem twoMeridiansPairReversed_link_zero (t : ℝ) :
    twoMeridiansPairReversed.link (0 : Fin 3) t = ((1, Circle.exp t), third) := rfl

/-- The component `1` of `Virtual.Witnesses.twoMeridiansPairReversed` is the meridian at level two
thirds. -/
theorem twoMeridiansPairReversed_link_one (t : ℝ) :
    twoMeridiansPairReversed.link (1 : Fin 3) t = ((Circle.exp t, 1), twoThirds) := rfl

/-- The component `2` of `Virtual.Witnesses.twoMeridiansPairReversed` is the circle parallel to the
meridian through `(1, -1)`, at level two thirds, run backwards. -/
theorem twoMeridiansPairReversed_link_two (t : ℝ) :
    twoMeridiansPairReversed.link (2 : Fin 3) t = ((Circle.exp (-t), -1), twoThirds) := rfl

/-- The links of the two pairs have the same image. -/
theorem carrier_twoMeridiansPairReversed :
    twoMeridiansPairReversed.link.carrier = twoMeridiansPair.link.carrier := by
  show twoMeridiansReversedLink.carrier = twoMeridiansLink.carrier
  rw [twoMeridiansReversedLink_eq_reorient, Knot.Link.carrier_reorient]

end Witnesses

end Virtual
