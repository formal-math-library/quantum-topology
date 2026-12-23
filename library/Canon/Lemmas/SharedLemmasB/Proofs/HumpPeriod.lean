import Canon.Bridge.Proofs.Kontsevich.Integral

/-!
# The hump of period one and the hump of period `2π`

The hump is an unknot in a vertical plane whose height has two maxima and two minima. The library
has it with period `2π` (`Kontsevich.hump`) and, inside proofs, with period one
(`Canon.Kontsevich.hump`). The second curve is the first one, run through in unit time and raised
by one half: `SharedLemmasB.HumpPeriod.hump_curve`. So the two are isotopic, by vertical translations:
`SharedLemmasB.HumpPeriod.type_hump`.
-/

open scoped Manifold
open Real

namespace SharedLemmasB.HumpPeriod

/-- The hump of period one runs through the hump in unit time, one half higher. -/
theorem hump_curve (s : ℝ) :
    Canon.Kontsevich.hump.curve s =
      Kontsevich.hump 0 (2 * π * s) + (1 / 2 : ℝ) • EuclideanSpace.single 2 1 := by
  show Canon.Kontsevich.humpCurve s =
    Kontsevich.humpCurve (2 * π * s) + (1 / 2 : ℝ) • EuclideanSpace.single 2 1
  ext j
  fin_cases j <;> simp [Kontsevich.humpCurve, Canon.Kontsevich.humpCurve, Kontsevich.humpHeight]

/-- The hump of period one is the form of period one of the hump raised by one half. -/
theorem toPeriodOneKnot_raisedHump :
    (Kontsevich.raisedHump (1 / 2)).toPeriodOneKnot = Canon.Kontsevich.hump := by
  have h : (fun (i : Fin 1) s => Kontsevich.raisedHump (1 / 2) i (2 * π * s)) =
      fun _ => Canon.Kontsevich.humpCurve := by
    funext i s
    exact (hump_curve s).symm
  refine Subtype.ext ?_
  simp only [Knot.Link.toPeriodOneKnot, Knot.Link.toPeriodOne, Canon.Kontsevich.hump,
    Canon.Kontsevich.humpLink]
  congr 1

/-- **The two humps are isotopic.** -/
theorem type_hump : Kontsevich.hump.toPeriodOneKnot.type = Canon.Kontsevich.hump.type := by
  rw [← toPeriodOneKnot_raisedHump, Knot.Link.type_toPeriodOneKnot_eq_iff]
  exact (Kontsevich.isotopicB_raisedHump _).symm

end SharedLemmasB.HumpPeriod
