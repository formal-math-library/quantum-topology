import Canon.Models.CableModels
import Canon.Models.TrefoilBand
import Canon.Topology.Knot.ColoredJones.KauffmanBracket.BracketValue

noncomputable section

namespace TrefoilBandTie

open Set unitInterval Real TrefoilBandModel

/-- The right-handed trefoil diagram of the cable models runs along the `(2,3)` torus curve
`torFun (-1)`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem posTrefoil_toFun (i : Fin CableModels.posTrefoil.n) (t : ℝ) :
    CableModels.posTrefoil.toFun i t = Khovanov.PlaneDiagram.CableModelsLift.torFun (-1) t :=
  rfl

/-- The velocity of the projected right-handed trefoil diagram is that of `torFun (-1)`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem posTrefoil_velocity (i : Fin CableModels.posTrefoil.n) (t : ℝ) :
    CableModels.posTrefoil.velocity i t =
      deriv (fun t => (Khovanov.PlaneDiagram.CableModelsLift.torFun (-1) t).1) t :=
  rfl

/-- The core of the framed trefoil at the angle `2πt` is the point `torFun (-1) t` of the
right-handed trefoil diagram, read in `ℝ³`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem trefoilBand_core (k : trefoilBand.ι) (t : ℝ) :
    trefoilBand.core k (Circle.exp (2 * π * t)) =
      ((Khovanov.PlaneDiagram.CableModelsLift.torFun (-1) t).1.1,
        (Khovanov.PlaneDiagram.CableModelsLift.torFun (-1) t).1.2,
        (Khovanov.PlaneDiagram.CableModelsLift.torFun (-1) t).2) := by
  show bandPoint (-1) (Circle.exp (2 * π * t), (⟨1 / 2, by norm_num, by norm_num⟩ : I),
    (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = _
  rw [bandPoint_exp]
  simp only [TrefoilBandModel.width, TrefoilBandModel.lift,
    Khovanov.PlaneDiagram.CableModelsLift.torFun]
  ext <;> simp only <;> ring

/-- The core of the mirrored band at the angle `2πt` is the point `torFun 1 t` (the left-handed
trefoil's heights), read in `ℝ³`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem trefoilBandMirror_core (k : trefoilBandMirror.ι) (t : ℝ) :
    trefoilBandMirror.core k (Circle.exp (2 * π * t)) =
      ((Khovanov.PlaneDiagram.CableModelsLift.torFun 1 t).1.1,
        (Khovanov.PlaneDiagram.CableModelsLift.torFun 1 t).1.2,
        (Khovanov.PlaneDiagram.CableModelsLift.torFun 1 t).2) := by
  show bandPoint 1 (Circle.exp (2 * π * t), (⟨1 / 2, by norm_num, by norm_num⟩ : I),
    (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = _
  rw [bandPoint_exp]
  simp only [TrefoilBandModel.width, TrefoilBandModel.lift,
    Khovanov.PlaneDiagram.CableModelsLift.torFun]
  ext <;> simp only <;> ring

/-- The framing annulus of the framed trefoil is a blackboard band of the right-handed trefoil
diagram `CableModels.posTrefoil`: its core runs along the diagram at the diagram's heights, and
each fibre lies on the horizontal normal line of the projected curve (at `μ = β/(2π)` times
`(-v₂, v₁)`, `β` the band coordinate).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem trefoilBand_isBlackboardRibbon :
    trefoilBand.IsBlackboardRibbon CableModels.posTrefoil := by
  refine ⟨Equiv.refl _, fun k t => ⟨trefoilBand_core k t, fun s =>
    ⟨width (FramedLink.band s) / (2 * π), ?_⟩⟩⟩
  show bandPoint (-1) (Circle.exp (2 * π * t), FramedLink.band s,
    (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = _
  rw [bandPoint_exp, posTrefoil_velocity, Khovanov.PlaneDiagram.CableModelsLift.torFun_velocity]
  simp only [posTrefoil_toFun, Khovanov.PlaneDiagram.CableModelsLift.torFun]
  have hπ : π ≠ 0 := pi_ne_zero
  simp only [TrefoilBandModel.lift]
  ext <;> simp only <;> field_simp <;> ring

/-- `CableModels.posTrefoil` is a diagram of the framed trefoil with the blackboard framing (the
isotopy is the identity).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem trefoilBand_isBlackboardLinkOf :
    trefoilBand.IsBlackboardLinkOf CableModels.posTrefoil :=
  ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    image_id _⟩, trefoilBand_isBlackboardRibbon⟩

/-- The cable of a framed link by one copy of each component has the ribbon of the link
(`parallelCopy 1 0` is the identity).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem cable_one_ribbon (L : FramedLink (ℝ × ℝ × ℝ)) :
    (L.cable fun _ => 1).ribbon = L.ribbon := by
  ext x
  constructor
  · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨k, θ, s, ?_⟩
    change _ = L.toFun k (FramedLink.parallelCopy 1 0 _)
    congr 1
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    change _ = (((1 : ℕ) : ℝ) - 1 + 2 * ((0 : ℕ) : ℝ) + _) / (4 * ((1 : ℕ) : ℝ) - 3)
    norm_num
  · rintro ⟨k, θ, s, rfl⟩
    refine ⟨⟨k, 0⟩, θ, s, ?_⟩
    change L.toFun k (FramedLink.parallelCopy 1 0 _) = _
    congr 1
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    change (((1 : ℕ) : ℝ) - 1 + 2 * ((0 : ℕ) : ℝ) + _) / (4 * ((1 : ℕ) : ℝ) - 3) = _
    norm_num

/-- The cable of the framed trefoil by one copy has the bracket value `A⁷ + A³ + A⁻¹ - A⁻⁹`, with
no hypothesis: it is tied to the right-handed trefoil diagram through the framed trefoil itself.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem trefoilBand_cable_one_isBracketValue :
    (trefoilBand.cable fun _ => 1).IsBracketValue
      (LaurentPolynomial.T 7 + LaurentPolynomial.T 3 + LaurentPolynomial.T (-1) -
        LaurentPolynomial.T (-9)) := by
  obtain ⟨L', ⟨φ, hφ, himg⟩, hL'⟩ := trefoilBand_isBlackboardLinkOf
  exact ⟨_, ⟨L', ⟨φ, hφ, by rw [cable_one_ribbon, himg]⟩, hL'⟩,
    CableModels.posTrefoil_kauffmanBracket⟩

/-- The right-handed trefoil diagram that the framed trefoil is tied to has crossings: its finite
set of crossings is not empty (it has three).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem posTrefoil_crossingFinset_nonempty : CableModels.posTrefoil.crossingFinset.Nonempty :=
  Finset.card_pos.1 (by
    rw [show CableModels.posTrefoil = Khovanov.PlaneDiagram.CableModelsLift.posTrefoil from rfl,
      Khovanov.PlaneDiagram.CableModelsLift.posTrefoil_card]
    norm_num)

end TrefoilBandTie
