/-
The coloured unit square whose black boundary consists of the left and the right edge.
-/
import Canon.Lemmas.Bordism.ColouredUnitSquare

/-!
# The coloured unit square with the faces exchanged

The unit square as an open-closed cobordism whose black boundary is `{s = 0} ∪ {s = 1}` and
whose coloured boundary is `{t = 0} ∪ {t = 1}`.

* `ColouredUnitSquare.squareT`: the square with the faces exchanged and two colours.
-/

noncomputable section

namespace ColouredUnitSquare

open Set Topology Manifold SquareTwoBordism ChartedSpace

/-- The unit square as a `⟨2⟩`-manifold with the faces `∂₀ = {s = 0} ∪ {s = 1}` and
`∂₁ = {t = 0} ∪ {t = 1}`: the two faces of `SquareTwoBordism.janichStructure`, exchanged. -/
def janichStructureT : JanichStructure (m := 2) Sq 2 :=
  JanichStructure.ofNotSubsetInter
    (face := ![face1, face0])
    (encard_connectedFaces := janichStructure.encard_connectedFaces)
    (isFace := fun i => by
      fin_cases i
      · exact janichStructure.isFace 1
      · exact janichStructure.isFace 0)
    (iUnion_face := by
      rw [← janichStructure.iUnion_face]
      ext x
      simp [Fin.exists_fin_two, janichStructure, face, or_comm])
    (not_subset_inter := fun i j hij F hF hsub => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact janichStructure.not_subset_inter 1 0 (by decide) F hF hsub
      · exact janichStructure.not_subset_inter 0 1 (by decide) F hF hsub
      · exact absurd rfl hij)

/-- On the coloured boundary `{t = 0} ∪ {t = 1}`, the side of a point: `true` on the lower edge
`{t = 0}`, `false` on the upper edge `{t = 1}`. -/
def sideT (p : janichStructureT.face 1) : Bool := decide ((tc p.1 : ℝ) < 1 / 2)

/-- A point of the coloured boundary has `t = 0` or `t = 1`. -/
theorem tc_eq_zero_or_one (p : janichStructureT.face 1) : tc p.1 = 0 ∨ tc p.1 = 1 := p.2

/-- The side map (`true` below, `false` above) is continuous. -/
theorem continuous_sideT : Continuous sideT := by
  have hs : Continuous fun p : janichStructureT.face 1 => (tc p.1 : ℝ) :=
    continuous_tc.comp continuous_subtype_val
  rw [continuous_discrete_rng]
  intro v
  have h1 : sideT ⁻¹' {true} = {p | (tc p.1 : ℝ) < 1 / 2} := by
    ext p
    simp [sideT]
  have h2 : sideT ⁻¹' {false} = {p | 1 / 2 < (tc p.1 : ℝ)} := by
    ext p
    simp only [sideT, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt,
      mem_ofPred_eq]
    rcases tc_eq_zero_or_one p with h | h <;> rw [h] <;> norm_num
  cases v
  · rw [h2]
    exact isOpen_lt continuous_const hs
  · rw [h1]
    exact isOpen_lt hs continuous_const

/-- The unit square as an `S`-coloured open-closed cobordism with black boundary
`∂₀ = {s = 0} ∪ {s = 1}` and coloured boundary `∂₁ = {t = 0} ∪ {t = 1}`, the standard
orientation, the colour `a` on the lower edge `{t = 0}` and the colour `b` on the upper edge
`{t = 1}`. -/
def squareT {S : Type} (a b : S) : OpenClosedCobordism.{0} S where
  carrier := Sq
  secondCountableTopology := inferInstanceAs (SecondCountableTopology (unitInterval × unitInterval))
  faces := janichStructureT
  compactSpace := inferInstanceAs (CompactSpace (unitInterval × unitInterval))
  orientation := orientation
  colouring c := if continuous_sideT.connectedComponentsLift c then a else b

end ColouredUnitSquare
