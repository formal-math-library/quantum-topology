/-
Meridian discs of the round annulus of the cube.
-/
import Canon.RibbonGraph.Meridian
import Canon.Lemmas.RibbonGraph.RoundAnnulus

/-!
# Meridian discs of the round annulus

* `RibbonGraphB.Diagram.isMeridianDisc_roundAnnulus`: an explicit meridian disc of the diagram
  `RibbonGraphB.Diagram.roundAnnulus X d`, the vertical disc of radius `1/8` centred at the point
  `(1/4, 1/2, 1/2)` of the circle, with the orientation that the direction `d` of the annulus
  requires.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- A meridian disc of the round annulus: the vertical disc of radius `1/8` centred at the point
`(1/4, 1/2, 1/2)` of the circle, in the plane through the axis of the circle, oriented by
`(1/8, 0, 0)` and `(0, 0, 1/8)` when the annulus is directed as its parametrization and by
`(1/8, 0, 0)` and `(0, 0, -1/8)` when it is directed against it. -/
theorem isMeridianDisc_roundAnnulus (X : C) (d : Bool)
    (ρ : Fin (roundAnnulus X d).graph.ribbons) :
    (roundAnnulus X d).IsMeridianDisc ρ (1 / 4, 1 / 2, 1 / 2) (1 / 8, 0, 0)
      (0, 0, outward d * (1 / 8)) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, roundStrand_half.symm, ?_, ?_⟩
  · intro x y hxy hmem
    rw [roundAnnulus_support] at hmem
    refine roundDisc_inter ?_ hxy hmem
    cases d <;> simp [outward]
  · exact det3_roundDisc_outward_pos d

end Diagram

end RibbonGraphB
