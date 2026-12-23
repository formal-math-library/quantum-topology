/-
The duals of the category of coloured ribbon diagrams over the square (Cooke, Excision of skein
categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.BraidedStructure
import Canon.Lemmas.RibbonGraph.CapCup
import Canon.Lemmas.RibbonGraph.ZigzagAlgebra
import Canon.Lemmas.RibbonGraph.ZigzagIsotopy

/-!
# The duals of ribbon diagrams over the square

The dual of an object of the category of coloured ribbon diagrams over the square has the same
points with the opposite directions. The unit of the duality is the cap of the object, the arcs
with both ends on the top face that join each point of the object to the same point of its
dual, and the counit is the cup, on the bottom face. The zigzag identities hold because the
zigzag of a cap and a cup in standard position is isotopic to a straight slide.

## Main definitions

* `RibbonGraphB.RibbonCat.rightRigidCategory`: the right duals of the monoidal structure of
  juxtaposition.
* `RibbonGraphB.RibbonCat.isCrossingTwist`: the monoidal structure of juxtaposition, the braided
  structure of crossings, these duals and the twist are the structure of the source.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace RibbonCat

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The first zigzag identity of the cap and the cup of an object. -/
theorem stackHom_capHom_cupHom (P : Boundary C) :
    stackHom k (tensorHom k (capHom k P) (idHom k P))
        (stackHom k (assocHom k P P.dual P) (tensorHom k (idHom k P) (cupHom k P))) =
      stackHom k (leftUnitorHom k P) (rightUnitorInvHom k P) := by
  obtain ⟨c, hc⟩ := P.exists_isPush
  obtain ⟨E, hE⟩ := exists_diagram_arcs true P hc Boundary.empty (P.tensor P.dual) rfl rfl
  obtain ⟨F, hF⟩ := exists_diagram_arcs false P hc (P.dual.tensor P) Boundary.empty rfl rfl
  rw [capHom_eq k P hc hE, cupHom_eq k P hc hF]
  refine stackHom_zigzag_of_standard k P P.dual E F fun T₁ T₂ S h₁ h₂ hS => ?_
  exact stackHom_toHom_zigzag k P hc hc T₁ T₂ S (by rw [h₁, hE]) (by rw [h₂, hF]) hS

/-- The second zigzag identity of the cap and the cup of an object. -/
theorem stackHom_capHom_cupHom' (P : Boundary C) :
    stackHom k (tensorHom k (idHom k P.dual) (capHom k P))
        (stackHom k (assocInvHom k P.dual P P.dual) (tensorHom k (cupHom k P) (idHom k P.dual))) =
      stackHom k (rightUnitorHom k P.dual) (leftUnitorInvHom k P.dual) := by
  obtain ⟨c, hc⟩ := P.exists_isPush
  obtain ⟨E, hE⟩ := exists_diagram_arcs true P hc Boundary.empty (P.tensor P.dual) rfl rfl
  obtain ⟨F, hF⟩ := exists_diagram_arcs false P hc (P.dual.tensor P) Boundary.empty rfl rfl
  rw [capHom_eq k P hc hE, cupHom_eq k P hc hF]
  refine stackHom_zigzag_of_standard' k P P.dual E F fun T₁ T₂ S h₁ h₂ hS => ?_
  exact stackHom_toHom_zigzag_dual k P hc hc T₁ T₂ S (by rw [h₁, hE]) (by rw [h₂, hF]) hS

variable (C)

/-- **The duals** of the category of coloured ribbon diagrams over the square with its monoidal
structure of juxtaposition: the right dual of an object has the same points with the opposite
directions, the unit of the duality is the cap of the object and the counit is its cup. -/
@[instance_reducible]
def rightRigidCategory : @RightRigidCategory (RibbonCat k C) _ (monoidalCategory k C) :=
  letI := monoidalCategory k C
  { rightDual := fun P =>
      { rightDual := Boundary.dual P
        exact :=
          { coevaluation' := capHom k P
            evaluation' := cupHom k P
            coevaluation_evaluation' := stackHom_capHom_cupHom' k P
            evaluation_coevaluation' := stackHom_capHom_cupHom k P } } }

/-- **The structure of the category of coloured ribbon diagrams over the square**: the monoidal
structure of juxtaposition, the braided structure of crossings, the duals of caps and cups and
the twist are the structure described by the source. -/
theorem isCrossingTwist :
    RibbonCat.IsCrossingTwist (monoidalCategory k C) (braidedCategory k C)
      (rightRigidCategory k C) (twistIso k C) := by
  refine ⟨isJuxtaposition_monoidalCategory k C, fun A B => ?_, fun A => ?_, fun A => rfl,
    fun P c hc => ?_, fun P c hc => ?_⟩
  · obtain ⟨E, hE, h⟩ := exists_diagram_braiding_eq k A B
    exact ⟨E, hE, congrArg Arrow.mk h⟩
  · obtain ⟨E, hE, h⟩ := exists_diagram_twistIso_eq k A
    exact ⟨E, hE, congrArg Arrow.mk h⟩
  · obtain ⟨E, hE⟩ := exists_diagram_arcs true P hc Boundary.empty (P.tensor P.dual) rfl rfl
    exact ⟨E, hE, congrArg Arrow.mk (capHom_eq k P hc hE)⟩
  · obtain ⟨E, hE⟩ := exists_diagram_arcs false P hc (P.dual.tensor P) Boundary.empty rfl rfl
    exact ⟨E, hE, congrArg Arrow.mk (cupHom_eq k P hc hE)⟩

end RibbonCat

end RibbonGraphB

end
