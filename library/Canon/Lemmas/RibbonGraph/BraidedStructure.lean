/-
The braided structure and the twist of the category of coloured ribbon diagrams over the
square (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.BraidHexagon
import Canon.Lemmas.RibbonGraph.TwistHom

/-!
# The braided structure of crossings and the twist

The braidings of ribbon diagrams over the square form a braided structure on the monoidal
structure of juxtaposition, and the twists form a natural automorphism of the identity functor.

## Main definitions

* `RibbonGraphB.RibbonCat.braidedCategory`: the braided structure of crossings on the monoidal
  structure of juxtaposition. The braiding of `A` and `B` is the morphism of every diagram whose
  figure is the figure of the braiding
  (`RibbonGraphB.RibbonCat.exists_diagram_braiding_eq`).
* `RibbonGraphB.RibbonCat.twistIso`: the twist, a natural automorphism of the identity functor.
  Its component at `A` is the morphism of every diagram whose figure is the tube of `A` along
  the full turn (`RibbonGraphB.RibbonCat.exists_diagram_twistIso_eq`).
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace RibbonCat

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- **The braided structure of crossings** on the category of coloured ribbon diagrams over the
square with its monoidal structure of juxtaposition: the braiding of `A` and `B` is given by the
vertical ribbons over `A` and `B` that cross, those over `A` through the front half of the
square and those over `B` through the back half. -/
@[instance_reducible]
def braidedCategory : @BraidedCategory (RibbonCat k C) _ (monoidalCategory k C) :=
  letI := monoidalCategory k C
  { braiding := fun A B =>
      ⟨braidHom k A B, braidInvHom k A B, stackHom_braidHom_braidInvHom k A B,
        stackHom_braidInvHom_braidHom k A B⟩
    braiding_naturality_right := fun X _ _ f => stackHom_tensorHom_braidHom k (idHom k X) f
    braiding_naturality_left := fun f Z => stackHom_tensorHom_braidHom k f (idHom k Z)
    hexagon_forward := fun A B D => hexagon_forward k A B D
    hexagon_reverse := fun A B D => hexagon_reverse k A B D }

/-- **The twist** of the category of coloured ribbon diagrams over the square, as a natural
automorphism of the identity functor: its component at `A` is given by the vertical ribbons
over `A` carried along the full turn of the square. -/
def twistIso : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C) :=
  NatIso.ofComponents
    (fun A => ⟨twistHom k A, twistInvHom k A, stackHom_twistHom_twistInvHom k A,
      stackHom_twistInvHom_twistHom k A⟩)
    (fun f => stackHom_twistHom k f)

variable {C}

/-- The braiding of the braided structure of crossings is the morphism of a diagram whose
figure is the figure of the braiding. -/
theorem exists_diagram_braiding_eq (A B : Boundary C) :
    ∃ E : Diagram (A.tensor B) (B.tensor A), E.figure = Boundary.braidFigure A B ∧
      (@BraidedCategory.braiding _ _ (monoidalCategory k C) (braidedCategory k C) A B).hom =
        E.hom k := by
  obtain ⟨E, hE⟩ := exists_diagram_braiding A B
  exact ⟨E, hE, braidHom_eq k A B hE⟩

/-- The component of the twist at an object is the morphism of a diagram whose figure is the
tube of the object along the full turn. -/
theorem exists_diagram_twistIso_eq (A : Boundary C) :
    ∃ E : Diagram A A, E.figure = A.tubeFigure Block.fullTurn ∧
      (twistIso k C).hom.app A = E.hom k := by
  obtain ⟨E, hE⟩ := exists_diagram_twist A
  exact ⟨E, hE, twistHom_eq k A hE⟩

end RibbonCat

end RibbonGraphB

end
