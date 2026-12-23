/-
The twist of the category of coloured ribbon diagrams over the square is a ribbon structure
(Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Lemmas.RibbonGraph.BalanceStructure
import Canon.Lemmas.RibbonGraph.PointInduction
import Canon.Lemmas.RibbonGraph.ZigzagMate
import Canon.Lemmas.RibbonGraph.ZigzagTwist

/-!
# The ribbon law of ribbon diagrams over the square

The law `(θ_X)^* = θ_{X^*}` of a ribbon structure passes to isomorphic objects, to the unit
object and, for a twist, to tensor products. Every object of the category of coloured ribbon
diagrams over the square is isomorphic to a juxtaposition of single points at the centre of
the square, so the law for these single points gives the law for all objects.

## Main results

* `TensorCat.rightMate_twist_of_iso`: the law passes to isomorphic objects.
* `RibbonGraphB.RibbonCat.isRibbon_of_point`: a twist of the category of ribbon diagrams over
  the square whose components at the single centre points satisfy the law is a ribbon
  structure.
* `RibbonGraphB.RibbonCat.isRibbon_twistIso`: the twist of the category of ribbon diagrams over
  the square is a ribbon structure.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- That the mate of the twist of an object is the twist of its dual passes to isomorphic
objects, whatever their duals. -/
theorem rightMate_twist_of_iso {X Y : C} (X' Y' : C) [ExactPairing X X'] [ExactPairing Y Y']
    (e : X ≅ Y) (h : Pivotal.rightMate X X' X X' (θ.hom.app X) = θ.hom.app X') :
    Pivotal.rightMate Y Y' Y Y' (θ.hom.app Y) = θ.hom.app Y' := by
  suffices H : ∀ (t : X ⟶ X) (s : Y ⟶ Y) (t' : X' ⟶ X') (s' : Y' ⟶ Y'),
      e.hom ≫ s = t ≫ e.hom →
      Pivotal.rightMate Y Y' X X' e.inv ≫ s' = t' ≫ Pivotal.rightMate Y Y' X X' e.inv →
      Pivotal.rightMate X X' X X' t = t' → Pivotal.rightMate Y Y' Y Y' s = s' from
    H _ _ _ _ (θ.hom.naturality e.hom)
      (θ.hom.naturality (Pivotal.rightMate Y Y' X X' e.inv)) h
  intro t s t' s' h₁ h₂ ht
  have hs : s = e.inv ≫ t ≫ e.hom := by rw [← h₁, Iso.inv_hom_id_assoc]
  rw [hs, CenterInduction.rightMate_comp (Y' := X'), CenterInduction.rightMate_comp (Y' := X'),
    ht, Category.assoc, ← h₂, ← Category.assoc, ← CenterInduction.rightMate_comp,
    Iso.inv_hom_id, CenterInduction.rightMate_id, Category.id_comp]

end TensorCat

namespace RibbonGraphB

namespace RibbonCat

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- A twist of the category of coloured ribbon diagrams over the square is a ribbon structure as
soon as the dual morphism of its component at every object with a single point, at the centre
of the square and framed by the first coordinate direction, is its component at the dual
object. -/
theorem isRibbon_of_point (θ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C))
    (hθ : @TensorCat.IsTwist (RibbonCat k C) _ (monoidalCategory k C) (braidedCategory k C) θ)
    (hpt : ∀ (P : Boundary C) (X : C) (d : Bool), P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)} →
      @rightAdjointMate (RibbonCat k C) _ (monoidalCategory k C) P P
        ((rightRigidCategory k C).rightDual P) ((rightRigidCategory k C).rightDual P)
        (θ.hom.app P) = θ.hom.app (Boundary.dual P)) :
    @TensorCat.IsRibbon (RibbonCat k C) _ (monoidalCategory k C) (braidedCategory k C)
      (rightRigidCategory k C) θ := by
  let := monoidalCategory k C
  let := braidedCategory k C
  let := rightRigidCategory k C
  refine ⟨hθ, fun A => ?_⟩
  show Pivotal.rightMate A Aᘁ A Aᘁ (θ.hom.app A) = θ.hom.app Aᘁ
  refine induction_points k (motive := fun A : RibbonCat k C =>
    Pivotal.rightMate A Aᘁ A Aᘁ (θ.hom.app A) = θ.hom.app Aᘁ) ?_ ?_ ?_ A
  · exact hθ.rightMate_app_unit _
  · intro P B X d hP hB
    exact hθ.rightMate_app_tensor_rightDual (hpt P X d hP) hB
  · rintro A B ⟨e⟩ hA
    exact TensorCat.rightMate_twist_of_iso θ _ _ e hA

variable (C) in
/-- **The ribbon law.** The twist of the category of coloured ribbon diagrams over the square,
with the monoidal structure of juxtaposition, the braided structure of crossings and the duals
of caps and cups, is a ribbon structure: it is a twist, and the dual morphism of the full turn
of an object is the full turn of the dual object. -/
theorem isRibbon_twistIso :
    @TensorCat.IsRibbon (RibbonCat k C) _ (monoidalCategory k C) (braidedCategory k C)
      (rightRigidCategory k C) (twistIso k C) :=
  isRibbon_of_point k (twistIso k C) (isTwist_twistIso k C) fun P _ _ hP =>
    rightAdjointMate_twist_of_standard k C P fun {_ _} hc hc' {_ _ _} T₁ M T₂ S h₁ hM h₂ hS =>
      stackHom_toHom_zigzag_twist k hP hc hc' T₁ M T₂ S h₁ hM h₂ hS

end RibbonCat

end RibbonGraphB
