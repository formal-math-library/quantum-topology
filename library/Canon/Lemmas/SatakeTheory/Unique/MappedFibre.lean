import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Images of monoidal functors to the objects over one label, in the fibres

A monoidal functor to the objects over one label has values in the fibre over one step.  When it is
known there, so is its image under a map of families.

## Main definitions and results

* `SatakeTheory.fiberNatIso`: isomorphic functors to the objects over one object.
* `SatakeTheory.OneLabelFunctor.nonempty_toFiber_map`
-/

universe u v₁ u₁

open CategoryTheory Functor SSet Simplicial InfinityCat LanglandsStatement MonoidalCategory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **Functors to the objects over one object** are isomorphic when they are so over its
identity. -/
def fiberNatIso {C 𝒳 O : Type*} [Category* C] [Category* 𝒳] [Category* O] {P : 𝒳 ⥤ O} {X : O}
    {F G : C ⥤ P.Fiber X} (i : F ⋙ Fiber.fiberInclusion ≅ G ⋙ Fiber.fiberInclusion)
    (hi : ∀ V, P.IsHomLift (𝟙 X) (i.hom.app V)) : F ≅ G :=
  NatIso.ofComponents (fun V => ⟨⟨i.hom.app V, hi V⟩,
    ⟨i.inv.app V, have : P.IsHomLift (𝟙 X) (i.app V).hom := hi V
      IsHomLift.lift_id_inv P X (i.app V)⟩,
    Subtype.ext (i.hom_inv_id_app V), Subtype.ext (i.inv_hom_id_app V)⟩)
    fun f => Subtype.ext (i.hom.naturality f)

variable {A B : SSet.{u + 1}} {p : A ⟶ nerve FactorisationOperad.{u + 1}}
  {q : B ⟶ nerve FactorisationOperad.{u + 1}} {Φ : A ⟶ B} (h : Φ ≫ q = p)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : OneLabelFunctor C (indexFunctor p))
  (hT : mapHomotopyCategory ((truncation 2).map Φ) ⋙ indexFunctor q = indexFunctor p)
  (hk : ∀ ⦃R S : FactorisationOperad.{u + 1}⦄ (f : R ⟶ S) x,
    KeepsAt (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map Φ)) f x)
  (hP : HasTuples (indexFunctor p)) (hQ : HasTuples (indexFunctor q))

/-- **The image of a functor to the objects over one label**, in the fibre. -/
theorem OneLabelFunctor.nonempty_toFiber_map
    {L : C ⥤ ((truncation 2).obj (fibre p (nerveEquiv.symm (steps.{u + 1} 1)) :
      SSet.{u + 1})).HomotopyCategory}
    (e : F.toFiber ≅ L ⋙ fibreToFiber p (nerveEquiv.symm (steps 1))) :
    Nonempty ((F.map hT hk hP hQ).toFiber ≅
      L ⋙ mapHomotopyCategory ((truncation 2).map (fibreMap Φ h (nerveEquiv.symm (steps 1)))) ⋙
        fibreToFiber q (nerveEquiv.symm (steps 1))) := by
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm (steps 1)
  let T := mapHomotopyCategory ((truncation 2).map Φ)
  have E : mapHomotopyCategory ((truncation 2).map (fibre p s).ι) ⋙ T =
      mapHomotopyCategory ((truncation 2).map (fibreMap Φ h s)) ⋙
        mapHomotopyCategory ((truncation 2).map (fibre q s).ι) := by
    rw [← mapHomotopyCategory_comp, ← mapHomotopyCategory_comp, fibreMap, Subcomplex.lift_ι]
  refine ⟨fiberNatIso (isoWhiskerRight (isoWhiskerRight e Fiber.fiberInclusion) T ≪≫
    isoWhiskerLeft L (eqToIso E)) fun V => ?_⟩
  have h₁ : (indexFunctor q).IsHomLift (𝟙 (steps 1)) (T.map (e.hom.app V).1) := by
    have : (T ⋙ indexFunctor q).IsHomLift (𝟙 (steps 1)) (e.hom.app V).1 :=
      hT.symm ▸ (e.hom.app V).2
    exact isHomLift_map_of_comp T (indexFunctor q) _ (e.hom.app V).1
  have h₂ : (indexFunctor q).IsHomLift (𝟙 (steps 1)) ((eqToIso E).hom.app (L.obj V)) := by
    rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_domain_lift_id _
      ((Functor.congr_obj hT _).trans ((fibreToFiber p s).obj (L.obj V)).2)
  have hc : ∀ {x y z} (a : x ⟶ y) (b : y ⟶ z), (indexFunctor q).IsHomLift (𝟙 (steps 1)) a →
      (indexFunctor q).IsHomLift (𝟙 (steps 1)) b →
        (indexFunctor q).IsHomLift (𝟙 (steps 1)) (a ≫ b) := fun a b _ _ =>
    Category.comp_id (𝟙 (steps.{u + 1} 1)) ▸
      (inferInstance : (indexFunctor q).IsHomLift (𝟙 _ ≫ 𝟙 _) (a ≫ b))
  exact hc _ _ h₁ h₂

end SatakeTheory
