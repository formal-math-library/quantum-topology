import Canon.Lemmas.InfinityCat.Descent.TransportComposite
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.SatakeTheory.Existence.Strata.Functors
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfColours
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries

/-!
# Families of stable infinity-categories

The fibres of a coCartesian fibration with stable fibres have triangulated homotopy categories, with
transports along the arrows of the base.  Over the factorisation operad, strata of these are
realised by the homotopy category of the total space.

## Main definitions and results

* `SatakeTheory.fibreTransport`: the transports, with `SatakeTheory.carries_chosenTransport`.
* `SatakeTheory.HasColourStrata.realisation`: the realisation.
-/

universe u

open CategoryTheory Limits SSet InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

section

variable {O : Type u} [Category.{0} O] {E : SSet.{u}} {q : E ⟶ nerve O}
  [InnerFibration q] (hq : IsCoCartesianFibration q)
  (hst : ∀ X : O, IsStableCategory (fibreQCat q X).obj) {X Y Z : O}

/-- A transport. -/
def chosenTransport (f : X ⟶ Y) : Transport q f :=
  (Transport.exists_transport hq f).some

/-- Transport on the homotopy categories of the fibres. -/
def fibreTransport (f : X ⟶ Y) : StableHomotopy (hst X) ⥤ StableHomotopy (hst Y) :=
  StableHomotopy.map (hst X) (hst Y) (chosenTransport hq f).functor.hom

/-- Transport carries all objects of the fibre. -/
theorem carries_chosenTransport (f : X ⟶ Y) :
    Carries q f (𝟙 _) (chosenTransport hq f).functor.hom :=
  ⟨_, (chosenTransport hq f).isCoCartesian, ((chosenTransport hq f).ι₀_homotopy).trans
    (Category.id_comp _).symm, (chosenTransport hq f).ι₁_homotopy⟩

/-- Transport along a composite. -/
theorem nonempty_fibreTransport_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (fibreTransport hq hst f ⋙ fibreTransport hq hst g ≅
      fibreTransport hq hst (f ≫ g)) := by
  rw [fibreTransport, fibreTransport, ← StableHomotopy.map_comp]
  exact StableHomotopy.nonempty_iso (((carries_chosenTransport hq f).comp
    ((carries_chosenTransport hq g).precomp _)).unique hq (carries_chosenTransport hq (f ≫ g)))

end

variable {E : SSet.{u}} {q : E ⟶ nerve FactorisationOperad.{u}} [InnerFibration q]
  {hq : IsCoCartesianFibration q}
  {hst : ∀ X : FactorisationOperad.{u}, IsStableCategory (fibreQCat q X).obj}

/-- **The strata of the fibres are realised by the total space.** -/
def HasColourStrata.realisation
    (h : HasColourStrata fun {X Y} => fibreTransport hq hst (X := X) (Y := Y)) :
    h.stratification.Realisation (indexFunctor q) where
  incl X := fibreHo q X
  isHomLift φ := (isFibreModel_fibreHo _).isHomLift φ
  existsUnique_map ψ hψ := (isFibreModel_fibreHo _).exists_map_eq ψ hψ |>.imp fun φ hφ =>
    ⟨hφ, fun φ' hφ' => (isFibreModel_fibreHo _).map_injective (hφ'.trans hφ.symm)⟩
  exists_iso x hx := by
    obtain ⟨A, rfl⟩ := (isFibreModel_fibreHo _).exists_obj_eq x hx
    exact ⟨A, Iso.refl _, (isFibreModel_fibreHo _).isHomLift (𝟙 A)⟩
  push f :=
    { app := (chosenTransport hq f).arrowAt
      naturality := fun _ _ m => (chosenTransport hq f).map_comp_arrowAt m }
  isStronglyCocartesian f A := (chosenTransport hq f).isStronglyCocartesian_arrowAt A

end SatakeTheory

end
