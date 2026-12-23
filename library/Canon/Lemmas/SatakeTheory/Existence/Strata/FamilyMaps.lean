import Canon.Lemmas.SatakeTheory.Existence.Strata.PulledRigidity
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableFibres

/-!
# Maps of families of stable infinity-categories

A map of families that keeps coCartesian edges commutes with the transports of the homotopy
categories of the fibres.

## Main definitions and results

* `SatakeTheory.fibreFunctor`: the functors of homotopy categories of the fibres.
* `SatakeTheory.nonempty_fibreTransport_comp_fibreFunctor`
-/

universe u

open CategoryTheory Limits SSet InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {O : Type u} [Category.{0} O] {E E' : SSet.{u}} {q : E ⟶ nerve O} {q' : E' ⟶ nerve O}
  [InnerFibration q] [InnerFibration q'] (hst : ∀ X : O, IsStableCategory (fibreQCat q X).obj)
  (hst' : ∀ X : O, IsStableCategory (fibreQCat q' X).obj) {S : E ⟶ E'} (hS : S ≫ q' = q)

/-- A map of families on the homotopy categories of the fibres. -/
def fibreFunctor (X : O) : StableHomotopy (hst X) ⥤ StableHomotopy (hst' X) :=
  StableHomotopy.map (hst X) (hst' X) (fibreMap S hS _)

/-- **A map that keeps coCartesian edges commutes with transport.** -/
theorem nonempty_fibreTransport_comp_fibreFunctor
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q')
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (S.app _ e)) {X Y : O} (f : X ⟶ Y) :
    Nonempty (fibreTransport hq hst f ⋙ fibreFunctor hst hst' hS Y ≅
      fibreFunctor hst hst' hS X ⋙ fibreTransport hq' hst' f) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hst X) (hD := hst' Y)
    (((carries_chosenTransport hq f).map hS hc).unique hq'
      ((carries_chosenTransport hq' f).precomp (fibreMap S hS _)))
  exact ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

end SatakeTheory

end
