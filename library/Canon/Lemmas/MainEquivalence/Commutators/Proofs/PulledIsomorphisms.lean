import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.ChainSlices

/-!
# Isomorphisms of crystals on chains, pulled back to a prestack

A map of sheaves on a de Rham prestack is an isomorphism when it is one on the points with elements
of functors such that each point has an element.  So let a prestack map to the chains with roots
over an operation.  A map of sheaves on the chains is an isomorphism on the prestack when each of
its points lies under one such that the map is an isomorphism on the chains with a map from the
image of this point.

## Main results

* `SatakeTheory.MainEquivalence.isIso_colours_of_forall_elements`: points with elements.
* `SatakeTheory.MainEquivalence.isIso_colourPullback_of_elements`: pullbacks to a prestack.
* `SatakeTheory.MainEquivalence.isIso_colourPullback_of_elementsProj`: chains with roots.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  LanglandsSpectral SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {Z D : ClassicalPrestack k}

/-- Isomorphisms of sheaves are seen on the points with elements when every point has one. -/
theorem isIso_colours_of_forall_elements {M N : sheafColours D.deRham} (f : M ⟶ N)
    {Φ : D.obj → D.obj ⥤ Type u} (g : ∀ w, (Φ w).obj w)
    (hf : ∀ w, IsIso ((colourPullback (deRhamMap (elementsProj D (Φ w)))).map f)) : IsIso f := by
  have h (Y : Prestack k) := isEquivalence_toSheafColours Y
  let E := (toSheafColours D.deRham).asEquivalence
  refine @isIso_of_reflects_iso _ _ _ _ _ _ f E.inverse (isIso_of_forall_elements _ g fun w => ?_) _
  let i : E.inverse ⋙ Prestack.sheafPullback (deRhamMap (elementsProj D (Φ w))) ⋙
      toSheafColours _ ≅ colourPullback (deRhamMap (elementsProj D (Φ w))) :=
    Functor.isoWhiskerLeft E.inverse (toSheafColoursIso _) ≪≫
      Functor.isoWhiskerRight E.counitIso (colourPullback _)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (toSheafColours _)
    ((NatIso.isIso_map_iff i f).2 (hf w)) _

/-- **Isomorphisms of pullbacks of sheaves** are seen on the points with elements of functors that
have one at the images. -/
theorem isIso_colourPullback_of_elements (F : Z.toBasedCategory ⥤ᵇ D.toBasedCategory)
    {M N : sheafColours D.deRham} (η : M ⟶ N)
    (h : ∀ z : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ z) (G : D.obj ⥤ Type u) (_ : G.obj (F.obj y)),
      IsIso ((colourPullback (deRhamMap (elementsProj D G))).map η)) :
    IsIso ((colourPullback (deRhamMap F)).map η) := by
  choose y m G g hG using h
  refine isIso_colours_of_forall_elements _ (Φ := fun z => coyoneda.obj (op (y z))) m fun z => ?_
  let ψ := deRhamMap ((sliceImage F (y z)).comp (sliceElements (G z) (g z)))
  obtain ⟨e, -⟩ := exists_colourPullback_square (φ := deRhamMap (elementsProj Z _))
    (ψ := deRhamMap F) (φ' := ψ) (ψ' := deRhamMap (elementsProj D (G z)))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))
  have := hG z
  have h := Functor.map_isIso (colourPullback ψ)
    ((colourPullback (deRhamMap (elementsProj D (G z)))).map η)
  exact (NatIso.isIso_map_iff e η).2 h

end

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- **Isomorphisms of sheaves on chains with roots, pulled back to a prestack**, are seen on the
chains with maps from the images of points. -/
theorem isIso_colourPullback_of_elementsProj {ρ : FactorisationOperation.{u + 1}}
    {M N : sheafColours (localFibre hL ρ).deRham} (η : M ⟶ N) {Z : ClassicalPrestack k}
    (F : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)
    (h : ∀ z : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ z), IsIso ((colourPullback
      (deRhamMap (elementsProj _ (chainMaps hL (F.obj y))))).map η)) :
    IsIso ((colourPullback (deRhamMap F)).map η) :=
  isIso_colourPullback_of_elements F η fun z =>
    let ⟨y, m, hy⟩ := h z
    ⟨y, m, chainMaps hL (F.obj y), chainMapId hL _, hy⟩

end SatakeTheory.MainEquivalence

end
