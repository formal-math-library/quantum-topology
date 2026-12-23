import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.Localization
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.CobordismGeneral.Localisation.Components

/-!
# Unit objects on the derived infinity-category

Let a functor on the derived infinity-category of `A` agree on fibrant complexes with one on all
complexes that inverts quasi-isomorphisms and takes a complex `N` to a unit object.  Then it takes
every fibrant complex quasi-isomorphic to `N` to a unit object.

## Main results

* `SatakeTheory.DeRhamLine.isUnitObject_of_quasiIso`.
-/

noncomputable section

universe v u

open CategoryTheory Opposite Simplicial SSet InfinityCat CobordismGeneral.Localisation

namespace SatakeTheory.DeRhamLine

/-- **Fibrant replacements of a complex that goes to the unit go to the unit.** -/
theorem isUnitObject_of_quasiIso {A : Type u} [Category.{v} A] [Abelian A]
    {C : SymmetricMonoidalInfinityCategory.{max u v}}
    {L : nerve (ChainComplex A ℤ) ⟶ (underlying C.proj : SSet.{max u v})}
    (hL : ∀ ⦃K M : ChainComplex A ℤ⦄ (f : K ⟶ M), QuasiIso f →
      SSet.IsInvertibleEdge _ (L.app _ (ComposableArrows.mk₁ f)))
    {E : derivedInfinityCategory A ⟶ (underlying C.proj : SSet.{max u v})}
    (hE : AreNaturallyEquivalent (derivedOfFibrant A ≫ E) (nerveMap (IsFibrantComplex A).ι ≫ L))
    {N : ChainComplex A ℤ} (hN : C.IsUnitObject (L.app _ (ComposableArrows.mk₀ N)))
    (M : (IsFibrantComplex A).FullSubcategory) (f : N ⟶ M.obj) (hf : QuasiIso f) :
    C.IsUnitObject ((derivedOfFibrant A ≫ E).app _ (ComposableArrows.mk₀ M)) := by
  have hp := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{max u v}) := quasicategory_fibre C.proj _
  let e : Edge (L.app _ (ComposableArrows.mk₀ N)) (L.app _ (ComposableArrows.mk₀ M.obj)) :=
    (nerve.edgeMk f).map L
  have he : InfinityCat.IsInvertibleEdge e :=
    isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) rfl (isInvertibleEdge_mk' (hL f hf))
  obtain ⟨I⟩ := he.nonempty_invStruct
  have hI : InfinityCat.IsInvertibleEdge I.inv := ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hM : C.IsUnitObject (L.app _ (ComposableArrows.mk₀ M.obj)) :=
    (hN.isUnitVertex.of_isInvertibleEdge hp hI).isUnitObject C.isSymmetricMonoidal
  obtain ⟨e', he'⟩ := hE.exists_edge (ComposableArrows.mk₀ M)
  exact (hM.isUnitVertex.of_isInvertibleEdge hp he').isUnitObject C.isSymmetricMonoidal

end SatakeTheory.DeRhamLine

end
