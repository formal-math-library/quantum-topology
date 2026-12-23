import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Compact sheaves in the monoidal homotopy categories

The monoidal homotopy category of sheaves on a prestack is triangulated, with coproducts that are
kept by tensor products.  Its compact objects are the compact sheaves.  On a perfect Artin stack the
sheaves with duals are compact.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.9.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_hoToColours`,
  `SatakeTheory.CoarseFunctor.isCardinalCompact_of_factorsFiniteSums`: compact sheaves.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_exactPairing`: perfect Artin stacks.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k)

/-- The monoidal homotopy category of sheaves satisfies the octahedral axiom. -/
theorem isTriangulatedColours : CategoryTheory.IsTriangulated (ColoursQCoh hm Y) := by
  let L := hoToColours hm Y
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let : L.CommShift ℤ := (chosenColours hm Y).commShift
  have : L.IsTriangulated := (chosenColours hm Y).isTriangulated
  let adj : L ⊣ L.inv := L.asEquivalence.toAdjunction
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : L.inv.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : CategoryTheory.IsTriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    isTriangulated_of_isCofiberTriangle (suspensionHoQCoh hm Y)
      (isStableCategory_underlyingSSet_qcohMonoidal hm Y) fun _ => Iff.rfl
  exact .of_fully_faithful_triangulated_functor L.inv

/-- The monoidal homotopy category of sheaves has coproducts. -/
theorem hasCoproductsColours : HasCoproducts.{u} (ColoursQCoh hm Y) := fun _ =>
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  Adjunction.hasColimitsOfShape_of_equivalence (hoToColours hm Y).inv

variable {hm Y}

/-- Tensoring with a sheaf on the right preserves coproducts. -/
theorem preservesCoproducts_tensorRight (N : ColoursQCoh hm Y) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorRight N) :=
  have := Tori.preservesCoproducts_tensorLeft N J
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)

/-- **Compact sheaves** are compact in the monoidal homotopy category. -/
theorem factorsFiniteSums_hoToColours {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0 x) :
    factorsFiniteSums.{u} (ColoursQCoh hm Y) ((hoToColours hm Y).obj (hoObj x)) := by
  have hY := isStableCategory_underlyingSSet_qcohMonoidal hm Y
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  let L := hoToColours hm Y
  have : L.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
  exact factorsFiniteSums_obj L.asEquivalence.toAdjunction
    ((isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hY (isCocomplete_qcoh Y) x).1 hx)

/-- Sheaves that are compact in the monoidal homotopy category are compact. -/
theorem isCardinalCompact_of_factorsFiniteSums {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : factorsFiniteSums.{u} (ColoursQCoh hm Y) ((hoToColours hm Y).obj (hoObj x))) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 x := by
  have hY := isStableCategory_underlyingSSet_qcohMonoidal hm Y
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  have : (hoToColours hm Y).Additive := Functor.additive_of_preserves_binary_products _
  have := hasCoproductsColours hm Y
  exact (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hY (isCocomplete_qcoh Y) x).2
    (factorsFiniteSums_of_fullyFaithful (F := hoToColours hm Y) hx)

/-- **Dualisable sheaves on a perfect Artin stack** are compact. -/
theorem factorsFiniteSums_of_exactPairing (hY : IsPerfectArtinStack Y) (P P' : ColoursQCoh hm Y)
    [ExactPairing P P'] : factorsFiniteSums.{u} (ColoursQCoh hm Y) P := by
  obtain ⟨x, ⟨e⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm Y) P
  refine (factorsFiniteSums.{u} _).prop_of_iso e (factorsFiniteSums_hoToColours ((hY.2.2 x).2 ?_))
  exact (isDualisable_iff_exactPairing (C := qcohMonoidal hm Y)).2
    ⟨P', ⟨exactPairingCongrLeft e⟩⟩

end SatakeTheory.CoarseFunctor
