import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactGenerators
import Canon.Lemmas.MainEquivalence.FieldPoints.HomBijective

/-!
# Sheaves with the right maps from the vacuum object

Let a functor `c` from a stable infinity-category to the sheaves on a perfect Artin stack preserve
colimits, with a left adjoint `e` on homotopy categories.  The structure sheaf is compact, and so is
its image by `e`.  The sheaves to which `e` is bijective on maps from the structure sheaf therefore
form a localizing subcategory.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_structureSheaf`
* `SatakeTheory.MainEquivalence.isLocalizing_unitBijective`
-/

universe u

open CategoryTheory CategoryTheory.Triangulated Limits Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} (hY : IsPerfectArtinStack Y)

include hY

/-- **The structure sheaf of a perfect stack is compact.** -/
theorem factorsFiniteSums_structureSheaf :
    factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh Y)) (hoObj (structureSheaf Y)) :=
  have := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  (StableHomotopy.isCardinalCompact_iff hY.2.1.2.1 _).1 ((hY.2.2 _).2
    (Operators.isDualisable_of_isUnitObject (C := C)
      ((isUnitVertex_structureSheaf Y).isUnitObject C.isSymmetricMonoidal)))

variable {D : SSet.{u + 1}} {hD : IsStableCategory D} (hD' : SSet.IsCocomplete.{u} D)
  {c : D ⟶ QCoh Y} (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy hD}
  (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh Y) c)

include hD' hc adj

/-- **The sheaves to which a left adjoint is bijective on maps from the structure sheaf** form a
localizing subcategory. -/
theorem isLocalizing_unitBijective :
    (e.homBijectiveFrom (hoObj (structureSheaf Y))).IsLocalizing.{u} := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD) hD'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD)
    (hD := isStableCategory_qcoh Y) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD)
    (hD := isStableCategory_qcoh Y) hD' hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  have h := factorsFiniteSums_structureSheaf hY
  exact isLocalizing_homBijectiveFrom e h (factorsFiniteSums_obj adj h)

end SatakeTheory.MainEquivalence

end
