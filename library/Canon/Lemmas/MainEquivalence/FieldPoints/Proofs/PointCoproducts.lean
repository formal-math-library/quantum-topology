import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactGenerators
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow

/-!
# Direct images from a point of a perfect stack preserve coproducts

The value at a point of a compact sheaf on a perfect Artin stack is compact, since compact sheaves
are dualisable.  So the right adjoint of the value preserves coproducts.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.MainEquivalence.isCardinalCompact_pointValue`: values of compact sheaves.
* `SatakeTheory.MainEquivalence.preservesCoproducts_of_pointValue`: the right adjoint.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} (hY : IsPerfectArtinStack Y)
  {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hv : (dgPoints.algebra Y).app _ v = algebraVertex R)

include hY

/-- **The value of a compact sheaf is compact.** -/
theorem isCardinalCompact_pointValue {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0 x) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 ((pointValue hv).app _ x) := by
  obtain ⟨z, ε, hε⟩ : ∃ (z : Y.points _⦋0⦌) (ε : SSet.Edge z v.1.1), Nonempty ε.InvStruct :=
    ⟨_, _, ⟨SSet.Edge.InvStruct.invStructId v.1.1⟩⟩
  obtain ⟨a, ha, hav⟩ := exists_isStronglyInitial_pointSlice ε hε
  have ha' : (dgPoints.algebra (pointSlice Y z)).app _ a = algebraVertex R := by
    rw [← hv, ← hav, ← dgPointsMap_algebra (pointSlice.toBase Y z)]
    rfl
  have h := isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 ha' ha
  rw [← underlyingPullback_comp_pointValue (pointSlice.toBase Y z) ha' hav hv]
  refine (h.isCardinalCompact_iff Cardinal.aleph0 _).2 ?_
  exact ((LanglandsSpectral.isPerfectArtinStack_of_isStronglyInitial ha).2.2 _).2
    (LanglandsSpectral.isDualisable_underlyingPullback _ ((hY.2.2 x).1 hx))

/-- **The right adjoint of the value at a point preserves coproducts.** -/
theorem preservesCoproducts_of_pointValue
    {G : StableHomotopy (isStableCategory_moduleCategory R) ⥤
      StableHomotopy (isStableCategory_qcoh Y)}
    (adj : StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_moduleCategory R)
      (pointValue hv) ⊣ G) (J : Type u) : PreservesColimitsOfShape (Discrete J) G := by
  have hQ : SSet.IsCocomplete.{u} (QCoh Y : SSet.{u + 1}) := hY.2.1.2.1
  have hM : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hQ
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hM
  obtain ⟨-, ι, S, hS, hdet⟩ := StableHomotopy.hasCompactGenerators.{u}
    (hC := isStableCategory_qcoh Y) hY.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory R) (preservesSmallColimits_pointValue hv)
  have := adj.right_adjoint_additive
  have hS' (p : ι × ℤ) := ObjectProperty.le_shift _ p.2 _ (hS p.1)
  exact CoarseFunctor.preservesCoproducts_of_compact.{u} adj (fun p : ι × ℤ => (S p.1)⟦p.2⟧)
    (fun p n => ⟨(p.1, p.2 + n), ⟨(shiftFunctorAdd _ p.2 n).app _⟩⟩)
    (fun Z hZ => hdet Z fun i n => hZ (i, n)) hS' (fun p =>
      (StableHomotopy.isCardinalCompact_iff hM _).1 (isCardinalCompact_pointValue hY hv
        ((StableHomotopy.isCardinalCompact_iff hQ _).2 (hS' p)))) J

end SatakeTheory.MainEquivalence
