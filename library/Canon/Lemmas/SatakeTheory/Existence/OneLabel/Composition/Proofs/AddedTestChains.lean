import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.GluedTestChains

/-!
# Test chains with one more bundle

A test chain of two steps is one of one step with one more bundle.

## Main definitions and results

* `SatakeTheory.outerFace`: the outer bundles of a test chain of two steps.
* `SatakeTheory.toAdded`: the outer bundles with the middle one.
* `SatakeTheory.isEquivalence_dmodPullback_toAdded`: crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory DerivedGeometry SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H)

/-- The outer places of two steps. -/
@[reducible] def outerPlaces : Fin 2 ↪o Fin 3 := twoOf (by decide : (0 : Fin 3) < 2)

/-- The outer bundles of a test chain of two steps. -/
@[reducible] def outerFace :
    (testChains hH 𝒜 F 1).toBasedCategory ⥤ᵇ (testChains hH 𝒜 F 0).toBasedCategory :=
  testFace hH 𝒜 F (n := 1) (m := 0) outerPlaces

variable {𝒜 F} in
/-- The outer bundles of a test chain of two steps with the middle one. -/
def TestChain.added (A : TestChain 𝒜 F 1) : AddedBundle (testLoops hH 𝒜 F 0) where
  point := A.face outerPlaces
  loop := ChartedChain.loop ((chartedTestChains hH 𝒜 F 1).obj A) 1

variable {𝒜 F} in
/-- The outer bundles of a map of test chains of two steps. -/
def TestChain.addedMap {A B : TestChain 𝒜 F 1}
    (g : @Quiver.Hom (testChains hH 𝒜 F 1).obj _ A B) :
    AddedBundle.Hom (A.added hH) (B.added hH) where
  point := (outerFace hH 𝒜 F).map g
  isArc := TestChain.takes_testFace hH outerPlaces g 1

/-- **A test chain of two steps as one of one step with one more bundle.** -/
def toAdded : (testChains hH 𝒜 F 1).toBasedCategory ⥤ᵇ
    (addedBundle (testLoops hH 𝒜 F 0)).toBasedCategory where
  toFunctor :=
    { obj := TestChain.added hH
      map := fun {A B} g => TestChain.addedMap hH (A := A) (B := B) g
      map_id := fun A => AddedBundle.Hom.ext ((outerFace hH 𝒜 F).map_id A)
      map_comp := fun f g => AddedBundle.Hom.ext ((outerFace hH 𝒜 F).map_comp f g) }
  w := rfl

variable {𝒜 F} in
/-- A test chain of one step with one more bundle is one of two steps smooth locally. -/
theorem TestChain.exists_addedHom (x : AddedBundle (testLoops hH 𝒜 F 0))
    (p : PrimeSpectrum (chainAt (testLoops hH 𝒜 F 0) x.point).base) :
    ∃ (A : TestChain 𝒜 F 1) (m : AddedBundle.Hom x (A.added hH)),
      (chainHom (testLoops hH 𝒜 F 0) m.point).change.base.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap
          (chainHom (testLoops hH 𝒜 F 0) m.point).change.base.hom.toRingHom) := by
  obtain ⟨B, r⟩ := x
  let l := ChartedChain.loop ((chartedTestChains hH 𝒜 F 0).obj B)
  obtain ⟨A, g, hg, ht⟩ := TestChain.exists_face hH outerPlaces B (fun
      | 0 => l 0
      | 1 => r
      | 2 => l 1) (fun
      | 0 => rfl
      | 1 => rfl) p
  exact ⟨A, ⟨g, ht 1⟩, hg⟩

/-- **Crystals on test chains of two steps** are those on test chains of one step with one more
bundle. -/
theorem isEquivalence_dmodPullback_toAdded :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (toAdded hH 𝒜 F)) := by
  refine isEquivalence_dmodPullback_of_reached _ (fun A B _ _ => ?_) fun x _ p => ?_
  · refine ⟨fun f g h => InducedCategory.hom_ext (TestChain.faceMap_injective outerPlaces
      (congrArg (fun f => InducedCategory.Hom.hom (AddedBundle.Hom.point f)) h)), fun g₀ => ?_⟩
    obtain ⟨g, hg⟩ := TestChain.exists_map_testFace hH outerPlaces (A := A) (B := B)
      (AddedBundle.Hom.point g₀) fun
        | 0 => TestChain.takes_place hH outerPlaces (AddedBundle.Hom.point g₀) 0
        | 1 => AddedBundle.Hom.isArc g₀
        | 2 => TestChain.takes_place hH outerPlaces (AddedBundle.Hom.point g₀) 1
    exact ⟨g, AddedBundle.Hom.ext hg⟩
  · obtain ⟨A, m, hm⟩ := TestChain.exists_addedHom hH x p
    exact ⟨A.added hH, m, ⟨A, ⟨𝟙 _⟩⟩, hm⟩

end SatakeTheory

end
