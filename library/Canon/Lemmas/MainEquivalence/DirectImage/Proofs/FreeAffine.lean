import Canon.Lemmas.MainEquivalence.Action.FiniteMaps
import Canon.Lemmas.MainEquivalence.DirectImage.ComposedImages
import Canon.Lemmas.MainEquivalence.DirectImage.FreeClasses
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FunctionMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedSheaf
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeStackFinite
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleSheaves

/-!
# Direct images of structure sheaves of free affine prestacks

On a classical affine prestack the structure sheaf is compact, detects zero and has no maps between
different shifts of itself.  So if the functions on an affine `W'` over an affine `W` are free over
those on `W`, then the direct image of the structure sheaf of `W'` is a coproduct of copies of that
of `W`.

## Main results

* `SatakeTheory.MainEquivalence.unit_of_isStronglyInitial`: the unit object.
* `SatakeTheory.MainEquivalence.nonempty_isColimit_directImage`: the coproduct.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  SatakeTheory.CoarseFunctor Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of a classical affine prestack has no maps between different shifts of
itself, and its maps to other sheaves detect these. -/
theorem unitObject_of_isStronglyInitial {W : Prestack k} {x : DiscretePoint W.proj}
    (hx : IsStronglyInitial x.pt) : factorsFiniteSums.{u} _ (unitObject W) ∧
      (∀ M, (∀ (n : ℤ) (f : (unitObject W)⟦n⟧ ⟶ M), f = 0) → IsZero M) ∧
      ∀ n : ℤ, n ≠ 0 → ∀ f : (unitObject W)⟦n⟧ ⟶ unitObject W, f = 0 := by
  obtain ⟨y, e, he, hy, hd⟩ := exists_chart_of_discretePoint hx
  obtain ⟨t, ht⟩ := exists_tStructure_of_isStronglyInitial hy
  refine ⟨(factorsFiniteSums_unitObject hy).2, fun M hM => ?_, fun n hn f => ?_⟩
  · have h (n : ℤ) := (subsingleton_hom_iff_homologyVanishes hy (isShift_unitObject n)
      (M := M.as.as)).1 ⟨fun f g => (hM n f).trans (hM n g).symm⟩
    have : t.IsLE M 0 := ⟨(ht 0 M).1.2 fun a m _ => h m a⟩
    have : t.IsGE M 1 := ⟨(ht 1 M).2.2 fun a m _ => h m a⟩
    exact (IsZero.iff_id_eq_zero M).2 (t.zero_of_isLE_of_isGE (𝟙 M) 0 1 (by lia) ‹_› ‹_›)
  · have : Subsingleton ((unitObject W)⟦n⟧ ⟶ unitObject W) := (subsingleton_hom_iff_homologyVanishes
      hy (isShift_unitObject n)).2 ((y.homologyVanishes_structureSheaf_iff n).2 (hd n hn))
    exact Subsingleton.elim f 0

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- The unit object of the sheaves on a classical affine prestack is compact, detects zero and has
no maps between different shifts of itself. -/
theorem unit_of_isStronglyInitial {W : Prestack k} {x : DiscretePoint W.proj}
    (hx : IsStronglyInitial x.pt) : factorsFiniteSums.{u} (ColoursQCoh hm W) (𝟙_ _) ∧
      (∀ M : ColoursQCoh hm W, (∀ (n : ℤ) (f : (𝟙_ _)⟦n⟧ ⟶ M), f = 0) → IsZero M) ∧
      ∀ n : ℤ, n ≠ 0 → ∀ f : (𝟙_ (ColoursQCoh hm W))⟦n⟧ ⟶ 𝟙_ _, f = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := unitObject_of_isStronglyInitial hx
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh W)
    (isCocomplete_qcoh W)
  let K := toColours hm W
  let : K.CommShift ℤ := (chosenColours hm W).commShift
  have : K.asEquivalence.functor.Additive := inferInstanceAs K.Additive
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm W
  let e (n : ℤ) : K.obj ((unitObject W)⟦n⟧) ≅ (𝟙_ (ColoursQCoh hm W))⟦n⟧ :=
    (K.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso u
  refine ⟨(factorsFiniteSums.{u} _).prop_of_iso u
    (factorsFiniteSums_obj K.asEquivalence.toAdjunction h₁), fun M hM => ?_, fun n hn f => ?_⟩
  · refine (K.map_isZero (h₂ (K.objPreimage M) fun n f => K.map_injective ?_)).of_iso
      (K.objObjPreimageIso M).symm
    rw [K.map_zero, ← cancel_epi (e n).inv, ← cancel_mono (K.objObjPreimageIso M).hom, comp_zero,
      zero_comp]
    exact hM n _
  · obtain ⟨g, hg⟩ := K.map_surjective ((e n).hom ≫ f ≫ u.inv)
    rw [h₃ n hn g, K.map_zero] at hg
    rw [← cancel_epi (e n).hom, ← cancel_mono u.inv, Category.assoc, ← hg, comp_zero, zero_comp]

/-- **Direct images of structure sheaves of free affine prestacks.** Let the functions on the affine
`W'` be free over those on the affine `W`, with basis `t`.  Then the direct image of the structure
sheaf of `W'` is a coproduct of copies of that of `W`. -/
theorem nonempty_isColimit_directImage {V W W' : Prestack k} {π : W ⟶ V} {π' : W' ⟶ V}
    {q : W' ⟶ W} (w : q ≫ π = π') {x : W.points _⦋0⦌} (hx : IsStronglyInitial x)
    {A : CommAlgCat.{u} k} (hA : W.proj.app _ x = discreteVertex A) {x' : W'.points _⦋0⦌}
    (hx' : IsStronglyInitial x') {A' : CommAlgCat.{u} k}
    (hA' : W'.proj.app _ x' = discreteVertex A') {Λ : Type u}
    {G : ColoursQCoh hm W ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm π ⊣ G)
    [PreservesColimitsOfShape (Discrete Λ) G] {G' : ColoursQCoh hm W' ⥤ ColoursQCoh hm V}
    (adj' : pullbackColourMap hm π' ⊣ G') {t : Λ → End (𝟙_ (ColoursQCoh hm W'))}
    (ht : Function.Bijective fun c : Λ →₀ End (𝟙_ (ColoursQCoh hm W)) =>
      c.sum fun n a => pulledFunction (pullbackColourMap hm q) a ≫ t n) :
    Nonempty (IsColimit (Cofan.mk (G'.obj (𝟙_ _)) fun n =>
      directImageMap adj adj' q w ≫ G'.map (t n))) := by
  obtain ⟨y, -, -, hy, -⟩ := exists_chart_of_discretePoint (x := ⟨x, A, hA⟩) hx
  let Q := pullbackColourMap hm q
  have : Q.IsLeftAdjoint := isLeftAdjoint_pullbackColourMap_of_isStronglyInitial
    (isPerfectArtinStack_of_isStronglyInitial hy).1.2.1 q hx'
  let a := Adjunction.ofIsLeftAdjoint Q
  obtain ⟨h₁, h₂, h₃⟩ := unit_of_isStronglyInitial (hm := hm) (x := ⟨x, A, hA⟩) hx
  obtain ⟨-, -, h₃'⟩ := unit_of_isStronglyInitial (hm := hm) (x := ⟨x', A', hA'⟩) hx'
  have hV (n : ℤ) (hn : n ≠ 0) (f : (𝟙_ (ColoursQCoh hm W))⟦n⟧ ⟶ Q.rightAdjoint.obj (𝟙_ _)) :
      f = 0 := by
    let e : Q.obj ((𝟙_ (ColoursQCoh hm W))⟦n⟧) ≅ (𝟙_ (ColoursQCoh hm W'))⟦n⟧ :=
      (Q.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso Q).symm
    have : Subsingleton (Q.obj ((𝟙_ (ColoursQCoh hm W))⟦n⟧) ⟶ 𝟙_ _) :=
      ⟨fun g h => (cancel_epi e.inv).1 ((h₃' n hn _).trans (h₃' n hn _).symm)⟩
    exact ((a.homEquiv _ _).symm.subsingleton_congr.2 this).elim f 0
  exact (nonempty_isColimit_of_free h₁ h₂ h₃ hV (a.bijective_sum_homEquiv ht)).elim fun h =>
    adj.nonempty_isColimit_unitImageMap adj' a (pullbackColourMapOfEq hm w) h

end SatakeTheory.MainEquivalence

end
