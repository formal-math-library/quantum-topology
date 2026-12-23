import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Characters.AdjointCounits
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Maps between categories of sheaves, on homotopy categories

A map of infinity-categories of quasi-coherent sheaves gives a functor of their homotopy categories.
If the map is pullback along a map of prestacks, then so is the functor.

## Main results

* `SatakeTheory.Tori.LiftsUniquely`: maps of values that come from exactly one isomorphism;
* `SatakeTheory.Tori.sheafMap`: the functor;
* `SatakeTheory.Tori.haveSameParts_of_adjoint_values`: parts of the values of right adjoints.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.Tori

/-- A map `φ` between values of a functor `V` **lifts uniquely** when it comes from an isomorphism,
distinct maps have distinct values, and there are no maps in negative degrees. -/
structure LiftsUniquely {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] (V : C ⥤ D)
    {K L : C} (φ : V.obj K ⟶ V.obj L) : Prop where
  subsingleton (m : ℤ) (hm : m < 0) : Subsingleton (K ⟶ L⟦m⟧)
  injective (f f' : K ⟶ L) (h : V.map f = V.map f') : f = f'
  exists_isIso : ∃ f : K ⟶ L, IsIso f ∧ V.map f = φ

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S T N : Prestack k}

/-- A map of infinity-categories of sheaves, on homotopy categories. -/
def sheafMap (F : (QCoh S : SSet.{u + 1}) ⟶ (QCoh T : SSet.{u + 1})) :
    qcohHo.obj (op S) ⥤ qcohHo.obj (op T) :=
  (hoFunctor.map F).toFunctor

/-- Pullback of sheaves comes from pullback between their infinity-categories. -/
theorem sheafMap_underlyingPullback (f : S ⟶ T) :
    sheafMap (underlyingPullback f) = sheafPullback f :=
  show sheafMap (underlyingPullback f.op.unop) = sheafPullback f from rfl

variable {V W : SSet.{u + 1}}

/-- A map out of an infinity-category of sheaves, on homotopy categories. -/
def sheafValue (E : (QCoh S : SSet.{u + 1}) ⟶ V) : qcohHo.obj (op S) ⥤ hoFunctor.obj V :=
  (hoFunctor.map E).toFunctor

/-- Equivalences give equivalences. -/
theorem isEquivalence_sheafValue [Quasicategory (QCoh S : SSet.{u + 1})] [Quasicategory V]
    {E : (QCoh S : SSet.{u + 1}) ⟶ V} (hE : IsEquivalence E) : (sheafValue E).IsEquivalence :=
  isEquivalence_hoFunctor_map hE

/-- Composites of maps out of an infinity-category of sheaves. -/
theorem nonempty_sheafMap_comp_iso [Quasicategory (QCoh S : SSet.{u + 1})] [Quasicategory V]
    {F : (QCoh S : SSet.{u + 1}) ⟶ (QCoh T : SSet.{u + 1})} {E : (QCoh T : SSet.{u + 1}) ⟶ V}
    {v : (QCoh S : SSet.{u + 1}) ⟶ V} (h : AreNaturallyEquivalent (F ≫ E) v) :
    Nonempty ((sheafMap F ⋙ sheafValue E : hoFunctor.obj (QCoh S : SSet.{u + 1}) ⥤ _) ≅
      (hoFunctor.map v).toFunctor) := by
  obtain ⟨e⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at e
  exact ⟨e⟩

/-- Squares with a pullback of sheaves. -/
theorem nonempty_sheafValue_comp_iso [Quasicategory (QCoh S : SSet.{u + 1})] [Quasicategory W]
    {E : (QCoh S : SSet.{u + 1}) ⟶ V} {f : T ⟶ S} {E' : (QCoh T : SSet.{u + 1}) ⟶ W} {J : V ⟶ W}
    (h : AreNaturallyEquivalent (E ≫ J) (underlyingPullback f ≫ E')) :
    Nonempty (sheafValue E ⋙ (hoFunctor.map J).toFunctor ≅ sheafPullback f ⋙ sheafValue E') := by
  rw [← sheafMap_underlyingPullback]
  obtain ⟨e⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at e
  exact ⟨e⟩

variable {D ι : Type*} [Category* D]

/-- Isomorphic values after pullback of sheaves. -/
theorem nonempty_iso_obj_of_pullback {Φ : D ⥤ qcohHo.obj (op S)} {r : T ⟶ S}
    {P : (QCoh S : SSet.{u + 1}) ⟶ V} {M : (QCoh T : SSet.{u + 1}) ⟶ V}
    (h : Nonempty (Φ ⋙ (hoFunctor.map P).toFunctor ≅
      Φ ⋙ (hoFunctor.map (underlyingPullback r ≫ M)).toFunctor)) (Z : D) :
    Nonempty ((SegalFibration.mapHo P).obj (Φ.obj Z) ≅
      (SegalFibration.mapHo M).obj ((sheafPullback r).obj (Φ.obj Z))) := by
  rw [← sheafMap_underlyingPullback]
  rw [hoFunctor.map_comp] at h
  exact h.map fun i => i.app Z

variable [Quasicategory (QCoh S : SSet.{u + 1})] [Quasicategory (QCoh N : SSet.{u + 1})]
  {VA VB : SSet.{u + 1}} {φB : (QCoh S : SSet.{u + 1}) ⟶ VB} {PB : VB ⟶ (QCoh S : SSet.{u + 1})}
  (adjB : (hoFunctor.map φB).toFunctor ⊣ (hoFunctor.map PB).toFunctor)
  {φA : (QCoh S : SSet.{u + 1}) ⟶ VA} {PA : VA ⟶ (QCoh S : SSet.{u + 1})}
  (adjA : (hoFunctor.map φA).toFunctor ⊣ (hoFunctor.map PA).toFunctor) {r : T ⟶ S} {g : T ⟶ N}
  {K : (QCoh T : SSet.{u + 1}) ⟶ VB} (hK : IsEquivalence K) {L : (QCoh T : SSet.{u + 1}) ⟶ VA}
  (hL : IsEquivalence L) {jB : (QCoh N : SSet.{u + 1}) ⟶ VB} {jA : (QCoh N : SSet.{u + 1}) ⟶ VA}
  (p : AreNaturallyEquivalent (underlyingPullback r ≫ K) φB)
  (q : AreNaturallyEquivalent jB (underlyingPullback g ≫ K))
  (l : AreNaturallyEquivalent jA (underlyingPullback g ≫ L)) {Φ : ι → D ⥤ qcohHo.obj (op S)}
  (hΦ : ∀ i, (Φ i).IsLeftAdjoint) (h : ∀ i, Nonempty (Φ i ⋙ (hoFunctor.map φA).toFunctor ≅
    Φ i ⋙ (hoFunctor.map (underlyingPullback r ≫ L)).toFunctor))

include adjB adjA hK hL p q l hΦ h in
/-- **Parts of the values of right adjoints** for categories of sheaves. -/
theorem haveSameParts_of_adjoint_values :
    HaveSameParts (sheafPullback r) (sheafPullback g) Φ (sheafMap (jB ≫ PB))
      (sheafMap (jA ≫ PA)) := by
  rw [← sheafMap_underlyingPullback, ← sheafMap_underlyingPullback]
  exact haveSameParts_of_maps adjB adjA hK hL p q l hΦ h

end SatakeTheory.Tori

end
