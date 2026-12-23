import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageValues
import Canon.Lemmas.MainEquivalence.Local.GysinValues
import Canon.Lemmas.MainEquivalence.Local.Proofs.DiagonalArrow
import Canon.Lemmas.MainEquivalence.Local.Proofs.SpreadColours
import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LocalEdges
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitEdges
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules

/-!
# Spectral Gysin values at the unit

Crystals on tuples of points of a curve pull back to the spread prestack, whose sheaves are the
objects of the spectral family over one Hecke colour.  The structure sheaf is the join of the values
at the unit.  A crystal on pairs of points whose maps are seen on the diagonal, and that is there
the second shift of the structure sheaf, goes to a Gysin value at the unit.

## Main results

* `SatakeTheory.MainEquivalence.isValueJoin_hoSpread_unitObject`: the structure sheaf.
* `SatakeTheory.MainEquivalence.isGysinValue_hoSpread`: Gysin values.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry LanglandsStatement Opposite SSet
  LanglandsTheory InfinityCat FactorisationOperad Simplicial TensorCat
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.CoarseFunctor (hoPull hoPullComp unitObject)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  [InnerFibration (representationFamily.proj X BG)]

/-- The objects of sheaves on the spread prestack: an exact functor. -/
theorem isExactFunctor_hoSpread (n : ℕ) : IsExactFunctor (hoSpread X BG n) := by
  have h := isEquivalence_fromSpreadSheaves X BG n
  have := h.1
  have := h.2.1
  exact StableHomotopy.isExactFunctor_map.{u, u + 1} h.preservesSmallColimits

variable [IsSmoothProjectiveCurve X.hom]
  (hr : IsCoCartesianFibration (representationFamily.proj X BG))

/-- **Crystals supported on the diagonal** go to objects supported there. -/
theorem isDiagonal_hoSpread
    {T : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 1)))}
    (hT : Tori.AcyclicOver (tuplesToPower X _)
      (avoiding _ (Tori.constantOn X (Setoid.ker joinTwo))) T) :
    IsDiagonal (sheafTransport hr)
      ((hoSpread X BG 1).obj ((hoPull (spreadProj X BG _)).obj T)) := by
  obtain ⟨θ⟩ := nonempty_hoSpread_mergeLabels (X := X) (BG := BG) hr
  have : (hoSpread X BG 0).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_fromSpreadSheaves X BG 0)
  have : (hoSpread X BG 1).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_fromSpreadSheaves X BG 1)
  have hT' := hT.sheafPullback_obj (spreadProj X BG _)
  exact fun _ _ _ _ hr' hD => isDiagonal_of_bijective_map
    (hasColourStrata_sheafTransport (labelledRepresentations X BG) hr)
    (bijective_map_of_iso θ (hT'.bijective_map_sheafPullback surjective_joinTwo
      (isPullback_spreadDiagonal X BG surjective_joinTwo)) (Iso.refl _)) hr' hD

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hη : IsClassifyingStack k A η)
  (hR : ∃ v : (representationFamily X BG) _⦋0⦌, R.toFunctor.obj (𝟙_ _) = HomotopyCategory.mk v ∧
    IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule (𝟙_ (FDComod.{u, u} k A))) v)

include hη hR

/-- **The structure sheaf is the join of the values at the unit.** -/
theorem isValueJoin_hoSpread_unitObject {p n : ℕ} (f : steps p ⟶ wholeObj.{u} n) :
    R.IsValueJoin (fun _ => 𝟙_ _) f (((spectralRealisation hr).incl _).obj
      ((hoSpread X BG n).obj (unitObject _))) := by
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have h {Y Z : FactorisationOperad.{u + 1}} (g : Y ⟶ Z) :=
    (isCoCartesianEdge_unitRepresentations X BG (nerve.edgeMk g).edge).isStronglyCocartesian_homMk
      (e := (nerve.edgeMk g).map (unitRepresentations X BG)) g rfl
  obtain ⟨v, hv, hv'⟩ := hR
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη
    (isGivenByRepresentation_unitRepresentations X η 0 _ (Module.finrank_self k) fun _ _ => rfl) hv'
  have hO : ((spectralRealisation hr).incl (wholeObj.{u} n)).obj
      ((hoSpread X BG n).obj (unitObject _)) =
        HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X BG))
          ((unitRepresentations X BG).app (op ⦋0⦌) (nerveEquiv.symm (wholeObj.{u} n))) :=
    congrArg (HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X BG)))
      fromSpreadSheaves_structureSheaf
  rw [hO]
  refine ⟨_, _, ⟨rfl, fun b => ?_⟩, h f⟩
  have : (indexFunctor (representationFamily.proj X BG)).IsHomLift
    (𝟙 (single ((steps.{u + 1} p).colour b))) e.hom := he
  rw [hv]
  exact ⟨_, isStronglyCocartesian_comp (h (positionMap (steps p) b)) (.of_isIso _ _ e.hom)
    (Category.comp_id _).symm⟩

/-- **Gysin values at the unit** come from crystals on pairs of points whose maps are seen on the
diagonal, and that are there the second shift of the structure sheaf. -/
theorem isGysinValue_hoSpread [IsAlgClosed k]
    {T : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 1)))}
    (hT : ∀ G, Function.Bijective ((hoPull (tuplesDiagonal X joinTwo)).map : (T ⟶ G) → _))
    (e : (hoPull (tuplesDiagonal X joinTwo)).obj T ≅ (unitObject _)⟦(2 : ℤ)⟧) :
    IsGysinValue R (spectralRealisation hr) (𝟙_ _)
      ((hoSpread X BG 1).obj ((hoPull (spreadProj X BG _)).obj T)) := by
  obtain ⟨T₀, -, h₀, ⟨e₀⟩, -⟩ := exists_universalArrow_joinTwo (X := X)
  obtain ⟨w, -⟩ := exists_iso_map_eq hT (bijective_map_tuplesDiagonal h₀) (e ≪≫ e₀.symm)
  have hw : spreadDiagonal X BG joinTwo ≫ spreadProj X BG _ =
      spreadProj X BG _ ≫ tuplesDiagonal X joinTwo :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (isPullback_spreadDiagonal X BG surjective_joinTwo).w)
  obtain ⟨s⟩ := nonempty_hoPull_unitObject_shift (spreadProj X BG (Labels.{u} 0)) 2
  have b := (hoPullComp hw).app T ≪≫ (hoPullComp rfl).symm.app T
  have b' := b ≪≫ (hoPull (spreadProj X BG (Labels.{u} 0))).mapIso e ≪≫ s
  have h : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule (𝟙_ (FDComod.{u, u} k A)))
      ((unitRepresentations X BG).app _ (nerveEquiv.symm (wholeObj.{u} 0))) :=
    isGivenByRepresentation_unitRepresentations X η 0 _ (Module.finrank_self k) fun _ _ => rfl
  rw [← fromSpreadSheaves_structureSheaf] at h
  exact ⟨fun hr' hD => (isDiagonal_hoSpread hr h₀ hr' hD).of_iso ((sheafTransport hr _).mapIso
    ((hoSpread X BG 1).mapIso ((hoPull (spreadProj X BG _)).mapIso w))),
      exists_iso_mergeLabels hr hη hR h b'⟩

end SatakeTheory.MainEquivalence
