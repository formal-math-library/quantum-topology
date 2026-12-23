import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.UnitLocusQuotient

/-!
# The projection formula for the atlas of a quotient stack

The projection of a quotient stack `X/G` is an equivalence followed by the fibre of a map to
`pt/G` at the base point, which is a left fibration, affine as soon as the slice under the base
point is affine over `pt/G`.  Pullback of sheaves along the equivalence is an equivalence, so in
homotopy categories pullback along the projection has a right adjoint, and their composite is
tensoring with the pushforward of the unit (Ben-Zvi, Francis and Nadler, Proposition 3.21).

## Main results

* `DerivedGeometry.IsQuotientStack.exists_factorisation`: the factorisation.
* `DerivedGeometry.IsQuotientStack.exists_iso_tensorRight`: `q_* q^* M = M ⊗ q_* 𝟙`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u}

/-- The projection of a quotient stack is an equivalence followed by a left fibration, the fibre
of a map to `pt/G` at the base point. -/
theorem IsQuotientStack.exists_factorisation [CommRing k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {X Z : Prestack k} {q : X ⟶ Z} (hq : IsQuotientStack k H q) :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj) (Y : Prestack k) (e : X ⟶ Y)
      (p : Y ⟶ Z),
      IsClassifyingStack k H η ∧ InfinityCat.IsEquivalence (Prestack.Hom.points e) ∧
        leftFibrations (Prestack.Hom.points p) ∧ e ≫ p = q ∧
          (IsAffineMorphism (altSlice.forget
              (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)) →
            IsAffineMorphism (Prestack.Hom.points p)) := by
  obtain ⟨-, BG, η, f, e, hη, he, hq⟩ := hq
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  exact ⟨BG, η, ⟨_, UnitLocusQuotient.leftFibrations_fibre f _⟩, ObjectProperty.homMk e,
    ObjectProperty.homMk (basePointFibre.fst f _), hη, he,
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_fibreProduct f.left (altSlice.forget (SSet.const _ : Δ[0] ⟶ BG.obj.left))).flip
      (altSlice.leftFibrations_forget _),
    InducedCategory.hom_ext hq, fun h => isAffineMorphism_basePointFibre_fst f _ h⟩

variable [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X Z : Prestack k} {q : X ⟶ Z}

/-- **Pullback to the atlas of a quotient stack followed by pushforward is tensoring with the
pushforward of the unit**, if the slice under the trivial torsor is affine over every classifying
stack. -/
theorem IsQuotientStack.exists_iso_tensorRight (hq : IsQuotientStack k H q)
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsAffineMorphism (altSlice.forget
        (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left))) :
    ∃ (Γ : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)) ⥤
        Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))
      (_ : Prestack.pullbackColourMap hm q ⊣ Γ),
      Nonempty (Prestack.pullbackColourMap hm q ⋙ Γ ≅
        MonoidalCategory.tensorRight (Γ.obj (𝟙_ _))) := by
  obtain ⟨BG, η, Y, e, p, hη, he, hp, rfl, ha'⟩ := hq.exists_factorisation
  have ha := ha' (hBG BG η hη)
  obtain ⟨Γ, adj, ⟨i⟩⟩ := Prestack.exists_iso_tensorRight_of_affine hm p hp ha
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (Prestack.pullbackColourMap hm e).IsEquivalence :=
    isEquivalence_colourMap (C := Prestack.qcohMonoidal hm Y) (D := Prestack.qcohMonoidal hm X)
      (Prestack.isSymMonFunctor_pullback hm e)
      (Prestack.isEquivalence_underlyingPullback_of_isEquivalence e he)
  let E := (Prestack.pullbackColourMap hm e).asEquivalence
  let c : Prestack.pullbackColourMap hm p ⋙ Prestack.pullbackColourMap hm e ≅
      Prestack.pullbackColourMap hm (e ≫ p) :=
    colourMapComp _ _ _ (Prestack.pullback_comp e p).symm
  refine ⟨E.inverse ⋙ Γ, (adj.comp E.toAdjunction).ofNatIsoLeft c, ⟨?_⟩⟩
  exact Functor.isoWhiskerRight c.symm _ ≪≫
    Functor.isoWhiskerLeft (Prestack.pullbackColourMap hm p)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.unitIso.symm Γ ≪≫
        Γ.leftUnitor) ≪≫ i ≪≫
    (tensoringRight _).mapIso (Γ.mapIso ((E.unitIso.app _) ≪≫
      E.inverse.mapIso (Functor.Monoidal.εIso (Prestack.pullbackColourMap hm e)).symm))

end SatakeTheory.RankOne.DerivedGeometry
