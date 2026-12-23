import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ExteriorCopowers
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ExteriorWords

/-!
# Copowers under the action of words of crystals

Let crystals on tuples of points act by exterior products on modules that come from sheaves on
local systems.  Then the pushforward of the structure sheaf of an affine scheme acts as a copower of
the structure sheaf for the words that these crystals give beside a module with labels.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.exists_actsAsCopower_wordAction`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  LanglandsSpectral.RankOne SegalAction
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k}

/-- **Copowers under the action of words of crystals**: the pushforward `K` of the structure sheaf
of an affine scheme to the local systems acts as a copower of the structure sheaf for the words that
crystals on tuples give beside a module with labels. -/
theorem exists_actsAsCopower_wordAction (hW : IsPerfectArtinStack (localSystems X W))
    {R : CommAlgCat.{u} k} {f : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) ⟶ localSystems X W}
    {S : ColoursQCoh hq _ ⥤ ColoursQCoh hq (localSystems X W)} (adj : pullbackColourMap hq f ⊣ S)
    {K : hoFunctor.obj (QCoh (localSystems X W) : SSet.{u + 1})}
    (i : (hoToColours hq _).obj K ≅ S.obj (𝟙_ _)) :
    ∃ (B : Type u) (q : B → (hoObj (structureSheaf (localSystems X W)) ⟶ K)),
      ∀ {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} (_ : IsCoCartesianFibration Q)
        {colours : A ⟶ representationFamily X W}
        {hcol : colours ≫ representationFamily.proj X W = Q ≫ nerveMap algebraPart} {n : ℕ}
        {D : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
          fibre Q (nerveEquiv.symm (moduleObject (n + 1)))} (_ : InfinityCat.IsEquivalence D)
        (_ : ActsByExteriorProducts hcol D)
        (_ : LanglandsTheory.IdentifiesFibre hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1)))
        {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
          representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}
        (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
            (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol'))
          (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
        {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
          fibre (pullback.snd (representationFamily.proj X W)
            (nerveMap (relabel ⋙ PlainOperator.colours)))
              (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
        (_ : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
        {M : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
          fibre (moduleColours hcol' ≫ pullback.snd (representationFamily.proj X W)
            (nerveMap (relabel ⋙ PlainOperator.colours)))
              (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))}
        (_ : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D ≫ (fibre _ _).ι)
        (ht : ForgetsColours n (toModuleAlone
          (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n))),
        ActsAsCopower (wordAction (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) hten
          ((mapHo (underlyingPullback (spreadProj X W (Labels n)) ≫ P) ⋙
            fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht)
          (mapHo (underlyingPullback (forgetTuple X W (Labels n)) ≫ M) ⋙ fibreHoAt _ _ _)) q := by
  obtain ⟨B, q, hB⟩ := exists_actsAsCopower_exterior_pushforward hW adj i
  refine ⟨B, q, fun {A Q} hQ {colours hcol n D} hD hact hid {hcol'} hten {P} hP {M} hM ht => ?_⟩
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n)))
  obtain ⟨j⟩ := nonempty_exterior_wordAction_iso hQ hM hact hid hten hP ht hT
  have := isEquivalence_mapHo_fibreHoAt hQ hM hD
  exact ((ActsAsCopower.comp_iff (mapHo M ⋙ fibreHoAt _ _ _)).2
    (hB (D := tuplesDeRham X (Labels.{u} n)) hT)).of_iso j

end SatakeTheory

end
