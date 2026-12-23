import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PairWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies
import Canon.Lemmas.SatakeTheory.Tori.Mates.WordSums
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Words of crystals act by exterior products

Let crystals on tuples of points act by exterior products on modules that come from sheaves on
local systems.  Then so do the words that these crystals give beside a module with labels, naturally
in the crystal and in the sheaf.  So the values of these words on a module keep coproducts of
crystals.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.nonempty_exterior_wordAction_iso`: words of crystals act by exterior products.
* `SatakeTheory.preservesCoproducts_wordValues`: their values on a module keep coproducts.
-/

universe w u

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
  {W : Prestack k} {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  (hQ : IsCoCartesianFibration Q) {colours : A ⟶ representationFamily X W}
  {hcol : colours ≫ representationFamily.proj X W = Q ≫ nerveMap algebraPart} {n : ℕ}
  {D : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (moduleObject (n + 1)))}
  {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
    representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}
  {M : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre (moduleColours hcol' ≫ pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))}
  (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D ≫ (fibre _ _).ι)

include hQ hM

omit [Quasicategory (DGAlgebra k)] in
/-- Modules with new labels as sheaves on local systems. -/
theorem isEquivalence_mapHo_fibreHoAt (hD : InfinityCat.IsEquivalence D) :
    (mapHo M ⋙ fibreHoAt _ (moduleColours hcol') _).IsEquivalence := by
  let p := pullback.snd (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))
  have sM := isPullback_moduleColours hcol'
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))
    (v := nerveEquiv.symm (moduleObject (n + 1))) (ComposableArrows.ext₀ rfl)
  obtain rfl : M = D ≫ e.inv := by
    rw [Iso.eq_comp_inv]
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, he]
    exact hM
  have hrp : IsCoCartesianFibration (moduleColours hcol' ≫ p) := .of_isPullback sM hQ
  have := hrp.1
  have := quasicategory_of_innerFibration (moduleColours hcol' ≫ p)
  have := hD.1
  have := hD.2.1
  have h := hD.comp (isEquivalence_of_isIso e.inv)
  have : (mapHo (D ≫ e.inv)).IsEquivalence := isEquivalence_hoFunctor_map h
  have := InfinityCat.SegalFibration.isEquivalence_fibreHoAt p (moduleColours hcol') hrp.1
    (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))
  infer_instance

/-- **Words of crystals act by exterior products.** -/
theorem nonempty_exterior_wordAction_iso (hact : ActsByExteriorProducts hcol D)
    (hid : LanglandsTheory.IdentifiesFibre hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1)))
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol'))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    {T : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n))).IsTensorProduct T) :
    Nonempty ((hoPair _ _ ⋙ mapHo (lift
        (fst _ _ ≫ underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels n))))
        (snd _ _ ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ T)) ⋙
        mapHo M ⋙ fibreHoAt _ _ _ ≅
      wordAction (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) hten
        ((mapHo (underlyingPullback (spreadProj X W (Labels n)) ≫ P) ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht)
        (mapHo (underlyingPullback (forgetTuple X W (Labels n)) ≫ M) ⋙ fibreHoAt _ _ _)) := by
  have : Quasicategory (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) := quasicategory_qcoh _
  have : Quasicategory (QCoh (localSystems X W) : SSet.{u + 1}) := quasicategory_qcoh _
  let a := lift (fst _ _ ≫ underlyingPullback
      (prod.snd (localSystems X W) (tuplesDeRham X (Labels.{u} n))))
    (snd _ _ ≫ underlyingPullback (forgetTuple X W (Labels.{u} n))) ≫ T
  let e := underlyingPullback (spreadProj X W (Labels.{u} n))
  let f := underlyingPullback (forgetTuple X W (Labels.{u} n))
  obtain ⟨j⟩ := nonempty_wordAction_iso_of_isPair hQ
    (isCoCartesianFibration_representationFamily X W) hid hten ht (v := e ≫ fromSpreadSheaves X W n)
    (v' := e ≫ P) (congrArg (e ≫ ·) hP) (N := f ≫ D) (N' := f ≫ M) (congrArg (f ≫ ·) hM)
    (a := a ≫ D) (a' := a ≫ M) (congrArg (a ≫ ·) hM)
    fun g hg => hact (fst _ _) (snd _ _) (by simpa only [Category.assoc] using hg) hT
  rw [InfinityCat.SegalFibration.mapHo_comp] at j
  exact ⟨j⟩

/-- **Values of words of crystals on a module keep coproducts.** -/
theorem preservesCoproducts_wordValues (hD : InfinityCat.IsEquivalence D)
    (hact : ActsByExteriorProducts hcol D)
    (hid : LanglandsTheory.IdentifiesFibre hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1)))
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol'))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    (N : ((truncation 2).obj (QCoh (localSystems X W) : SSet.{u + 1})).HomotopyCategory)
    (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (wordValues (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n)
      hten ((mapHo (underlyingPullback (spreadProj X W (Labels n)) ≫ P) ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht)
      ((mapHo (underlyingPullback (forgetTuple X W (Labels n)) ≫ M) ⋙ fibreHoAt _ _ _).obj N)) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n)))
  obtain ⟨j⟩ := nonempty_exterior_wordAction_iso hQ hM hact hid hten hP ht hT
  have := isEquivalence_mapHo_fibreHoAt hQ hM hD
  obtain ⟨i⟩ := nonempty_hoPair_tensor_iso hT
    (underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels.{u} n))))
    (underlyingPullback (forgetTuple X W (Labels.{u} n)))
  let U := underlyingToColours (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n)))
  have : U.IsEquivalence := isEquivalence_underlyingToColours _
  let pr : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      QCoh (localSystemsWithTuples X W (Labels.{u} n)) :=
    underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels.{u} n)))
  have : PreservesColimitsOfShape (Discrete J) (mapHo pr) :=
    preservesCoproducts_hoFunctor_underlyingPullback _ J
  let c := (mapHo (underlyingPullback (forgetTuple X W (Labels.{u} n))) ⋙ U).obj N
  have := Tori.preservesCoproducts_tensorLeft (hq := hq) c J
  have : PreservesColimitsOfShape (Discrete J) (tensorRight c) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
  have h₁ : PreservesColimitsOfShape (Discrete J) ((mapHo pr ⋙ U) ⋙ tensorRight c) :=
    have := comp_preservesColimitsOfShape (J := Discrete J) (mapHo pr) U
    comp_preservesColimitsOfShape _ _
  let S := CategoryTheory.Prod.sectL
    ((truncation 2).obj (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})).HomotopyCategory N
  let a := hoPair _ _ ⋙ mapHo (lift (fst _ _ ≫ pr)
    (snd _ _ ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ T)
  have h₂ : PreservesColimitsOfShape (Discrete J) ((S ⋙ a) ⋙ U) :=
    preservesColimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      dsimp [S, c]
      simp) ≪≫ Functor.isoWhiskerLeft S i : (mapHo pr ⋙ U) ⋙ tensorRight c ≅ _)
  have h₃ : PreservesColimitsOfShape (Discrete J) (S ⋙ a) :=
    preservesColimitsOfShape_of_reflects_of_preserves _ U
  have h₄ : PreservesColimitsOfShape (Discrete J) (S ⋙ a ⋙ mapHo M ⋙ fibreHoAt _ _ _) :=
    comp_preservesColimitsOfShape (S ⋙ a) (mapHo M ⋙ fibreHoAt _ _ _)
  exact @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
    (Functor.isoWhiskerLeft S j ≪≫ sectLWordActionIso hten _ _ N) h₄

end SatakeTheory

end
