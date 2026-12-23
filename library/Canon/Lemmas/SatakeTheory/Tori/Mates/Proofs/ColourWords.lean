import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.KeptColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.MonoidalWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Words that act on colours

In a family of operators with colours let sheaves on the spread prestack act on the colours with
the same labels.  As words in the category of colours they act by tensor products: on sheaves, and
on all colours after an equivalence with the monoidal category of sheaves.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.ColourEmbedding.exists_twoColours`: two sheaves as colours, the first of which acts.
* `SatakeTheory.nonempty_wordAction_colours_iso`: the action on sheaves.
* `SatakeTheory.exists_wordAction_colours_iso`: the action on all colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt isEquivalence_fibreHoAt)

noncomputable section

namespace SatakeTheory

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X W} (Y : ColourEmbedding q (representationFamily.proj X W) col)
  {m : ℕ}

/-- **Two colours beside a module**, the first of which acts: their values are the other colour and
the tensor product. -/
theorem ColourEmbedding.exists_twoColours {K : SSet.{u + 1}}
    {V V' N : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    (hN : IsTensorOfSheaves ![V, V'] N)
    {p : newColours (representationFamily.proj X W) ⟶ nerve LabelledOperator.{u + 1}}
    (hp : Y.keptMap ≫ pullback.snd _ _ = p)
    {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {J : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre p (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    ∃ w : K ⟶ fibre p (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)),
      AreNaturallyEquivalent (w ≫ InfinityCat.fibreMap Y.keptMap hp _) (V' ≫ P) ∧
        Carries p (toModuleAlone (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) w
          (V ≫ J) ∧ Carries p (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) w (N ≫ J) := by
  have hR := isCoCartesianFibration_representationFamily X W
  -- the colours over the labels of a module, as those of the family
  have sN : IsPullback (pullback.fst (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours)) p (representationFamily.proj X W)
        (nerveMap LabelledOperator.colours) :=
    (Y.keptMap_comp.symm.trans hp) ▸ .of_hasPullback _ _
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sN
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
    (v := nerveEquiv.symm (withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
    (ComposableArrows.ext₀ rfl)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sN
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)) (ComposableArrows.ext₀ rfl)
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours)))
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
    (v := nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)) (ComposableArrows.ext₀ rfl)
  have hE : (J ≫ e'.hom) ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι := by
    rw [Category.assoc, he']
    exact hJ
  obtain ⟨w, -, -, -, hact, hforget, hkept⟩ := exists_twoColours_labelled hN hE
  have hge : (w ≫ e.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = w ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have hJe (N : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})) :
      (N ≫ J) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = (N ≫ J ≫ e'.hom) ≫ (fibre _ _).ι := by
    rw [Category.assoc, Category.assoc, Category.assoc, he']
  refine ⟨w ≫ e.inv, ?_, .of_isPullback_of_heq sN hR rfl rfl HEq.rfl hge (hJe _) hforget,
    .of_isPullback_of_heq sN hR rfl rfl HEq.rfl hge (hJe _) hact⟩
  have hPc : P ≫ c.hom = J ≫ e'.hom := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, hc, hE]
    exact hP
  have hk : Carries (representationFamily.proj X W) (PlainOperator.colours.map
      (LabelledOperator.act.app (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))) w
        (((w ≫ e.inv) ≫ InfinityCat.fibreMap Y.keptMap hp _) ≫ c.hom) := by
    have hκ : Y.keptMap ≫ pullback.fst _ _ = Y.kept := pullback.lift_fst _ _ _
    have h₀ : ((w ≫ e.inv) ≫ (fibre _ _).ι) ≫ pullback.snd _ _ = SSet.const
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) :=
      (congrArg (((w ≫ e.inv) ≫ (fibre _ _).ι) ≫ ·) (Y.keptMap_comp.symm.trans hp)).trans
        ((Category.assoc _ _ _).trans ((congrArg ((w ≫ e.inv) ≫ ·)
          (fibre_ι_comp p _)).trans (comp_const _ _)))
    have h₁ : ((w ≫ e.inv) ≫ (fibre _ _).ι) ≫ Y.kept =
        (((w ≫ e.inv) ≫ InfinityCat.fibreMap Y.keptMap hp _) ≫ c.hom) ≫ (fibre _ _).ι := by
      rw [Category.assoc _ c.hom, hc, ← hκ, Category.assoc (w ≫ e.inv), Category.assoc (w ≫ e.inv)]
      exact congrArg ((w ≫ e.inv) ≫ ·) (Straightening.fibreMap_ι_assoc Y.keptMap hp _ _).symm
    have h := Y.isTransportOf_kept.comp_left ((w ≫ e.inv) ≫ (fibre _ _).ι)
    exact (h.of_eq h₀ ((Category.assoc _ _ _).trans hge) h₁).carries
  refine areNaturallyEquivalent_of_comp_isIso c.isIso_hom ?_
  rw [Category.assoc V', hPc]
  exact hk.unique hR hkept

/-- **Words of colours act on colours by tensor products.** -/
theorem nonempty_wordAction_colours_iso [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo Y.keptMap)
        (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {J : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (Y.keptMap ≫ pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {T} (hT : (qcohMonoidal hq (spreadPrestack X W (Labels.{u} m))).IsTensorProduct T) :
    Nonempty ((hoPair _ _ ⋙ mapHo (lift (snd _ _) (fst _ _) ≫ T)) ⋙ mapHo J ⋙ fibreHoAt _ _ _ ≅
      wordAction (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hten
        ((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht)
        (mapHo J ⋙ fibreHoAt _ _ _)) := by
  have hR := isCoCartesianFibration_representationFamily X W
  let p := pullback.snd (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))
  have : Quasicategory (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) :=
    quasicategory_qcoh _
  have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _) hR
  have hrp : IsCoCartesianFibration (Y.keptMap ≫ p) :=
    Y.keptMap_comp.symm ▸ .of_isPullback (.of_hasPullback _ _) hR
  have := quasicategory_tensorObj (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})
    (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})
  obtain ⟨_, _, _, hN⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_refl (lift (snd _ _) (fst _ _) ≫ T))
  obtain ⟨w, hw, hforget, hact⟩ := Y.exists_twoColours hN.isTensorOfSheaves rfl hP hJ
  obtain ⟨i⟩ := nonempty_wordAction_iso hp.1 hrp.1 hten ht hw hforget hact
  exact ⟨eqToIso (congrArg (hoPair _ _ ⋙ · ⋙ fibreHoAt _ _ _) (mapHo_comp _ J).symm) ≪≫ i⟩

/-- **Words of colours act by tensor products** on all colours. -/
theorem exists_wordAction_colours_iso
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo Y.keptMap)
        (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {J : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (Y.keptMap ≫ pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    ∃ Φ : (mapHo Y.keptMap ⋙ indexFunctor (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))).Fiber
          (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) ⥤ sheafColours (spreadPrestack X W (Labels.{u} m)),
      Φ.IsEquivalence ∧ Nonempty ((mapHo J ⋙ fibreHoAt _ _ _) ⋙ Φ ≅ toSheafColours _) ∧
        Nonempty (wordAction hten ((mapHo P ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht) (𝟭 _) ⋙ Φ ≅
            CategoryTheory.Prod.swap _ _ ⋙ Φ.prod (toSheafColours _) ⋙ tensor _) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hR := isCoCartesianFibration_representationFamily X W
  let C := (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})
  let p := pullback.snd (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (spreadPrestack X W (Labels.{u} m)))
  obtain ⟨i⟩ := nonempty_wordAction_colours_iso Y hten ht hP hJ hT
  obtain ⟨j⟩ := nonempty_tensor_families_iso hT (snd C C) (fst C C)
  have hJ' : (mapHo J ⋙ fibreHoAt p Y.keptMap _).IsEquivalence := by
    have sN : IsPullback (pullback.fst (representationFamily.proj X W)
        (nerveMap LabelledOperator.colours)) (Y.keptMap ≫ p) (representationFamily.proj X W)
          (nerveMap LabelledOperator.colours) := Y.keptMap_comp.symm ▸ .of_hasPullback _ _
    obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sN
      (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
      (v := nerveEquiv.symm (LanglandsTheory.RanTuples.wholeObj.{u} m))
      (ComposableArrows.ext₀ (colours_moduleObject _))
    have hE := isEquivalence_fromSpreadSheaves X W m
    have hJe : J = fromSpreadSheaves X W m ≫ e.inv := by
      rw [Iso.eq_comp_inv]
      refine (cancel_mono (fibre _ _).ι).1 ?_
      rw [Category.assoc, he]
      exact hJ
    have := Y.quasicategory_newColours
    have := hR.1
    have := hE.2.1
    have : (mapHo J).IsEquivalence :=
      isEquivalence_hoFunctor_map (hJe ▸ hE.comp (isEquivalence_of_isIso e.inv))
    have := isEquivalence_fibreHoAt p Y.keptMap (IsCoCartesianFibration.of_isPullback sN hR).1
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    exact Functor.isEquivalence_trans (mapHo J) _
  exact exists_wordAction_tensor_iso hJ' (hoPair_comp_fst C C) (hoPair_comp_snd C C) i
    (isEquivalence_underlyingToColours _) j

end SatakeTheory
