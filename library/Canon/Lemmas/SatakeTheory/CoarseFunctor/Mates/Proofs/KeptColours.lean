import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.DualColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.KeptActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.RelabelledColimits
import Canon.Lemmas.SatakeTheory.Tori.Mates.SpreadFamilies
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PlainFibres
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.DiagonalEdges

/-!
# Families whose universal colours keep the action of one colour

Let the colours of a family over the Hecke operad be sheaves on the spread prestacks of the
classifying stack of a connected reductive group.  The universal colours of the family keep
coCartesian edges along the action of one colour at all labels of a module, if this action and the
universal colours preserve small colimits, if structure sheaves act by equivalences, and if crystals
keep the couniversal arrows to enough modules.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main result

* `SatakeTheory.CoarseFunctor.keeps_actOn`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet LanglandsSpectral LanglandsTheory SegalAction SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- **Universal colours keep the action of one colour**, if this action and the universal colours
preserve small colimits, if the structure sheaf acts by equivalences, and if crystals keep the
couniversal arrows to enough modules. -/
theorem keeps_actOn {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
    (hQ : IsCoCartesianFibration Q) {col : A ⟶ representationFamily X B}
    {hcol : col ≫ representationFamily.proj X B = Q ≫ nerveMap HeckeActionOperad.algebraPart}
    (hcc : ∀ e, IsCoCartesianEdge Q e →
      IsCoCartesianEdge (representationFamily.proj X B) (col.app _ e))
    (hid : ∀ {Z : HeckeActionOperad.{u + 1}} {t : ℕ} (f : Z ⟶ HeckeActionOperad.moduleObject t),
      Z.scalars.card = 0 → (∀ a, f.act a = none) → Function.Bijective f.label →
        IdentifiesFibre hcol f)
    {m : ℕ} {N : SSet.{u + 1}}
    {D : N ⟶ fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1)))}
    (hD : IsEquivalence D)
    {Y : ColourEmbedding (plainProj Q) (representationFamily.proj X B) (pullback.fst _ _ ≫ col)}
    (hb : ∀ {g b}, IsPair hcol (ModuleFibre.forgetColours (wholeObj m) (m + 1))
      (fst _ N ≫ fromSpreadSheaves X B m) (snd _ _ ≫ D) g →
        Carries Q (ModuleFibre.colourAction m id) g b → PreservesColimitsInEachVariable.{u} b)
    (hR : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Y.adjoint Y.isOver.2.1
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))))
    (hu : ∀ (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
          (mapHo (moduleColours (plainPart_colours hcol)))
            (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
      (ht : ForgetsColours m (toModuleAlone
        (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
      {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (relabelledProj (representationFamily.proj X B))
            (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
      (_ : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
      {O : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
      (_ : sheafClass O = 1), (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))).IsEquivalence)
    {S : Set (N _⦋0⦌)} (hS : GeneratesUnderColimits (fun K => ∀ n, Small.{u} (K.obj n)) S)
    (h : ∀ (hq : IsCoCartesianFibration (plainProj Q))
      (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
        (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
      (hten' : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
        (mapHo (moduleColours (plainPart_colours hcol)))
          (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
      (ht : ForgetsColours m (toModuleAlone
        (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
      {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (relabelledProj (representationFamily.proj X B))
            (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
      (_ : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
      {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (Y.keptMap ≫ relabelledProj (representationFamily.proj X B))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
      (_ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
      {M : N ⟶ fibre (pullback.snd (plainProj Q) (nerveMap relabel))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
      (_ : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D ≫ (fibre _ _).ι),
      let w := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
        fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
      let t := wordValues hten w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
      ∀ x ∈ S, ∃ V n, (∀ V', KeepsCouniversal (Y.orbitHom hq
        (isCoCartesianFibration_representationFamily X B) (plainPart_colours hcol))
          hten hten' t (w.obj V') n) ∧ Nonempty (hten'.valueFiber (w.obj V) n ≅
            (mapHo M ⋙ hoFibre (moduleColours_comp (plainPart_colours hcol)) _).obj (hoObj x))) :
    Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) := by
  have hr := isCoCartesianFibration_representationFamily X B
  have hq : IsCoCartesianFibration (plainProj Q) := .of_isPullback (.of_hasPullback _ _) hQ
  have hcol' := plainPart_colours hcol
  have hcc' := isCoCartesianEdge_plainPart_colours hQ hcc
  have hid' {Z : PlainOperator.{u + 1}} {n : ℕ} (f : Z ⟶ PlainOperator.moduleObject n)
      (hact : ∀ a, HeckeActionOperad.Hom.act f a = none)
      (hlabel : Function.Bijective (HeckeActionOperad.Hom.label f)) :=
    exists_value_of_identifiesFibre f (hid (PlainOperator.toHecke.map f) rfl hact hlabel) hcol'
  have hten := Y.isTensored_keptMap hr (exists_isEquivalence_lift_representations X B) m
  have hten' := isTensored_moduleColours hq hr hcol' hcc' hid' m
  have ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) := ⟨_, rfl⟩
  have ht₁ : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m)) := ⟨_, rfl⟩
  obtain ⟨P, hPe, hP⟩ := exists_spreadSheaves_of_isPullback
    (IsPullback.of_hasPullback (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
    (x := labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)
    (colours_moduleObject (Fin.elim0 : Fin 0 → _))
  obtain ⟨P₁, -, hP₁⟩ := exists_spreadSheaves_of_isPullback
    (IsPullback.of_hasPullback (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
    (x := labelled (steps 1) m) rfl
  obtain ⟨J, -, hJ⟩ := exists_spreadSheaves_of_isPullback
    (Y.keptMap_comp.symm ▸ IsPullback.of_hasPullback (representationFamily.proj X B)
      (nerveMap LabelledOperator.colours)) (x := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
    (colours_moduleObject _)
  obtain ⟨M, hM, hM'⟩ := exists_relabelled (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hD
  obtain ⟨_, _, -, ⟨β⟩, -⟩ := exists_wordAction_crystals_iso Y hten ht hP hJ
  have h₀ {O} (hO : sheafClass O = 1) := isEquivalence_act_of_tensor β (G := hoObj O) <| by
    obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hO
    exact Functor.isEquivalence_of_iso
      ((tensoringRight _).mapIso i ≪≫ rightUnitorNatIso _).symm
  refine keeps_actOn_of_values Y hten ht hP ht₁ hP₁ hJ hPe hq hcol' hcc' hid' hM
    (fun h₁ h₂ h₃ => preservesColimitsInEachVariable_relabelled hQ hP hb hM' h₁ h₂ h₃) hR hten' hη
    hH hL hS
    (fun hO n _ _ hc V => ?_) (fun j _ hV _ hD n _ _ hc V => ?_) (h hq hten hten' ht hP hJ hM')
  · have := h₀ hO
    have := hu hten' ht hP hO
    exact bijective_actHom_of_isEquivalence _ hten hten' _ hc V
  · exact bijective_actHom_step _ hten hten' hP hP₁ ht ht₁ (fun _ => h₀)
      (fun _ => hu hten' ht hP) j hV hD hc V

end SatakeTheory.CoarseFunctor

end
