import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableIsomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.GeneratedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.StepAction
import Canon.Lemmas.SatakeTheory.Tori.Mates.CounitWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourColimits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CrystalParts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.GeneratedModules
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.KeptGenerators
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SheafProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpreadActions

/-!
# Universal colours keep the action of one colour

Let `B` be the classifying stack of a reductive group and let a family of operators have colours
that are sheaves on the spread prestacks of `B`.  The universal colours of the family keep
coCartesian edges along the action of one colour at all labels of a module, if crystals keep the
couniversal arrows among the arrows out of values of crystals, and if dualisable sheaves on `B` that
act at one label keep all couniversal arrows.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.keepsCouniversal_spread`: sheaves on the spread prestack.
* `SatakeTheory.CoarseFunctor.keeps_actOn_of_crystals`: the criterion.
* `SatakeTheory.CoarseFunctor.keeps_actOn_of_values`: the criterion with generators.
-/

universe v u' u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet LanglandsSpectral SegalAction SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

/-- A product of words that keep all couniversal arrows keeps them. -/
theorem keepsCouniversal_of_product {𝒟 𝒜 𝒳 𝒩 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳]
    [Category* 𝒩] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
    {F : LinearHom q r r'} {hr : IsTensored q r o T} {hr' : IsTensored q r' o T}
    {A O W : Word q o T} (P : WordProduct A O W) (hO : ∀ n, KeepsCouniversal F hr hr' (𝟭 _) O n)
    (hW : ∀ n, KeepsCouniversal F hr hr' (𝟭 _) W n) (n) : KeepsCouniversal F hr hr' (𝟭 _) A n :=
  fun _ _ he G => P.bijective_actHom F hr hr' (hO _ (hW n he) G)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {m : ℕ} {E : SSet.{u + 1}}
  {q : E ⟶ nerve PlainOperator.{u + 1}} {col : E ⟶ representationFamily X B}
  (Y : ColourEmbedding q (representationFamily.proj X B) col)
  (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
    (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (relabelledProj (representationFamily.proj X B))
      (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  (ht₁ : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m)))
  {P₁ : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    fibre (relabelledProj (representationFamily.proj X B))
      (nerveEquiv.symm (labelled (steps.{u + 1} 1) m))}
  (hP₁ : P₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B 0 ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (Y.keptMap ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)

section Sheaves

variable (hB : IsPerfectArtinStack B) (hB' : IsDerivedStack B.obj)
  {𝒩 : Type u'} [Category.{v} 𝒩]
  {r' : 𝒩 ⥤
    ((truncation 2).obj (relabelledColours (representationFamily.proj X B))).HomotopyCategory}
  {F : LinearHom (indexFunctor (relabelledProj (representationFamily.proj X B)))
    (mapHo Y.keptMap) r'}
  {hten' : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B))) r'
    (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m)}

include hP hP₁ hJ hB hB'

/-- **Sheaves on the spread prestack keep couniversal arrows** if the unit and dualisable sheaves at
one label do so, and if crystals keep them among the arrows out of values of crystals. -/
theorem keepsCouniversal_spread
    [(F.fibreFunctor (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)).IsLeftAdjoint] :
    let w := (mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let w' := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let t := wordValues hten w' ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∀ (_ : ∀ {O}, sheafClass O = 1 → ∀ n, KeepsCouniversal F hten hten' (𝟭 _) (w.obj (hoObj O)) n)
      (_ : ∀ (j : Fin (m + 1)) {V : sheafColours B}, (∃ A, Nonempty (ExactPairing V A)) →
        ∀ {D}, sheafClass D = pullbackClass (entryValue X B ⟨0⟩) (toSkeleton V) →
          ∀ n, KeepsCouniversal F hten hten' (𝟭 _) (((mapHo P₁ ⋙ fibreToFiber _ _) ⋙
            fibreWord (actUpTo j (Fin.last 1)) ht₁).obj (hoObj D)) n)
      {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
      (_ : ∀ n, KeepsCouniversal F hten hten' t (w'.obj (hoObj N)) n)
      {v : Labels.{u} m → sheafColours B} (_ : ∀ i, ∃ A, Nonempty (ExactPairing (v i) A)) {A}
      (_ : sheafClass A = pullbackClass (spreadProj X B (Labels.{u} m)) (sheafClass N) *
        spreadClass X fun i => toSkeleton (v i)) (n),
          KeepsCouniversal F hten hten' (𝟭 _) (w.obj (hoObj A)) n := by
  intro w w' t h₀ h₁ N hN v hv A hA n
  have hdual {x : Labels.{u} m → sheafColours B} (hx : ∀ i, ∃ A, Nonempty (ExactPairing (x i) A))
      {O} (hO : sheafClass O = spreadClass X fun i => toSkeleton (x i)) :
      ∀ n, KeepsCouniversal F hten hten' (𝟭 _) (w.obj (hoObj O)) n :=
    of_steps (s := fun j => actUpTo j (Fin.last 1)) (fun _ => rfl)
      (fun j => act_actUpTo j (Fin.last 1) 0) hP hP₁ ht ht₁ (v := fun i => toSkeleton (x i))
      (R := fun W => ∀ n, KeepsCouniversal F hten hten' (𝟭 _) W n) (fun O hO => h₀ hO)
      (fun j D hD U V ⟨Q⟩ hU => keepsCouniversal_of_product Q (h₁ j (hx ⟨j⟩) hD) hU) hO
  let L := {x : Labels.{u} m → sheafColours B // ∀ i, ∃ A, Nonempty (ExactPairing (x i) A)}
  choose O hO using fun l : L => exists_sheafClass_eq (Y := spreadPrestack X B (Labels.{u} m))
    (spreadClass X fun i => toSkeleton (l.1 i))
  choose C hC using fun l : L => exists_sheafClass_eq (Y := spreadPrestack X B (Labels.{u} m))
    (spreadClass X (fun i => toSkeleton (l.1 i)) *
      pullbackClass (spreadProj X B (Labels.{u} m)) (sheafClass N))
  let N' := (underlyingPullback (spreadProj X B (Labels.{u} m))).app (op ⦋0⦌) N
  have hN' : sheafClass N' = pullbackClass (spreadProj X B (Labels.{u} m)) (sheafClass N) :=
    (pullbackClass_sheafClass _ N).symm
  obtain ⟨Φ, hΦ, ⟨e⟩, ⟨β⟩, ⟨β'⟩⟩ := exists_wordAction_crystals_iso Y hten ht hP hJ
  have hiso {V V'} (v : V ⟶ V')
      (h : ∀ l, IsColocal t (valueMap hten (𝟙 (w.obj (hoObj (O l)))) v)) : IsIso v := by
    have := quasicategory_dgAlgebra k
    have hm := isCoCartesianFamily_moduleFamilyProj k
    have : IsIso (Φ.map v) := isIso_of_isColocal_spread X (hm := hm) hB hB' fun x hx K hK => by
      obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hK.trans (hO ⟨x, hx⟩).symm)
      exact ((isColocal_map_valueMap_iff β).1 ((isColocal_wordValues_iff β' e).1
        (h ⟨x, hx⟩))).of_iso (e₁ := Φ.map v ▷ K) (whiskerLeftIso _ i) (whiskerLeftIso _ i)
          (whisker_exchange _ _)
    exact isIso_of_reflects_iso v Φ
  have hcrystal (n) : KeepsCouniversal F hten hten' (𝟭 _) (w.obj (hoObj N')) n := fun U c hc V =>
    bijective_actHom_of_twists F hten hten' (Adjunction.ofIsLeftAdjoint _) t
      (W := w.obj (hoObj N')) (O := fun l => w.obj (hoObj (O l)))
      (A := fun l => w.obj (hoObj (C l)))
      (fun l => (nonempty_wordProduct hP ht (by rw [hC, hO, hN'])).some)
      (fun l => (nonempty_wordProduct hP ht (by rw [hC, hO, hN', mul_comm])).some)
      (fun l _ M _ hc => hdual l.2 (hO l) M hc) hiso (fun {_ M _} hc => hN M hc) hc V
  obtain ⟨Q⟩ := nonempty_wordProduct hP ht (A := A) (B := O ⟨v, hv⟩) (C := N')
    (by rw [hA, hO, hN', mul_comm])
  exact keepsCouniversal_of_product Q (hdual hv (hO _)) hcrystal n

end Sheaves

variable (hPe : IsEquivalence P) (hq : IsCoCartesianFibration q)
  (hcol : col ≫ representationFamily.proj X B = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e →
    IsCoCartesianEdge (representationFamily.proj X B) (col.app _ e))
  (hid : ∀ {X : PlainOperator.{u + 1}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
    (∀ a, HeckeActionOperad.Hom.act f a = none) →
    Function.Bijective (HeckeActionOperad.Hom.label f) →
    ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsAssociatedFunctor q (nerve.edgeMk f) F ∧
        IsEquivalence (lift (LanglandsTheory.colourMap hcol _) F))
  {N : SSet.{u + 1}} {M : N ⟶ fibre (pullback.snd q (nerveMap relabel))
    (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))} (hM : IsEquivalence M)
  (hb : ∀ {a b}, AreNaturallyEquivalent
    (a ≫ InfinityCat.fibreMap (moduleColours hcol) (moduleColours_comp hcol) _) (fst _ N ≫ P) →
      Carries (pullback.snd q (nerveMap relabel))
        (toModuleAlone (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) a
          (snd _ _ ≫ M) →
        Carries (pullback.snd q (nerveMap relabel)) (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) a b →
          PreservesColimitsInEachVariable.{u} b)
  (hR : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Y.adjoint Y.isOver.2.1
    (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))))

include hP hPe hq hcc hid hM hb hR

omit [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Pairs of a colour and a module, with the action of the colour on modules and on their universal
colours. -/
theorem exists_actedPairs :
    ∃ a, IsEquivalence a ∧ AreNaturallyEquivalent
        (a ≫ InfinityCat.fibreMap (moduleColours hcol) (moduleColours_comp hcol) _) (fst _ N ≫ P) ∧
      Carries (pullback.snd q (nerveMap relabel))
        (toModuleAlone (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) a
          (snd _ _ ≫ M) ∧
      (∃ b, Carries (pullback.snd q (nerveMap relabel)) (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) a b ∧
        PreservesColimitsInEachVariable.{u} b) ∧
      ∃ c, Carries (pullback.snd (representationFamily.proj X B) (nerveMap colours))
        (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) (a ≫ InfinityCat.fibreMap Y.adjoint Y.isOver.2.1 _) c ∧
          PreservesColimitsInEachVariable.{u} c := by
  have hr := isCoCartesianFibration_representationFamily X B
  have hpq : IsCoCartesianFibration (pullback.snd q (nerveMap relabel)) :=
    .of_isPullback (.of_hasPullback _ _) hq
  have := hM.1
  have := hM.2.1
  obtain ⟨a, hae, ha, haM⟩ := exists_relabelledPairs hq hr hcol hid hPe hM
  obtain ⟨b, hb₁⟩ := exists_carries hpq (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) a
  obtain ⟨c, hc₁⟩ := exists_carries (.of_isPullback (.of_hasPullback _ _) hr)
    (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) (a ≫ InfinityCat.fibreMap Y.adjoint Y.isOver.2.1 _)
  exact ⟨a, hae, ha, haM, ⟨b, hb₁, hb ha haM hb₁⟩, c, hc₁,
    Y.preservesColimitsInEachVariable_of_carries hq hcol hcc hid hP
      (PresentableObj.preservesSmallColimits_comp hM.preservesSmallColimits hR) ha haM hc₁⟩

variable (hten' : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
    (mapHo (moduleColours hcol)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)

include hP₁ hJ hη hH

/-- **Universal colours keep the action of one colour** if the unit and dualisable sheaves at one
label keep couniversal arrows, crystals keep them among the arrows out of values of crystals, and
the action and the universal colours preserve small colimits. -/
theorem keeps_actOn_of_crystals :
    let F := Y.orbitHom hq (isCoCartesianFibration_representationFamily X B) hcol
    let w := (mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let w' := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let t := wordValues hten w' ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∀ (_ : ∀ {O}, sheafClass O = 1 → ∀ n, KeepsCouniversal F hten hten' (𝟭 _) (w.obj (hoObj O)) n)
      (_ : ∀ (j : Fin (m + 1)) {V : sheafColours B}, (∃ A, Nonempty (ExactPairing V A)) →
        ∀ {D}, sheafClass D = pullbackClass (entryValue X B ⟨0⟩) (toSkeleton V) →
          ∀ n, KeepsCouniversal F hten hten' (𝟭 _) (((mapHo P₁ ⋙ fibreToFiber _ _) ⋙
            fibreWord (actUpTo j (Fin.last 1)) ht₁).obj (hoObj D)) n)
      (_ : ∀ V n, KeepsCouniversal F hten hten' t (w'.obj V) n),
      Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) := by
  intro F w w' t h₀ h₁ h₂
  have hr := isCoCartesianFibration_representationFamily X B
  have : Algebra.Smooth k H := hH.1
  have hB := isPerfectArtinStack_of_isClassifyingStack hη
  have := hPe.1
  have := hM.1
  obtain ⟨a, hae, ha, haM, ⟨b, hb₁, hb'⟩, c, hc₁, hc'⟩ :=
    exists_actedPairs Y hP hPe hq hcol hcc hid hM hb hR
  refine Y.keeps_of_generators hq hr hcol hten hten' ht hae ha haM hb₁ hb' hc₁ hc' hR
    (generatesUnderColimits_dualisable X hη hH (Labels.{u} m)) fun V ⟨v, hv, N, hVN⟩ _ _ _ he => ?_
  have hpq : IsCoCartesianFibration (pullback.snd q (nerveMap relabel)) :=
    .of_isPullback (.of_hasPullback _ _) hq
  have := hpq.1
  have := Y.quasicategory_relabelled
  have := isLeftAdjoint_fibreFunctor (F := F) Y.adjunction.homotopyCategoryAdjunction
    (Y.isHomLift_adjoint hcol) (Y.isHomLift_counit hcol) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
  exact keepsCouniversal_spread Y hten ht hP ht₁ hP₁ hJ hB hη.2.1 h₀ h₁ (h₂ (hoObj N)) hv hVN _ he

/-- **Universal colours keep the action of one colour** also if crystals keep the couniversal arrows
to a set of modules whose values under crystals generate all modules under colimits. -/
theorem keeps_actOn_of_values [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hL : IsPerfectArtinStack (localSystems X B)) {S : Set (N _⦋0⦌)}
    (hS : GeneratesUnderColimits (fun K => ∀ n, Small.{u} (K.obj n)) S) :
    let F := Y.orbitHom hq (isCoCartesianFibration_representationFamily X B) hcol
    let w := (mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let w' := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let t := wordValues hten w' ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∀ (_ : ∀ {O}, sheafClass O = 1 → ∀ n, KeepsCouniversal F hten hten' (𝟭 _) (w.obj (hoObj O)) n)
      (_ : ∀ (j : Fin (m + 1)) {V : sheafColours B}, (∃ A, Nonempty (ExactPairing V A)) →
        ∀ {D}, sheafClass D = pullbackClass (entryValue X B ⟨0⟩) (toSkeleton V) →
          ∀ n, KeepsCouniversal F hten hten' (𝟭 _) (((mapHo P₁ ⋙ fibreToFiber _ _) ⋙
            fibreWord (actUpTo j (Fin.last 1)) ht₁).obj (hoObj D)) n)
      (_ : ∀ x ∈ S, ∃ V n, (∀ V', KeepsCouniversal F hten hten' t (w'.obj V') n) ∧
        Nonempty (hten'.valueFiber (w'.obj V) n ≅
          (mapHo M ⋙ hoFibre (moduleColours_comp hcol) _).obj (hoObj x))),
      Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) := by
  intro F w w' t h₀ h₁ h
  obtain ⟨a, hae, ha, haM, ⟨b, hb₁, hb'⟩, c, hc₁, hc'⟩ :=
    exists_actedPairs Y hP hPe hq hcol hcc hid hM hb hR
  have := quasicategory_qcoh (tuplesDeRham X (Labels.{u} m))
  obtain ⟨G, hG, hτ⟩ := exists_crystalPart Y hten ht hP hJ hη hH hL
  exact keeps_actOn_of_crystals Y hten ht hP ht₁ hP₁ hJ hPe hq hcol hcc hid hM hb hR hten' hη hH
    h₀ h₁ (keepsCouniversal_of_values Y hq (isCoCartesianFibration_representationFamily X B) hcol
      hten hten' ht hP hM ha haM hb₁ hb' hc₁ hc' hR hG hτ hS
      (fun V _ _ _ => isColocal_valueMap_crystals Y hten ht hP hJ hη hH hL V) h)

end SatakeTheory.CoarseFunctor
