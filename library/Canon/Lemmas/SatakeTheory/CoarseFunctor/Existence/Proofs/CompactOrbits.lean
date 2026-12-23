import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.DualAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ModuleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TensorValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Dualisable colours keep compact values

Let the family over the sources of a Satake map be embedded in the sections of colours.  If the
value of a colour is compact, so is that of its tensor product with a dualisable sheaf at one label:
the action of this sheaf has a right adjoint that preserves coproducts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.isCardinalCompact_of_adjunction`: left adjoints and compact objects.
* `SatakeTheory.CoarseFunctor.isCardinalCompact_orbit_of_dualisable`: the values.
-/

universe w u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral
  SegalAction ClassicalLanglands LanglandsTheory InfinityFoundations CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Left adjoints keep compact objects** of a stable infinity-category, if their right adjoints
preserve coproducts: a version for the homotopy category. -/
theorem isCardinalCompact_of_adjunction [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)] {M : SSet.{u}}
    (hM : IsStableCategory M) (hMc : SSet.IsCocomplete.{w} M) {C : Type u₁} [Category.{v₁} C]
    (H : hoFunctor.obj M ⥤ C) [H.IsEquivalence] {A R : C ⥤ C} (adj : A ⊣ R)
    (hR : ∀ I : Type w, PreservesColimitsOfShape (Discrete I) R) {x x' : M _⦋0⦌}
    (i : H.obj (hoObj x') ≅ A.obj (H.obj (hoObj x)))
    (hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x' := by
  have := hM.quasicategory
  obtain ⟨_, _, _, _, _, -, -⟩ := exists_isTriangulated_hoFunctor M hM
  have : HasCoproducts.{w} (hoFunctor.obj M) := DiscreteDiagram.hasCoproducts.{w, u} hMc
  let E := H.asEquivalence
  let a := (E.toAdjunction.comp adj).comp E.symm.toAdjunction
  have : (E.symm.inverse ⋙ R ⋙ E.inverse).Additive := by
    have := hasFiniteCoproducts_of_hasCoproducts.{w} (hoFunctor.obj M)
    have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := hoFunctor.obj M)
    have := a.rightAdjoint_preservesLimits
    exact Functor.additive_of_preserves_binary_products _
  rw [isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hM hMc] at hx ⊢
  have (I : Type w) : PreservesColimitsOfShape (Discrete I) (E.symm.inverse ⋙ R ⋙ E.inverse) := by
    have := hR I
    have : PreservesColimitsOfShape (Discrete I) E.symm.inverse :=
      inferInstanceAs (PreservesColimitsOfShape (Discrete I) H)
    infer_instance
  exact (factorsFiniteSums.{w} _).prop_of_iso
    (E.inverse.mapIso i.symm ≪≫ (E.unitIso.app (hoObj x')).symm) (factorsFiniteSums_obj a hx)

open LabelledOperator ColourEmbedding

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {m : ℕ}
  (hu : ∀ {N : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) : SSet.{u + 1})}
      {g : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
        (nerveEquiv.symm (ModuleFibre.withModule (wholeObj m) (m + 1))) : SSet.{u + 1})},
      IsPair (satakeFamily_colours_proj hχ hS) (ModuleFibre.forgetColours (wholeObj m) (m + 1))
        (SSet.const (structureSheaf _) ≫ fromSpreadSheaves X BG m) N g →
          Carries (satakeFamily.proj hχ S) (ModuleFibre.colourAction m id) g N)
  (Y : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S))
  {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)

include hH hG hu hV in
/-- **Dualisable colours at one label keep compact values**, if the structure sheaf keeps each
module. -/
theorem isCardinalCompact_orbit_of_dualisable (j : Labels.{u} m) {U : sheafColours BG}
    (hU : ∃ A, Nonempty (ExactPairing U A))
    {Z Z' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass Z' = sheafClass Z * pullbackClass (Tori.entryValue X BG j) (toSkeleton U))
    (hZ : SSet.IsCardinalCompact.{u} Cardinal.aleph0
      ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z)) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0
      ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z') := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := isCoCartesianFibration_representationFamily X BG
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hcol := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hten := Y.isTensored_keptMap hR (exists_isEquivalence_lift_representations X BG) m
  have hten' := isTensored_moduleColours hq hR hcol (isCoCartesianEdge_plainPart_colours hQ
    (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
      (fun f ha hl => exists_value_satakeFamily hχ hS hG hL hA f ha hl hcol) m
  have ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)),
      P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι := by
    obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
      (representationFamily.proj X BG) (nerveMap (relabel ⋙ PlainOperator.colours)))
      (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
      (v := nerveEquiv.symm (wholeObj.{u} m)) (ComposableArrows.ext₀
        (colours_moduleObject (Fin.elim0 : Fin 0 → _)))
    exact ⟨fromSpreadSheaves X BG m ≫ c.inv, by rw [Category.assoc, ← hc, c.inv_hom_id_assoc]⟩
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryValue X BG j) (toSkeleton U))
  obtain ⟨A, ⟨_⟩⟩ := hU
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryValue X BG j) (toSkeleton A))
  have := isEquivalence_act_satakeFamily hH hS hG hten' hP ht hu (O := structureSheaf _)
    (by rw [sheafClass_structureSheaf]; exact isUnit_one)
  obtain ⟨adj⟩ := nonempty_act_adjunction hten' hP ht j U A hO hO'
  obtain ⟨i⟩ := nonempty_orbit_tensor_iso Y hq hcol hten hten' ht hP hV
    (h.trans (congrArg (_ * ·) hO.symm))
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
    (s := nerveEquiv.symm (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  obtain ⟨hs, hc⟩ := isStableCategory_fibre_satakeFamily hS hG (m + 1)
  have hs' := isStableCategory_of_iso e.symm hs
  have := hs.quasicategory
  have := hs'.quasicategory
  have hp : IsCoCartesianFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel.{u + 1})) := .of_isPullback (.of_hasPullback _ _) hq
  have := hp.1
  have := Y.quasicategory_relabelled
  let F : hoFunctor.obj (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel.{u + 1})) _ : SSet.{u + 1}) ⥤ _ :=
      hoFibre (moduleColours_comp hcol) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
  have : F.IsEquivalence := isEquivalence_hoFibre (moduleColours_comp hcol) _
  exact isCardinalCompact_of_adjunction hs'
    (FurtherTheory.hasSmallColimits_of_isEquivalence (isEquivalence_of_isIso e.inv) hc) F adj
      (preservesCoproducts_act_satakeFamily hH hS hG hten' hP ht O') i hZ

end SatakeTheory.CoarseFunctor

end
