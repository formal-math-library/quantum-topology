import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.OrbitEdges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SpectralEdges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.CounitColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CrystalColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.InvertibleMate
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LabelledMate
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.MateSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RestrictedModules

/-!
# Maps to sections of colours, for maps corepresented by the structure sheaf

Let `A` be a half-twisted crystal and `Φ` a map from the family over the sources of a Satake map to
the spectral family that keeps the colours.  Let an arrow from the structure sheaf of the local
systems to `Φ A` identify the maps from `A` to a half-twisted crystal with the maps from the
structure sheaf to its image.  The orbits of `A` and of the structure sheaf give maps to sections of
colours.  On modules without labels `Φ` carries the one to the other.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_map_of_corepresenting`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

attribute [local instance] quasicategory_fibre

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  (hjE : InfinityCat.IsEquivalence j) (hO : sheafClass O = 1)
  (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
  (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  (YB : OrbitEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (j.app _ O))
  (hV : HasRestrictionValues (fromTupleSheaves X BG) YB.toColourEmbedding)

include hG hGd hη hS hi hj hjE hO hA hV in
/-- **The maps to sections of colours agree** on modules without labels, for a map of families whose
value at the one vacuum object is corepresented by the structure sheaf. -/
theorem equivalent_map_of_corepresenting
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hΦc : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (u : Edge (j.app _ O) ((InfinityCat.fibreMap Φ hΦ _).app _ (i.app _ A)))
    (hu : ∀ y : (fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective fun g : HomotopyCategory.mk (i.app _ A) ⟶ HomotopyCategory.mk y =>
        HomotopyCategory.homMk u.toTruncated ≫ (mapHo (InfinityCat.fibreMap Φ hΦ _)).map g) :
    AreNaturallyEquivalentOver (SectionFamily.proj _ _)
      ((fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι ≫ YA.map)
      ((fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι ≫ Φ ≫ YB.map) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hQ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hr := isCoCartesianFibration_representationFamily X BG
  have hQA := isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hQ
  have hQB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQA
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hQB
  have hcol₁ := plainPart_colours (satakeFamily_colours_proj hχ hS.1)
  have hcol₂ := plainPart_colours (spectralFamily.keepColours_proj X BG)
  have hR := exists_isEquivalence_lift_representations X BG
  have hid₁ {Z : PlainOperator.{u + 1}} {n : ℕ} (f : Z ⟶ PlainOperator.moduleObject n)
      (hf : ∀ a, HeckeActionOperad.Hom.act f a = none)
      (hf' : Function.Bijective (HeckeActionOperad.Hom.label f)) :=
    exists_value_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hQ f hf hf' hcol₁
  have hid₂ {Z : PlainOperator.{u + 1}} {n : ℕ} (f : Z ⟶ PlainOperator.moduleObject n)
      (hf : ∀ a, HeckeActionOperad.Hom.act f a = none)
      (hf' : Function.Bijective (HeckeActionOperad.Hom.label f)) :=
    exists_value_spectralFamily X BG f hf hf' hcol₂
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : InnerFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap colours.{u + 1})) := (hr.of_isPullback (.of_hasPullback _ _)).1
  have : InnerFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap relabel.{u + 1})) := (hq₁.of_isPullback (.of_hasPullback _ _)).1
  have : InnerFibration (pullback.snd (plainProj (spectralFamily.proj X BG))
      (nerveMap relabel.{u + 1})) := (hq₂.of_isPullback (.of_hasPullback _ _)).1
  obtain ⟨θ, θ₀, θ₁, hθ, hθc, hθu⟩ := exists_universalTransformation hG hη hLS hS
    (isEquivalence_of_fromBunSheaves hi hG hS.1.choose) hi hjE hj hO YA YB hΦ hcc hΦc u hu
  obtain ⟨T, T₀, T₁, hT, hk, hTu⟩ := exists_mate_isUniversalAt hΦ θ₀ θ₁ hθ
    (YA.isInvertibleTransformation_counit hq₁ hr hcol₁ hid₁ hR)
    (YB.isInvertibleTransformation_counit hq₂ hr hcol₂ hid₂ hR) hΦc.areNaturallyEquivalent hθc
  have hKA {S₁ S₂ : LabelledOperator.{u + 1}} (f : S₁ ⟶ S₂)
      (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) : YA.Keeps f :=
    keeps_satakeFamily hG hGd hη hLS hS hi hA YA f hf
  have hKB {S₁ S₂ : LabelledOperator.{u + 1}} (f : S₁ ⟶ S₂)
      (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) : YB.Keeps f :=
    keeps_spectralFamily hη hGd hLS hV f hf
  refine equivalent_map_of_isIso_mateAt hΦ T₀ T₁ hT hr hq₂ hcc _ fun z' z S' x hz hx => ?_
  obtain ⟨hS', h₀⟩ := index_restrict YA.toColourEmbedding hx hz
  obtain ⟨o, m, l⟩ := S'
  obtain rfl : o = PlainOperator.moduleObject 0 := h₀
  obtain ⟨J, -, hJ⟩ := exists_newColours_of_spreadSheaves X BG (fun i : Fin (m + 1) => i)
  obtain ⟨x', hx', x'', hx''⟩ := exists_carries_restrict YA.toColourEmbedding hS' hz
  refine (isIso_mateAt_iff_of_labelled hΦ T₀ T₁ hT hr hq₁ hcc (fun S => hKA S.toLabelled
    inferInstance) (fun S => hKB S.toLabelled inferInstance)
      ((congrArg ((pullback.fst _ (nerveMap relabel)).app _) hx).trans hx')).2 ?_
  refine isIso_mateAt_of_crystals hGd hη hLS hΦ T₀ T₁ hT hq₁ hcol₁
    (isCoCartesianEdge_plainPart_colours hQA (isCoCartesianEdge_satakeFamily_colours hχ hS.1
      (hglobal L χ hχ) hlocal hQ)) hid₁ hcc hk hKA hKB
    (generatesUnderColimits_plainPart hS.1 hS.2.1 (hglobal L χ hχ) hlocal hQ
      (generatesUnderColimits_twistedExteriorCrystals hG L _))
    (preservesSmallColimits_adjoint_satakeFamily hG hGd hη hLS hS.1 hS.2.1 hi hA YA
      (fun e _ hO N => isAction_of_sheafClass_eq_one (hglobal L χ hχ) hlocal hG hS hQ e N hO)
      (T := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (n := m + 1) rfl)
    (preservesSmallColimits_adjoint_spectralFamily YB.toColourEmbedding hη hLS
      (fun l _ hE => hV.exists_values (isEquivalence_fromTupleSheaves X BG) l hE)
      (T := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (s := m + 1) rfl) (hcolim _) hJ
      (fun _ => Iff.rfl) ?_ x' ?_
  · rintro x ⟨y, x', hx', hx⟩ N
    exact (hTu _ x).1 (hθu hJ N hx' hx)
  · exact ⟨_, x'', hx''⟩

end SatakeTheory.CoarseFunctor

end
