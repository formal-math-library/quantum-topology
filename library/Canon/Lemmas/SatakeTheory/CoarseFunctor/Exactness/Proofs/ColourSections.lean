import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.AdjointValues

/-!
# Sections of colours of the image of a Langlands functor

Let `c` be a Langlands functor whose coefficient is corepresented by the half-twisted crystal `A`.
Maps from colours, restricted to tuples of points of the curve, to the image `c M` of a half-twisted
crystal `M` are the same as maps from the values of the colours on `A` to `M`, with the tuples as
parameters.

## Main results

* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_orbit`: the orbit of a half-twisted crystal.
* `SatakeTheory.CoarseFunctor.exists_sectionsIso`: sections of colours under Langlands functors.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Functors that agree with a left adjoint up to an equivalence are left adjoints. -/
theorem nonempty_adjunction_of_isEquivalence {A B D : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory D] {F : A ⟶ B} {m : B ⟶ D} (hm : InfinityCat.IsEquivalence m) {g : A ⟶ D}
    (h : AreNaturallyEquivalent (F ≫ m) g) {r : D ⟶ A}
    (a : (hoFunctor.map g).toFunctor ⊣ (hoFunctor.map r).toFunctor) :
    Nonempty ((hoFunctor.map F).toFunctor ⊣ (hoFunctor.map (m ≫ r)).toFunctor) := by
  have := isEquivalence_hoFunctor_map hm
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  let E := (hoFunctor.map m).toFunctor
  rw [hoFunctor.map_comp] at i ⊢
  let i' : (hoFunctor.map F).toFunctor ⋙ E ≅ (hoFunctor.map g).toFunctor := i
  exact ⟨(a.comp E.asEquivalence.symm.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerRight i'.symm E.inv ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)⟩

section Orbit

open LabelledOperator

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {s m : ℕ}
  {l : Fin s → Fin (m + 1)}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
  {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
  (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι) {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

include hL hA hi hJ hM in
/-- **The orbit of a half-twisted crystal** consists of the values of colours on it. -/
theorem areNaturallyEquivalent_orbit
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) :
    AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const A) ≫ b) ≫ M)
      (J ≫ InfinityCat.fibreMap Y.orbit Y.orbit_comp _) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have hQ' : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hQ
  have := hQ'.1
  have hcol := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have h := hb.precomp (lift (𝟙 _) (SSet.const A))
  rw [lift_fst_assoc, lift_snd_assoc] at h
  have h₁ := actsWithValues_of_isAction hS hG hL hA hi hJ hM
    ((congrArg (IsAction χ hχ id _ _) (Category.assoc _ _ _)).mpr h)
  have h₂ := (actsWithValues_orbit hQ' hR Y).comp_left (J ≫ (fibre _ _).ι)
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  have h₃ := h₁.equivalent hQ' hR hcol (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    (fun P => exists_value_satakeFamily hχ hS hG hL hA (PlainOperator.forgetColours.app P)
      (fun _ => rfl) Function.bijective_id hcol) h₂ (by
        have e : SSet.const A ≫ i ≫ (fibre _ _).ι =
            (J ≫ (fibre _ _).ι) ≫ SSet.const (i.app _ A) ≫ (fibre _ _).ι := by
          rw [SSet.const_comp (i.app _ A), SSet.comp_const]
          exact SSet.const_comp _ _
        exact (congrArg (AreNaturallyEquivalentOver _ _ ·) e).mp
          (CatTransfer.areNaturallyEquivalentOver_rfl _))
  refine areNaturallyEquivalent_of_ι ?_
  have h₄ : InfinityCat.fibreMap Y.orbit Y.orbit_comp (nerveEquiv.symm
      (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1})) ≫ (fibre _ _).ι =
    (fibre _ _).ι ≫ Y.orbit := Subcomplex.lift_ι _ _
  rw [Category.assoc] at h₂ h₃
  rw [Category.assoc J, h₄]
  exact h₃

end Orbit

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

/-- **Sections of colours of the image of a half-twisted crystal** under a Langlands functor: the
restriction of sheaves to tuples of points and the values of colours on the corepresenting crystal
have right adjoints, which correspond. -/
theorem exists_sectionsIso (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι)) (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS.1 hG' b) :
    ∃ (r : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
          QCoh (spreadPrestack X BG (Labels.{u} m)))
      (r' : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
          QCoh (spreadPrestack X BG (Labels.{u} m))),
      Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) b).flip.obj (hoObj A) ⊣
        StableHomotopy.map _ (isStableCategory_qcoh _) r) ∧
      Nonempty (hoPull (restrictToTuple X BG (Labels.{u} m)) ⊣
        StableHomotopy.map _ (isStableCategory_qcoh _) r') ∧
      AreNaturallyEquivalent (c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m)) ≫ r')
        (halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ r) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  have hj' := hj
  rw [← fromSheaves_eq] at hj
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X BG))
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  obtain ⟨YB, -, hVB⟩ := exists_structureSheafOrbit x₀ hη
    (LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη) hO hj
  obtain ⟨χ₀, hχ₀, i₀, hi₀, h⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA hc hje hj hO YB hVB
  obtain ⟨i, hi⟩ := exists_fromBunSheaves_plain (hχ := hχ) hS.1.choose
  obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i.app _ A)
  obtain ⟨YA₀⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ₀ hGd hη hS.1 (i₀.app _ A)
  have := quasicategory_colourSectionsOver (isCoCartesianFibration_representationFamily X BG)
    (PlainOperator.moduleObject 0)
  have := (isCoCartesianFibration_representationFamily X BG).1
  have : InnerFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours)) := ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have := quasicategory_fibre (pullback.snd (representationFamily.proj X BG)
    (nerveMap LabelledOperator.colours)) ((fibre (nerveMap LabelledOperator.proj) _).ι.app _
      (Tori.newLabels m))
  have e := (equivalent_sections_of_isDetRatio hG hS.1 hi hi₀ YA YA₀).trans (h YA₀)
  have hL := (leftFibrations_chains (X := X) hG).1
  have hQ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS.1 hG' hL hQ)).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  obtain ⟨V, hV, hV'⟩ := exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin (m + 1))
  obtain ⟨RA, ⟨aA⟩, hRA⟩ := YA.exists_adjoint_fibreValue (Tori.newLabels m) hV
  obtain ⟨RB, ⟨aB⟩, hRB⟩ := YB.exists_adjoint_fibreValue (Tori.newLabels m) hV
  obtain ⟨MA, hMA, hMA', hMA₀⟩ :=
    exists_newModuleCrystals hS.1 hG' hL hQ hi YA.toColourEmbedding m
  obtain ⟨MB, hMB, hMB', hMB₀⟩ := exists_relabelled_moduleSheaves
    (isEquivalence_fromTupleSheaves X BG) hB (Tori.carries_fromTupleSheaves X BG)
    YB.toColourEmbedding hj' ⟨m, Fin.elim0⟩
  have := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
  have (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  have := hMA.2.1
  have := hMB.2.1
  have := hV.2.1
  obtain ⟨a⟩ := nonempty_adjunction_of_isEquivalence hMA
    (areNaturallyEquivalent_orbit hS.1 hG' hL hQ hi hV' hMA' YA hb) aA
  obtain ⟨a'⟩ := nonempty_adjunction_of_isEquivalence hMB (hVB _ hV' hMB') aB
  refine ⟨MA ≫ RA, MB ≫ RB, ⟨?_⟩, ⟨a'⟩, hV.cancel_right ?_⟩
  · rw [StableHomotopy.map₂_flip_obj]
    exact a
  · have h₁ := hMA₀.comp_right (RA ≫ V)
    have h₂ := hRA.comp_left i
    have h₃ := (hMB₀.comp_right (RB ≫ V)).comp_left c
    have h₄ := hRB.comp_left (c ≫ j)
    have h₅ := e.comp_right (SectionFamily.fibreValue (Tori.newLabels m))
    simp only [Category.assoc] at h₁ h₂ h₃ h₄ h₅ ⊢
    exact h₃.symm.trans (h₄.trans (h₅.symm.trans (h₂.symm.trans h₁)))

end SatakeTheory.CoarseFunctor

end
