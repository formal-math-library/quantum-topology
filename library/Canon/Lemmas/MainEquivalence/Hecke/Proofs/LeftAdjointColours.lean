import Canon.Lemmas.MainEquivalence.Hecke.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactValues

/-!
# The left adjoint of a Langlands functor at colours

A sheaf on the spread prestack gives a sheaf on local systems: its restriction to local systems with
a tuple of points, integrated over the points.  The left adjoint of a Langlands functor takes it to
the integral of the crystal that the sheaf makes, as a Hecke colour, from the value of the left
adjoint at the structure sheaf.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definitions and results

* `SatakeTheory.MainEquivalence.nonempty_iso_leftAdjoint_structureSheaf`: the value at the structure
  sheaf corepresents the coefficient.
* `SatakeTheory.MainEquivalence.hoRestrictToTuple`: sheaves on the spread prestack, on local systems.
* `SatakeTheory.MainEquivalence.nonempty_colour_iso`: **the left adjoint at colours**.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor SatakeTheory.Tori
open InfinityCat.FreeSections (mapHo_id)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A left adjoint, read through an equivalence. -/
theorem nonempty_adjunction_of_iso_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ C} {R : C ⥤ A} (a : F ⊣ R) {P : A ⥤ B} {M : B ⥤ C} [M.IsEquivalence]
    (e : F ≅ P ⋙ M) : Nonempty (P ⊣ M ⋙ R) :=
  ⟨(a.comp M.asEquivalence.symm.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft P M.asEquivalence.unitIso.symm ≪≫ P.rightUnitor)⟩

/-- A left adjoint on homotopy categories, read through an equivalence. -/
theorem nonempty_hoAdjunction_of_equivalence {A B C : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory C] {F : A ⟶ C} {R : C ⟶ A}
    (a : (hoFunctor.map F).toFunctor ⊣ (hoFunctor.map R).toFunctor) {P : A ⟶ B} {M : B ⟶ C}
    (hM : InfinityCat.IsEquivalence M) (h : AreNaturallyEquivalent F (P ≫ M)) :
    Nonempty ((hoFunctor.map P).toFunctor ⊣ (hoFunctor.map (M ≫ R)).toFunctor) := by
  have := isEquivalence_hoFunctor_map hM
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at i ⊢
  exact nonempty_adjunction_of_iso_comp a i

/-- The object of a universal arrow to a right adjoint is the value of the left adjoint. -/
theorem nonempty_iso_of_universal {C D : Type*} [Category* C] [Category* D] {e : C ⥤ D} {c : D ⥤ C}
    (adj : e ⊣ c) {x : C} {a : D} (u : x ⟶ c.obj a)
    (hu : ∀ y, Function.Bijective fun g : a ⟶ y => u ≫ c.map g) : Nonempty (a ≅ e.obj x) := by
  have : IsIso ((adj.homEquiv x a).symm u) := isIso_of_coyoneda_map_bijective _ fun y => by
    convert (adj.homEquiv x y).symm.bijective.comp (hu y) using 1
    funext g
    exact (adj.homEquiv_naturality_right_symm u g).symm
  exact ⟨(asIso ((adj.homEquiv x a).symm u)).symm⟩

/-- **The object that corepresents a coefficient** is the value of the left adjoint at the structure
sheaf. -/
theorem nonempty_iso_leftAdjoint_structureSheaf {k : Type u} [Field k] [CharZero k]
    {W : ClassicalPrestack k} {L : StackLine W} {Z : Prestack k}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι)) (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh Z}
    (hc : IsRightAdjointOn (underlyingPullback (toPoint Z)) c coeff)
    {e : StableHomotopy (isStableCategory_qcoh Z) ⥤ HoHalfTwisted L}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh Z) c) :
    Nonempty ((hoObj A : HoHalfTwisted L) ≅ e.obj (hoObj (structureSheaf Z))) := by
  have := (isStableCategory_halfTwisted L).quasicategory
  have := quasicategory_qcoh (point k)
  have := quasicategory_qcoh Z
  obtain ⟨ε, hε⟩ := exists_bijective_of_isRightAdjointOn hc
  obtain ⟨δ, hδ⟩ : ∃ δ : mapHo coeff ⋙ mapHo Ψ ⟶ 𝟭 _, ∀ v z, Function.Bijective
      fun g : v ⟶ (mapHo coeff).obj z => (mapHo Ψ).map g ≫ δ.app z :=
    mapHo_id (halfTwisted L : SSet.{u + 1}) ▸ exists_bijective_of_isRightAdjointOn hΨc
  obtain ⟨u, hu⟩ := exists_corepresentingArrow ε δ hε hδ (hoObj (structureSheaf (point k)))
  obtain ⟨a⟩ := nonempty_iso_of_isTensorWith hΨ
  obtain ⟨o⟩ := nonempty_iso_of_sheafClass_eq_one (sheafClass_structureSheaf Z)
  obtain ⟨i⟩ := nonempty_iso_of_universal adj u hu
  exact ⟨a.symm ≪≫ i ≪≫ e.mapIso o.symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : IsCompactlyCorepresented coeff)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n : ℕ}

/-- Sheaves on the spread prestack at the tuples of points on which a local system is given. -/
abbrev hoRestrictToTuple (X : Over (Spec (CommRingCat.of k))) (BG : Prestack k) (n : ℕ) :
    StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} n))) :=
  StableHomotopy.map _ _ (underlyingPullback (restrictToTuple X BG (Labels.{u} n)))

include hGd hη hcoeff hc adj in
/-- **The left adjoint of a Langlands functor at colours**: it takes the integral of `V` to that of
the value of `V`, as a Hecke colour, at the vacuum object, the value of the left adjoint at the
structure sheaf.  This is natural in `V`. -/
theorem nonempty_colour_iso
    {I : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} n))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adjI : I ⊣ StableHomotopy.map _ _ (underlyingPullback (forgetTuple X BG (Labels.{u} n))))
    {J : HoHalfTwistedProd L (pointsStack X (Labels.{u} n)) ⥤ HoHalfTwisted L}
    (adjJ : J ⊣ hoHalfTwistedFst L (pointsStack X (Labels.{u} n)))
    {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a) :
    Nonempty (hoRestrictToTuple X BG n ⋙ I ⋙ e ≅ hoSatake hG hS.1 n ⋙
      (hoHeckeValue hG a).flip.obj (e.obj (hoObj (structureSheaf (localSystems X BG)))) ⋙ J) := by
  obtain ⟨A, Ψ, hA, hΨ, hΨc⟩ := hcoeff
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  have hj' := hj
  rw [← fromSheaves_eq] at hj
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  have hO := sheafClass_structureSheaf (localSystems X BG)
  obtain ⟨YB, hff, hV⟩ := exists_structureSheafOrbit x₀ hη hLS hO hj
  obtain ⟨χ', hχ', i', hi', h⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA hc hje hj hO YB hV
  obtain ⟨i, hi⟩ := exists_bunModules (hS := hS.1) (hG := hC)
  obtain ⟨YA'⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ' hGd hη hS.1 (i'.app _ A)
  obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i.app _ A)
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS.1 hC hL hF)).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
  have h := (equivalent_sections_of_isDetRatio hG hS.1 hi hi' YA YA').trans (h YA')
  obtain ⟨V, hVe, hV'⟩ := exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin (n + 1))
  obtain ⟨RA, ⟨aA⟩, hRA⟩ := YA.exists_adjoint_fibreValue (Tori.newLabels n) hVe
  obtain ⟨RB, ⟨aB⟩, hRB⟩ := YB.exists_adjoint_fibreValue (Tori.newLabels n) hVe
  obtain ⟨MA, hMA, hMA', hMA₀⟩ := exists_newModuleCrystals hS.1 hC hL hF hi YA.toColourEmbedding n
  obtain ⟨MB, hMB, hMB', hMB₀⟩ := exists_relabelled_moduleSheaves
    (isEquivalence_fromTupleSheaves X BG) hB (Tori.carries_fromTupleSheaves X BG)
      YB.toColourEmbedding hj' ⟨n, Fin.elim0⟩
  -- quasicategories
  have : InnerFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel.{u + 1})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd (plainProj (spectralFamily.proj X BG))
      (nerveMap LabelledOperator.relabel.{u + 1})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours.{u + 1})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have hQA (s) : Quasicategory (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel)) s : SSet.{u + 1}) := quasicategory_fibre _ _
  have hQB (s) : Quasicategory (fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
    (nerveMap LabelledOperator.relabel)) s : SSet.{u + 1}) := quasicategory_fibre _ _
  have hQC (s) : Quasicategory (fibre (pullback.snd (representationFamily.proj X BG)
    (nerveMap LabelledOperator.colours)) s : SSet.{u + 1}) := quasicategory_fibre _ _
  have := (isStableCategory_halfTwisted L).quasicategory
  have hQ (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  -- the right adjoints
  have k₁ : AreNaturallyEquivalent (i ≫ SectionFamily.pairValue (Tori.newLabels n) YA.restrict
      YA.restrict_comp ≫ RA) (c ≫ j ≫ SectionFamily.pairValue (Tori.newLabels n) YB.restrict
        YB.restrict_comp ≫ RB) := by
    refine hVe.cancel_right ?_
    have h₁ := hRA.comp_left i
    have h₂ := h.comp_right (SectionFamily.fibreValue (Tori.newLabels n))
    have h₃ := hRB.comp_left (c ≫ j)
    simp only [Category.assoc] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃.symm)
  have k₂ : AreNaturallyEquivalent (halfTwistedFst L (pointsStack X (Labels.{u} n)) ≫ MA ≫ RA)
      (c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} n)) ≫ MB ≫ RB) := by
    have h₁ := hMA₀.comp_right RA
    have h₂ := (hMB₀.comp_right RB).comp_left c
    simp only [Category.assoc] at h₁ h₂
    exact h₁.symm.trans (k₁.trans h₂)
  -- the left adjoints
  obtain ⟨E, hE, hEι, hEo⟩ := (ha.isColourValue hS.1).exists_orbit hL hF hi YA hV'
  have hME : MA ≫ E = crystalsToFibre hC (n + 1) := (cancel_mono (fibre _ _).ι).1
    ((Category.assoc _ _ _).trans ((congrArg (MA ≫ ·) hEι).trans hMA'))
  have : Quasicategory (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm
      ⟨PlainOperator.moduleObject 0, n, Fin.elim0⟩) : SSet.{u + 1}) := hQA _
  have : Quasicategory (fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
    (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm
      ⟨PlainOperator.moduleObject 0, n, Fin.elim0⟩) : SSet.{u + 1}) := hQB _
  let b := lift (fst _ (halfTwisted L : SSet.{u + 1}) ≫ fromSpreadSheaves X BG n ≫
    fibreMap S hS.1.choose _) (snd _ _) ≫ a
  have k₃ : AreNaturallyEquivalent (V ≫ InfinityCat.fibreMap YA.orbit YA.orbit_comp _)
      ((lift (𝟙 _) (SSet.const A) ≫ b) ≫ MA) :=
    hE.cancel_right ((congrArg (AreNaturallyEquivalent _)
      ((Category.assoc _ MA E).trans (congrArg (_ ≫ ·) hME))).mpr hEo)
  have k₄ : AreNaturallyEquivalent (V ≫ InfinityCat.fibreMap YB.orbit YB.orbit_comp _)
      (underlyingPullback (restrictToTuple X BG (Labels n)) ≫ MB) := (hV _ hV' hMB').symm
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))).quasicategory
  obtain ⟨bA⟩ := nonempty_hoAdjunction_of_equivalence aA hMA k₃
  obtain ⟨bB⟩ := nonempty_hoAdjunction_of_equivalence aB hMB k₄
  obtain ⟨θ⟩ := k₂.nonempty_iso_hoFunctor
  have r₁ : (hoFunctor.map (halfTwistedFst L (pointsStack X (Labels.{u} n)) ≫ MA ≫ RA)).toFunctor =
      (hoFunctor.map (halfTwistedFst L (pointsStack X (Labels.{u} n)))).toFunctor ⋙
        (hoFunctor.map (MA ≫ RA)).toFunctor :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ (MA ≫ RA))
  have r₂ : (hoFunctor.map (c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} n)) ≫ MB ≫
      RB)).toFunctor = (hoFunctor.map c).toFunctor ⋙ (hoFunctor.map (underlyingPullback
        (forgetTuple X BG (Labels.{u} n)))).toFunctor ⋙ (hoFunctor.map (MB ≫ RB)).toFunctor :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp c _)).trans (congrArg (_ ⋙ ·)
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ (MB ≫ RB))))
  rw [r₁, r₂] at θ
  let ω := ((bB.comp adjI).comp adj).leftAdjointUniq ((bA.comp adjJ).ofNatIsoRight θ)
  -- the colours of sheaves
  have hP : lift (𝟙 (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})) (SSet.const A) ≫ b =
      (fromSpreadSheaves X BG n ≫ fibreMap S hS.1.choose _) ≫ lift (𝟙 _) (SSet.const A) ≫ a := by
    simp only [b]
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd, comp_lift_assoc, Category.comp_id]
    rfl
  have r₃ : StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_halfTwistedProd L _)
      (lift (𝟙 _) (SSet.const A) ≫ b) =
        hoSatake hG hS.1 n ⋙ (hoHeckeValue hG a).flip.obj (hoObj A) := by
    rw [hP]
    exact (StableHomotopy.map_comp (hD := isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n))) _ _).trans (congrArg (_ ⋙ ·)
        (StableHomotopy.map₂_flip_obj a A).symm)
  obtain ⟨hR, -⟩ := exists_plainMap_of_hasLanglandsLaws hG hS hLS hc hj
  obtain ⟨o⟩ := nonempty_iso_leftAdjoint_structureSheaf hΨ hΨc hR adj
  exact ⟨(Functor.associator _ _ _).symm ≪≫ ω ≪≫ Functor.isoWhiskerRight (eqToIso r₃) J ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      ((hoHeckeValue hG a).flip.mapIso o) J)⟩

end SatakeTheory.MainEquivalence

end
