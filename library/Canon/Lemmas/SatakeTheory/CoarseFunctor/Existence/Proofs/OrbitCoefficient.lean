import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.OrbitValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PointCoefficient
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.NewModules
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TrivialAction
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coefficient
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues

/-!
# The coefficient is global sections of the Langlands functor

The family over the sources of a Satake map is embedded in the sections of colours by the orbit of
a half-twisted crystal `A`, and the spectral family by restriction of colours to tuples of points.
For crystals on tuples as colours, the universal colour of a half-twisted crystal `F` has the
complex of arrows from `A` to `F` as its fibre at a tuple, and that of a sheaf on local systems its
global sections.  So a map between the families that is compatible with the embeddings takes the
functor that `A` corepresents to global sections.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_coefficient_fibreValue`: half-twisted crystals.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_sections_fibreValue`: sheaves on local systems.
* `SatakeTheory.CoarseFunctor.isRightAdjointOn_of_orbits`: maps of families.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat LanglandsStatement DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsTheory LanglandsTheory.ModuleLabels LanglandsSpectral
  SatakeTheory.ModuleFibre SatakeTheory.Tori InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Tensor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- A functor that tensors pullbacks with a sheaf is the twisted pullback. -/
theorem areNaturallyEquivalent_of_isTensorWith {Z D : Prestack k}
    {K : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {f : Z ⟶ D} {T} (hT : (qcohMonoidal hq Z).IsTensorProduct T)
    {F : (QCoh D : SSet.{u + 1}) ⟶ QCoh Z} (hF : IsTensorWith K (underlyingPullback f) F) :
    AreNaturallyEquivalent F (twistedPullback hq f T K).hom := by
  obtain ⟨W, F', G₀, G₁, hF', hG₀, hG₁, h₀, h₁, h⟩ := hF
  have h' := FoundationalLemmas.areNaturallyEquivalent_tensor_fold hT hF' hG₀ hG₁ h₀ h₁
  have := quasicategory_qcoh Z
  refine h.symm.trans (h'.symm.trans ((congrArg (AreNaturallyEquivalent _) ?_).mp
    (areNaturallyEquivalent_refl _)))
  exact (congrArg (· ≫ T) (by rw [comp_lift, Category.comp_id, comp_const])).trans
    (Category.assoc (underlyingPullback f) (lift (𝟙 _) (SSet.const K)) T)

end Tensor

section Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {n : ℕ}
  (x : point k ⟶ tuplesDeRham X (Labels.{u} n))
  {T : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⊗
    (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})}
  (hT : (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} n))).IsTensorProduct T)
  {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
  {E : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels n))}
  (hE : IsEquivalence E)
  (hE' : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG n ≫ (fibre _ _).ι)
  {P : ⟨_, hE.2.1⟩ ⟶ underlyingQCat (qcohMonoidal hq (tuplesDeRham X (Labels.{u} n)))}
  (adj : InfinityCat.Adjunction (twistedPullback hq (spreadProj X BG (Labels.{u} n)) T O ≫
    (ObjectProperty.homMk E : underlyingQCat (qcohMonoidal hq (spreadPrestack X BG _)) ⟶
      ⟨_, hE.2.1⟩)) P)

include hT hO hE' adj

/-- **The functor corepresented by a half-twisted crystal** is the fibre at a tuple of points of the
universal crystal on tuples with an arrow from its exterior product. -/
theorem areNaturallyEquivalent_coefficient_fibreValue {L : StackLine (bunStack X (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (hI : IsIdentityOnTuples S)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc : IsRightAdjointOn Ψ (𝟙 _) coeff) :
    AreNaturallyEquivalent coeff (i ≫ fibreMap Y.map Y.map_proj _ ≫
      SectionFamily.fibreValue (newLabels n) ≫ P.hom ≫ underlyingPullback x) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ).1
  have := (isCoCartesianFibration_representationFamily X BG).1
  have := quasicategory_qcoh (point k)
  have := quasicategory_qcoh (squareRootGerbe L).deRham
  have := quasicategory_qcoh (rootedTuples L (n + 1)).deRham
  let N := (halfTwistedFst L (pointsStack X (Labels.{u} n))).app _ A
  obtain ⟨TZ, hTZ⟩ :=
    Operators.exists_tensorProduct (qcohMonoidal hq (rootedTuples L (n + 1)).deRham)
  obtain ⟨TW, hTW⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (squareRootGerbe L).deRham)
  obtain ⟨κ, hκ⟩ := exists_exteriorProducts A n hTZ
  -- crystals on tuples act by exterior products
  obtain ⟨M, hM, hMD, hM'⟩ := exists_newModuleCrystals hS hG hL hA hi Y.toColourEmbedding n
  obtain ⟨e, he, hie⟩ := exists_moduleIso hG hi
  have hy := ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) (i.app (op ⦋0⦌) A)
  have hN : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      (SSet.const (e.hom.app _ (i.app _ A)) ≫ forgetSource hχ S _ : Δ[0] ⟶ _)
      (SSet.const N ≫ crystalsToFibre hG (n + 1)) := by
    refine (congrArg₂ (Carries _ _) ?_ ?_).mp ((carries_halfTwistedFst (L := L) hG hA (m := 0)
      (n := n + 1) (relabelModule _ Fin.elim0)).precomp (SSet.const A : Δ[0] ⟶ _))
    · exact (congrArg (SSet.const A ≫ ·) hie).symm.trans ((SSet.const_comp _ _).trans
        (SSet.const_comp (e.hom.app _ (i.app _ A)) (forgetSource hχ S _)).symm)
    · rfl
  have h₁ := areNaturallyEquivalent_orbit_twisted hS hI hG hL hA hy Y hE' hMD hT (O := O) hN
    (isAction_structureSheaf hS hU hG hL hA hN hO) hTZ hκ
  -- the universal crystals are a right adjoint
  have := hE.2.1
  have := hM.1
  obtain ⟨R, ⟨adjR⟩, hR⟩ := Y.exists_rightAdjoint_fibreValue (newLabels n) adj
    (κ := (ObjectProperty.homMk κ : underlyingQCat (qcohMonoidal hq (tuplesDeRham X _)) ⟶
      ⟨_, hM.1⟩)) hM hM' ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr h₁)
  -- the fibre at the point
  have hA' : Quasicategory (halfTwisted L : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨adjG⟩ := nonempty_adjunction_of_isRightAdjointOn
    (C := underlyingQCat (qcohMonoidal hq (point k))) (D := ⟨_, hA'⟩) (Ψ := ObjectProperty.homMk Ψ)
    (c := ObjectProperty.homMk coeff) hc
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwisted L).ι).toFunctor.Full ∧
    (hoFunctor.map (halfTwisted L).ι).toFunctor.Faithful :=
      OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwistedProd L (pointsStack X _)).ι).toFunctor.Full ∧
    (hoFunctor.map (halfTwistedProd L (pointsStack X (Labels.{u} n))).ι).toFunctor.Faithful :=
      OneLabel.full_faithful_fullSubcomplex_ι _
  have hZ : IsIso (prod.lift (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _))
      (actingTuple L (id : Fin (n + 1) → _))) := by
    rw [actingTuple_eq_tuplePart]
    exact isIso_lift_bundlePart X (squareRootGerbe L) (Labels.{u} n)
  have h₂ := areNaturallyEquivalent_coefficient_point
    (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
      (Labels.{u} n)) hZ x hTW hTZ (y := A.1) adjG (areNaturallyEquivalent_of_isTensorWith hTW hΨ)
    adjR ((congrArg (AreNaturallyEquivalent · _) hκ).mpr (areNaturallyEquivalent_refl _))
    (a := halfTwistedFst L (pointsStack X (Labels.{u} n))) (Subcomplex.lift_ι _ _)
    areNaturallyEquivalent_of_comp_ι
  have h₃ := hR.comp_right (underlyingPullback x)
  simp only [Category.assoc] at h₃
  exact h₂.trans h₃.symm

omit [Algebra.FiniteType k H] [IsProper X.hom] in
/-- **Global sections of sheaves on local systems** are the fibre at a tuple of points of the
universal crystal on tuples with an arrow from its pullback. -/
theorem areNaturallyEquivalent_sections_fibreValue (hW : IsPerfectArtinStack (localSystems X BG))
    {col : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}
    (Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      col) (hY : HasRestrictionValues (fromTupleSheaves X BG) Y)
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {Γ : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adjΓ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X BG))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) Γ) :
    AreNaturallyEquivalent (j ≫ fibreMap Y.map Y.map_proj _ ≫
      SectionFamily.fibreValue (newLabels n) ≫ P.hom ≫ underlyingPullback x) Γ.hom := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  have := (isCoCartesianFibration_representationFamily X BG).1
  obtain ⟨M, hM, hMD, h₀⟩ := exists_newModuleSheaves (isEquivalence_fromTupleSheaves X BG) hB
    (Tori.carries_fromTupleSheaves X BG) Y (hj.trans (by rw [← fromSheaves_eq])) n
  have := hE.2.1
  have := hM.1
  have : Quasicategory (fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
    (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm
      ⟨PlainOperator.moduleObject 0, n, Fin.elim0⟩) : SSet.{u + 1}) := hM.2.1
  exact Y.areNaturallyEquivalent_fibreValue_point hq hW x adjΓ (newLabels n) adj hM h₀
    (((hY Fin.elim0 hE' hMD).comp_left _).symm.trans
      ((areNaturallyEquivalent_restrictToTuple hq hT hO).comp_right M))

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **A map of families takes the coefficient to global sections**, if it is compatible with the
embeddings in the sections of colours by the orbit of the half-twisted crystal `A` that corepresents
the coefficient, and by restriction to tuples of points. -/
theorem isRightAdjointOn_of_orbits (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hW : IsPerfectArtinStack (localSystems X BG)) (hS : IsSatakeMap P Pd η S)
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)} (hc : IsRightAdjointOn Ψ (𝟙 _) coeff)
    -- the embeddings
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {col : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      col) (hYB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    -- the map
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hcj : AreNaturallyEquivalent (i ≫ fibreMap Φ hΦ _) (c ≫ j)) :
    IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_qcoh (point k)
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hG' L χ hχ) hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hG' L χ hχ) hL hA)
  -- crystals on tuples as colours
  obtain ⟨x⟩ := nonempty_tuplePoint X (Labels.{u} 0)
  let Z := spreadPrestack X BG (Labels.{u} 0)
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq Z)
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses Z)
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin 1)
  obtain ⟨G, ⟨a⟩⟩ := exists_pushforward_spreadProj (X := X) (J := Labels.{u} 0) hη hGd hq
  obtain ⟨Q, ⟨a'⟩, -⟩ := exists_adjunction_twistedPullback hq hT (O := O) (O' := O)
    (by rw [hO, mul_one]) a
  obtain ⟨F, ⟨b⟩, -⟩ := exists_adjoints_of_isEquivalence (C := underlyingQCat (qcohMonoidal hq Z))
    (D := ⟨_, hE.2.1⟩) (Φ := ObjectProperty.homMk E) hE
  obtain ⟨b⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨b⟩
  obtain ⟨d⟩ := a'.nonempty_comp b
  obtain ⟨Γ, adjΓ, -⟩ := exists_pushforward_toPoint hq (localSystems X BG) hW.2.1 hW.2.2
  -- both functors are fibres of the universal crystals at a tuple
  have h₁ := areNaturallyEquivalent_coefficient_fibreValue x hT hO hE hE' d hS.1 (hG' L χ hχ) hL hA
    hS.2.1 hU hi YA hΨ hc
  have h₂ := areNaturallyEquivalent_sections_fibreValue x hT hO hE hE' d hW YB hYB hj adjΓ
  let m : (nerve PlainOperator.{u + 1}) _⦋0⦌ := nerveEquiv.symm (PlainOperator.moduleObject 0)
  have h := AreNaturallyEquivalentOver.fibreMap (hF := by rw [Category.assoc, YB.map_proj, hΦ])
    (hG := YA.map_proj) hΦY m
  rw [show InfinityCat.fibreMap (Φ ≫ YB.map) _ m = fibreMap Φ hΦ m ≫ fibreMap YB.map YB.map_proj m
    from (cancel_mono (fibre _ _).ι).1 rfl] at h
  let V := SectionFamily.fibreValue (newLabels 0) ≫ (F ≫ Q).hom ≫ underlyingPullback x
  refine (isRightAdjointOn_iff adjΓ c coeff).2 (h₁.trans (((h.comp_right V).comp_left i).symm.trans
    ((hcj.comp_right (fibreMap YB.map YB.map_proj m ≫ V)).trans (h₂.comp_left c))))

end SatakeTheory.CoarseFunctor

end
