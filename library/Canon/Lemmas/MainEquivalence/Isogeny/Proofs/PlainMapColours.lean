import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CrystalColours

/-!
# The universal transformation at crystals, for maps with unital values

Let `S` be a map from the categories of representations to half-twisted crystals that keeps values
and colimits, is the identity on crystals on tuples of points, and has unital values: a Satake map
of any group.  Let `Φ` be a map from the family over the sources of `S` to the spectral family that
keeps the colours, corepresented on modules without labels by an arrow from the structure sheaf.
The transformation of orbits that this arrow gives is universal at crystals on the tuples of points.

## Main results

* `SatakeTheory.CoarseFunctor.exists_constants_of_isUnitalAt`: constants of half-twisted crystals.
* `SatakeTheory.CoarseFunctor.exists_universalTransformation_of_isUnitalAt`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hG : HopfAlgebra.IsReductive k H)

include hG

/-- **A map with the values of a Satake map at the trivial representations has unital values**. -/
theorem isUnitalAt_satakeFamily_of_hasUnitValues {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} (hη : IsClassifyingStack k Hd η)
    (hS : UnitAssociative.HasUnitValues P S) :
    IsUnitalAt (satakeFamily.proj hχ S) (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)
      (IsTrivialColour X η) := by
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  exact isUnitalAt_satakeFamily_of_actsAsProjection hχ (hG' L χ hχ) hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_hasUnitValues hG hS hχ (hG' L χ hχ) hL hA)

variable (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hiE : InfinityCat.IsEquivalence i)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

include hS hI hU hiE hi

section Constants

attribute [local instance] preadditiveColours hasShiftColours

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The pullback of a module without labels has constants**: it is the value of each shift of the
unit at a module without labels, and the arrows from values at this shift are given by arrows of
modules. -/
theorem exists_constants_of_isUnitalAt (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    {V : newColours (representationFamily.proj X BG) ⊗ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ⟶
        relabelled (plainProj (satakeFamily.proj hχ S))}
    (h : ActsWithValues (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (fst _ _) (snd _ _ ≫ (fibre _ _).ι) V) {m : ℕ}
    {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {U : ColoursQCoh hq (tuplesDeRham X (Labels.{u} m)) ⥤
      ((truncation 2).obj (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})).HomotopyCategory}
    (hE : U ⋙ hoToColours hq _ ≅ 𝟭 _)
    {y : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})}
    {x' : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{u + 1})}
    (hx' : Carries (plainProj (satakeFamily.proj hχ S)) (x := PlainOperator.moduleObject 0)
      (y := PlainOperator.moduleObject (m + 1))
      (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
        (Fin.elim0 : Fin 0 → Fin (m + 1))) y x')
    {x : (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι) (n : ℤ) :
    ∃ y, Nonempty ((U.prod (𝟭 _) ⋙ (mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫
          J)).prod (𝟭 _) ⋙ hoValues V h.comp_eq _).obj ((pullbackColourMap hq (toPoint _)).obj
            ((𝟙_ (ColoursQCoh hq (point k)))⟦n⟧), y) ≅ HomotopyCategory.mk x) ∧
      HasConstants (pullbackColourMap hq (toPoint _))
        (U.prod (𝟭 _) ⋙ (mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫
          J)).prod (𝟭 _) ⋙ hoValues V h.comp_eq _) (HomotopyCategory.mk (i.app _ A))
            ((𝟙_ _)⟦n⟧) y := by
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS (hG' L χ hχ) hL hA
  have := hQ.1
  have hQC (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨_, _⟩ : (mapHo (halfTwisted L).ι).Full ∧ (mapHo (halfTwisted L).ι).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : (mapHo (halfTwistedProd L (pointsStack X (Labels.{u} m))).ι).Full ∧
      (mapHo (halfTwistedProd L (pointsStack X (Labels.{u} m))).ι).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham)
  obtain ⟨b, hb, -⟩ := exists_exteriorPairs hT
  -- half-twisted crystals on bundles with a tuple of points
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq
    (isIso_fibreMap_of_card_eq_zero (hχ := hχ) hS.choose (Y := moduleObject.{u + 1} (m + 1)) rfl)
    (isEquivalence_crystalsToFibre (hG' L χ hχ) (m + 1))
  obtain ⟨M, hM, hMD⟩ := exists_relabelled (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hD
  have hM' : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre (hG' L χ hχ) (m + 1) ≫ (fibre _ _).ι :=
    (congrArg (· ≫ pullback.fst _ S) hMD).trans ((Category.assoc _ _ _).trans
      (((congrArg (D ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) hD')))
  have : (mapHo i).IsEquivalence := isEquivalence_hoFunctor_map hiE
  have : (mapHo M).IsEquivalence := isEquivalence_hoFunctor_map hM
  obtain ⟨γ⟩ := nonempty_hoValues_iso (.of_isPullback (.of_hasPullback _ _) hQ)
    (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (satakeFamily_colours_proj hχ hS))
    (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS (hG' L χ hχ) hL hA))
    (fun P => exists_value_satakeFamily hχ hS (hG' L χ hχ) hL hA
      (PlainOperator.forgetColours.app P) (fun _ => rfl) Function.bijective_id _) h
    (C := underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J) (i := i) (b := b) (M := M)
    (actsWithValues_crystals hS hI hU (hG' L χ hχ) hL hA hi hJ hM' hT (V := fst _ _)
      (N := snd _ _) (N' := b) hb)
  obtain ⟨B, ⟨β⟩⟩ := exists_bundleModule_iso hS (hG' L χ hχ) hL hA hi hiE hM' hx' hx
  obtain ⟨B', ⟨e⟩⟩ := exists_shift_halfTwisted (hq := hq) (hoObj B) (-n)
  obtain ⟨s⟩ := nonempty_shiftedValue_iso hT hb hE γ (J := halfTwistedFst L _)
    (Subcomplex.lift_ι _ _) e
  obtain ⟨Ψ, _, ⟨ψ⟩⟩ := exists_isLeftAdjoint_halfTwisted (hm := hq) hG A
  refine ⟨(mapHo i).obj B', ⟨s ≪≫ β⟩, hasConstants_exteriorProducts hT hb hE γ (K := hoObj A)
    (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
      _) (isIso_lift_bundlePart X (squareRootGerbe L) (Labels.{u} m)) (fun F => ?_) n _⟩
  have hE (Z : Prestack k) : (hoToColours hq Z).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hq Z)
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwisted L).ι).toFunctor.Full ∧
      (hoFunctor.map (halfTwisted L).ι).toFunctor.Faithful := ⟨‹_›, ‹_›⟩
  let I := (hoFunctor.map (halfTwisted L).ι).toFunctor ⋙ hoToColours hq (squareRootGerbe L).deRham
  exact ⟨_, _, bijective_map_comp_counit (Adjunction.ofIsLeftAdjoint Ψ) (I := I)
    (U := hoToColours hq (point k))
    (G := pullbackColourMap hq (toPoint _) ⋙ MonoidalCategory.tensorRight (I.obj (hoObj A))) ψ F⟩

end Constants

/-- **A corepresenting arrow gives a transformation of orbits that is universal at crystals** on the
tuples of points, for the arrows to pullbacks of modules without labels. -/
theorem exists_universalTransformation_of_isUnitalAt
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    [InnerFibration (pullback.snd (plainProj (spectralFamily.proj X BG)) (nerveMap relabel))]
    (hW : IsPerfectArtinStack (localSystems X BG)) (hjE : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    (hO : sheafClass O = 1)
    (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    (YB : OrbitEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (j.app _ O))
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hΦc : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (u : Edge (j.app _ O) ((InfinityCat.fibreMap Φ hΦ _).app _ (i.app _ A)))
    (hu : ∀ y : (fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective fun g : HomotopyCategory.mk (i.app _ A) ⟶ HomotopyCategory.mk y =>
        HomotopyCategory.homMk u.toTruncated ≫ (mapHo (InfinityCat.fibreMap Φ hΦ _)).map g) :
    ∃ (θ : newColours (representationFamily.proj X BG) ⊗ Δ[1] ⟶
        relabelled (plainProj (spectralFamily.proj X BG)))
      (θ₀ : ι₀ ≫ θ = YB.orbit) (θ₁ : ι₁ ≫ θ = YA.orbit ≫ relabelledMap Φ hΦ)
      (hθ : θ ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _),
      IsInvertibleTransformation (θ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
        spectralFamily.keepColours X BG) ∧
      ∀ {m : ℕ} {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
        (_ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
        (N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
        {y : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})}
        {x' : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{u + 1})}
        (_ : Carries (plainProj (satakeFamily.proj hχ S)) (x := PlainOperator.moduleObject 0)
          (y := PlainOperator.moduleObject (m + 1))
          (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
            (Fin.elim0 : Fin 0 → Fin (m + 1))) y x')
        {x : (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) _⦋0⦌}
        (_ : SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι),
        IsUniversalAt hΦ θ₀ θ₁ hθ
          ((underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J).app _ N) x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hR := isCoCartesianFibration_representationFamily X BG
  have hQ₁ := isCoCartesianFibration_satakeFamily hχ hS (hG' L χ hχ) hL hA
  have hQ₂ := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ₁
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hQ₂
  have hcol₁ := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hcol₂ := plainPart_colours (spectralFamily.keepColours_proj X BG)
  have hcc₁ := isCoCartesianEdge_plainPart_colours hQ₁
    (isCoCartesianEdge_satakeFamily_colours hχ hS (hG' L χ hχ) hL hA)
  have hcc₂ := isCoCartesianEdge_plainPart_colours hQ₂
    (isCoCartesianEdge_spectralFamily_keepColours X BG)
  have hid₁ P := exists_value_satakeFamily hχ hS (hG' L χ hχ) hL hA
    (PlainOperator.forgetColours.app P) (fun _ => rfl) Function.bijective_id hcol₁
  have hid₂ P := exists_value_spectralFamily X BG (PlainOperator.forgetColours.app P)
    (fun _ => rfl) Function.bijective_id hcol₂
  have := hq₁.1
  have := (hq₁.of_isPullback (.of_hasPullback _ (nerveMap relabel.{u + 1}))).1
  -- the values of colours on modules without labels
  obtain ⟨V₁, h₁⟩ := exists_actsWithValues hq₁ hR hcol₁ hcc₁ hid₁ (fst _ _) (snd _ _)
  obtain ⟨V₂, h₂⟩ := exists_actsWithValues hq₂ hR hcol₂ hcc₂ hid₂ (fst _ _) (snd _ _)
  obtain ⟨θ, θ₀, θ₁, hθ, hθc, key⟩ := exists_orbitTransformation_of_edge hΦ YA YB h₁ h₂ hq₁ hq₂ hR
    hcol₁ hcol₂ hcc₁ hcc₂ hid₁ hid₂ hcc hΦc u
  refine ⟨θ, θ₀, θ₁, hθ, hθc, fun {m J} hJ N {y x'} hx' {x} hx => ?_⟩
  obtain ⟨l, hl⟩ := key (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨p⟩ := nonempty_tuplePoint X (Labels.{u} m)
  let E := hoToColours hq (tuplesDeRham X (Labels.{u} m))
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq _)
  let U := E.inv
  have : U.EssSurj := E.isEquivalence_inv.essSurj
  have hE : U ⋙ E ≅ 𝟭 _ := E.asEquivalence.counitIso
  exact (hl _ _).2 (bijective_values_of_units (U := U) p l
    (fun y => by
      obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
      exact hu y)
    (W := mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J))
    (exists_constants_of_isUnitalAt hG hS hI hU hiE hi A h₁ hJ hE hx' hx)
    (hasConstants_localSystems hW hjE hj hO h₂ hJ hE) (HomotopyCategory.mk N))

end SatakeTheory.CoarseFunctor

end
