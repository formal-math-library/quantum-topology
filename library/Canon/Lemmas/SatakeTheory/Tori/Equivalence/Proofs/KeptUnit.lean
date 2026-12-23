import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.LocalSystemsUnit
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.NewModules
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointSheaves
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coefficient
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TestObjects

/-!
# Maps of families fix the structure sheaf

Let the modules of a family over the operators of Hecke actions be the sheaves on the local systems
of a torus with tuples of points, and let a map to the spectral family turn its orbit of colours
into that of the spectral family.  On modules without labels the map is an endofunctor of the
sheaves on local systems.  It fixes the structure sheaf, up to equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.HasCharacterValues.exists_newValues`: values of colours at modules without labels
  correspond in the two families.
* `SatakeTheory.Tori.nonempty_iso_unitSheaf`: the structure sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra DerivedGeometry.Prestack LanglandsTheory.ModuleLabels
  LanglandsTheory.BunPicard AlgebraicGeometry.TrivialisedTorsor
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
  {colA : plainPart Q ⟶ representationFamily X BG}
  {YA : ColourEmbedding (plainProj Q) (representationFamily.proj X BG) colA}
  {colB : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}
  {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    colB}

/-- **The values of colours at modules without labels correspond** in the two families, for all
products of characters with crystals. -/
theorem HasCharacterValues.exists_newValues (hV : HasCharacterValues ψ D YA)
    (hQ : IsCoCartesianFibration Q) (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries Q f (D m) (underlyingPullback
        (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
    (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    {i : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι)
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj (spectralFamily.proj X BG))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0) ≫
        (fibre _ _).ι) {m : ℕ}
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels m))}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι) :
    ∃ (M : (QCoh (localSystemsWithTuples X BG (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
          (nerveMap LabelledOperator.relabel))
          ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels m)))
      (G : (fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
          (nerveMap LabelledOperator.relabel))
          ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
          ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels m))),
      IsEquivalence M ∧ IsEquivalence G ∧
      AreNaturallyEquivalent
        (j ≫ SectionFamily.pairValue (newLabels m) YB.restrict YB.restrict_comp)
        (underlyingPullback (forgetTuple X BG (Labels m)) ≫ M) ∧
      AreNaturallyEquivalent (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
        (E ≫ InfinityCat.fibreMap YB.orbit YB.orbit_comp _) ∧
      AreNaturallyEquivalent
        (i ≫ SectionFamily.pairValue (newLabels m) YA.restrict YA.restrict_comp)
        ((j ≫ SectionFamily.pairValue (newLabels m) YB.restrict YB.restrict_comp) ≫ G) ∧
      ∀ [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k)) {T}
        (_ : (qcohMonoidal hq (spreadPrestack X BG (Labels m))).IsTensorProduct T)
        (l : Labels m → Λ) {O} (_ : sheafClass O = characterClass X ψ (Labels m) (.ofAdd l)),
        AreNaturallyEquivalent
          ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
            InfinityCat.fibreMap YA.orbit YA.orbit_comp _)
          (((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
            InfinityCat.fibreMap YB.orbit YB.orbit_comp _) ≫ G) := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hDB := isEquivalence_fromTupleSheaves X BG
  obtain ⟨M, hM, hMD, hiM⟩ := exists_newModuleSheaves hD hQ hDc YA hi m
  obtain ⟨M', hM', hMD', hjM⟩ := exists_newModuleSheaves hDB hB (carries_fromTupleSheaves X BG) YB
    hj m
  have := hM.2.1
  have : Quasicategory (fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
    (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩) : SSet.{u + 1}) := hM.2.1
  obtain ⟨G, hG, hG'⟩ := exists_equivalence_comp hM hM'
  have key {C : SSet.{u + 1}} (g : C ⟶ (QCoh (localSystemsWithTuples X BG (Labels m)))) :
      AreNaturallyEquivalent (g ≫ M) ((g ≫ M') ≫ G) := by
    simpa only [Category.assoc] using hG'.comp_left g
  refine ⟨M', G, hM', hG, hjM, hVB Fin.elim0 hE hMD',
    hiM.trans ((key _).trans (hjM.comp_right G).symm), fun hq T hT l O hO => ?_⟩
  have k₀ := key ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫
    underlyingPullback (restrictToTuple X BG (Labels m)))
  rw [Category.assoc, Category.assoc] at k₀
  exact (hV Fin.elim0 hE hMD hq hT l hO).trans (k₀.trans
    ((hVB.hasCharacterValues hDB Fin.elim0 hE hMD' hq hT l hO).comp_right G).symm)

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  DivisionRing.toRatAlgebra

open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H Hd : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd] {Z : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {η : classifyingPoints k Hd ⟶ BG.obj}
  {r : ℕ} {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {O : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}

/-- **The structure sheaf of the local systems of a torus is kept** by a map of families that keeps
the orbits of colours. -/
theorem nonempty_iso_unitSheaf [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    -- the kernel of the torus
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (hO : Scheme.LineClass.mk _ O.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹) (hm : HasTensorValues m) (hm' : IsGroupTensorMap m)
    (hP : HasPoincareLaws M (O.pointFunctor.comp (bunLineMap X)) m P)
    (hW : IsPerfectArtinStack (localSystems X Z)) (hP' : IsTransformKernel hq P)
    (hη : IsClassifyingStack k Hd η) (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate ed i) η ζ (f i)) {g : (SheafClasses Z)ˣ}
    (hg : g.val = sheafClass M) {b : Λ → Fin r → ℤ} (hb : Function.Surjective b)
    (hψ : ∀ l, ψ (.ofAdd l) = ∏ i, Units.map (pullbackClass (f i)) (g ^ b l i))
    (hψw : HasWeights BG fun l : Λ => (ψ (.ofAdd l)).val)
    (hψc : ∀ l, (ψ l).val ∈ connectiveClasses BG) (hHd : HopfAlgebra.IsReductive k Hd)
    (x₀ : point k ⟶ tuplesDeRham X (Labels.{u} 0))
    -- the families
    (hQ : IsCoCartesianFibration Q) (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries Q f (D m) (underlyingPullback
        (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
    (hV : HasCharacterValues ψ D YA) (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
    -- the map
    {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X BG)}
    {hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj Q}
    (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    (hΦl : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))))
    {i : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι)
    (hie : IsEquivalence i)
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj (spectralFamily.proj X BG))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hje : IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0) ≫
        (fibre _ _).ι)
    {Ψ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hΨ : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (Ψ ≫ j)) :
    Nonempty ((hoFunctor.map Ψ).toFunctor.obj (unitSheaf (localSystems X BG)) ≅
      unitSheaf (localSystems X BG)) := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : InnerFibration (plainProj Q) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  have := (isCoCartesianFibration_representationFamily X BG).1
  have hq' := fun Y : Prestack k => quasicategory_qcoh Y
  have hLS := isPerfectArtinStack_localSystems X hη ed
  -- the parts of values of colours for families of characters
  choose E hE hE' using fun n : ℕ =>
    exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin (n + 1))
  choose N G hN hG h₀ h₁ h₂ h₃ using fun n => hV.exists_newValues hQ hD hDc hVB hi hj (hE' n)
  choose T hT using fun n : ℕ => Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels n)))
  choose V hV' using fun (n : ℕ) (l : Labels.{u} n → Λ) => exists_sheafClass_eq
    (characterClass X ψ (Labels n) (.ofAdd l) : SheafClasses (spreadPrestack X BG (Labels n)))
  obtain ⟨R, hR, hR'⟩ := exists_characterValues hq YB hη hHd hψw (hff _) hT hV' hE
  have hΨR (n : ℕ) (l : Labels.{u} n → Λ) := YA.areNaturallyEquivalent_comp_fibreValue YB
    (newLabels n) (hC := (hE n).2.1) (hR n l).some (e := 𝟙 _) (i := i) (j := j) (hG n)
    (by rw [Category.id_comp]; exact h₂ n) (h₃ n hq (hT n) l (hV' n l)) hΦ hΦY hΨ
  simp only [Category.id_comp] at hΨR
  -- global sections
  obtain ⟨S, ⟨adjS⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange (toPoint (localSystems X BG))
    (hq' _) (hq' _) hLS (isPerfectArtinStack_pointPrestack k)
  -- the sheaf at the trivial local system
  obtain ⟨-, w, -, -⟩ := exists_trivialLocalSystem X η
  obtain ⟨f', S', adj', y, θ, ⟨g'⟩, hθ⟩ := exists_pointSheaf hq hLS w
  have hK := nonempty_iso_of_smoothAlgebra hη hψw hQ hD hDc hV hVB hHd hψc hLS x₀ hff hΦY hi hje hj
    hΨ adj' g'
  have := hie.2.1
  have := hje.2.1
  have hΨl : SSet.PreservesSmallColimits.{u} Ψ := preservesSmallColimits_of_comp_isEquivalence hje
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hΨ).1
      (PresentableObj.preservesSmallColimits_comp hie.preservesSmallColimits hΦl))
  have hΨS : AreNaturallyEquivalent (Ψ ≫ S.hom) S.hom :=
    ((isRightAdjointOn_iff adjS Ψ S.hom).1 (YB.isRightAdjointOn_of_restriction hq (newLabels 0) YA
      hLS x₀ adjS (hT 0) (O := V 0 0)
      ((hV' 0 0).trans (by rw [ofAdd_zero, map_one, Units.val_one])) (hE 0) (hR 0 0).some (hN 0)
      (h₀ 0) (h₁ 0) (isEquivalence_of_isIso (𝟙 _)) (hG 0) (by rw [Category.id_comp]; exact h₂ 0)
      (h₃ 0 hq (hT 0) 0 (hV' 0 0)) (areNaturallyEquivalent_refl _) hΦ hΦY hΨ)).symm
  obtain ⟨u, hu, -⟩ := exists_isIso_unit_localSystems hζ hO hm hm' hP hW hP' hη ed e hf hg
    (fun l => (congrArg Units.val (hψ l)).trans (Units.coe_prod _ _)) hb YB hje hN h₀ hE h₁ hT hV'
    hR hR' adjS hΨl hΨS hΨR (hoPullback_obj_unitSheaf _) θ hθ hK
  exact ⟨(asIso u).symm⟩

end SatakeTheory.Tori

end
