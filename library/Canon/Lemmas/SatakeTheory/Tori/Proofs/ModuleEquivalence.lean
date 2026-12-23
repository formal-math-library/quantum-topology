import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.CharacterDetection
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptTuples
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptUnit
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptValues
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalOrbits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.KeptProducts
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusEquivalence
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeAdjoint

/-!
# Maps of families are equivalences on the modules without labels

Let the family over a Satake map of a torus and the spectral family embed in the sections of
colours, with the same values of characters.  Then a map of the first family to the second one that
is compatible with these embeddings, keeps coCartesian edges and preserves colimits is an
equivalence on the modules without labels.

Both categories of modules are the sheaves on the local systems of the dual torus, so the map is a
functor `Ψ` between these.  It extends to functors `Φ₁` on the sheaves on local systems with tuples
of points of the curve.  The functor `Ψ` keeps the structure sheaf, hence `Φ₁` keeps the
restrictions of all characters, is bijective on the morphisms out of them, and carries universal
arrows from them to pullbacks to universal ones.  Since the restrictions of characters detect
isomorphisms of sheaves on local systems, `Ψ` is an equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.4.

## Main results

* `SatakeTheory.Tori.exists_tupleFunctor`: the functors on sheaves on local systems with tuples.
* `SatakeTheory.Tori.isEquivalence_of_iso_unitSheaf`: sheaves on local systems.
* `SatakeTheory.Tori.isEquivalence_fibreMap_of_values`: the modules without labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra DerivedGeometry.Prestack LanglandsTheory.ModuleLabels
  LanglandsTheory.BunPicard AlgebraicGeometry.TrivialisedTorsor LanglandsSpectral.RankOne
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.Tori

/-- Functors to the target of an equivalence lift. -/
theorem exists_comp_of_isEquivalence {A B K : SSet.{u}} {j : A ⟶ B} (hj : IsEquivalence j)
    (F : K ⟶ B) : ∃ G : K ⟶ A, AreNaturallyEquivalent F (G ≫ j) := by
  obtain ⟨_, _, G, -, hG⟩ := hj
  exact ⟨F ≫ G, ((congrArg₂ AreNaturallyEquivalent (Category.assoc F G j) (Category.comp_id F)).mp
    (hG.comp_left F)).symm⟩

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A B : SSet.{u + 1}} {QA : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {QB : B ⟶ nerve HeckeActionOperad.{u + 1}}

/-- Functors on modules without labels, as functors on the fibres of the families. -/
theorem areNaturallyEquivalent_plainFibreMap {Φ : plainPart QA ⟶ plainPart QB}
    (hΦ : Φ ≫ plainProj QB = plainProj QA) {P : PlainOperator.{u + 1}} {K K' : SSet.{u + 1}}
    {i : K ⟶ fibre (plainProj QA) (nerveEquiv.symm P)}
    {a : K ⟶ fibre QA (nerveEquiv.symm P.operator)}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ = a ≫ (fibre _ _).ι)
    {j : K' ⟶ fibre (plainProj QB) (nerveEquiv.symm P)}
    {b : K' ⟶ fibre QB (nerveEquiv.symm P.operator)}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = b ≫ (fibre _ _).ι) {Ψ : K ⟶ K'}
    (h : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (Ψ ≫ j)) :
    AreNaturallyEquivalent (a ≫ plainFibreMap hΦ P) (Ψ ≫ b) := by
  obtain rfl : i ≫ (plainFibreIso QA P).hom = a := (cancel_mono (fibre _ _).ι).1 (by
    rw [Category.assoc, plainFibreIso_hom_ι, hi])
  obtain rfl : j ≫ (plainFibreIso QB P).hom = b := (cancel_mono (fibre _ _).ι).1 (by
    rw [Category.assoc, plainFibreIso_hom_ι, hj])
  rw [Category.assoc, plainFibreIso_hom_comp, ← Category.assoc, ← Category.assoc]
  exact h.comp_right _

/-- The functor between fibres preserves small colimits if the map does. -/
theorem preservesSmallColimits_plainFibreMap {Φ : plainPart QA ⟶ plainPart QB}
    (hΦ : Φ ≫ plainProj QB = plainProj QA) {P : PlainOperator.{u + 1}}
    [Quasicategory (fibre QA (nerveEquiv.symm P.operator) : SSet.{u + 1})]
    [Quasicategory (fibre QB (nerveEquiv.symm P.operator) : SSet.{u + 1})]
    (h : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm P))) :
    SSet.PreservesSmallColimits.{u} (plainFibreMap hΦ P) := by
  have := (plainFibreIso QA P).isIso_inv
  have := (plainFibreIso QB P).isIso_inv
  have := (plainFibreIso QB P).isIso_hom
  have := (isEquivalence_of_isIso (plainFibreIso QA P).inv).2.1
  have := (isEquivalence_of_isIso (plainFibreIso QB P).inv).2.1
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso (plainFibreIso QA P).inv).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp h
      (isEquivalence_of_isIso (plainFibreIso QB P).hom).preservesSmallColimits)

/-- Pullback to the tuples is carried from the modules without labels. -/
theorem carries_moduleSheaves {D : ∀ n,
      (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
        fibre QA (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries QA f (D m) (underlyingPullback
        (tupleChange X W fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n)) (n : ℕ) :
    Carries QA (ModuleFibre.relabelModule _ Fin.elim0)
      (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))) ≫ D 0)
      (underlyingPullback (forgetTuple X W (Labels.{u} n)) ≫ D (n + 1)) := by
  have h := (hDc (m := 0) (n := n + 1) (ModuleFibre.relabelModule _ Fin.elim0)).precomp
    (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))))
  refine (congrArg (Carries QA _ _) ?_).mp h
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D (n + 1))
    ((Prestack.underlyingPullback_comp _ _).symm.trans
      (congrArg underlyingPullback (tupleChange_forgetTuple X W _))))

end

section

attribute [local instance] DivisionRing.toRatAlgebra hasShiftColours

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S)}
  {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj} {r : ℕ}
  {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  (hη : IsClassifyingStack k Hd η) (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
  (hD : ∀ n, IsEquivalence (D n))
  (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
    Carries (satakeFamily.proj hχ S) f (D m) (underlyingPullback
      (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
  (hDe : ∀ n, ActsByExteriorProducts (satakeFamily_colours_proj hχ hS) (D (n + 1)))
  -- the map
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
  (hΦc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
  (hΦl : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  {Ψ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hΨ : AreNaturallyEquivalent ((underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫
    D 0) ≫ plainFibreMap hΦ (PlainOperator.moduleObject 0)) (Ψ ≫
      underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0))
  (hΨl : SSet.PreservesSmallColimits.{u} Ψ)
  (hK : ∀ {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {f : Prestack.Spec
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) ⟶
        localSystems X BG} {S : ColoursQCoh hq _ ⥤ ColoursQCoh hq (localSystems X BG)}
    (_ : pullbackColourMap hq f ⊣ S) {n : ℤ} {y : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (_ : (hoToColours hq _).obj (hoObj y) ≅ (S.obj (𝟙_ _))⟦n⟧),
      Nonempty (hoObj (Ψ.app _ y) ≅ hoObj y))

include hS hG hL hA hη ed hD hDc hDe hΦY hΦc hΦl hΨ hΨl hK

/-- **The functors on sheaves on local systems with tuples** commute with pullback and keep
universal arrows to pullbacks. -/
theorem exists_tupleFunctor (n : ℕ) :
    ∃ Φ₁ : (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} n)),
      AreNaturallyEquivalent (D (n + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (n + 1)))
        (Φ₁ ≫ fromTupleSheaves X BG (n + 1)) ∧
      ∃ α : sheafPullback (forgetTuple X BG (Labels.{u} n)) ⋙ (hoFunctor.map Φ₁).toFunctor ≅
          (hoFunctor.map Ψ).toFunctor ⋙ sheafPullback (forgetTuple X BG (Labels.{u} n)),
        ∀ M : hoFunctor.obj (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}),
        ∃ (N : _) (u : M ⟶ (sheafPullback (forgetTuple X BG (Labels.{u} n))).obj N),
        (sheafPullback (forgetTuple X BG (Labels.{u} n))).IsUniversalArrowTo u ∧
          (sheafPullback (forgetTuple X BG (Labels.{u} n))).IsUniversalArrowTo
            ((hoFunctor.map Φ₁).toFunctor.map u ≫ α.hom.app N) := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hDB := isEquivalence_fromTupleSheaves X BG
  have hq' := fun Y : Prestack k => quasicategory_qcoh Y
  have hcol := ColourEmbedding.areNaturallyEquivalentOver_colours
    (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (satakeFamily_colours_proj hχ hS))
    (plainPart_colours (spectralFamily.keepColours_proj X BG))
    (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    (isCoCartesianEdge_plainPart_colours hB (isCoCartesianEdge_spectralFamily_keepColours X BG))
    YA YB hΦY
  obtain ⟨Φ₁, h₁⟩ := exists_comp_of_isEquivalence (hDB (n + 1))
    (D (n + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (n + 1)))
  have hl : SSet.PreservesSmallColimits.{u} Φ₁ := by
    have : Quasicategory (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm
      (PlainOperator.moduleObject (n + 1)).operator) : SSet.{u + 1}) := (hD (n + 1)).2.1
    have : Quasicategory (fibre (spectralFamily.proj X BG) (nerveEquiv.symm
      (PlainOperator.moduleObject (n + 1)).operator) : SSet.{u + 1}) := (hDB (n + 1)).2.1
    have := (hD (n + 1)).2.1
    have := (hDB (n + 1)).2.1
    exact preservesSmallColimits_of_comp_isEquivalence (hDB (n + 1))
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h₁).1
        (PresentableObj.preservesSmallColimits_comp (hD (n + 1)).preservesSmallColimits
          (preservesSmallColimits_plainFibreMap hΦ (hΦl _))))
  have hA₁ := carries_moduleSheaves hDc n
  have hB₁ := carries_moduleSheaves (carries_fromTupleSheaves X BG) n
  obtain ⟨α⟩ := (areNaturallyEquivalent_pullback_of_plain hQ hB hΦc hΨ hA₁ (hDB (n + 1)) hB₁
    h₁).nonempty_iso_comp
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} n)))
  obtain ⟨x₀⟩ := nonempty_tuplePoint X (Labels.{u} n)
  exact ⟨Φ₁, h₁, α ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)),
    exists_isUniversalArrowTo_map_forgetTuple hη ed x₀ hΨl hK hl hT (fun V M =>
      areNaturallyEquivalent_exterior_of_plain hQ hB hΦc hΨ hA₁ (hDB (n + 1)) hB₁ h₁
        (hcA := satakeFamily_colours_proj hχ hS) (hcB := spectralFamily.keepColours_proj X BG) hcol
        (identifiesFibre_satakeFamily hχ hS hG hL hA
          (ModuleFibre.identifiesFibre_forgetColours hG hL hA (wholeObj n) (n + 1)))
        (hDe n) (actsByExteriorProducts_spectralFamily X BG n) hT V M) _⟩

/-- **Maps of families are equivalences on sheaves on local systems**, if they keep the structure
sheaf and pushforwards from smooth algebras. -/
theorem isEquivalence_of_iso_unitSheaf (hGd : HopfAlgebra.IsReductive k Hd)
    (hψw : HasWeights BG fun l : Λ => (ψ (.ofAdd l)).val)
    (hV : HasCharacterValues ψ D YA) (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
    (hO : Nonempty ((hoFunctor.map Ψ).toFunctor.obj (unitSheaf (localSystems X BG)) ≅
      unitSheaf _)) : IsEquivalence Ψ := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hDB := isEquivalence_fromTupleSheaves X BG
  have hLS := isPerfectArtinStack_localSystems X hη ed
  have hq' := fun Y : Prestack k => quasicategory_qcoh Y
  choose Φ₁ h₁ α hα using exists_tupleFunctor hS hG hL hA hη ed hD hDc hDe hΦ hΦY hΦc hΦl hΨ hΨl hK
  -- the restrictions of characters are kept
  have hO₁ (n : ℕ) : Nonempty ((hoFunctor.map (Φ₁ n)).toFunctor.obj (unitSheaf _) ≅ unitSheaf _) :=
    hO.map fun e => (hoFunctor.map (Φ₁ n)).toFunctor.mapIso
      (eqToIso (hoPullback_obj_unitSheaf (forgetTuple X BG (Labels.{u} n))).symm) ≪≫
        (α n).app _ ≪≫ (sheafPullback (forgetTuple X BG (Labels.{u} n))).mapIso e ≪≫
          eqToIso (hoPullback_obj_unitSheaf _)
  have hL₁ (n : ℕ) (l : Labels.{u} n → Λ) := nonempty_iso_and_bijective_of_unit hS hG hL hA hD hV
    (hVB.hasCharacterValues hDB) hΦ hΦY hΦc (h₁ n) (hO₁ n) l
  obtain ⟨R, hR, hR'⟩ := exists_adjoints_of_characterValues hη hGd hψw hB hDB
    (carries_fromTupleSheaves X BG) (hff _) (hVB.hasCharacterValues hDB)
  obtain ⟨G, ⟨adj⟩⟩ : ∃ G : (⟨QCoh (localSystems X BG), hq' _⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨QCoh (localSystems X BG), hq' _⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk Ψ) G) := by
    obtain ⟨hP, hP'⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hLS
    exact exists_rightAdjoint_of_preservesSmallColimits hP'
      (hasSmallFillers_of_locallySmall hP'.2.1) (isEquivalence_of_isIso (𝟙 _)) hΨl
  have := adj.homotopyCategoryAdjunction.isEquivalence_of_isUniversalArrowTo
    (ι := Σ n : ℕ, Labels.{u} n → Λ) (fun t => α t.1) (fun t => (hR t.1 t.2).some)
    (fun f hf => hR' f fun n l => hf ⟨n, l⟩) (fun t => (hR t.1 t.2).some)
    (fun f hf => hR' f fun n l => hf ⟨n, l⟩) (fun t V => (hL₁ t.1 t.2 V).1)
    (fun t V s => (hL₁ t.1 t.2 V).2 _) fun t V => hα t.1 _
  exact adj.isEquivalence_of_isEquivalence_functor

end

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Maps of families are equivalences on the modules without labels.** -/
theorem isEquivalence_fibreMap_of_values (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hT : Function.Injective P.torus) (hTd : Function.Injective Pd.torus)
    (hS : IsSatakeMap P Pd η S)
    -- the data of the torus
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {O : OffDiagonal X (ClassicalLanglands.ClassifyingStack.multiplicativeGroup k)}
    (hO : Scheme.LineClass.mk _ O.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (hm' : IsGroupTensorMap m)
    {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hQ : HasPoincareLaws M (O.pointFunctor.comp (bunLineMap X)) m Q)
    (hW : IsPerfectArtinStack (localSystems X Z)) (hQ' : IsTransformKernel hq Q) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ Λ) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate (torusCoordinates hTd b.dualBasis) i) η ζ (f i))
    {g : (SheafClasses Z)ˣ} (hg : g.val = sheafClass M)
    {ψ : Multiplicative (Module.Dual ℤ Λ) →* (SheafClasses BG)ˣ}
    (hψ : ∀ l, ψ (.ofAdd l) =
      ∏ i, Units.map (pullbackClass (f i)) (g ^ b.dualBasis.equivFun l i))
    (hψw : HasWeights BG fun l : Module.Dual ℤ Λ => (ψ (.ofAdd l)).val)
    (hψc : ∀ l, (ψ l).val ∈ connectiveClasses BG)
    -- the two embeddings
    {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
    (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries (satakeFamily.proj hχ S) f (D m) (underlyingPullback
        (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
    (hDe : ∀ n, ActsByExteriorProducts (satakeFamily_colours_proj hχ hS.1) (D (n + 1)))
    {YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)}
    (hV : HasCharacterValues ψ D YA)
    {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)}
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
    (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    -- the map
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    (hΦc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hΦl : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s)) :
    IsEquivalence (InfinityCat.fibreMap Φ hΦ
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))) := by
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hQf := isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hA
  have hDB := isEquivalence_fromTupleSheaves X BG
  have hLS := isPerfectArtinStack_localSystems X hη (torusCoordinates hTd b.dualBasis)
  obtain ⟨x₀⟩ := nonempty_tuplePoint X (Labels.{u} 0)
  obtain ⟨i, hie, hi⟩ := exists_moduleSheaves hD
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves hDB
  have hq' := fun Y : Prestack k => quasicategory_qcoh Y
  have := hie.2.1
  have := hje.2.1
  -- the functor on sheaves on local systems
  obtain ⟨Ψ, hΨ⟩ := exists_comp_of_isEquivalence hje (i ≫ InfinityCat.fibreMap Φ hΦ _)
  have hO' := nonempty_iso_unitSheaf hζ hO hm hm' hQ hW hQ' hη (torusCoordinates hTd b.dualBasis)
    (torusCoordinates hT b) hf hg (b := b.dualBasis.equivFun) b.dualBasis.equivFun.surjective hψ
    hψw hψc hGd x₀ hQf hD hDc hV hVB hff hΦY (hΦl _) hi hie hje hj hΨ
  have hΨl : SSet.PreservesSmallColimits.{u} Ψ := preservesSmallColimits_of_comp_isEquivalence hje
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hΨ).1
      (PresentableObj.preservesSmallColimits_comp hie.preservesSmallColimits (hΦl _)))
  have h := isEquivalence_of_iso_unitSheaf hS.1 (hglobal L χ hχ) hlocal hA (hq := hq) hη
    (torusCoordinates hTd b.dualBasis) hD hDc hDe hΦ hΦY hΦc hΦl
    (areNaturallyEquivalent_plainFibreMap hΦ hi hj hΨ) hΨl
    (nonempty_iso_of_smoothAlgebra hη hψw hQf hD hDc hV hVB hGd hψc hLS x₀ hff hΦY hi hje hj hΨ)
    hGd hψw hV hVB hff hO'
  exact hie.of_comp_left ((h.comp hje).of_areNaturallyEquivalent hΨ.symm)

end SatakeTheory.Tori
