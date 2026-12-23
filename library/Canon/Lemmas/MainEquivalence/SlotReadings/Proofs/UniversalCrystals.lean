import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.UniversalColours
import Canon.Lemmas.MainEquivalence.Kunneth.TensorExteriors
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalFamilies
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.KeptCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LabelledSheaves
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.UniversalValues

/-!
# Universal actions of crystals

Let `c` be a Langlands functor with a left adjoint `e` on homotopy categories.  It takes the
half-twisted crystal `e 𝒪` of the structure sheaf to a sheaf with a section.  The actions of a
crystal on tuples of points of the curve on `e 𝒪` are the maps out of the pullback of the crystal to
the local systems with points.

## Main results

* `SatakeTheory.MainEquivalence.exists_labelledFiber`: crystals with labels are the modules.
* `SatakeTheory.MainEquivalence.bijective_crystalValue`: the actions on the values of the left
  adjoint.
* `SatakeTheory.MainEquivalence.exists_universalValue`: the universal actions.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Fibres

variable {𝒳 𝒮 𝒦 : Type*} [Category* 𝒳] [Category* 𝒮] [Category* 𝒦] {p : 𝒳 ⥤ 𝒮} {s : 𝒮}
  {I : 𝒦 ⥤ p.Fiber s} [I.IsEquivalence] {Λ : 𝒦 ⥤ 𝒳} (h : I ⋙ Functor.Fiber.fiberInclusion = Λ)

include h

omit [I.IsEquivalence] in
private theorem isHomLift_map {M N : 𝒦} (f : M ⟶ N) : p.IsHomLift (𝟙 s) (Λ.map f) := by
  subst h
  exact (I.map f).2

private theorem existsUnique_map {M N : 𝒦} {f : Λ.obj M ⟶ Λ.obj N} (hf : p.IsHomLift (𝟙 s) f) :
    ∃! f', Λ.map f' = f := by
  subst h
  let ψ : I.obj M ⟶ I.obj N := ⟨f, hf⟩
  have e := congrArg Subtype.val (I.map_preimage ψ)
  exact ⟨I.preimage ψ, e, fun g hg => I.map_injective (Subtype.ext (hg.trans e.symm))⟩

private theorem exists_iso_obj {N : 𝒳} (hN : p.obj N = s) :
    ∃ (N' : 𝒦) (z : N ≅ Λ.obj N'), p.IsHomLift (𝟙 s) z.hom := by
  subst h
  let z := I.objObjPreimageIso ⟨N, hN⟩
  exact ⟨_, Functor.Fiber.fiberInclusion.mapIso z.symm, z.inv.2⟩

end Fibres

/-- **Half-twisted crystals with labels are the modules with labels**, on homotopy categories. -/
theorem exists_labelledFiber {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (n : ℕ) :
    ∃ I : hoFunctor.obj (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⥤
        (indexFunctor (plainProj (satakeFamily.proj hχ S))).Fiber (PlainOperator.moduleObject n),
      I.IsEquivalence ∧ I ⋙ Functor.Fiber.fiberInclusion =
        mapHo (labelledCrystals hS hG n ≫ (fibre _ _).ι) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := (hQ.of_isPullback (.of_hasPullback _ (nerveMap PlainOperator.toHecke))).1
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  exact ⟨mapHo (labelledCrystals hS hG n) ⋙ fibreToFiber _ _,
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      (isEquivalence_hoFunctor_map (isEquivalence_labelledCrystals hS hG n))
        (isEquivalence_fibreToFiber _ _), (mapHo_comp _ _).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hH : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
  (hLS : (localSystems X BG).IsPerfectArtinStack)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hI : IsIdentityOnTuples S)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
  (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (indexFunctor (spectralFamily.proj X BG))
    (mapHo (spectralFamily.keepColours X BG)) (mapHo (Φ ≫ pullback.fst _ _)))

include hH hL hLS hS hI hc hi hcolim in
/-- **Actions of crystals on the values of a left adjoint** are the maps out of the pullbacks of the
crystals, tensored with the sheaf. -/
theorem bijective_crystalValue [Quasicategory (DGAlgebra k)]
    {i₀ : mapHo (i ≫ (fibre _ _).ι) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
      ((mapHo c ⋙ toColours (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG)) ⋙
        pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
          (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0}
    (hi₀ : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (i₀.hom.app M))
    (B : StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
    {O : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X BG (ULift.{u} (Fin 0)))}
    (o : O ≅ (pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))).obj
      ((toColours (isCoCartesianFamily_moduleFamilyProj k) _).obj B)) {n : ℕ}
    {A : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (tuplesDeRham X (Labels.{u} n))}
    (x : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
      (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) A 0 ((mapHo (i ≫ (fibre _ _).ι)).obj
        (e.obj B)))
    {N : hoFunctor.obj (plainPart (satakeFamily.proj hχ S))}
    {P : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X BG (ULift.{u} (Fin (n + 1))))}
    {j₁ : (mapHo (Φ ≫ pullback.fst _ _)).obj N ≅
      ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module (n + 1)).obj P}
    (hj₁ : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j₁.hom) :
    Function.Bijective fun f : {f : x.object ⟶ N //
        (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
          (actingCrystal n (Fin.elim0 : Fin 0 → Fin (n + 1))) f} =>
      _ ◁ ((systemSpaces X BG).pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).map
          (o.hom ≫ (pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))).map
            ((toColours _ _).map (adj.unit.app B))) ≫
        (hC.crystals _).value (spectralCrystals x₀ BG) x (i := i₀.app (e.obj B)) (hi₀ _) f.2
          hj₁ := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hR, hG⟩ := leftFibrations_chains (X := X) hH
  replace hG := hG L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  let f₀ := pullbackColourMap hm (forgetTuple X BG (ULift.{u} (Fin 0)))
  let η := (toColours hm _).map (adj.unit.app B)
  have hη : (mapHo c ⋙ toColours hm (localSystems X BG)).IsUniversalArrowTo η := fun W =>
    (congrArg Function.Bijective (funext fun _ => (toColours hm _).map_comp _ _)).mp
      (.comp ⟨(toColours hm _).map_injective, (toColours hm _).map_surjective⟩
        (adj.isUniversalArrowTo_unit B W))
  obtain ⟨A, rfl⟩ : ∃ A', (toColours hm (tuplesDeRham X (Labels.{u} n))).obj A' = A := by
    obtain ⟨I, -, h⟩ := exists_fromColours (qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
    exact ⟨I.obj A, Functor.congr_obj h A⟩
  -- crystals beside half-twisted crystals
  obtain ⟨m, hm'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X (Labels.{u} n))).deRham)
  obtain ⟨E, hE, -⟩ := exists_exteriorPairs hm'
  obtain ⟨w, ω, hω⟩ := exists_crystalPairs hS hI hG hR hA hi hm' hE
  obtain ⟨c₁, hc₁, j', hj'⟩ := exists_labelledSheaves x₀ hm hS hG hR hA hΦ hcolim n
  obtain ⟨I, _, hΛ⟩ := exists_labelledFiber hS hG hR hA (n + 1)
  obtain ⟨N', z, hz⟩ := exists_iso_obj hΛ (congrArg (fun Y : HeckeActionOperad.{u + 1} =>
    (⟨Y.points, Y.size⟩ : PlainOperator)) ((@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _
      (hC.keepsLifts.isHomLift (IsHomLift.id rfl (a := N)))).symm.trans
        (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ hj₁)))
  refine CrystalFunctor.bijective_value_of_iso (isColouring_satakeFamily hχ hS hG hR hA)
    (spectralCrystals x₀ BG) (hC.crystals _) (x' := w.pair (A, e.obj B)) (hi₀ _) hz hj₁
      (j' := j'.app N') (hj' N') ?_
  refine w.bijective_value (spectralCrystals x₀ BG) (hC.crystals _) hi₀ hj' hω
    (existsUnique_map hΛ) (isHomLift_map hΛ) ?_
  have key := ExteriorProduct.isUniversalArrowTo_whiskerLeft_comp (f₀ := f₀)
    (f := pullbackColourMap hm (prod.fst (localSystems X BG) (tuplesDeRham X (Labels.{u} n))))
    (g := (systemSpaces X BG).pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1)))
    (eqToIso (pullbackColourMap_comp hm (tupleChange_forgetTuple X BG _))) (γ := Iso.refl _)
    (v := w.valueIso (spectralCrystals x₀ BG) (hC.crystals _) hi₀ hj' hω)
    (fun κ => _root_.MainEquivalence.isUniversalArrowTo_tupleColours hH hL hLS hm' hE hc hc₁ adj
      (Iso.refl _) (Iso.refl _) κ hη A) o (congrArg (o.hom ≫ ·) (Category.comp_id _)).symm
  exact key N'

include hH hL hLS hS hI hc adj hj hi hΦ hcolim hF in
/-- **Universal actions of crystals**: the actions of a crystal on the half-twisted crystal of the
structure sheaf are the maps out of the pullback of the crystal. -/
theorem exists_universalValue :
    have := quasicategory_dgAlgebra k
    ∃ (M₀ : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
        (localSystemsWithTuples X BG (ULift.{u} (Fin 0))))
      (i₀ : (mapHo (Φ ≫ pullback.fst _ _)).obj ((mapHo (i ≫ (fibre _ _).ι)).obj
        (e.obj (unitObject (localSystems X BG)))) ≅
          ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0).obj M₀)
      (hi₀ : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) i₀.hom)
      (e₀ : 𝟙_ _ ⟶ M₀),
      ∀ {n : ℕ} {A : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
          (tuplesDeRham X (Labels.{u} n))}
        (x : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
          (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) A 0 ((mapHo (i ≫ (fibre _ _).ι)).obj
            (e.obj (unitObject (localSystems X BG)))))
        {N : hoFunctor.obj (plainPart (satakeFamily.proj hχ S))}
        {P : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
          (localSystemsWithTuples X BG (ULift.{u} (Fin (n + 1))))}
        {j₁ : (mapHo (Φ ≫ pullback.fst _ _)).obj N ≅
          ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module (n + 1)).obj P}
        (hj₁ : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j₁.hom),
        Function.Bijective fun f : {f : x.object ⟶ N //
            (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
              (actingCrystal n (Fin.elim0 : Fin 0 → Fin (n + 1))) f} =>
          _ ◁ ((systemSpaces X BG).pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).map e₀ ≫
            (hC.crystals _).value (spectralCrystals x₀ BG) x hi₀ f.2 hj₁ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let f₀ := pullbackColourMap hm (forgetTuple X BG (ULift.{u} (Fin 0)))
  obtain ⟨i₀, hi₀⟩ := exists_iso_langlandsSheaves x₀ hm hj hΦ hF
  obtain ⟨o⟩ := nonempty_toColours_unitObject_iso hm (localSystems X BG)
  exact ⟨_, i₀.app _, hi₀ _, _, fun x => bijective_crystalValue x₀ hH hL hLS hS hI hc adj hi hΦ
    hcolim hC hi₀ (unitObject (localSystems X BG)) (Functor.Monoidal.εIso f₀ ≪≫ f₀.mapIso o.symm) x⟩

end SatakeTheory.MainEquivalence

end
