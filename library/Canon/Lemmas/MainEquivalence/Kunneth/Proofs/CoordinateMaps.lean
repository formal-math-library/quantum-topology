import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FamilyMaps
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.FamilyColimits
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PushedBundles
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PushedEdges
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PushedMaps
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# Maps of automorphic families from sheaves with a point of affine space

Two Satake maps `S₁` and `S₂` with the same sources give families of half-twisted crystals for two
groups whose colours are these sources.  Let `t` be a map from the sheaves on the global Hecke
spaces of the second group to the sheaves for the first group with a point of affine space.  If it
is `S₁` on colours, then its direct image is a map of the families that keeps the colours strictly.
It keeps the values of operations and small colimits, and it is known on crystals on the bundles.

## Main results

* `MainEquivalence.exists_plainMap_of_coordinates`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands
  LanglandsTheory LanglandsSpectral HopfAlgebra SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (structureSheaf)
open SatakeTheory.MainEquivalence (prodFst exists_plainMap_of_colourMap
  preservesSmallColimits_fibreMap_of_isPullback)

noncomputable section

namespace MainEquivalence

section Push

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
  [hE : SSet.Quasicategory (globalHeckeSheaves χ hχ)]
  [hE' : SSet.Quasicategory (coordinateFamily χ hχ n)]
  {G : (⟨coordinateFamily χ hχ n, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨globalHeckeSheaves χ hχ, hE⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk
    (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)) G)
  (hadj : adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
    (moduleFamilyProj k)) (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom))

include hH α hadj

/-- **Direct images keep small colimits.** -/
theorem preservesSmallColimits_push {A : SSet.{u + 1}} {p : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {Φ : A ⟶ coordinateFamily χ hχ n}
    (hΦ : Φ ≫ globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom = p)
    {s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌}
    (h : SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s)) {Ψ : A ⟶ globalHeckeSheaves χ hχ}
    (hΨ : Ψ = Φ ≫ G.hom) (hp : Ψ ≫ globalProjection χ hχ = p) :
    SSet.PreservesSmallColimits.{u} (fibreMap Ψ hp s) := by
  have := quasicategory_dgAlgebra k
  have hg := isAlgebraDatum_globalCoordinateSpace χ hχ n
  obtain ⟨c, sq⟩ := exists_isPullback_coordinatePoint χ hχ α
  have hG := preservesSmallColimits_fibreMap_of_isPullback rfl rfl
    (leftFibrations_globalPoints hH χ hχ) (hg.leftFibrations_lift hH) sq
      (hasCompactUnits_affineCoordinates α) hadj s
  subst hΨ
  have e : fibreMap (Φ ≫ G.hom) hp s = fibreMap Φ hΦ s ≫ fibreMap G.hom hadj.2.1 s := rfl
  exact e ▸ PresentableObj.preservesSmallColimits_comp h hG

end Push

section Sources

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

include hH in
/-- A map out of the sheaves that keeps small colimits does so on the sources of a Satake map. -/
theorem preservesSmallColimits_satakeFamily_comp {W : Prestack k}
    {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X)
      S) {B : SSet.{u + 1}} {q : B ⟶ nerve HeckeActionOperad.{u + 1}}
    {t : globalHeckeSheaves χ hχ ⟶ B} (ht : t ≫ q = globalProjection χ hχ)
    {s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌}
    (h : SSet.PreservesSmallColimits.{u} (fibreMap t ht s))
    (hp : (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
      (globalAutomorphicFamily χ hχ).ι ≫ t) ≫ q = satakeFamily.proj hχ S) :
    SSet.PreservesSmallColimits.{u} (fibreMap (pullback.fst (globalAutomorphicFamily.keepColours χ
      hχ) S ≫ (globalAutomorphicFamily χ hχ).ι ≫ t) hp s) := by
  have e : fibreMap (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
      (globalAutomorphicFamily χ hχ).ι ≫ t) hp s =
      fibreMap (p := satakeFamily.proj hχ S) (q := globalAutomorphicFamily.proj χ hχ)
        (pullback.fst _ S) rfl s ≫ fibreMap (p := globalAutomorphicFamily.proj χ hχ)
          (q := globalProjection χ hχ) (globalAutomorphicFamily χ hχ).ι rfl s ≫
            fibreMap t ht s := rfl
  exact e ▸ PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_satakeFamily hH hS (hχ := hχ) s).2
    (PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_globalAutomorphicFamily_ι hH χ hχ s) h)

end Sources

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {W : Prestack k}
  {S₁ : representationFamily X W ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  {S₂ : representationFamily X W ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  (hS₁ : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₁ X)
    S₁)
  (hS₂ : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₂ X)
    S₂) {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
  {t : globalHeckeSheaves χ₂ hχ₂ ⟶ coordinateFamily χ₁ hχ₁ n}
  (ht : t ≫ globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom =
    correspondenceFamily.proj (globalOperations χ₂ hχ₂) (pullback.snd _ _) (moduleFamilyProj k))

include h₁ h₂ hS₁ hS₂ in
/-- **The map of the parts without scalars** given by a map to sheaves with a point of affine
space that is `S₁` on colours. -/
theorem exists_plainMap_of_coordinates
    (htc : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      ((pullback.fst (globalAutomorphicFamily.keepColours χ₂ hχ₂) S₂ ≫
        (globalAutomorphicFamily χ₂ hχ₂).ι ≫ t) ≫
          globalDatumSheaves.keepColours (keptCoordinates χ₁ hχ₁ n) (keptCoordinates_hom χ₁ hχ₁ n))
      (((pullback.snd (globalAutomorphicFamily.keepColours χ₂ hχ₂) S₂ ≫ S₁) ≫
        (automorphicFamily k H₁ X).ι) ≫ datumSheaves.fromChains (coordinateSpace k H₁ X n).hom))
    (htw : ∀ x, IsHalfTwistedOnCurve χ₂ hχ₂ x →
      IsHalfTwistedDatum (globalCoordinateSpace χ₁ hχ₁ n).hom (t.app _ x))
    (hte : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₂ S₂)) e →
      IsCoCartesianEdge (globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom)
        ((pullback.fst (satakeFamily.proj hχ₂ S₂) _ ≫ pullback.fst _ S₂ ≫
          (globalAutomorphicFamily χ₂ hχ₂).ι ≫ t).app _ e))
    (htl : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap t ht s))
    {x y : (Prestack.QCoh ((squareRootGerbe L₁).prod (.ofFunctor F)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ _) (SSet.const (structureSheaf _)))
    {Q T : (halfTwisted L₂ : SSet.{u + 1}) ⟶
      Prestack.QCoh ((squareRootGerbe L₁).prod (.ofFunctor F)).deRham}
    {κ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hκ : VacuumUnique.IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) (.ofFunctor F))) y Q
      (κ ≫ (halfTwisted L₁).ι)) (hT : IsTensorWith x Q T)
    (htm : AreNaturallyEquivalent ((halfTwisted L₂).ι ≫ bunSheaves χ₂ hχ₂ ≫ fibreMap t ht _)
      (T ≫ coordinateSheaves χ₁ hχ₁ α)) :
    ∃ (Ψ : plainPart (satakeFamily.proj hχ₂ S₂) ⟶ plainPart (satakeFamily.proj hχ₁ S₁))
      (hΨ : Ψ ≫ plainProj (satakeFamily.proj hχ₁ S₁) = plainProj (satakeFamily.proj hχ₂ S₂)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₂ S₂)) e →
        IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₁ S₁)) (Ψ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Ψ hΨ s)) ∧
      Ψ ≫ pullback.fst _ _ ≫ pullback.snd _ S₁ = pullback.fst _ _ ≫ pullback.snd _ S₂ ∧
      ∀ (i₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₂ S₂))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₂ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₂ =
          globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫ (fibre _ _).ι)
        (i₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₁ S₁))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₁ =
          globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁ ≫ (fibre _ _).ι),
        AreNaturallyEquivalent (i₂ ≫ InfinityCat.fibreMap Ψ hΨ _) (κ ≫ i₁) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hE, hE', G, adj, hadj⟩ := exists_adjunction_fromChains (χ := χ₁) (hχ := hχ₁) h₁ α
    (hasCompactUnits_affineCoordinates α)
  let Φ := pullback.fst (globalAutomorphicFamily.keepColours χ₂ hχ₂) S₂ ≫
    (globalAutomorphicFamily χ₂ hχ₂).ι ≫ t
  have hΦ : Φ ≫ globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom =
      satakeFamily.proj hχ₂ S₂ :=
    (Category.assoc _ _ _).trans (_ ≫= ((Category.assoc _ _ _).trans (_ ≫= ht)))
  obtain ⟨Ξ, hΞι, hΞ, hΞc⟩ := exists_automorphicPush h₁ α adj hadj hΦ htc fun y =>
      htw _ ((vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst (globalAutomorphicFamily.keepColours
        χ₂ hχ₂) S₂).app _ y).2).1
  have := innerFibration_globalProjection h₁ χ₁ hχ₁
  refine exists_plainMap_of_colourMap h₁ h₂ hS₁ hS₂ hΞ hΞc (fun e he => ?_) (fun s => ?_)
    fun j hj => ?_
  · obtain ⟨P, P', f, hf⟩ := ComposableArrows.mk₁_surjective
      ((plainProj (satakeFamily.proj hχ₂ S₂)).app _ e)
    refine isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ (Eq.mpr (congrArg (IsCoCartesianEdge _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΞι (op ⦋1⦌)) _))
        (isCoCartesianEdge_push h₁ α adj hadj f ?_ ((SSet.Edge.mk _ rfl rfl).map Φ) (hte e he) ?_))
    · exact hasPulledBackColours_of_areNaturallyEquivalentOver h₁ htc _
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋1⦌)) _).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := satakeFamily.proj
          hχ₂ S₂) (g := nerveMap PlainOperator.toHecke)) (op ⦋1⦌)) e).trans ?_)
      exact (congrArg ((nerveMap PlainOperator.toHecke).app _) hf).trans
        (CategoryTheory.nerveMap_app_mk₁ _ _)
  · obtain ⟨hL₂, hG₂⟩ := leftFibrations_chains (X := X) h₂
    have := (isCoCartesianFibration_satakeFamily hχ₂ hS₂ (hG₂ L₂ χ₂ hχ₂) hL₂
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₂ χ₂ hχ₂)).1
    exact preservesSmallColimits_fibreMap_of_comp_ι hΞ s (preservesSmallColimits_push h₁ α adj hadj
      hΦ (preservesSmallColimits_satakeFamily_comp h₂ hS₂ ht (htl s) hΦ) hΞι _)
  · have := quasicategory_fibre (globalProjection χ₁ hχ₁)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))
    have h := (htm.comp_right (fibreMap G.hom hadj.2.1 _)).trans
      (areNaturallyEquivalent_push_coordinateSheaves h₁ α adj hadj hxy hκ hT)
    have e₁ : (j ≫ Ξ) ≫ (globalAutomorphicFamily χ₁ hχ₁).ι = (((halfTwisted L₂).ι ≫
        bunSheaves χ₂ hχ₂ ≫ fibreMap t ht _) ≫ fibreMap G.hom hadj.2.1 _) ≫ (fibre _ _).ι := by
      have h' := hj =≫ ((globalAutomorphicFamily χ₂ hχ₂).ι ≫ t ≫ G.hom)
      simp only [Category.assoc] at h'
      exact (Category.assoc _ _ _).trans ((j ≫= (hΞι.trans ((Category.assoc _ _ _).trans
        (_ ≫= Category.assoc _ _ _)))).trans h')
    have e₂ : (κ ≫ globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁ ≫ (fibre _ _).ι) ≫
        (globalAutomorphicFamily χ₁ hχ₁).ι =
          ((κ ≫ (halfTwisted L₁).ι) ≫ bunSheaves χ₁ hχ₁) ≫ (fibre _ _).ι := rfl
    exact areNaturallyEquivalentOver_fullSubfamily
      ((congrArg₂ (AreNaturallyEquivalentOver _) e₁ e₂).mpr h.comp_fibre_ι)

end MainEquivalence

end
