import Canon.Lemmas.LanglandsSpectral.CF.RightAdjointOnFibres
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.SmallDescent
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.UniversalGenerators

/-!
# Coefficients of coefficients

Let `κ` be the maps from an invertible sheaf `y` along a morphism, with values in half-twisted
crystals.  If `κ` has a left adjoint `l`, and a coefficient `c` of half-twisted crystals is
corepresented by a compact crystal `A`, then `κ`, followed by `c`, is corepresented by `l A`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrow`: universal arrows, from homotopy categories.
* `SatakeTheory.MainEquivalence.isCompactlyCorepresented_comp`: coefficients of coefficients.
* `SatakeTheory.MainEquivalence.isCompactlyCorepresented_comp_timesRoot`,
  `SatakeTheory.MainEquivalence.isCompactlyCorepresented_comp_rootTimes`: the factors of a product.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry LanglandsSpectral LanglandsStatement
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong sheafQCat sheafArrow
  nonempty_adjunction_tensor isTensorWith_pullback_unit)

namespace SatakeTheory.MainEquivalence

/-- **Universal arrows**, from those of the homotopy categories. -/
theorem exists_isUniversalArrow {C D : SSet.{u + 1}} {hC : IsStableCategory C}
    {hD : IsStableCategory D} {Q : D ⟶ C} (hQ : SSet.PreservesSmallColimits.{u} Q) {c : C _⦋0⦌}
    {N : StableHomotopy hD} {η : (hoObj c : hoFunctor.obj C) ⟶ (StableHomotopy.map hD hC Q).obj N}
    (hη : (StableHomotopy.map hD hC Q).IsUniversalArrowTo η) :
    ∃ (d : D _⦋0⦌) (e : Edge c (Q.app _ d)), hoObj d = N ∧ IsUniversalArrow Q e := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨d, rfl⟩ : ∃ d : D _⦋0⦌, hoObj d = N := ⟨N.as.as, rfl⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq η
  exact ⟨d, e, rfl, isUniversalArrow_of_isUniversalArrowTo hD hC hQ (fun _ => inferInstance) hη⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- Tensor products with a sheaf preserve small colimits. -/
theorem preservesSmallColimits_tensor {T : Prestack k}
    (hT : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      T).IsPresentablySymmetricMonoidal.{u}) {y : (QCoh T : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (QCoh T : SSet.{u + 1}) ⟶ QCoh T} (h : IsTensorWith y (𝟙 _) Ψ) :
    SSet.PreservesSmallColimits.{u} Ψ := by
  have := (isStableCategory_qcoh T).quasicategory
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) T
  obtain ⟨m, hm⟩ := C.exists_isTensorProduct_of_isPresentable
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh T) hK)
    ((hT.2 m hm).1 y) (h.areNaturallyEquivalent_lift C.isSymmetricMonoidal hm).symm

section Comp

variable {X Y : ClassicalPrestack k} {L₀ : StackLine X} {L : StackLine Y} {T : Prestack k}
  (hL₀ : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
    (squareRootGerbe L₀).deRham).IsPresentablySymmetricMonoidal.{u})
  (hL : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
    (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})
  (hT : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
    T).IsPresentablySymmetricMonoidal.{u})
  {p : T ⟶ (squareRootGerbe L).deRham} {t : T ⟶ (squareRootGerbe L₀).deRham}
  {G : sheafQCat T ⟶ sheafQCat (squareRootGerbe L).deRham}
  (adjG : InfinityCat.Adjunction (sheafArrow (underlyingPullback p)) G)
  (hG : SSet.PreservesSmallColimits.{u} G.hom) {x y : (QCoh T : SSet.{u + 1}) _⦋0⦌}
  (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ QCoh T) (SSet.const (structureSheaf T)))
  {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}
  (hκ : IsMapsAlong p y ((halfTwisted L₀).ι ≫ underlyingPullback t) (κ ≫ (halfTwisted L).ι))
  {l : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    StableHomotopy (isStableCategory_halfTwisted L₀)} (adj : l ⊣ StableHomotopy.map _ _ κ)

include hL₀ hL hT adjG hG hxy hκ adj

/-- **Coefficients of coefficients** are corepresented by compact crystals. -/
theorem isCompactlyCorepresented_comp {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc : IsCompactlyCorepresented c) : IsCompactlyCorepresented (κ ≫ c) := by
  obtain ⟨A, v, hA, hv, hR⟩ := hc
  obtain ⟨Ψ, hΨ, hκ⟩ := hκ
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hst := isStableCategory_halfTwisted L
  have hst₀ := isStableCategory_halfTwisted L₀
  have := hst.quasicategory
  have := hst₀.quasicategory
  have := (isStableCategory_qcoh (point k)).quasicategory
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have := (isStableCategory_qcoh T).quasicategory
  have hTm := isSymmetricMonoidal_qcohProj hm T
  let Q := (halfTwisted L₀).ι ≫ underlyingPullback t
  have hQ : SSet.PreservesSmallColimits.{u} Q :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L₀)
      (preservesSmallColimits_underlyingPullback_field t)
  have h₁ : IsTensorWith (Ψ.app _ A.1) (underlyingPullback (toPoint T))
      ((v ≫ (halfTwisted L).ι) ≫ Ψ) := by
    have h := hv.pullback hm p
    rw [← Prestack.underlyingPullback_comp, comp_toPoint_eq] at h
    refine h.assoc hTm
      (by simpa only [Category.assoc] using hΨ.comp_left (v ≫ (halfTwisted L).ι)) ?_
    have h' := hΨ.comp_left (SSet.const A.1 : (QCoh (point k) : SSet.{u + 1}) ⟶ _)
    rwa [const_comp, const_comp] at h'
  obtain ⟨V, hV⟩ := exists_isTensorWith hTm x (𝟙 _)
  obtain ⟨b⟩ := nonempty_adjunction_tensor adjG hxy hΨ hV
  have h₂ := (isRightAdjointOn_iff b _ _).1 hκ
  have hκ' : SSet.PreservesSmallColimits.{u} κ :=
    InfinityCat.Generation.preservesSmallColimits_of_comp_ι _ _
      (preservesSmallColimits_of_areNaturallyEquivalent
        (fun K hK => hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) hK)
        (PresentableObj.preservesSmallColimits_comp hQ
          (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_tensor hT hV) hG))
        h₂.symm)
  -- the right adjoint
  have hP := isPresentable_qcoh_point (k := k) inferInstance
  obtain ⟨_, hL'⟩ := hL.1
  obtain ⟨G', ⟨b'⟩⟩ := exists_adjunction_of_overObjects
    (sheafArrow (B := point k) (v ≫ (halfTwisted L).ι)) fun d =>
      exists_isStronglyFinal_overObjects hP (hasSmallFillers_of_locallySmall hL'.2.1) _
        ((preservesSmallColimits_iff _).1 (preservesSmallColimits_of_isTensorWith_pullback hL hv)) d
  have h₃ : IsRightAdjointOn v (𝟙 _) ((halfTwisted L).ι ≫ G'.hom) := by
    refine isRightAdjointOn_of_fullInclusions (π := v ≫ (halfTwisted L).ι) (a := 𝟙 _)
      (b := (halfTwisted L).ι) (Category.id_comp _).symm (isFullInclusion_id _)
      (isFullInclusion_infinityCat_fullSubcomplex _) ?_
    rw [Category.comp_id, Category.id_comp]
    exact (isRightAdjointOn_iff b' _ _).2 (areNaturallyEquivalent_refl _)
  obtain ⟨a⟩ := nonempty_adjunction_of_isRightAdjointOn (C := sheafQCat (point k))
    (D := ⟨(halfTwisted L : SSet.{u + 1}), hst.quasicategory⟩) (Ψ := ObjectProperty.homMk v)
    (c := ObjectProperty.homMk c) hR
  obtain ⟨d⟩ := b'.nonempty_comp b
  have h₄ : IsRightAdjointOn ((v ≫ (halfTwisted L).ι) ≫ Ψ) Q (κ ≫ c) :=
    (isRightAdjointOn_iff d _ _).2 ((((isRightAdjointOn_iff a _ _).1 h₃).symm.comp_left κ).trans
      (h₂.comp_right G'.hom))
  -- the universal arrow
  have h₅ := exists_bijective_map_of_isRightAdjointOn hst₀ (isStableCategory_qcoh _)
    (isStableCategory_qcoh T) hκ
  rw [StableHomotopy.map_comp (hD := hst) κ] at h₅
  obtain ⟨ε, hε⟩ := h₅
  obtain ⟨B, e, hB, he⟩ := exists_isUniversalArrow hQ
    (_root_.MainEquivalence.isUniversalArrowTo_of_adjunction adj
      (T := ofHalfTwisted L ⋙ StableHomotopy.map _ _ Ψ) ε (fun v z => (hε _ z).comp
        ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L)).map_bijective v _)) (hoObj A))
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hst) (isCocomplete_halfTwisted L)
  have (J : Type u) := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hst₀) (hD := hst)
    (isCocomplete_halfTwisted L₀) hκ' J
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hst₀) (hD := hst) hκ'
  exact isCompactlyCorepresented_of_isUniversalArrow hL₀ hT t h₁ h₄
    ((StableHomotopy.isCardinalCompact_iff (hC := hst₀) (isCocomplete_halfTwisted L₀) B).2
      (hB ▸ Triangulated.factorsFiniteSums_obj adj ((StableHomotopy.isCardinalCompact_iff
        (isCocomplete_halfTwisted L) A).1 hA))) he

end Comp

/-- Direct images from a product with a prestack with compact units preserve small colimits. -/
theorem exists_pushforward_of_isPullback {P A W : Prestack k} {q₁ : P ⟶ A} {q₂ : P ⟶ W}
    (sq : IsPullback (dgPointsMap q₁) (dgPointsMap q₂) (dgPointsMap (toPoint A))
      (dgPointsMap (toPoint W)))
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra A)) :
    ∃ G, Nonempty (InfinityCat.Adjunction (sheafArrow (underlyingPullback q₂)) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom := by
  have hl : leftFibrations (dgPointsMap q₂) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq
      (leftFibrations_dgPointsMap _ A.property)
  obtain ⟨-, G, adj, hG, -⟩ :=
    exists_pushforward_of_hasCompactUnits q₂ hl (hasCompactUnits_dgPointsMap sq hA).2
  exact ⟨G, ⟨adj⟩, hG⟩

section Products

variable {X Y W Z : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))
  (hL₀ : HasSmallDescent (squareRootGerbe L₀)) (hL : HasSmallDescent (squareRootGerbe L))
  (hM : HasSmallDescent (squareRootGerbe M)) (hZ : HasSmallDescent Z)
  (hZ' : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
    (dgPoints.algebra Z.deRham)) {x ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
  (hx : IsTensorWith x (SSet.const ε : Δ[0] ⟶ QCoh Z.deRham) (SSet.const (structureSheaf Z.deRham)))

include hL₀ hZ hZ' hx

include hL in
/-- Coefficients after the coefficient in the second factor. -/
theorem isCompactlyCorepresented_comp_timesRoot
    {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory}
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L) Z))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L) Z))).app _ ε)
      ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap (timesRoot φ ρ)))
      (κ ≫ (halfTwisted L).ι)) {l : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_halfTwisted L₀)} (adj : l ⊣ StableHomotopy.map _ _ κ)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)} (hc : IsCompactlyCorepresented c) :
    IsCompactlyCorepresented (κ ≫ c) := by
  obtain ⟨G, ⟨b⟩, hG⟩ := exists_pushforward_of_isPullback
    (q₁ := deRhamMap (prodSnd (squareRootGerbe L) Z))
    (q₂ := deRhamMap (prodFst (squareRootGerbe L) Z))
    (isPullback_dgPointsMap_toPoint
      (LanglandsTheory.isIso_deRhamProdComparison (squareRootGerbe L) Z)).flip hZ'
  exact isCompactlyCorepresented_comp (p := deRhamMap (prodFst (squareRootGerbe L) Z))
    (t := deRhamMap (timesRoot φ ρ)) hL₀.isPresentablySymmetricMonoidal
    hL.isPresentablySymmetricMonoidal (hL.prod hZ).isPresentablySymmetricMonoidal b hG
    (isTensorWith_pullback_unit hx _) hκ adj hc

include hM in
/-- Coefficients after the coefficient in the first factor. -/
theorem isCompactlyCorepresented_comp_rootTimes
    {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted M}
    (hκ : IsMapsAlong (deRhamMap (prodSnd Z (squareRootGerbe M)))
      ((underlyingPullback (deRhamMap (prodFst Z (squareRootGerbe M)))).app _ ε)
      ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap (rootTimes φ ρ)))
      (κ ≫ (halfTwisted M).ι)) {l : StableHomotopy (isStableCategory_halfTwisted M) ⥤
      StableHomotopy (isStableCategory_halfTwisted L₀)} (adj : l ⊣ StableHomotopy.map _ _ κ)
    {c : (halfTwisted M : SSet.{u + 1}) ⟶ QCoh (point k)} (hc : IsCompactlyCorepresented c) :
    IsCompactlyCorepresented (κ ≫ c) := by
  obtain ⟨G, ⟨b⟩, hG⟩ := exists_pushforward_of_isPullback
    (q₁ := deRhamMap (prodFst Z (squareRootGerbe M)))
    (q₂ := deRhamMap (prodSnd Z (squareRootGerbe M)))
    (isPullback_dgPointsMap_toPoint
      (LanglandsTheory.isIso_deRhamProdComparison Z (squareRootGerbe M))) hZ'
  exact isCompactlyCorepresented_comp (p := deRhamMap (prodSnd Z (squareRootGerbe M)))
    (t := deRhamMap (rootTimes φ ρ)) hL₀.isPresentablySymmetricMonoidal
    hM.isPresentablySymmetricMonoidal (hZ.prod hM).isPresentablySymmetricMonoidal b hG
    (isTensorWith_pullback_unit hx _) hκ adj hc

end Products

end SatakeTheory.MainEquivalence

end
