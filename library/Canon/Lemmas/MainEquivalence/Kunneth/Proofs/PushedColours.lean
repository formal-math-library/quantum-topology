import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ColourCoordinates
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.AffineDeRham
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PulledColours
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.FullSheaves

/-!
# The counit on sheaves with pulled back colours

Sheaves on the global Hecke spaces are pulled back to the spaces of chains with a point of affine
space.  The counit of this adjunction is invertible on the colours of a sheaf when they are pulled
back.

## Main results

* `MainEquivalence.fullyFaithful_positionRestriction`
* `MainEquivalence.HasPulledBackColours.essImage_positionSheaf`
* `MainEquivalence.isInvertibleEdge_counit_colours`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement SatakeTheory ClassicalLanglands
  LanglandsTheory LanglandsTheory.Sections LanglandsSpectral
open DerivedGeometry.Prestack (Hom.points dgPoints.algebra)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

section Products

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : leftFibrations (lift ω a))
  (hM : leftFibrations (lift ω' a')) {A : Prestack k} {b : M ⟶ A.points}
  (sq : IsPullback b g A.proj a) (σ₀ : ComposableArrows O 0) (r : Fin (π.obj (σ₀.obj 0)).card)
  [InnerFibration (moduleFamilyProj k)]

/-- Pullback of sheaves on the space at a position of a tuple. -/
abbrev positionRestriction := restrictionFunctor (q := moduleFamilyProj k)
  (mapPosition σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) r)
  (mapPosition_base σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha)
    (pullback.lift_snd _ _ _) r)

include sq hW hM

/-- **Pullback at a position has a right adjoint** when the spaces are products with one that has
compact units. -/
theorem exists_adjunction_positionRestriction [Quasicategory (DGAlgebra k)]
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra A)) :
    ∃ G, Nonempty (InfinityCat.Adjunction (positionRestriction hω ha σ₀ r) G) := by
  obtain ⟨h₁, h₂⟩ := SatakeTheory.MainEquivalence.hasCompactUnits_operationPrestackMap hω ha hW hM sq
    hA (positionOperation σ₀ r)
  obtain ⟨-, G, adj, -⟩ := exists_pushforward_of_hasCompactUnits _ h₁ h₂
  have := (Prestack.isStableCategory_qcoh (positionPrestack hW σ₀ r)).quasicategory
  have := (Prestack.isStableCategory_qcoh (positionPrestack hM σ₀ r)).quasicategory
  refine LanglandsTheory.Sections.exists_rightAdjoint_of_model adj _
    (ΦC := ObjectProperty.homMk (ofPositionSheaf hW r))
    (ΦD := ObjectProperty.homMk (ofPositionSheaf hM r))
    (InfinityCat.isEquivalence_of_isIso (ofPositionSheaf hW r))
    (InfinityCat.isEquivalence_of_isIso (ofPositionSheaf hM r)) ?_
  exact (congrArg (AreNaturallyEquivalent · _)
    (underlyingPullback_ofPositionSheaf hω ha hW hM σ₀ r)).mpr (areNaturallyEquivalent_refl _)

/-- **Pullback at a position is fully faithful** when pullback along products with the fibre is. -/
theorem fullyFaithful_positionRestriction (hA : ∀ {W W' : Prestack k} {a : W' ⟶ A} {e : W' ⟶ W},
      IsPullback (Hom.points a) (Hom.points e) A.proj W.proj →
        (colourPullback e).Full ∧ (colourPullback e).Faithful) :
    (HoCat.functor (positionRestriction hω ha σ₀ r)).Full ∧
      (HoCat.functor (positionRestriction hω ha σ₀ r)).Faithful := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c, -, h⟩ := SatakeTheory.MainEquivalence.exists_isPullback_operationPrestackMap hω ha hW hM
    sq (positionOperation σ₀ r)
  have := (Prestack.isStableCategory_qcoh (positionPrestack hW σ₀ r)).quasicategory
  have := (Prestack.isStableCategory_qcoh (positionPrestack hM σ₀ r)).quasicategory
  exact fullyFaithful_of_square (InfinityCat.isEquivalence_of_isIso (ofPositionSheaf hW r))
    (InfinityCat.isEquivalence_of_isIso (ofPositionSheaf hM r))
    (underlyingPullback_ofPositionSheaf hω ha hW hM σ₀ r)
    (fullyFaithful_underlyingPullback (isCoCartesianFamily_moduleFamilyProj k) (hA h))

omit sq [InnerFibration (moduleFamilyProj k)] in
/-- A sheaf whose value at a position is pulled back has a pulled back sheaf there. -/
theorem essImage_positionSheaf_of_edge {t : (MarkedPair.sectionsOver (moduleFamilyProj k)
      (positionBase (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) σ₀ r)) _⦋0⦌}
    {v : (sheavesOver ω' a' σ₀) _⦋0⦌}
    (f : Edge ((MarkedPair.restriction (moduleFamilyProj k)
      (mapPosition σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) r)
      (mapPosition_base σ₀ _ _ (pullback.lift_snd _ _ _) r)).app _ t)
        ((valueAt _ _ _ σ₀ r).app _ v))
    (hf : IsInvertibleEdge f) :
    (Prestack.sheafPullback (operationPrestackMap hω ha hW hM (positionOperation σ₀ r))).essImage
      ((hoFunctor.map (positionSheaf hM σ₀ r)).toFunctor.obj (HomotopyCategory.mk v)) := by
  have h₁ : inv (ofPositionSheaf hW r) ≫ Prestack.underlyingPullback
      (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)) =
      MarkedPair.restriction (moduleFamilyProj k)
        (mapPosition σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) r)
        (mapPosition_base σ₀ _ _ (pullback.lift_snd _ _ _) r) ≫ inv (ofPositionSheaf hM r) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact underlyingPullback_ofPositionSheaf hω ha hW hM σ₀ r
  obtain ⟨t', f', hf'⟩ := exists_edge_of_comp_eq h₁.symm rfl f hf
  have := (Prestack.isStableCategory_qcoh (positionPrestack hM σ₀ r)).quasicategory
  have h₂ := (isInvertibleEdge_iff_isIso_class f').1 hf'
  exact ⟨HomotopyCategory.mk t', ⟨@asIso _ _ _ _ _ h₂⟩⟩

end Products

section Data

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {M M₁ : SSet.{u + 1}} {g : M ⟶ (globalAutomorphicPoints χ hχ).left}
  {g₁ : M₁ ⟶ (automorphicPoints k H X).left}
  (α : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (g₁ ≫ automorphicPoints.toOperation k H X) ⟶ M)
  (hα : α ≫ g = keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl ≫
    globalAutomorphicPoints.keptColour χ hχ)

/-- The dg points of the local Hecke spaces with a datum lie over the operations. -/
theorem dgPointsOverMap_localOperations :
    dgPointsOverMap (a := automorphicPoints.toAlgebras k H X) g₁ rfl ≫
        pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X =
      pullback.fst (g₁ ≫ automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        g₁ ≫ automorphicPoints.toOperation k H X := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc]

/-- Kept dg points with a datum are kept dg points. -/
theorem keptDatumDgPoints_comp_map :
    keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1}
        (dgPointsOverMap_localOperations (g₁ := g₁)) ≫ keptColourDgPoints χ hχ =
      keptDatumDgPoints α hα ≫ dgPointsOverMap g rfl := by
  refine pullback.hom_ext ?_ ?_
  · simp only [keptColourDgPoints, keptDatumDgPoints, dgPointsOverMap, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, hα]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)).trans
      (Category.assoc _ _ _))
    · simp only [keptPointsMap, Category.assoc, pullback.lift_fst]
    · simp only [keptPointsMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc]
  · simp only [keptPointsMap, keptColourDgPoints, keptDatumDgPoints, dgPointsOverMap,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

end Data

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ}

section Colours

variable {x : (coordinateFamily χ hχ n) _⦋0⦌} (hx : HasPulledBackColours χ hχ n x)
  {s : ComposableArrows HeckeActionOperad.{u + 1} 0}
  {v : (sheavesOver ((globalCoordinateSpace χ hχ n).hom ≫ globalAutomorphicPoints.toOperation χ hχ)
    ((globalCoordinateSpace χ hχ n).hom ≫ globalAutomorphicPoints.toAlgebras χ hχ) s) _⦋0⦌}
  (hv : ((toFibre _ _ _ s).app _ v).1 = x)
  (a : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj
    ((s ⋙ HeckeActionOperad.algebraPart).obj 0)).card)

include hH hx hv

/-- **Pulled back colours** are pulled back at their positions. -/
theorem HasPulledBackColours.exists_edge_valueAt :
    ∃ (t : (MarkedPair.sectionsOver (moduleFamilyProj k) (positionBase (globalOperations χ hχ)
        (pullback.snd _ _) s (keptPosition HeckeActionOperad.algebraEmbedding s a))) _⦋0⦌)
      (f : Edge ((MarkedPair.restriction (moduleFamilyProj k)
          (mapPosition s (dgPointsOverMap (globalCoordinateSpace χ hχ n).hom rfl)
            (dgPointsOverMap_globalOperations _) _)
          (mapPosition_base s _ _ (pullback.lift_snd _ _ _) _)).app _ t)
        ((valueAt _ _ (moduleFamilyProj k) s
          (keptPosition HeckeActionOperad.algebraEmbedding s a)).app _ v)), IsInvertibleEdge f := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hD := isChainDatum_coordinateSpace k H X n
  obtain ⟨w, e, he⟩ := hx
  obtain ⟨u, f, hf⟩ := exists_edge_keepSections HeckeActionOperad.algebraEmbedding
    (keptDatumDgPoints_operations (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n))
    (pullback.lift_snd _ _ _) (h := dgPointsOverMap (coordinateSpace k H X n).hom rfl)
    dgPointsOverMap_localOperations (pullback.lift_snd _ _ _) s
    (isCoCartesianFibration_localHeckeSheaves hH) (hD.isCoCartesianFibration hH).1 (v := v)
    (e.ofEq rfl (congrArg (fun z => (globalDatumSheaves.keepColours
      (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n)).app _ z) hv.symm))
    (isInvertibleEdge_of_edge_eq (f := e) rfl he)
  have : IsIso (keptPositionPoints HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) s a) := isIso_keptPointsAt_keptColourDgPoints χ hχ _
  have : IsIso (keptPositionPoints HeckeActionOperad.algebraEmbedding
      (keptDatumDgPoints (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n))
      (keptDatumDgPoints_operations _ _) s a) :=
    isIso_keptPointsAt_keptDatumDgPoints (isPullback_keptCoordinates χ hχ n) _
  exact MainEquivalence.exists_edge_valueAt HeckeActionOperad.algebraEmbedding
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (keptDatumDgPoints_operations _ _) (pullback.lift_snd _ _ _)
    (dgPointsOverMap_globalOperations _) (pullback.lift_snd _ _ _) dgPointsOverMap_localOperations
    (pullback.lift_snd _ _ _) (keptDatumDgPoints_comp_map _ _) s f hf a

/-- **The sheaves at pulled back colours are pulled back.** -/
theorem HasPulledBackColours.essImage_positionSheaf
    (hW : leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)))
    (hM : leftFibrations (lift
      ((globalCoordinateSpace χ hχ n).hom ≫ globalAutomorphicPoints.toOperation χ hχ)
      ((globalCoordinateSpace χ hχ n).hom ≫ globalAutomorphicPoints.toAlgebras χ hχ))) :
    (Prestack.sheafPullback (operationPrestackMap rfl rfl hW hM (positionOperation s
      (keptPosition HeckeActionOperad.algebraEmbedding s a)))).essImage
        ((hoFunctor.map (positionSheaf hM s _)).toFunctor.obj (HomotopyCategory.mk v)) := by
  obtain ⟨t, f, hf⟩ := hx.exists_edge_valueAt hH hv a
  exact essImage_positionSheaf_of_edge rfl rfl hW hM s _ f hf

end Colours

variable {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
  [hE : SSet.Quasicategory (globalHeckeSheaves χ hχ)]
  [hE' : SSet.Quasicategory (coordinateFamily χ hχ n)]
  {G : (⟨coordinateFamily χ hχ n, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨globalHeckeSheaves χ hχ, hE⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk
    (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)) G)
  (hadj : adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
    (moduleFamilyProj k)) (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom))

include hH α hadj

/-- **The counit is invertible on pulled back colours.** -/
theorem isInvertibleEdge_counit_colours {x : (coordinateFamily χ hχ n) _⦋0⦌}
    (hx : HasPulledBackColours χ hχ n x) :
    (datumSheaves (coordinateSpace k H X n).hom).IsInvertibleEdge
      ((globalDatumSheaves.keepColours (keptCoordinates χ hχ n)
        (keptCoordinates_hom χ hχ n)).app _ (adj.counitArrow x).edge) := by
  have hg := isAlgebraDatum_globalCoordinateSpace χ hχ n
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFibration_globalHeckeSheaves hH χ hχ).1
  have := (hg.isCoCartesianFibration hH).1
  have := ((isChainDatum_coordinateSpace k H X n).isCoCartesianFibration hH).1
  have hQ := quasicategory_of_innerFibration (datumSheaves.proj (coordinateSpace k H X n).hom)
  let s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ := (globalDatumSheaves.proj _).app _ x
  let y : (fibre (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom) s :
    SSet.{u + 1}) _⦋0⦌ := ⟨x, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  obtain ⟨A, -, hA⟩ := hadj.exists_fibreAdjunction_unit s
  obtain ⟨c, sq⟩ := exists_isPullback_coordinatePoint χ hχ α
  have hWl := leftFibrations_globalPoints hH χ hχ
  have hMl := hg.leftFibrations_lift hH
  have hk := isInvertibleEdge_keep_counitArrow HeckeActionOperad.algebraEmbedding
    (keptDatumDgPoints (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n))
    (keptDatumDgPoints_operations _ _) (pullback.lift_snd _ _ _)
    (g := dgPointsOverMap (globalCoordinateSpace χ hχ n).hom rfl)
    (dgPointsOverMap_globalOperations _) (pullback.lift_snd _ _ _) s hQ
    (fun r => exists_adjunction_positionRestriction rfl rfl hWl hMl sq s r
      (hasCompactUnits_affineCoordinates α))
    (fun a => fullyFaithful_positionRestriction rfl rfl hWl hMl sq s _
      (full_and_faithful_colourPullback_of_isPullback α)) A y
    fun v hv a => hx.exists_edge_valueAt hH (congrArg Subtype.val hv) a
  have hc : (fibre (globalDatumSheaves.proj _) s).ι.app _ (A.counitArrow y).edge =
      (adj.counitArrow x).edge := (HoCat.component_comp_map A.counit (fibre _ s).ι y).symm.trans
    ((congrArg (fun c => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ c)) hA).trans
      (HoCat.component_whiskerRight adj.counit (fibre _ s).ι y))
  exact (congrArg (fun z => SSet.IsInvertibleEdge _ ((globalDatumSheaves.keepColours
    (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n)).app _ z)) hc).mp hk

end MainEquivalence

end
