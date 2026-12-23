import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalisationLeaves
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.AlgebraBaseChange
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.PrestackModels
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RanSectionsAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RanSectionsExtend
import Canon.Lemmas.MainEquivalence.HorizontalSections.StructureMapLifts

/-!
# Horizontal sections of an affine family are affine

Let `X` be a smooth proper connected curve, `S` a prestack and `q` an affine left fibration over
`S × X_dR`.  The prestack of horizontal sections of `q` is affine over `S`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `MainEquivalence.exists_structureMap_bijective_lifts`,
  `MainEquivalence.isAffineMorphism_of_bijective_lifts`: a left fibration over `S` with the lifts of
  an affine family over `S × Ran X`.
* `MainEquivalence.isAffineMorphism_horizontalBase`: horizontal sections.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory Simplicial SSet Opposite
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.sectionsAt (cylinder)
open LanglandsSpectral.StructureArrows (HasInitialComposites structureUnder)

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {S Y Z : Prestack k} {π : Y ⟶ S}
  (hπ : SSet.leftFibrations (Hom.points π)) {r : Z ⟶ Prestack.prod S (ranSpace X)}
  (hr : SSet.leftFibrations (Hom.points r)) (ha : IsAffineMorphism (Hom.points r))
  (c : Prestack.prod Y (ranSpace X) ⟶ Z)
  (sq : IsPullback (dgPointsMap (ranBase X Y)) (dgPointsMap (ranChange X π)) (dgPointsMap π)
    (dgPointsMap (ranBase X S)))
  (hcD : dgPointsMap c ≫ dgPointsMap r = dgPointsMap (ranChange X π))
  (hl : ∀ {A : SSet.{u + 1}} (z : A ⟶ (dgPoints S : SSet.{u + 1})), SSet.leftFibrations z →
    Function.Bijective (SSet.mapπ₀ (liftsAlong sq (dgPointsMap c) hcD
      (z' := pullback.snd z (dgPointsMap (ranBase X S)))
      (g := pullback.fst z _) pullback.condition.symm)))
  {R : sheafColours Z ⥤ sheafColours (Prestack.prod S (ranSpace X))} (adj : colourPullback r ⊣ R)
  (hR : IsExtendableSheaf (ranEnlargements S X) (R.obj (𝟙_ _)))

omit [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left] in
include hπ hr hl in
/-- **Functions on the family of universal lifts.**  The universal arrow `e` from the functions on
`Z` gives a structure map from `Y` to its target.  It does not change lifts. -/
theorem exists_structureMap_bijective_lifts
    {b : (algebraSections (Prestack.prod S (ranSpace X))) _⦋0⦌}
    (mB : (dgPoints Z : SSet.{u + 1}) ⟶ sectionArrows (algebraFamilyProj k)
      (universalSectionValue b)
      (dgPoints.algebra (Prestack.prod S (ranSpace X)) ≫ unitAlgebras k))
    (hmB : mB ≫ sectionArrows.proj (algebraFamilyProj k) (universalSectionValue b)
      (dgPoints.algebra (Prestack.prod S (ranSpace X)) ≫ unitAlgebras k) = dgPointsMap r)
    (hyB : ∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap r) y,
      IsStronglyInitial (SSet.yonedaEquiv x) ∧
        HasInitialComposites (x ≫ structureUnder mB hmB y))
    (hb : IsExtendableSheaf (ranEnlargements S X) (sectionColour b))
    {C : (algebraSections S) _⦋0⦌} {e : Edge b ((restrictAlgebras (ranBase X S)).app _ C)}
    (he : InfinityCat.IsUniversalArrow (restrictAlgebras (ranBase X S)) e) :
    ∃ (m : (dgPoints Y : SSet.{u + 1}) ⟶ sectionArrows (algebraFamilyProj k)
        (universalSectionValue C) (dgPoints.algebra S ≫ unitAlgebras k))
      (hm : m ≫ sectionArrows.proj (algebraFamilyProj k) (universalSectionValue C)
        (dgPoints.algebra S ≫ unitAlgebras k) = dgPointsMap π),
      (∃ Q : (dgPoints (Prestack.prod Y (ranSpace X)) : SSet.{u + 1}) ⊗ Δ[2] ⟶
          (algebraFamily k : SSet.{u + 1}),
        Q ≫ algebraFamilyProj k = CartesianMonoidalCategory.fst _ _ ≫ dgPoints.algebra _ ∧
        _ ◁ stdSimplex.δ 2 ≫ Q = dgPointsMap (ranChange X π) ▷ Δ[1] ≫ cylinder e ∧
        _ ◁ stdSimplex.δ 0 ≫ Q =
          dgPointsMap (ranBase X Y) ▷ Δ[1] ≫ (β_ _ Δ[1]).hom ≫ sectionArrows.arrow m ∧
        _ ◁ stdSimplex.δ 1 ≫ Q =
          dgPointsMap c ▷ Δ[1] ≫ (β_ _ Δ[1]).hom ≫ sectionArrows.arrow mB) ∧
      ∀ {A : SSet.{u + 1}} (z : A ⟶ (dgPoints S : SSet.{u + 1})), SSet.leftFibrations z →
        Function.Bijective (SSet.mapπ₀ (mapOver.postcomp z m hm)) := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := innerFibration_algebraFamilyProj k
  obtain ⟨m, hm, Q, hQ, hQ₂, hQ₀, hQ₁⟩ := exists_structureMap hp.1 (unitAlgebras_comp_proj k)
    isCoCartesianEdge_unitAlgebras (dgPointsMap_algebra (ranBase X S)) (dgPointsMap c) hcD e mB hmB
    (dgPointsMap_algebra π) (dgPointsMap_algebra (ranChange X π))
    (dgPointsMap_algebra (ranBase X Y)) (restrictEdge X π e) rfl
    (isUniversalArrow_restrictAlgebras_baseChange X π hb he _ rfl)
  have H : ∀ {T : Prestack k} (τ : T ⟶ S), SSet.leftFibrations (Hom.points τ) →
      Function.Bijective (SSet.mapπ₀ (mapOver.postcomp (dgPointsMap τ) m hm)) := fun {T} τ hτ => by
    have sqT : IsPullback (dgPointsMap (ranBase X T)) (dgPointsMap (ranChange X τ)) (dgPointsMap τ)
        (dgPointsMap (ranBase X S)) :=
      isPullback_dgPointsMap_of_points (isPullback_prodMap τ (ranSpace X)) (ranChange_fst X τ).symm
    refine bijective_postcomp_structureMap hp.1 (unitAlgebras_comp_proj k)
      isCoCartesianEdge_unitAlgebras (dgPointsMap_algebra (ranBase X S))
      (leftFibrations_dgPointsAlgebra _) sq (leftFibrations_dgPointsMap _ hr) (dgPointsMap c) hcD
      e mB hmB hyB m hm Q (hQ.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
        (dgPointsMap_algebra (ranChange X π)).symm)) hQ₂ hQ₀ hQ₁
      (z' := dgPointsMap (ranChange X τ)) (h := dgPointsMap (ranBase X T)) sqT.w.symm
      (dgPointsMap_algebra τ) (dgPointsMap_algebra _) (dgPointsMap_algebra _) (restrictEdge X τ e)
      rfl (isUniversalArrow_restrictAlgebras_baseChange X τ hb he _ rfl) ?_
    have := quasicategory_dgPoints S
    have := quasicategory_dgPoints (Prestack.prod S (ranSpace X))
    have := quasicategory_dgPoints T
    have := quasicategory_dgPoints (Prestack.prod T (ranSpace X))
    refine (bijective_mapπ₀_liftsAlong_iff sq (dgPointsMap c) hcD pullback.condition.symm
      (leftFibrations_dgPointsMap _ hπ) (leftFibrations_dgPointsMap _ hr) _
      (isEquivalence_of_isIso (𝟙 _)) (Category.id_comp _)
      (e' := sqT.isoPullback.hom) (isEquivalence_of_isIso _) sqT.isoPullback_hom_snd
      ?_).1 (hl (dgPointsMap τ) (leftFibrations_dgPointsMap _ hτ))
    rw [sqT.isoPullback_hom_fst, Category.comp_id]
  exact ⟨m, hm, ⟨Q, hQ, hQ₂, hQ₀, hQ₁⟩, fun z hz => bijective_postcomp_of_prestack
    (leftFibrations_dgPointsMap _ hπ) (sectionArrows.leftFibrations_proj_of_source
      (by rw [universalSectionValue_comp, Category.assoc, unitAlgebras_comp_proj, Category.comp_id])
      (sectionsAt.isCoCartesianEdge_value C)) m hm H z hz⟩

include hπ hr ha hl adj hR in
/-- **The family of universal lifts is affine.** -/
theorem isAffineMorphism_of_bijective_lifts : IsAffineMorphism (Hom.points π) := by
  have := quasicategory_dgAlgebra k
  have hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e) :=
    fun _ he => isCartesianEdge_algebraFamilyForget k he
  obtain ⟨b, mB, hmB, hyB, hyB'⟩ := exists_affineDictionary
    (fun _ hB => exists_affine_of_connective hB)
    (fun g => isInvertibleEdge_of_isCartesianEdge_unitAlgebras g) r hr ha
  obtain ⟨C, e, η, he, hη⟩ := exists_homology_algebra X S r mB hmB hyB hcart adj hR
  have hC := mem_connectiveAlgebras_of_isUniversalArrowTo
    (isUniversallyLeftAdjointable_prodFst_ranSpace X _)
    (connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace X) r mB hmB hyB hcart adj C η hη
  obtain ⟨iB⟩ := nonempty_iso_pushforward_unit r (universalSectionValue_comp b) mB hmB hyB
    hcart adj _ (value_forget_inv _ b)
  obtain ⟨m, hm, -, hb'⟩ := exists_structureMap_bijective_lifts X hπ hr c sq hcD hl mB hmB hyB'
    (hR.of_iso _ iB.symm) he
  have := innerFibration_algebraFamilyProj k
  have hE : SSet.leftFibrations (sectionArrows.proj (algebraFamilyProj k) (universalSectionValue C)
      (dgPoints.algebra S ≫ unitAlgebras k)) := sectionArrows.leftFibrations_proj_of_source
    (by rw [universalSectionValue_comp, Category.assoc, unitAlgebras_comp_proj, Category.comp_id])
    (sectionsAt.isCoCartesianEdge_value C)
  have := quasicategory_dgPoints S
  have hπd := leftFibrations_dgPointsMap _ hπ
  obtain ⟨n, hn, hne⟩ := exists_isEquivalence_of_bijective_postcomp hπd hE m hm (hb' _ hE).2
    (hb' _ hπd).1
  refine isAffineMorphism_points_of_dgPointsMap π (IsAffineMorphism.of_isEquivalence_comp
    (hn ▸ isAffineMorphism_iff_forall_underObjects.2 fun y => ?_) hne)
  obtain ⟨x, hx, -⟩ := exists_point_connectiveFamily (fun _ hB => exists_affine_of_connective hB)
    S C hC y
  exact ⟨_, hx⟩

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {S E : Prestack k} {q : E ⟶ Prestack.prod S (schemeDeRham X)}
  (hq : SSet.leftFibrations (Hom.points q)) (ha : IsAffineMorphism (Hom.points q))

include ha in
/-- **Horizontal sections of an affine family are affine over the base.** -/
theorem isAffineMorphism_horizontalBase :
    IsAffineMorphism (Hom.points (horizontalBase X q hq)) := by
  have := quasicategory_dgAlgebra k
  have hr := isAffineMorphism_ranSectionsBase hq ha
  have hl : SSet.leftFibrations (Hom.points (ranSectionsBase X q hq)) :=
    leftFibrations_sectionsBase _ _ q hq
  obtain ⟨R, adj, -⟩ := exists_iso_tensorRight_of_affine (isCoCartesianFamily_moduleFamilyProj k)
    (ranSectionsBase X q hq) hl hr
  exact isAffineMorphism_of_bijective_lifts X (leftFibrations_sectionsBase _ _ q hq) hl hr
    (ranRestriction X q hq) (isPullback_horizontalSections X q hq)
    (dgPointsMap_ranRestriction X q hq) (bijective_mapπ₀_liftsAlong_ranRestriction X q hq ha) adj
    (isExtendableSheaf_ranSections X q hq hr adj)

end MainEquivalence

end
