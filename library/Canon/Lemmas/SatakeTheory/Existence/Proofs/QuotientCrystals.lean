import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekLevels
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ElementsScheme
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PresentedSections
import Canon.Lemmas.SatakeTheory.Existence.QuotientFrames

/-!
# Invariant crystals descend to the quotient by a group

Let a functor of groups act on the functor of points of a scheme `W`, let `Q` be a class of crystals
on `W` whose inverse images under the action and under the projection are equivalent and on which
inverse image to the powers of the group over `W` is fully faithful.  Then pullback to `W` is an
equivalence between the crystals on the quotient prestack whose pullback lies in `Q` and `Q`.

## Main results

* `SatakeTheory.isEquivalenceBetween_underlyingPullback_atlasDeRham`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry DerivedGeometry
open InfinityCat DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open InfinityCat.MarkedPair (sectionsOver restriction)
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemePointOfDgPoint
  isPullback_schemePointOfDgPoint schemeDeRhamPrestackMap)

namespace SatakeTheory

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : ActedFunctor G}
  {W : Over (Spec (CommRingCat.of k))}
  (θ : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj W)

/-- The map from the de Rham prestack of the scheme to that of the quotient. -/
def atlasDeRham : schemeDeRham W ⟶ (quotient A).deRham :=
  ClassicalPrestack.deRhamMap (quotientAtlas θ)

variable (A) in
/-- The dg points of the quotient with a frame. -/
abbrev framedPoints : Over (dgPoints (quotient A).deRham : SSet.{u + 1}) :=
  nerveElements (classicalPoints (quotient A)) (frames A)

/-- The dg points with a frame, as dg points of the scheme. -/
def framedScheme : (framedPoints A).left ⟶ (dgPoints (schemeDeRham W) : SSet.{u + 1}) :=
  elementsScheme (quotient A) (framesToScheme_π θ)

theorem framedScheme_algebra : framedScheme θ ≫ dgPoints.algebra (schemeDeRham W) =
    (framedPoints A).hom ≫ dgPoints.algebra (quotient A).deRham :=
  elementsScheme_algebra (quotient A) (framesToScheme_π θ)

theorem trivialFibrations_framedScheme : SSet.trivialFibrations (framedScheme θ) := by
  obtain ⟨hfull, hfaith, hsurj⟩ := full_faithful_surjective_framesToScheme θ
  exact trivialFibrations_elementsScheme (quotient A) _ hsurj

theorem schemeFramed_condition :
    dgPointsMap (atlasDeRham θ) ≫ classicalPoints (quotient A) =
      (schemePointOfDgPoint W ≫ nerveMap (trivialFrame θ)) ≫
        nerveMap (CategoryOfElements.π (frames A)) := by
  have h : nerveMap (trivialFrame θ) ≫ nerveMap (CategoryOfElements.π (frames A)) =
    pointsMap (quotientAtlas θ) := rfl
  have h' : classicalPoints (schemePointsPrestack W) = schemePointOfDgPoint W := rfl
  exact (dgPointsMap_classicalPoints (quotientAtlas θ)).trans
    ((congrArg₂ (· ≫ ·) h' h.symm).trans (Category.assoc _ _ _).symm)

/-- The dg points of the scheme with their trivial frames. -/
def schemeFramed : (dgPoints (schemeDeRham W) : SSet.{u + 1}) ⟶ (framedPoints A).left :=
  pullback.lift _ _ (schemeFramed_condition θ)

theorem schemeFramed_hom :
    schemeFramed θ ≫ (framedPoints A).hom = dgPointsMap (atlasDeRham θ) :=
  pullback.lift_fst _ _ _

theorem schemeFramed_framedScheme : schemeFramed θ ≫ framedScheme θ = 𝟙 _ := by
  refine (isPullback_schemePointOfDgPoint W).hom_ext ?_ ?_
  · rw [Category.assoc, framedScheme, elementsScheme_point, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (framesToScheme θ))
      (pullback.lift_snd _ _ (schemeFramed_condition θ))).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (schemePointOfDgPoint W ≫ ·)
      (congrArg nerveMap (trivialFrame_framesToScheme θ))).trans (Category.comp_id _)
  · rw [Category.assoc, framedScheme, elementsScheme_algebra, ← Category.assoc, schemeFramed_hom,
      dgPointsMap_algebra, Category.id_comp]

variable {m : SimplexCategory} {Y : Over (Spec (CommRingCat.of k))}
  (ψ : actedPowers A m.len ≅ (Scheme.schemePoints (CommRingCat.of k)).obj Y)

/-- The tuples of frames, as dg points of a scheme. -/
def tupleScheme : fibrePowerObj (framedPoints A).hom m ⟶
    (dgPoints (schemeDeRham Y) : SSet.{u + 1}) :=
  have := isIso_familiesComparison (classicalPoints (quotient A)) (frames A) m
  inv (familiesComparison (classicalPoints (quotient A)) (frames A) m) ≫
    elementsScheme (quotient A) (familiesToScheme_π ψ)

theorem familiesComparison_tupleScheme :
    familiesComparison (classicalPoints (quotient A)) (frames A) m ≫ tupleScheme ψ =
      elementsScheme (quotient A) (familiesToScheme_π ψ) := by
  have := isIso_familiesComparison (classicalPoints (quotient A)) (frames A) m
  rw [tupleScheme, IsIso.hom_inv_id_assoc]

theorem trivialFibrations_tupleScheme : SSet.trivialFibrations (tupleScheme ψ) := by
  have := isIso_familiesComparison (classicalPoints (quotient A)) (frames A) m
  obtain ⟨hfull, hfaith, hsurj⟩ := full_faithful_surjective_familiesToScheme ψ
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
    (MorphismProperty.of_isIso _ _) (trivialFibrations_elementsScheme (quotient A) _ hsurj)

theorem tupleScheme_algebra : tupleScheme ψ ≫ dgPoints.algebra (schemeDeRham Y) =
    fibrePowerObj.image (framedPoints A).hom m ≫ dgPoints.algebra (quotient A).deRham := by
  have := isIso_familiesComparison (classicalPoints (quotient A)) (frames A) m
  rw [← cancel_epi (familiesComparison (classicalPoints (quotient A)) (frames A) m),
    reassoc_of% familiesComparison_tupleScheme ψ, elementsScheme_algebra]
  rfl

/-- A member of a tuple of frames gives the point to which its element of the group moves the first
one. -/
theorem fibreMember_framedScheme (i : Fin (m.len + 1)) (a : Y ⟶ W)
    (ha : ∀ (R : CommAlgCat.{u} k) (x : A.space.obj R) (g : Fin m.len → G.obj R),
      ((Scheme.schemePoints (CommRingCat.of k)).map a).app R (ψ.hom.app R (x, g)) =
        θ.hom.app R (A.act R ((Fin.cons 1 g : Fin (m.len + 1) → G.obj R) i) x)) :
    fibreMember (framedPoints A).hom m i ≫ framedScheme θ =
      tupleScheme ψ ≫ dgPointsMap (schemeDeRhamPrestackMap a) := by
  have := isIso_familiesComparison (classicalPoints (quotient A)) (frames A) m
  rw [← cancel_epi (familiesComparison (classicalPoints (quotient A)) (frames A) m),
    reassoc_of% familiesComparison_tupleScheme ψ]
  exact elementsOverMap_elementsScheme (quotient A) (framesToScheme_π θ) (familiesToScheme_π ψ)
    (elementFamilies.member (frames A) i) a (mapElements_member_framesToScheme θ ψ i a ha)

variable [Algebra ℚ k]

/-- The crystals on a scheme from the sections over the points with a frame. -/
def framedSections :
    sectionsOver (moduleOneProj k) ((framedPoints A).hom ≫ dgPoints.algebra (quotient A).deRham) ⟶
      (QCoh (schemeDeRham W) : SSet.{u + 1}) :=
  restriction (moduleOneProj k) (schemeFramed θ) (by
      rw [← Category.assoc, schemeFramed_hom, dgPointsMap_algebra]) ≫
    (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) (schemeDeRham W)).hom

theorem sheafSections_framedSections :
    sheafSections (isCoCartesianFibration_moduleFamilyProj k) (framedScheme θ)
      (framedScheme_algebra θ) ≫ framedSections θ = 𝟙 _ := by
  rw [framedSections, ← Category.assoc, sheafSections_comp_restriction, Prestack.sheafSections]
  have h : ∀ {π : (dgPoints (schemeDeRham W) : SSet.{u + 1}) ⟶ dgPoints (schemeDeRham W)}
      (_ : π = 𝟙 _) (h : π ≫ dgPoints.algebra _ = dgPoints.algebra _),
      restriction (moduleOneProj k) π h = 𝟙 _ := by
    rintro _ rfl _
    exact InfinityCat.MarkedPair.restriction_id _ _
  rw [h (schemeFramed_framedScheme θ), Category.comp_id, Iso.inv_hom_id]

theorem isEquivalence_framedSections : IsEquivalence (framedSections θ) := by
  have := quasicategory_dgAlgebra k
  have h := isEquivalence_sheafSections (isCoCartesianFibration_moduleFamilyProj k)
    (trivialFibrations_framedScheme θ) (framedScheme_algebra θ)
  obtain ⟨_, _, -⟩ := id h
  refine h.of_comp_left ?_
  rw [sheafSections_framedSections]
  exact isEquivalence_of_isIso _

theorem underlyingPullback_atlasDeRham :
    underlyingPullback (atlasDeRham θ) =
      (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) (quotient A).deRham).inv ≫
        restriction (moduleOneProj k) (framedPoints A).hom rfl ≫ framedSections θ := by
  rw [underlyingPullback_eq_restriction (isCoCartesianFibration_moduleFamilyProj k), framedSections]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [InfinityCat.MarkedPair.restriction_comp]
  exact congrArg (_ ≫ ·) (InfinityCat.MarkedPair.restriction_congr _ _ (schemeFramed_hom θ).symm)

omit [Algebra ℚ k] in
/-- Every point of the quotient has a frame. -/
theorem exists_framedPoint (z : (dgPoints (quotient A).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ u, (framedPoints A).hom.app _ u = z :=
  ⟨elementsOverMk (classicalPoints (quotient A)) (frames A) (n := ⦋0⦌) z (ULift.up 1),
    fst_elementsOverMk (classicalPoints (quotient A)) (n := ⦋0⦌) z _⟩

/-- **Invariant crystals descend to the quotient by a group.** -/
theorem isEquivalenceBetween_underlyingPullback_atlasDeRham
    {Y : ℕ → Over (Spec (CommRingCat.of k))}
    (ψ : ∀ m, actedPowers A m ≅ (Scheme.schemePoints (CommRingCat.of k)).obj (Y m))
    (p : ∀ m, Y m ⟶ W) (a : Y 1 ⟶ W)
    (hp : ∀ m (R : CommAlgCat.{u} k) (x : A.space.obj R) (g : Fin m → G.obj R),
      ((Scheme.schemePoints (CommRingCat.of k)).map (p m)).app R ((ψ m).hom.app R (x, g)) =
        θ.hom.app R x)
    (ha : ∀ (R : CommAlgCat.{u} k) (x : A.space.obj R) (g : Fin 1 → G.obj R),
      ((Scheme.schemePoints (CommRingCat.of k)).map a).app R ((ψ 1).hom.app R (x, g)) =
        θ.hom.app R (A.act R (g 0) x))
    {Q : Set ((QCoh (schemeDeRham W) : SSet.{u + 1}) _⦋0⦌)}
    (hQ : ∀ {x y : (QCoh (schemeDeRham W) : SSet.{u + 1}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q → y ∈ Q)
    (hinv : ∀ M ∈ Q, ∃ e : Edge ((underlyingPullback (schemeDeRhamPrestackMap (p 1))).app _ M)
      ((underlyingPullback (schemeDeRhamPrestackMap a)).app _ M), IsInvertibleEdge e)
    (hff : ∀ m, InfinityCat.IsFullyFaithful ((InfinityCat.fullSubcomplex _ Q).ι ≫
      underlyingPullback (schemeDeRhamPrestackMap (p m)))) :
    IsEquivalenceBetween (underlyingPullback (atlasDeRham θ))
      {s | (underlyingPullback (atlasDeRham θ)).app _ s ∈ Q} Q := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_dgAlgebra k
  have hK : SSet.leftFibrations (dgPoints.algebra (quotient A).deRham) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints (quotient A).deRham) (quotient A).deRham.2
  have := hK.innerFibration
  have := quasicategory_of_innerFibration (dgPoints.algebra (quotient A).deRham)
  have := MarkedPair.quasicategory_sectionsOver hq.1 (dgPoints.algebra (quotient A).deRham)
  have := InfinityCat.quasicategory_of_iso (sectionsIso hM (quotient A).deRham)
  have hact (R : CommAlgCat.{u} k) (x : A.space.obj R) : A.act R 1 x = x := by
    rw [map_one]
    rfl
  have hsq (m : SimplexCategory) (i : Fin (m.len + 1)) (a : Y m.len ⟶ W)
      (ha : ∀ (R : CommAlgCat.{u} k) (x : A.space.obj R) (g : Fin m.len → G.obj R),
        ((Scheme.schemePoints (CommRingCat.of k)).map a).app R ((ψ m.len).hom.app R (x, g)) =
          θ.hom.app R (A.act R ((Fin.cons 1 g : Fin (m.len + 1) → G.obj R) i) x)) :=
    sheafSections_square hM (schemeDeRhamPrestackMap a) (tupleScheme_algebra (ψ m.len))
      (framedScheme_algebra θ) (fibreMember (framedPoints A).hom m i)
      (fibreMember_comp_comp _ _ _ _) (fibreMember_framedScheme θ (ψ m.len) i a ha).symm
  have key := isEquivalenceBetween_of_presentation
    (leftFibrations_elementsOver (classicalPoints (quotient A)) (frames A)) exists_framedPoint hq
    (isEquivalence_sheafSections hM (trivialFibrations_framedScheme θ) (framedScheme_algebra θ))
    (sheafSections_framedSections θ)
    (fun m => isEquivalence_sheafSections hM (trivialFibrations_tupleScheme (ψ m.len))
      (tupleScheme_algebra (ψ m.len)))
    (fun m => hsq m 0 (p m.len) fun R x g =>
      (hp m.len R x g).trans (congrArg (θ.hom.app R) (hact R x).symm))
    (hsq ⦋1⦌ 1 a fun R x g => ha R x g) hQ hinv fun m => hff m.len
  rw [underlyingPullback_atlasDeRham]
  exact isEquivalenceBetween_comp (isEquivalenceBetween_preimage_of_isIso _ fun _ => Iff.rfl) key

end SatakeTheory

end
