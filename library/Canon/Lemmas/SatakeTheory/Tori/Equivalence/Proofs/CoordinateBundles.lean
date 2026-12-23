import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointTwists
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.GroupTensor

/-!
# Line bundles as bundles of a split torus

A line bundle gives a bundle of a split torus with this line bundle at one coordinate and trivial
ones at the others.  Along this map of stacks the class of the kernel of the torus is the value of
the Poincaré bundle, and a class that adds for tensor products is pulled back from the one
coordinate only.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `SatakeTheory.Tori.pullbackClass_torusClass_cocharacter`: the kernel at bundles induced along a
  cocharacter.
* `SatakeTheory.Tori.exists_coordinateBundle`: the map of stacks.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra InfinityCat LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral
  LanglandsSpectral.RK1 LanglandsStatement LanglandsStatement.RankOne
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

attribute [local instance] isAffineHom_tensorObj flat_tensorObj
  locallyOfFinitePresentation_tensorObj flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  isMonHom_one

section Cocharacter

variable {k H : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Z BG : Prestack k} {r : ℕ}
  {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {Y : ClassicalPrestack k}

/-- The value at an induced bundle in the line bundle of a character. -/
theorem familyClass_bunCharacter {W : Prestack k}
    (hW : InfinityCat.IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (T : W ⟶ Y.deRham) (χ : AddMonoidAlgebra k ℤ →ₐc[k] H)
    {l : multiplicativeGroup k ⟶ hopfGroup k H} [IsMonHom l]
    {ω : multiplicativeGroup k ⟶ multiplicativeGroup k} [IsMonHom ω]
    (hω : l ≫ algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H) = ω)
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (multiplicativeGroup k)).toBasedCategory) :
    haveI : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
    familyClass hW h Q
        (T ≫ ClassicalPrestack.deRhamMap ((F.comp (bunStackMap X l)).comp (bunCharacter X χ))) =
      familyClassAt hW h Q T F ω := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec χ
  have e₁ : (F.comp (bunStackMap X l)).comp (bunCharacter X χ) =
      ((F.comp (bunStackMap X l)).comp (bunStackMap X
        (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)))).comp (bunLineMap X) :=
    (BasedFunctor.comp_assoc _ _ _).symm
  rw [e₁]
  exact familyClassAt_comp hW h Q T F l (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) hω

/-- The value at the zeroth power. -/
theorem familyClassAt_power_zero {W : Prestack k}
    (hW : InfinityCat.IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (T : W ⟶ Y.deRham) (hQ : HasPoincareLaws M a m Q) (hm : IsGroupTensorMap m)
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (multiplicativeGroup k)).toBasedCategory) :
    familyClassAt hW h Q T F (power k 0) = 1 :=
  (isUnit_familyClassAt hW h T F hQ _).mul_eq_left.1 (familyClassAt_mul hW h T F hQ hm (power k 0)
    (power k 0) ((Hom.mul_def _ _).symm.trans (power_add 0 0).symm)).symm

/-- The value at the first power. -/
theorem familyClassAt_power_one {W : Prestack k}
    (hW : InfinityCat.IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (T : W ⟶ Y.deRham)
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (multiplicativeGroup k)).toBasedCategory) :
    familyClassAt hW h Q T F (power k 1) =
      familyClass hW h Q (T ≫ ClassicalPrestack.deRhamMap (F.comp (bunLineMap X))) := by
  have key {ω : multiplicativeGroup k ⟶ multiplicativeGroup k} [IsMonHom ω] (hω : ω = 𝟙 _) :
      familyClassAt hW h Q T F ω =
        familyClass hW h Q (T ≫ ClassicalPrestack.deRhamMap (F.comp (bunLineMap X))) := by
    subst hω
    obtain ⟨α⟩ := nonempty_hom_bunStackMap_id X (multiplicativeGroup k)
    have e₂ : (F.comp (BasedFunctor.id _)).comp (bunLineMap X) = F.comp (bunLineMap X) :=
      congrArg (BasedFunctor.comp · (bunLineMap X)) (BasedFunctor.comp_id _)
    have h := familyClass_deRhamMap_eq (P := Q) hW h T
      (BasedCategory.whiskerRight (BasedCategory.whiskerLeft F α) (bunLineMap X))
    rw [e₂] at h
    exact h.symm
  exact key power_one

/-- **The kernel class of a torus at bundles induced along a cocharacter** with one coordinate. -/
theorem pullbackClass_torusClass_cocharacter (hQ : HasPoincareLaws M a m Q)
    (hm : IsGroupTensorMap m) (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)) (f : Fin r → (BG ⟶ Z))
    {l : multiplicativeGroup k ⟶ hopfGroup k H} [IsMonHom l] {i : Fin r}
    (hl : ∀ j, l ≫ algHomEquivSpec (χ j : AddMonoidAlgebra k ℤ →ₐ[k] H) =
      power k ((Pi.single i 1 : Fin r → ℤ) j))
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (multiplicativeGroup k)).toBasedCategory) :
    haveI : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
    pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap (k := k) (F.comp (bunStackMap X l))))
        (torusClass X f χ (sheafClass Q)) =
      pullbackClass (prod.map (localSystemsMap X (f i)) (ClassicalPrestack.deRhamMap (k := k)
        (F.comp (bunLineMap X)))) (sheafClass Q) := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hW := isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham)
  refine (pullbackClass_torusClass f χ _).trans ((Finset.prod_eq_single i (fun j _ hj => ?_)
    fun h => (h (Finset.mem_univ i)).elim).trans ?_)
  · exact (familyClass_bunCharacter hW _ _ (χ j)
      ((hl j).trans (by rw [Pi.single_eq_of_ne hj])) F).trans
        (familyClassAt_power_zero hW _ _ hQ hm F)
  · rw [pullbackClass_familyClass]
    exact (familyClass_bunCharacter hW _ _ (χ i) ((hl i).trans (by rw [Pi.single_eq_same]))
      F).trans (familyClassAt_power_one hW _ _ F)

end Cocharacter

section Classes

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves

variable {k H : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {ε : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
    (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L}
  {Y : ClassicalPrestack k}

/-- The classes along characters of bundles induced along a cocharacter. -/
theorem pointClassPullback_bunCharacter (χ : AddMonoidAlgebra k ℤ →ₐc[k] H)
    {l : multiplicativeGroup k ⟶ hopfGroup k H} [IsMonHom l]
    {ω : multiplicativeGroup k ⟶ multiplicativeGroup k} [IsMonHom ω]
    (hω : l ≫ algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H) = ω)
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (multiplicativeGroup k)).toBasedCategory) :
    haveI : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (F.comp (bunStackMap X l)))
        (pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (bunCharacter X χ)) ε) =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        ((F.comp (bunStackMap X ω)).comp (bunLineMap X))) ε := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec χ
  have e₁ : (F.comp (bunStackMap X l)).comp (bunCharacter X χ) =
      ((F.comp (bunStackMap X l)).comp (bunStackMap X
        (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)))).comp (bunLineMap X) :=
    (BasedFunctor.comp_assoc _ _ _).symm
  rw [pointClassPullback_deRhamMap_comp, e₁]
  exact pointClassPullback_bunStackMap_comp F l
    (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) hω ε

/-- A class that adds for tensor products vanishes at the zeroth power. -/
theorem pointClassPullback_power_zero
    (hε : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε)
    (hm : IsGroupTensorMap m)
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (multiplicativeGroup k)).toBasedCategory) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
      ((F.comp (bunStackMap X (power k 0))).comp (bunLineMap X))) ε = 0 :=
  left_eq_add.1 (pointClassPullback_mul hε hm F (power k 0) (power k 0) (power_add 0 0).symm)

/-- A class at the first power. -/
theorem pointClassPullback_power_one
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (multiplicativeGroup k)).toBasedCategory) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        ((F.comp (bunStackMap X (power k 1))).comp (bunLineMap X))) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (F.comp (bunLineMap X))) ε := by
  have key {ω : multiplicativeGroup k ⟶ multiplicativeGroup k} [IsMonHom ω] (hω : ω = 𝟙 _) :
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
          ((F.comp (bunStackMap X ω)).comp (bunLineMap X))) ε =
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (F.comp (bunLineMap X))) ε := by
    subst hω
    obtain ⟨α⟩ := nonempty_hom_bunStackMap_id X (multiplicativeGroup k)
    have e₂ : (F.comp (BasedFunctor.id _)).comp (bunLineMap X) = F.comp (bunLineMap X) :=
      congrArg (BasedFunctor.comp · (bunLineMap X)) (BasedFunctor.comp_id _)
    have h := pointClassPullback_eq_of_iso
      (BasedCategory.whiskerRight (BasedCategory.whiskerLeft F α) (bunLineMap X)) ε
    rw [e₂] at h
    exact h.symm
  exact key power_one

end Classes

section Coordinate

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves

variable {k H : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Z BG : Prestack k} {r : ℕ}
  {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {ε : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
    (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L}

/-- **Line bundles as bundles of a torus with one coordinate**: the kernel class of the torus and
the classes of the coordinates. -/
theorem exists_coordinateBundle [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (i : Fin r) (hm : HasTensorValues m)
    (hm' : IsGroupTensorMap m) (hQ : HasPoincareLaws M a m Q) (f : Fin r → (BG ⟶ Z))
    (hε : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε) :
    ∃ p : (picardPrestack X).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory,
      (∀ (F : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
        (_ : F ⟶ (trivialBundle X (multiplicativeGroup k)).comp (bunLineMap X))
        (s : point k ⟶ (ClassicalPrestack.base k).deRham),
        pullbackClass (prod.lift (𝟙 (localSystems X BG)) (toPoint (localSystems X BG) ≫ s ≫
            ClassicalPrestack.deRhamMap (F.comp p)))
          (torusClass X f (coordinate e) (sheafClass Q)) = 1) ∧
      ∀ {Y : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory),
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap (k := k) (F.comp p)))
            (torusClass X f (coordinate e) (sheafClass Q)) =
          pullbackClass (prod.map (localSystemsMap X (f i))
            (ClassicalPrestack.deRhamMap (k := k) F)) (sheafClass Q) ∧
        ∀ j, pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (F.comp p))
            (pointClassPullback
              (ClassicalPrestack.deRhamMap (k := k) (bunCharacter X (coordinate e j))) ε) =
          if j = i then pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) ε else 0 := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨l, hl, hl'⟩ := exists_cocharacter e (Pi.single i 1)
  have := bunLineMap_full X
  have := bunLineMap_faithful X
  obtain ⟨Ψ, ⟨δ⟩, ⟨κ⟩⟩ := exists_inverse_of_fullyFaithful (reachesPoints_bunLineMap X)
    (bunStackMap X l)
  have hF {Y : ClassicalPrestack k}
      (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
      F.comp (Ψ.comp (bunStackMap X l)) = (F.comp Ψ).comp (bunStackMap X l) :=
    (BasedFunctor.comp_assoc _ _ _).symm
  have hF' {Y : ClassicalPrestack k}
      (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
      Nonempty ((F.comp Ψ).comp (bunLineMap X) ⟶ F) := by
    have h := BasedCategory.whiskerLeft F δ
    rw [BasedFunctor.comp_id, ← BasedFunctor.comp_assoc] at h
    exact ⟨h⟩
  refine ⟨Ψ.comp (bunStackMap X l), fun F t s => ?_, fun F => ⟨?_, fun j => ?_⟩⟩
  · obtain ⟨α⟩ := nonempty_trivialBundle_comp_bunStackMap X l
    have h₁ := pullbackClass_lift_eq_of_natTrans (BasedCategory.whiskerRight t
      (Ψ.comp (bunStackMap X l))) (toPoint (localSystems X BG) ≫ s)
      (torusClass X f (coordinate e) (sheafClass Q))
    have h₂ := pullbackClass_lift_eq_of_natTrans
      (BasedCategory.whiskerLeft (trivialBundle X (multiplicativeGroup k)) κ)
      (toPoint (localSystems X BG) ≫ s) (torusClass X f (coordinate e) (sheafClass Q))
    have h₃ := pullbackClass_lift_eq_of_natTrans α (toPoint (localSystems X BG) ≫ s)
      (torusClass X f (coordinate e) (sheafClass Q))
    rw [← BasedFunctor.comp_assoc] at h₂
    rw [← Category.assoc, h₁, h₂, ← h₃, Category.assoc]
    exact pullbackClass_torusClass_trivialBundle X hm hQ f (coordinate e) s
  · obtain ⟨t⟩ := hF' F
    rw [hF, pullbackClass_torusClass_cocharacter hQ hm' (coordinate e) f hl',
      pullbackClass_familyClass, pullbackClass_familyClass]
    exact familyClass_deRhamMap_eq _ _ _ t
  · obtain ⟨t⟩ := hF' F
    rw [hF]
    split_ifs with hj
    · rw [pointClassPullback_bunCharacter (coordinate e j)
        ((hl' j).trans (by rw [hj, Pi.single_eq_same])), pointClassPullback_power_one]
      exact pointClassPullback_eq_of_iso t ε
    · rw [pointClassPullback_bunCharacter (coordinate e j)
        ((hl' j).trans (by rw [Pi.single_eq_of_ne hj])), pointClassPullback_power_zero hε hm']

end Coordinate

end SatakeTheory.Tori

end
