import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.EvaluationClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.PicardChart
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TwistMaps

/-!
# Line bundles of multiples of points of a curve

Points `x j` of a curve and integers `l j` give the line bundle `O(∑ l j • x j)`.  Its degree is
`∑ l j`, the value of a Poincaré bundle at it is the product of the powers of the universal local
systems at the points, and a class that adds for tensor products is the sum of the multiples of its
values at the points.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main definitions

* `SatakeTheory.Tori.multiplePoint`: the line bundle of a multiple of a point.

## Main results

* `SatakeTheory.Tori.pointClassPullback_multiplePoint`, `SatakeTheory.Tori.pullbackClass_multiplePoint`:
  the values at a multiple of a point.
* `SatakeTheory.Tori.exists_pointTwist`: the line bundle of several points.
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

section Degree

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (D : OffDiagonal X (multiplicativeGroup k))

/-- The line bundle of a multiple of a point of the curve. -/
def multiplePoint (n : ℤ) :
    (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  (D.pointFunctor.comp (bunStackMap X (power k n))).comp (bunLineMap X)

/-- The degree of a multiple of a point. -/
theorem hasDegree_multiplePoint [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {D : OffDiagonal X (multiplicativeGroup k)}
    (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹) (n : ℤ) (p : (schemePrestack X).obj) :
    HasDegree n ((multiplePoint D n).obj p) := by
  have h := (isDegreeClass_atPoint hD p.2).zpow n
  rw [mul_one, ← lineClassAlong_power] at h
  exact h.hasFibreDegree rfl

end Degree

section Classes

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {ε : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
    (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L}
  {Y : ClassicalPrestack k}

/-- A class that adds along a tensor product map adds at products of families. -/
theorem pointClassPullback_prodLift_comp
    (hε : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε)
    (q : Y.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (q.comp m)) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (q.comp (picardSquareFst X))) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
          (q.comp (picardSquareSnd X))) ε := by
  rw [← pointClassPullback_deRhamMap_comp, hε, pointClassPullback_add,
    pointClassPullback_deRhamMap_comp, pointClassPullback_deRhamMap_comp]

/-- A class at induced families of bundles is that of the composite character. -/
theorem pointClassPullback_bunStackMap_comp {S G : Over (Spec (CommRingCat.of k))} [GrpObj S]
    [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (R : Y.toBasedCategory ⥤ᵇ (bunStack X S).toBasedCategory) (π : S ⟶ G) [IsMonHom π]
    (θ : G ⟶ multiplicativeGroup k) [IsMonHom θ] {ω : S ⟶ multiplicativeGroup k} [IsMonHom ω]
    (e : π ≫ θ = ω)
    (ε : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        (((R.comp (bunStackMap X π)).comp (bunStackMap X θ)).comp (bunLineMap X))) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        ((R.comp (bunStackMap X ω)).comp (bunLineMap X))) ε := by
  subst e
  obtain ⟨α⟩ := nonempty_bunStackMap_comp X π θ
  exact pointClassPullback_eq_of_iso
    (BasedCategory.whiskerRight (BasedCategory.whiskerLeft R α) (bunLineMap X)) ε

/-- A class that adds along the tensor product map of bundles of the multiplicative group adds for
characters. -/
theorem pointClassPullback_mul
    (hε : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε)
    (hm : IsGroupTensorMap m) {S : Over (Spec (CommRingCat.of k))} [GrpObj S]
    (R : Y.toBasedCategory ⥤ᵇ (bunStack X S).toBasedCategory)
    (χ ψ : S ⟶ multiplicativeGroup k) [IsMonHom χ] [IsMonHom ψ] {ω : S ⟶ multiplicativeGroup k}
    [IsMonHom ω] (e : χ * ψ = ω) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        ((R.comp (bunStackMap X ω)).comp (bunLineMap X))) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
          ((R.comp (bunStackMap X χ)).comp (bunLineMap X))) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
          ((R.comp (bunStackMap X ψ)).comp (bunLineMap X))) ε := by
  obtain ⟨β⟩ := hm
  let E := R.comp (bunStackMap X (lift χ ψ))
  have h := pointClassPullback_prodLift_comp hε (E.comp (bunLinePair X))
  have e₁ : (E.comp (bunLinePair X)).comp (picardSquareFst X) =
      (E.comp (bunStackMap X (fst _ _))).comp (bunLineMap X) :=
    (BasedFunctor.comp_assoc _ _ _).trans ((congrArg E.comp (prodLift_comp_fst _ _)).trans
      (BasedFunctor.comp_assoc _ _ _).symm)
  have e₂ : (E.comp (bunLinePair X)).comp (picardSquareSnd X) =
      (E.comp (bunStackMap X (snd _ _))).comp (bunLineMap X) :=
    (BasedFunctor.comp_assoc _ _ _).trans ((congrArg E.comp (prodLift_comp_snd _ _)).trans
      (BasedFunctor.comp_assoc _ _ _).symm)
  rw [e₁, e₂, BasedFunctor.comp_assoc E (bunLinePair X) m,
    pointClassPullback_eq_of_iso (BasedCategory.whiskerLeft E β),
    ← BasedFunctor.comp_assoc E (bunStackMap X μ) (bunLineMap X)] at h
  rw [← pointClassPullback_bunStackMap_comp R (lift χ ψ) μ ((Hom.mul_def _ _).symm.trans e),
    ← pointClassPullback_bunStackMap_comp R (lift χ ψ) (fst _ _) (lift_fst χ ψ),
    ← pointClassPullback_bunStackMap_comp R (lift χ ψ) (snd _ _) (lift_snd χ ψ)]
  exact h

/-- A class that adds for tensor products at a multiple of a point. -/
theorem pointClassPullback_multiplePoint
    (hε : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε)
    (hm : IsGroupTensorMap m) (D : OffDiagonal X (multiplicativeGroup k))
    (x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) (n : ℤ) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (x.comp (multiplePoint D n))) ε =
      n • pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        (x.comp (multiplePoint D 1))) ε := by
  let f := AddMonoidHom.mk' (fun n : ℤ => pointClassPullback
    (ClassicalPrestack.deRhamMap (k := k) (multiplePoint D n)) ε) fun a b =>
      pointClassPullback_mul hε hm D.pointFunctor (power k a) (power k b) (power_add a b).symm
  have h := map_zsmul ((AddMonoidHom.mk' _ (pointClassPullback_add (L := L)
    (ClassicalPrestack.deRhamMap (k := k) x))).comp f) n 1
  rw [zsmul_eq_mul, mul_one] at h
  rw [← pointClassPullback_deRhamMap_comp, ← pointClassPullback_deRhamMap_comp]
  exact h

end Classes

section Kernel

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z BG : Prestack k} {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {Y : ClassicalPrestack k}

/-- The value of a Poincaré bundle along a family, as a class of the base. -/
theorem pullbackClass_familyClass (f : BG ⟶ Z)
    (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    pullbackClass (prod.map (localSystemsMap X f) (ClassicalPrestack.deRhamMap F))
        (sheafClass Q) =
      familyClass (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham))
        (prod.fst _ _ ≫ localSystemsMap X f) Q (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap F) :=
  pullbackClass_sheafClass _ _

/-- The value of a Poincaré bundle at a product of families. -/
theorem pullbackClass_square_comp
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hQ : HasPoincareLaws M a m Q) (f : BG ⟶ Z)
    (q : Y.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory) :
    pullbackClass (prod.map (localSystemsMap X f) (ClassicalPrestack.deRhamMap (q.comp m)))
        (sheafClass Q) =
      pullbackClass (prod.map (localSystemsMap X f) (ClassicalPrestack.deRhamMap
          (q.comp (picardSquareFst X)))) (sheafClass Q) *
        pullbackClass (prod.map (localSystemsMap X f) (ClassicalPrestack.deRhamMap
          (q.comp (picardSquareSnd X)))) (sheafClass Q) := by
  have h := hQ.toSkeleton_familyValue_mul
    (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham))
    (prod.fst _ _ ≫ localSystemsMap X f) (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap q)
  rw [← deRhamMap_comp_assoc, ← deRhamMap_comp_assoc, ← deRhamMap_comp_assoc] at h
  rw [pullbackClass_familyClass, pullbackClass_familyClass, pullbackClass_familyClass]
  exact h

/-- The value of a Poincaré bundle at a multiple of a point. -/
theorem pullbackClass_multiplePoint
    (hQ : HasPoincareLaws M (D.pointFunctor.comp (bunLineMap X)) m Q) (hm : IsGroupTensorMap m)
    {g : (SheafClasses Z)ˣ} (hg : g.val = sheafClass M) (f : BG ⟶ Z)
    (x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) (n : ℤ) :
    pullbackClass (prod.map (localSystemsMap X f) (ClassicalPrestack.deRhamMap
        (x.comp (multiplePoint D n)))) (sheafClass Q) =
      (Units.map (pullbackClass (prod.map (𝟙 (localSystems X BG)) (ClassicalPrestack.deRhamMap x) ≫
        universalMap X BG)) (Units.map (pullbackClass f) g ^ n)).val := by
  have h := familyClassAt_pointFunctor
    (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham))
    (prod.fst _ _ ≫ localSystemsMap X f) (prod.snd _ _) D hQ hm x (ω := power k n)
    (n := n.toNat) (n' := (-n).toNat) (power_mul_pow k (by omega))
  rw [universalClass_prodMap, ← hg] at h
  let u := Units.map (pullbackClass (prod.map (𝟙 (localSystems X BG))
    (ClassicalPrestack.deRhamMap x) ≫ universalMap X BG)) (Units.map (pullbackClass f) g)
  have hu : u ^ n * u ^ (-n).toNat = u ^ n.toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 1
    omega
  have e : ((x.comp D.pointFunctor).comp (bunStackMap X (power k n))).comp (bunLineMap X) =
      x.comp (multiplePoint D n) :=
    ((BasedFunctor.comp_assoc _ _ _).trans (BasedFunctor.comp_assoc _ _ _)).trans
      (congrArg x.comp (BasedFunctor.comp_assoc _ _ _).symm)
  rw [map_zpow, pullbackClass_familyClass, ← e]
  exact (u ^ (-n).toNat).isUnit.mul_right_cancel (h.trans (congrArg Units.val hu).symm)

end Kernel

section Twist

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {Y : ClassicalPrestack k}

/-- **The line bundle of several points** of the curve with multiplicities. -/
theorem exists_pointTwist
    (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹) (hm : HasTensorValues m) (hm' : IsGroupTensorMap m)
    {J : Type*} [Fintype J] [Nonempty J] (l : J → ℤ)
    (x : J → (Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)) :
    ∃ b : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      (∀ y, HasDegree (∑ j, l j) (b.obj y)) ∧
      (∀ {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
        {ε : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
          (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L}
        (_ : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
          pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
            pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε),
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) b) ε =
          ∑ j, l j • pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
            ((x j).comp (multiplePoint D 1))) ε) ∧
      ∀ {Z BG : Prestack k} {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
        {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
        (_ : HasPoincareLaws M (D.pointFunctor.comp (bunLineMap X)) m Q)
        {g : (SheafClasses Z)ˣ} (_ : g.val = sheafClass M) (f : BG ⟶ Z),
        pullbackClass (prod.map (localSystemsMap X f) (ClassicalPrestack.deRhamMap b))
            (sheafClass Q) =
          (∏ j, Units.map (pullbackClass (prod.map (𝟙 (localSystems X BG))
            (ClassicalPrestack.deRhamMap (x j)) ≫ universalMap X BG))
              (Units.map (pullbackClass f) g ^ l j)).val := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty =>
    refine ⟨(x (Classical.arbitrary J)).comp (multiplePoint D 0),
      fun _ => hasDegree_multiplePoint hD 0 _, fun hε => ?_, fun {Z BG M Q} hQ {g} hg f => ?_⟩
    · rw [pointClassPullback_multiplePoint hε hm', zero_smul, Finset.sum_empty]
    · rw [pullbackClass_multiplePoint hQ hm' hg, zpow_zero, map_one, Finset.prod_empty]
  | insert j s hj ih =>
    obtain ⟨b, h₁, h₂, h₃⟩ := ih
    let q : Y.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
      ClassicalPrestack.prodLift ((x j).comp (multiplePoint D (l j))) b
    have e₁ : q.comp (picardSquareFst X) = (x j).comp (multiplePoint D (l j)) :=
      prodLift_comp_fst _ _
    have e₂ : q.comp (picardSquareSnd X) = b := prodLift_comp_snd _ _
    refine ⟨q.comp m, fun y => ?_, fun hε => ?_, fun {Z BG M Q} hQ {g} hg f => ?_⟩
    · rw [Finset.sum_insert hj]
      exact hm.hasDegree_add (de := (l j, ∑ j ∈ s, l j))
        ⟨hasDegree_multiplePoint hD _ _, h₁ y⟩
    · rw [Finset.sum_insert hj, pointClassPullback_prodLift_comp hε, e₁, e₂, h₂ hε,
        pointClassPullback_multiplePoint hε hm']
    · rw [Finset.prod_insert hj, Units.val_mul, pullbackClass_square_comp hQ, e₁, e₂, h₃ hQ hg f,
        pullbackClass_multiplePoint hQ hm' hg f]

end Twist

end SatakeTheory.Tori

end
