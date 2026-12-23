import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.Exists
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.HeckeEigen

/-!
# Families of bundles of a torus twisted at points of the curve

A family of bundles of a split torus can be twisted by a cocharacter at a family of points of the
curve. The class of the kernel of the torus is then multiplied by the universal local system there,
in the representation of the dual torus given by the cocharacter. Twists of the trivial bundle at
finitely many points give all products of such local systems.

## Main results

* `SatakeTheory.Tori.exists_bundlePair`: bundles for a product of groups are pairs of bundles.
* `SatakeTheory.Tori.exists_pullbackClass_twist`: twists at one point.
* `SatakeTheory.Tori.exists_twistMap`: twists of the trivial bundle at finitely many points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

attribute [local instance] isAffineHom_tensorObj flat_tensorObj
  locallyOfFinitePresentation_tensorObj flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- **Two families of bundles are induced from one of the product of the groups.** -/
theorem exists_bundlePair {k : CommRingCat.{u}} (X : Over (Spec k)) {G G' : Over (Spec k)}
    [GrpObj G] [GrpObj G'] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    {Y : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory)
    (E : Y.toBasedCategory ⥤ᵇ (bunStack X G').toBasedCategory) :
    ∃ R : Y.toBasedCategory ⥤ᵇ (bunStack X (G ⊗ G')).toBasedCategory,
      Nonempty (R.comp (bunStackMap X (fst G G')) ⟶ F) ∧
        Nonempty (R.comp (bunStackMap X (snd G G')) ⟶ E) := by
  have : IsIso (lift (fst G G') (snd G G')) := by rw [lift_fst_snd]; infer_instance
  have := bunStackPair_full X (fst G G') (snd G G')
  have := bunStackPair_faithful X (fst G G') (snd G G')
  obtain ⟨R, ⟨τ⟩⟩ := HeckeKernel.exists_lift_through _
    (reachesPoints_bunStackPair X (fst G G') (snd G G')) (ClassicalPrestack.prodLift F E)
  exact ⟨R, ⟨BasedCategory.whiskerRight τ (ClassicalPrestack.fiberProductFst _ _)⟩,
    ⟨BasedCategory.whiskerRight τ (ClassicalPrestack.fiberProductSnd _ _)⟩⟩

/-- **The values of a Poincaré bundle at twisted bundles.** -/
theorem familyClassAt_bundlePair {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {Z W : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {Y : ClassicalPrestack k} (hW : InfinityCat.IsSymmetricMonoidal (qcohProj W))
    (h : W ⟶ localSystems X Z) (T : W ⟶ Y.deRham) (hP : HasPoincareLaws L a m P)
    (hm : IsGroupTensorMap m) {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']
    [IsCommMonObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    {R : Y.toBasedCategory ⥤ᵇ (bunStack X (G ⊗ G')).toBasedCategory}
    {F : Y.toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory}
    {E : Y.toBasedCategory ⥤ᵇ (bunStack X G').toBasedCategory}
    (α : R.comp (bunStackMap X (fst G G')) ⟶ F) (β : R.comp (bunStackMap X (snd G G')) ⟶ E)
    (l : G' ⟶ G) [IsMonHom l] (χ : G ⟶ multiplicativeGroup k) [IsMonHom χ] :
    familyClassAt hW h P T (R.comp (bunStackMap X (translation l))) χ =
      familyClassAt hW h P T F χ * familyClassAt hW h P T E (l ≫ χ) := by
  rw [← familyClassAt_eq_of_hom hW h P T α χ, ← familyClassAt_eq_of_hom hW h P T β (l ≫ χ),
    familyClassAt_comp hW h P T R (translation l) χ rfl,
    familyClassAt_comp hW h P T R (fst _ _) χ rfl,
    familyClassAt_comp hW h P T R (snd _ _) (l ≫ χ) rfl]
  exact familyClassAt_mul hW h T R hP hm _ _ (translation_comp l χ)

variable {k H : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [CommRing H]
  [HopfAlgebra k H] {Z : Prestack k} {r : ℕ} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {Y : ClassicalPrestack k}

/-- **Twists at a point of the curve** multiply the kernel class of a torus by the universal local
system at the point. -/
theorem exists_pullbackClass_twist [Algebra.FiniteType k H] [IsCommMonObj (hopfGroup k H)]
    (hP : HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P) (hm : IsGroupTensorMap m)
    (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)) {l : multiplicativeGroup k ⟶ hopfGroup k H}
    [IsMonHom l] {d : Fin r → ℤ}
    (hl : ∀ i, l ≫ algHomEquivSpec (χ i : AddMonoidAlgebra k ℤ →ₐ[k] H) = power k (d i))
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory)
    (x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) :
    ∃ F' : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory,
      ∀ (BG : Prestack k) (f : Fin r → (BG ⟶ Z)) (n n' : Fin r → ℕ) (_ : ∀ i, d i + n' i = n i)
        (σ : SheafClasses BG) (_ : σ * ∏ i, pullbackClass (f i) (sheafClass L) ^ n' i =
          ∏ i, pullbackClass (f i) (sheafClass L) ^ n i),
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap F'))
            (torusClass X f χ (sheafClass P)) =
          pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap F))
              (torusClass X f χ (sheafClass P)) *
            pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap x) ≫ universalMap X BG)
              σ := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨R, ⟨α⟩, ⟨β⟩⟩ := exists_bundlePair X F (x.comp D.pointFunctor)
  refine ⟨R.comp (bunStackMap X (translation l)), fun BG f n n' hn σ hσ =>
    pullbackClass_torusClass_of_values hP f χ (fun i => ?_) hσ⟩
  have := BorelTorus.isMonHom_algHomEquivSpec (χ i)
  have e₁ : ∀ F : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory,
      F.comp (bunCharacter X (χ i)) = (F.comp (bunStackMap X
        (algHomEquivSpec (χ i : AddMonoidAlgebra k ℤ →ₐ[k] H)))).comp (bunLineMap X) :=
    fun F => (BasedFunctor.comp_assoc F _ _).symm
  have hW := isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham)
  rw [e₁, e₁]
  have h := familyClassAt_bundlePair hW (prod.fst _ _ ≫ localSystemsMap X (f i)) (prod.snd _ _)
    hP hm α β l (algHomEquivSpec (χ i : AddMonoidAlgebra k ℤ →ₐ[k] H))
  refine (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans (congrArg (_ * ·) ?_))
  exact familyClassAt_pointFunctor hW _ _ D hP hm x (by rw [hl, power_mul_pow k (hn i)])

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **The kernel class of a torus at the trivial bundle** over any parameters is trivial. -/
theorem pullbackClass_torusClass_toFinal_trivialBundle [Algebra.FiniteType k H]
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (hP : HasPoincareLaws L a m P) {BG : Prestack k} (f : Fin r → (BG ⟶ Z))
    (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)) (Y : ClassicalPrestack k) :
    pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
        (Y.toFinal.comp (trivialBundle X (hopfGroup k H))))) (torusClass X f χ (sheafClass P)) =
      1 := by
  obtain ⟨s⟩ := nonempty_pointToBase k
  have h := congrArg (pullbackClass (prod.fst (localSystems X BG) Y.deRham))
    (pullbackClass_torusClass_trivialBundle X hm hP f χ s)
  rw [map_one, pullbackClass_pullbackClass] at h
  rw [← h]
  refine congrArg (fun t => pullbackClass t _) (prod.hom_ext ?_ ?_)
  · rw [prod.map_fst, Category.assoc, prod.lift_fst]
  · rw [prod.map_snd, Category.assoc, prod.lift_snd, deRhamMap_comp_assoc]
    refine (congrArg (· ≫ _) (hom_deRham_base_ext _ (prod.fst _ _ ≫ toPoint _ ≫ s))).trans ?_
    simp only [Category.assoc]

/-- **Twists of the trivial bundle at finitely many points** give all products of universal local
systems in representations of the dual torus. -/
theorem exists_twistMap (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (hm : HasTensorValues m)
    (hm' : IsGroupTensorMap m)
    (hP : HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P) {J : Type*} [Fintype J]
    (l : J → Fin r → ℤ) (x : J → (Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)) :
    ∃ a : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory,
      ∀ (BG : Prestack k) (f : Fin r → (BG ⟶ Z)) (n n' : J → Fin r → ℕ)
        (_ : ∀ j i, l j i + n' j i = n j i) (σ : J → SheafClasses BG)
        (_ : ∀ j, σ j * ∏ i, pullbackClass (f i) (sheafClass L) ^ n' j i =
          ∏ i, pullbackClass (f i) (sheafClass L) ^ n j i),
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap a))
            (torusClass X f (coordinate e) (sheafClass P)) =
          ∏ j, pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap (x j)) ≫
            universalMap X BG) (σ j) := by
  classical
  have := isCommMonObj_hopfGroup e
  have : Algebra.FiniteType k H :=
    .equiv inferInstance (e.symm : AddMonoidAlgebra k (Fin r → ℤ) ≃ₐ[k] H)
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty =>
    exact ⟨_, fun BG f _ _ _ _ _ => (pullbackClass_torusClass_toFinal_trivialBundle hm hP f _
      Y).trans Finset.prod_empty.symm⟩
  | insert j s hj ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨c, hc, hl⟩ := exists_cocharacter e (l j)
    obtain ⟨F', hF'⟩ := exists_pullbackClass_twist hP hm' (coordinate e) hl F (x j)
    refine ⟨F', fun BG f n n' hn σ hσ => ?_⟩
    rw [Finset.prod_insert hj, mul_comm, ← hF BG f n n' hn σ hσ]
    exact hF' BG f _ _ (hn j) _ (hσ j)

end SatakeTheory.Tori

end
