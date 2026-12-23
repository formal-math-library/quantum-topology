import Canon.Lemmas.LanglandsTheory.LocalSystem.Exponential
import Canon.Lemmas.LanglandsTheory.Tori.EigenValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusClass

/-!
# The kernel class of a torus at two families of bundles

Let the values of a Poincaré bundle at two families of bundles of a torus differ, for the `i`-th
coordinate, by the power `l i` of the universal local system at a family of points of the curve.
Then the values of the kernel class of the torus differ by the value, at the family of points, of
the universal local system in the line bundle of the character `l` on the classifying stack of the
dual torus.

## Main results

* `SatakeTheory.Tori.prodMap_localSystemsMap_universal`: maps of values of local systems.
* `SatakeTheory.Tori.pullbackClass_torusClass_of_values`: the kernel class.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands HopfAlgebra LanglandsTheory LanglandsStatement

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k]

/-- The universal local system as a map of prestacks. -/
abbrev universalMap (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k) :
    prod (localSystems X Z) (schemeDeRham X) ⟶ Z :=
  ObjectProperty.homMk (universalLocalSystem X Z)

/-- **The universal local system of a map of values.** -/
theorem prodMap_localSystemsMap_universal (X : Over (Spec (CommRingCat.of k))) {Z Z' : Prestack k}
    (g : Z ⟶ Z') :
    prod.map (localSystemsMap X g) (𝟙 (schemeDeRham X)) ≫ universalMap X Z' =
      universalMap X Z ≫ g := by
  refine ObjectProperty.hom_ext _ ((Over.OverMorphism.ext ?_).trans
    ((localSystemsMap_universalLocalSystem g (𝟙 (localSystems X Z).obj)).trans
      (congrArg (· ≫ g.hom) uncurry_id_eq_universalLocalSystem)))
  refine congrArg (· ≫ (universalLocalSystem X Z').left) (Limits.pullback.hom_ext ?_ ?_)
  · exact (Limits.pullback.lift_fst _ _ _).trans ((congrArg (_ ≫ CommaMorphism.left ·)
      (Category.id_comp _).symm).trans (Limits.pullback.lift_fst _ _ _).symm)
  · exact ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans
      (Limits.pullback.lift_snd _ _ _).symm

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG Z : Prestack k} {r : ℕ}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {Y : ClassicalPrestack k}

/-- The class of the universal local system at a family of points, along a map of values. -/
theorem universalClass_prodMap (g : BG ⟶ Z)
    (x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) :
    universalClass (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham)) L
        (prod.fst _ _ ≫ localSystemsMap X g)
        (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap x) =
      pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap x) ≫ universalMap X BG)
        (pullbackClass g (sheafClass L)) := by
  refine (pullbackClass_sheafClass _ L).symm.trans ?_
  rw [pullbackClass_pullbackClass]
  refine congrArg (fun t => pullbackClass t (sheafClass L)) ?_
  have e : prod.map (𝟙 (localSystems X BG)) (ClassicalPrestack.deRhamMap x) ≫
      prod.map (localSystemsMap X g) (𝟙 (schemeDeRham X)) =
        prod.lift (prod.fst _ _ ≫ localSystemsMap X g)
          (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap x) :=
    (prod.map_map _ _ _ _).trans (congrArg₂ prod.map (Category.id_comp _) (Category.comp_id _))
  exact (congrArg (· ≫ universalMap X Z) e.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (prodMap_localSystemsMap_universal X g)).trans (Category.assoc _ _ _).symm))

/-- The value of the kernel class of a torus at a family of bundles. -/
theorem pullbackClass_torusClass (f : Fin r → (BG ⟶ Z))
    (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H))
    (F : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory) :
    pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap F))
        (torusClass X f χ (sheafClass P)) =
      ∏ i, familyClass (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham))
        (prod.fst _ _ ≫ localSystemsMap X (f i)) P
        (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap (F.comp (bunCharacter X (χ i)))) :=
  (pullbackClass_prodMap_pairClass _ _ _ _ _).trans (Finset.prod_congr rfl fun i _ =>
    (congrArg (fun t => pullbackClass t (sheafClass P)) (congrArg₂ prod.lift
      (congrArg (prod.fst _ _ ≫ ·) (Category.id_comp (localSystemsMap X (f i))))
      ((Category.assoc _ _ _).symm.trans
        (deRhamMap_comp_assoc (prod.snd _ _) F (bunCharacter X (χ i))).symm))).trans
      (pullbackClass_sheafClass _ P))

/-- **The kernel class of a torus at two families of bundles** whose values differ, for each
coordinate, by powers of the universal local system at a family of points. -/
theorem pullbackClass_torusClass_of_values (hP : HasPoincareLaws L a m P)
    (f : Fin r → (BG ⟶ Z)) (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H))
    {F G : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory}
    {x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory} {n n' : Fin r → ℕ}
    (h : ∀ i, familyClass (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham))
        (prod.fst _ _ ≫ localSystemsMap X (f i)) P
        (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap (F.comp (bunCharacter X (χ i)))) *
          universalClass (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham)) L
            (prod.fst _ _ ≫ localSystemsMap X (f i))
            (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap x) ^ n' i =
      familyClass (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham))
        (prod.fst _ _ ≫ localSystemsMap X (f i)) P
        (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap (G.comp (bunCharacter X (χ i)))) *
          universalClass (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham)) L
            (prod.fst _ _ ≫ localSystemsMap X (f i))
            (prod.snd _ _ ≫ ClassicalPrestack.deRhamMap x) ^ n i)
    {σ : SheafClasses BG} (hσ : σ * ∏ i, pullbackClass (f i) (sheafClass L) ^ n' i =
      ∏ i, pullbackClass (f i) (sheafClass L) ^ n i) :
    pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap F))
        (torusClass X f χ (sheafClass P)) =
      pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap G))
          (torusClass X f χ (sheafClass P)) *
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap x) ≫ universalMap X BG) σ := by
  let u := pullbackClass (prod.map (𝟙 (localSystems X BG)) (ClassicalPrestack.deRhamMap x) ≫
    universalMap X BG)
  have hW := isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham)
  have hu : IsUnit (u (∏ i, pullbackClass (f i) (sheafClass L) ^ n' i)) := by
    rw [map_prod]
    refine IsUnit.prod_univ_iff.2 fun i => ?_
    rw [map_pow, ← universalClass_prodMap]
    exact (isUnit_universalClass hP hW _ _).pow _
  refine hu.mul_right_cancel ?_
  rw [mul_assoc, ← map_mul, hσ, map_prod, map_prod, pullbackClass_torusClass,
    pullbackClass_torusClass, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, ← universalClass_prodMap]
  exact h i

end SatakeTheory.Tori

end
