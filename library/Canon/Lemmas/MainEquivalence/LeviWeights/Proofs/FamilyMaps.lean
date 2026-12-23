import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.EigenClass

/-!
# Pointwise maps of local systems

A map `f` of a prestack `W` to local systems with values in `Z` is a family of local systems, a map
from `W × X_dR` to `Z`. Every such map is the family of one, and maps with homotopic families are
homotopic. So a map `g : T × Z ⟶ Z'` acts on the values of local systems, with a parameter in `T`.

## Main definitions

* `SatakeTheory.MainEquivalence.familyOfMap`: the family of local systems of a map.
* `SatakeTheory.MainEquivalence.IsPointwiseMap`: maps of local systems given by maps of values.

## Main results

* `SatakeTheory.MainEquivalence.exists_familyOfMap_eq`
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_of_familyOfMap`
* `SatakeTheory.MainEquivalence.exists_isPointwiseMap`

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, 10.1.
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {T W W' Z Z' : Prestack k}

/-- The family of local systems of a map to the stack of local systems. -/
def familyOfMap (f : W ⟶ localSystems X Z) : prod W (schemeDeRham X) ⟶ Z :=
  prod.map f (𝟙 _) ≫ universalMap X Z

/-- The family is the map adjunct to the map to the mapping object. -/
theorem familyOfMap_hom (f : W ⟶ localSystems X Z) :
    (familyOfMap f).hom = mappingFibration.uncurry f.hom := by
  refine Over.OverMorphism.ext ?_
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (Limits.pullback.hom_ext ?_ ?_)
  · exact (Limits.pullback.lift_fst _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm
  · exact ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans
      (Limits.pullback.lift_snd _ _ _).symm

/-- **Every family of local systems is that of a map.** -/
theorem exists_familyOfMap_eq (φ : prod W (schemeDeRham X) ⟶ Z) :
    ∃ f : W ⟶ localSystems X Z, familyOfMap f = φ := by
  obtain ⟨e, he⟩ := mappingFibration.exists_uncurry_eq (N := (schemeDeRham X).obj) W.property φ.hom
  exact ⟨ObjectProperty.homMk e, ObjectProperty.hom_ext _ ((familyOfMap_hom _).trans he)⟩

/-- **Maps with homotopic families are homotopic.** -/
theorem areNaturallyEquivalentOver_of_familyOfMap {f g : W ⟶ localSystems X Z}
    (h : AreNaturallyEquivalentOver Z.proj (Hom.points (familyOfMap f))
      (Hom.points (familyOfMap g))) :
    AreNaturallyEquivalentOver (localSystems X Z).proj (Hom.points f) (Hom.points g) := by
  have := animatedAlgebras.quasicategory k
  have e : ∀ f : W ⟶ localSystems X Z,
      Hom.points (familyOfMap f) = (mappingFibration.uncurry f.hom).left :=
    fun f => congrArg CommaMorphism.left (familyOfMap_hom f)
  rw [e, e] at h
  exact mappingFibration.areNaturallyEquivalentOver_of_uncurry W.property Z.property h

theorem familyOfMap_comp (w : W' ⟶ W) (f : W ⟶ localSystems X Z) :
    familyOfMap (w ≫ f) = prod.map w (𝟙 _) ≫ familyOfMap f := by
  rw [familyOfMap, familyOfMap, ← Category.assoc, prod.map_map, Category.comp_id]

theorem familyOfMap_id : familyOfMap (𝟙 (localSystems X Z)) = universalMap X Z := by
  rw [familyOfMap, prod.map_id_id, Category.id_comp]

theorem familyOfMap_localSystemsMap (f : W ⟶ localSystems X Z) (g : Z ⟶ Z') :
    familyOfMap (f ≫ localSystemsMap X g) = familyOfMap f ≫ g := by
  rw [familyOfMap_comp, familyOfMap, prodMap_localSystemsMap_universal, ← Category.assoc]
  rfl

/-- A map `a` of local systems with a parameter in `T` *is given pointwise by* the map `g` of
values. -/
def IsPointwiseMap (g : prod T Z ⟶ Z') (a : prod T (localSystems X Z) ⟶ localSystems X Z') :
    Prop :=
  familyOfMap a = prod.lift (prod.fst _ _ ≫ prod.fst _ _) (familyOfMap (prod.snd _ _)) ≫ g

/-- **A map of values acts on local systems.** -/
theorem exists_isPointwiseMap (X : Over (Spec (CommRingCat.of k))) (g : prod T Z ⟶ Z') :
    ∃ a : prod T (localSystems X Z) ⟶ localSystems X Z', IsPointwiseMap g a :=
  exists_familyOfMap_eq _

/-- The family of a value of a pointwise map. -/
theorem IsPointwiseMap.familyOfMap_lift {g : prod T Z ⟶ Z'}
    {a : prod T (localSystems X Z) ⟶ localSystems X Z'} (ha : IsPointwiseMap g a) (t : W ⟶ T)
    (f : W ⟶ localSystems X Z) :
    familyOfMap (prod.lift t f ≫ a) = prod.lift (prod.fst _ _ ≫ t) (familyOfMap f) ≫ g := by
  rw [familyOfMap_comp, ha, ← Category.assoc]
  refine congrArg (· ≫ g) (prod.hom_ext ?_ ?_)
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc, prod.map_fst,
      Category.assoc, prod.lift_fst]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← familyOfMap_comp, prod.lift_snd]

/-- The value of a pointwise map at a point of the parameters is given by the map of values. -/
theorem IsPointwiseMap.areNaturallyEquivalentOver_lift {g : prod T Z ⟶ Z'}
    {a : prod T (localSystems X Z) ⟶ localSystems X Z'} (ha : IsPointwiseMap g a) {t : point k ⟶ T}
    {u : Z ⟶ Z'} (h : AreNaturallyEquivalentOver Z'.proj
      (Hom.points (prod.lift (toPoint Z ≫ t) (𝟙 Z) ≫ g)) (Hom.points u)) :
    AreNaturallyEquivalentOver (localSystems X Z').proj
      (Hom.points (prod.lift (toPoint (localSystems X Z) ≫ t) (𝟙 _) ≫ a))
      (Hom.points (localSystemsMap X u)) := by
  have e₁ : familyOfMap (prod.lift (toPoint (localSystems X Z) ≫ t) (𝟙 _) ≫ a) =
      universalMap X Z ≫ prod.lift (toPoint Z ≫ t) (𝟙 Z) ≫ g := by
    rw [ha.familyOfMap_lift, familyOfMap_id]
    refine (congrArg (· ≫ g) (prod.hom_ext ?_ ?_)).trans (Category.assoc _ _ _)
    · rw [prod.lift_fst, Category.assoc, prod.lift_fst, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ t) (toPoint_ext _ _)
    · rw [prod.lift_snd, Category.assoc, prod.lift_snd, Category.comp_id]
  have e₂ : familyOfMap (localSystemsMap X u) = universalMap X Z ≫ u := by
    rw [← Category.id_comp (localSystemsMap X u), familyOfMap_localSystemsMap, familyOfMap_id]
  refine areNaturallyEquivalentOver_of_familyOfMap ?_
  rw [e₁, e₂]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points (universalMap X Z)) h

/-- Pointwise maps form homotopic squares if the maps of values do. -/
theorem IsPointwiseMap.areNaturallyEquivalentOver_square {V Z₁ Z₁' : Prestack k} {g : prod T Z ⟶ Z'}
    {a : prod T (localSystems X Z) ⟶ localSystems X Z'} (ha : IsPointwiseMap g a)
    {g₁ : prod V Z₁ ⟶ Z₁'} {a₁ : prod V (localSystems X Z₁) ⟶ localSystems X Z₁'}
    (ha₁ : IsPointwiseMap g₁ a₁) {t : T ⟶ V} {p : Z ⟶ Z₁} {q : Z' ⟶ Z₁'}
    (h : AreNaturallyEquivalentOver Z₁'.proj (Hom.points (g ≫ q))
      (Hom.points (prod.map t p ≫ g₁))) :
    AreNaturallyEquivalentOver (localSystems X Z₁').proj (Hom.points (a ≫ localSystemsMap X q))
      (Hom.points (prod.map t (localSystemsMap X p) ≫ a₁)) := by
  have e₁ : familyOfMap (a ≫ localSystemsMap X q) =
      prod.lift (prod.fst _ _ ≫ prod.fst _ _) (familyOfMap (prod.snd _ _)) ≫ g ≫ q := by
    rw [familyOfMap_localSystemsMap, ha, Category.assoc]
  have e₂ : familyOfMap (prod.map t (localSystemsMap X p) ≫ a₁) =
      prod.lift (prod.fst _ _ ≫ prod.fst _ _) (familyOfMap (prod.snd _ _)) ≫ prod.map t p ≫ g₁ := by
    rw [prod.map, ha₁.familyOfMap_lift, familyOfMap_localSystemsMap]
    refine (congrArg (· ≫ g₁) (prod.hom_ext ?_ ?_)).trans (Category.assoc _ _ _)
    · rw [prod.lift_fst, Category.assoc, prod.map_fst, ← Category.assoc, ← Category.assoc,
        prod.lift_fst]
    · rw [prod.lift_snd, Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd]
  refine areNaturallyEquivalentOver_of_familyOfMap ?_
  rw [e₁, e₂]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left
    (Hom.points (prod.lift (prod.fst _ _ ≫ prod.fst _ _) (familyOfMap (prod.snd _ _)))) h

end SatakeTheory.MainEquivalence

end
