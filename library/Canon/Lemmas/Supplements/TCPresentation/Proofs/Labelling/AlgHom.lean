/-
Families of algebras as maps of four variables to the row.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelLifts

/-!
# Families of algebras as maps of four variables

A family, indexed by a simplicial set, of chains of maps between algebras of a row is determined by
its map of four variables to the row.  This map lies over pointed finite sets, its edges are
invertible, and it determines the restrictions of the family along maps of multi-indices.

## Main definitions and results

* `Supplements.AlgFamilies.algHom`: the map of four variables of a family.
* `Supplements.AlgFamilies.algHom_comp_proj`: it lies over pointed finite sets.
* `Supplements.AlgFamilies.algHom_injective`: it determines the family.
* `Supplements.AlgFamilies.comp_map_eq_const`: the families with constant restrictions.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge ComparisonTheorems.TCPresentation

namespace Supplements.AlgFamilies

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {K K' : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- The map of four variables of a family of chains of maps between algebras. -/
noncomputable abbrev algHom (ι : Y ⟶ rowsAmbient 𝒱 n) (x : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    levelDomain n m (1 : ℕ) K ⊗ L ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  levelHom (x ≫ (ι.app (1 : ℕ)).app (op K))

/-- The map of three variables of a family of chains of maps between algebras. -/
noncomputable abbrev algTotal (ι : Y ⟶ rowsAmbient 𝒱 n) (x : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    chainDomain n m K ⊗ L ⟶ rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K) :=
  totalMap (P := rowBase 𝒱 n (1 : ℕ) _) (x ≫ (ι.app (1 : ℕ)).app (op K))

/-- The map to pointed finite sets under the maps of four variables. -/
noncomputable abbrev algCells (n m : ℕ) (K : Fin (n + 1 + m) → SimplexCategory) :
    levelDomain.{u} n m (1 : ℕ) K ⟶ NFin.{u} :=
  fst _ _ ≫ _ ◁ NDelta.overProj.{u} _ ≫ InfinityCat.gammaBase.{u} n (1 : ℕ)

/-- The map of four variables is natural in the index of the family. -/
theorem algHom_comp {L' : SSet.{u}} (f : L' ⟶ L) (x : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    algHom ι (f ≫ x) = _ ◁ f ≫ algHom ι x :=
  (congrArg levelHom (Category.assoc _ _ _)).trans (levelHom_comp _ _)

/-- The map of four variables is natural in the multi-index. -/
theorem algHom_map (w : K' ⟶ K) (x : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    algHom ι (x ≫ (Y.obj (1 : ℕ)).map w.op) =
      levelDomainMap (1 : ℕ) w ▷ L ≫ algHom ι x ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op := by
  refine Eq.trans (congrArg levelHom ?_) (levelHom_map w _)
  simp only [Category.assoc, (ι.app (1 : ℕ)).naturality]

/-- The map of four variables of a constant family is constant. -/
theorem algHom_const_app {d : SimplexCategoryᵒᵖ} (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (z : (levelDomain.{u} n m (1 : ℕ) K).obj d) (l l' : L.obj d) :
    (algHom ι (SSet.const y)).app d (z, l) = (algHom ι (SSet.const y)).app d (z, l') := by
  rw [algHom, levelHom_comp]
  rfl

variable (hι : IsAlgRowsEmbedding π ι)

section Base

include hι

/-- The map of three variables of a family of algebras lies in the power of the row. -/
theorem exists_algTotal_eq_comp (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    ∃ F : L ⟶ levelChains π n K, algTotal ι G = totalMap F ≫ (levelPower π n K).ι ∧
      totalMap F ≫ deltaPower.proj _ n (1 : ℕ) = fst _ _ ≫ fst _ _ ≫ NDelta.overProj.{u} _ ∧
        ∀ j x, (MonoidalClosed.uncurry F).app (op ⦋0⦌) (j, x) ∈
          (rowAlg π n (1 : ℕ) _ _).obj (op ⦋0⦌) := by
  obtain ⟨F, hF, hFp, hFv⟩ := exists_power_family hι G
  exact ⟨F, (congrArg totalMap hF).symm.trans (totalMap_map F _), hFp, hFv⟩

/-- The map to the base of a family of algebras. -/
theorem levelBase_eq (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    levelBase (G ≫ (ι.app (1 : ℕ)).app (op K)) = fst _ _ ≫ fst _ _ ≫ NDelta.overProj.{u} _ := by
  obtain ⟨F, hF, hFp, -⟩ := exists_algTotal_eq_comp hι G
  rw [← hFp]
  exact (congrArg (· ≫ snd _ _) hF).trans (Category.assoc _ _ _)

/-- The map of four variables of a family of algebras lies over pointed finite sets. -/
theorem algHom_comp_proj (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    algHom ι G ≫ π.app _ = fst _ _ ≫ algCells n m K := by
  obtain ⟨F, hF, hFp, -⟩ := exists_algTotal_eq_comp hι G
  have h : (totalMap F ≫ (levelPower π n K).ι ≫ fst _ _) ≫ (ihom _).map (π.app _) =
      (fst _ _ ≫ fst _ _ ≫ NDelta.overProj.{u} _) ≫
        MonoidalClosed.curry (InfinityCat.gammaBase.{u} n (1 : ℕ)) := by
    rw [← hFp]
    simp only [Category.assoc]
    exact congrArg (totalMap F ≫ ·)
      (range_le_eqLocus_iff.1 ((Subfunctor.range_ι _).le.trans inf_le_left))
  change ((α_ _ _ _).hom ▷ L ≫ (α_ _ _ _).hom ≫
    MonoidalClosed.uncurry (algTotal ι G ≫ fst _ _)) ≫ _ = _
  rw [hF, Category.assoc, Category.assoc, Category.assoc, ← MonoidalClosed.uncurry_natural_right, h,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A family of algebras is determined by its map of four variables. -/
theorem algHom_injective {x y : L ⟶ (Y.obj (1 : ℕ)).obj (op K)} (h : algHom ι x = algHom ι y) :
    x = y :=
  have := (hι (1 : ℕ) K).1
  (cancel_mono ((ι.app (1 : ℕ)).app (op K))).1
    (levelHom_ext h ((levelBase_eq hι x).trans (levelBase_eq hι y).symm))

/-- The edges of a family of algebras are invertible. -/
theorem isEquivalenceEdge_algHom (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) (x : (levelDomain.{u} n m (1 : ℕ) K) _⦋0⦌) (e : L _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' ((algHom ι G).app _ ((levelDomain n m (1 : ℕ) K).σ 0 x, e))) := by
  have := kanComplex_of_isAlgRows hπ ⟨ι, hι⟩ (1 : ℕ) (op K)
  have h := isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_of_kanComplex (G.app _ e))
    (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ levelHom ((ι.app (1 : ℕ)).app (op K)))
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ h
  rw [algHom, levelHom_comp]
  exact congrArg ((levelHom ((ι.app (1 : ℕ)).app (op K))).app (op ⦋1⦌))
    (Prod.ext (const_app_one x (G.app _ e)) rfl)

end Base

section Restriction

variable {w : K' ⟶ K}

/-- A family that is constant along a map of multi-indices is constant on the image of this map. -/
theorem algHom_app_eq_of_comp_map (hw : IsIso ((dropFunctor (n + 1) m).map w))
    {x : L ⟶ (Y.obj (1 : ℕ)).obj (op K)} {y : ((Y.obj (1 : ℕ)).obj (op K')) _⦋0⦌}
    (h : x ≫ (Y.obj (1 : ℕ)).map w.op = SSet.const y) {d : SimplexCategoryᵒᵖ}
    {z : (levelDomain.{u} n m (1 : ℕ) K).obj d}
    (hz : z ∈ (Subcomplex.range (levelDomainMap (1 : ℕ) w)).obj d) (l l' : L.obj d) :
    (algHom ι x).app d (z, l) = (algHom ι x).app d (z, l') := by
  obtain ⟨z, rfl⟩ := hz
  have hi : Function.Injective ((𝒱.map ((dropFunctor (n + 1) m).map w).op).app d) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have e (l : L.obj d) : (𝒱.map ((dropFunctor (n + 1) m).map w).op).app d
      ((algHom ι x).app d ((levelDomainMap (1 : ℕ) w).app d z, l)) =
        (algHom ι (SSet.const y)).app d (z, l) :=
    congrArg (fun φ : levelDomain.{u} n m (1 : ℕ) K' ⊗ L ⟶ _ => φ.app d (z, l))
      ((algHom_map w x).symm.trans (congrArg (algHom ι) h))
  exact hi ((e l).trans ((algHom_const_app y z l l').trans (e l').symm))

/-- Families with the same restriction along a map of multi-indices have the same map of four
variables on the image of this map. -/
theorem comp_algHom_eq_of_comp_map_eq (hw : IsIso ((dropFunctor (n + 1) m).map w))
    {x y : L ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    (h : x ≫ (Y.obj (1 : ℕ)).map w.op = y ≫ (Y.obj (1 : ℕ)).map w.op) :
    levelDomainMap.{u} (1 : ℕ) w ▷ L ≫ algHom ι x =
      levelDomainMap.{u} (1 : ℕ) w ▷ L ≫ algHom ι y := by
  rw [← cancel_mono (𝒱.map ((dropFunctor (n + 1) m).map w).op), Category.assoc, Category.assoc,
    ← algHom_map, ← algHom_map, h]

/-- Families with the same restriction along a map of multi-indices that keeps the shapes have the
same values in the row of the restriction. -/
theorem algHom_comp_map_eq (hw : IsIso (levelDomainMap.{u} (1 : ℕ) w))
    {x y : L ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    (h : x ≫ (Y.obj (1 : ℕ)).map w.op = y ≫ (Y.obj (1 : ℕ)).map w.op) :
    algHom ι x ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op =
      algHom ι y ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op := by
  rw [← cancel_epi (levelDomainMap.{u} (1 : ℕ) w ▷ L), ← algHom_map, ← algHom_map, h]

include hι

/-- Families with the same map of four variables on the image of a map of multi-indices have the
same restriction along it. -/
theorem comp_map_eq_of_comp_algHom_eq {x y : L ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    (h : levelDomainMap.{u} (1 : ℕ) w ▷ L ≫ algHom ι x =
      levelDomainMap.{u} (1 : ℕ) w ▷ L ≫ algHom ι y) :
    x ≫ (Y.obj (1 : ℕ)).map w.op = y ≫ (Y.obj (1 : ℕ)).map w.op :=
  algHom_injective hι (by rw [algHom_map, algHom_map, reassoc_of% h])

/-- Families with the same values in the row of a restriction have the same restriction. -/
theorem comp_map_eq_of_algHom_comp_map_eq {x y : L ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    (h : algHom ι x ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op =
      algHom ι y ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op) :
    x ≫ (Y.obj (1 : ℕ)).map w.op = y ≫ (Y.obj (1 : ℕ)).map w.op :=
  algHom_injective hι (by rw [algHom_map, algHom_map, h])

/-- A family that is constant on the image of a map of multi-indices has a constant restriction
along this map, with the value of any part of the family. -/
theorem comp_map_eq_const {x : L ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    (h : ∀ d, ∀ z ∈ (Subcomplex.range (levelDomainMap.{u} (1 : ℕ) w)).obj d, ∀ l l',
      (algHom ι x).app d (z, l) = (algHom ι x).app d (z, l')) {A : SSet.{u}} (i : A ⟶ L)
    (l₀ : A _⦋0⦌) {y : ((Y.obj (1 : ℕ)).obj (op K')) _⦋0⦌}
    (hy : (i ≫ x) ≫ (Y.obj (1 : ℕ)).map w.op = SSet.const y) :
    x ≫ (Y.obj (1 : ℕ)).map w.op = SSet.const y := by
  have e : levelDomainMap.{u} (1 : ℕ) w ▷ L ≫ algHom ι x =
      levelDomainMap.{u} (1 : ℕ) w ▷ L ≫ _ ◁ SSet.const (i.app _ l₀) ≫ algHom ι x :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => h d _ ⟨p.1, rfl⟩ _ _
  have e' : x ≫ (Y.obj (1 : ℕ)).map w.op =
      SSet.const (i.app _ l₀) ≫ x ≫ (Y.obj (1 : ℕ)).map w.op := algHom_injective hι (by
    rw [algHom_comp (SSet.const _), algHom_map, whisker_exchange_assoc, reassoc_of% e])
  rw [e', SSet.const_comp]
  exact congrArg SSet.const ((congrArg (fun φ : A ⟶ _ => φ.app _ l₀) hy).trans
    (const_app_zero y l₀))

end Restriction

end Supplements.AlgFamilies
