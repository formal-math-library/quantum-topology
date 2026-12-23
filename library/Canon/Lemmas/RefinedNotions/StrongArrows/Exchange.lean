import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows

/-!
# Families of maps with exchanged parameters

An algebra of strong arrows is a family, with parameters in a simplicial set `O`, of maps from a
simplicial set `A` to diagrams of shape `K` in `V`. The same data is a diagram of shape `K` of
families of maps from `A` to `V`.

## Main definitions

* `RefinedNotions.total`: a family of families of maps, as one map.
* `RefinedNotions.exchanged`: the exchange of the parameters.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open ComparisonTheorems.TCPresentation.StrongArrows
open CartesianMonoidalCategory (fst snd lift)

namespace RefinedNotions

section Total

variable {T T' O A N V W : SSet.{u}}

/-- The values in `V` of a map to the maps from `O` to the families of maps from `A` to `V`. -/
noncomputable def total (g : T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) : A ⊗ (O ⊗ T) ⟶ V :=
  MonoidalClosed.uncurry (MonoidalClosed.uncurry g ≫ fst _ _)

/-- A map to families is determined by its values and by its projection to `N`. -/
theorem hom_ext_total {g g' : T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)} (h : total g = total g')
    (h' : MonoidalClosed.uncurry g ≫ snd _ _ = MonoidalClosed.uncurry g' ≫ snd _ _) : g = g' :=
  MonoidalClosed.uncurry_injective
    (CartesianMonoidalCategory.hom_ext _ _ (MonoidalClosed.uncurry_injective h) h')

/-- The values of a restricted map. -/
theorem total_comp (t : T' ⟶ T) (g : T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) :
    total (t ≫ g) = A ◁ O ◁ t ≫ total g := by
  rw [total, total, MonoidalClosed.uncurry_natural_left t g, Category.assoc,
    MonoidalClosed.uncurry_natural_left]

/-- The values of a family, after a map out of `V`. -/
theorem total_comp_map (g : T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) (φ : V ⟶ W) :
    total (g ≫ (ihom O).map ((ihom A).map φ ▷ N)) = total g ≫ φ := by
  rw [total, total, MonoidalClosed.uncurry_natural_right, Category.assoc,
    CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
    MonoidalClosed.uncurry_natural_right]

/-- A map out of `V` keeps the projection to `N`. -/
theorem uncurry_comp_map_snd (g : T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) (φ : V ⟶ W) :
    MonoidalClosed.uncurry (g ≫ (ihom O).map ((ihom A).map φ ▷ N)) ≫ snd _ _ =
      MonoidalClosed.uncurry g ≫ snd _ _ := by
  rw [MonoidalClosed.uncurry_natural_right, Category.assoc,
    CartesianMonoidalCategory.whiskerRight_snd]

/-- The map between families that a composite gives. -/
theorem map_comp_map (φ : V ⟶ W) {X : SSet.{u}} (ψ : W ⟶ X) :
    (ihom O).map ((ihom A).map φ ▷ N) ≫ (ihom O).map ((ihom A).map ψ ▷ N) =
      (ihom O).map ((ihom A).map (φ ≫ ψ) ▷ N) :=
  ((ihom A ⋙ tensorRight N ⋙ ihom O).map_comp φ ψ).symm

end Total

/-- The factors of a product of four, in another order. -/
@[simps]
noncomputable def reorder (K O A T : SSet.{u}) : A ⊗ (O ⊗ (K ⊗ T)) ≅ K ⊗ (A ⊗ (O ⊗ T)) where
  hom := lift (snd _ _ ≫ snd _ _ ≫ fst _ _)
    (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))
  inv := lift (snd _ _ ≫ fst _ _)
    (lift (snd _ _ ≫ snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))

variable {K O A N V T : SSet.{u}}

/-- Exchange of the parameters of a family of maps. -/
noncomputable def exchanged (g : T ⟶ (ihom O).obj ((ihom A).obj ((ihom K).obj V) ⊗ N)) :
    K ⊗ T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N) :=
  MonoidalClosed.curry (lift (MonoidalClosed.curry ((reorder K O A T).hom ≫
    MonoidalClosed.uncurry (total g))) (O ◁ snd _ _ ≫ MonoidalClosed.uncurry g ≫ snd _ _))

/-- The values of a family with exchanged parameters. -/
theorem total_exchanged (g : T ⟶ (ihom O).obj ((ihom A).obj ((ihom K).obj V) ⊗ N)) :
    total (exchanged g) = (reorder K O A T).hom ≫ MonoidalClosed.uncurry (total g) := by
  rw [total, exchanged, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_fst,
    MonoidalClosed.uncurry_curry]

/-- The exchange of parameters keeps the projection to `N`. -/
theorem uncurry_exchanged_snd (g : T ⟶ (ihom O).obj ((ihom A).obj ((ihom K).obj V) ⊗ N)) :
    MonoidalClosed.uncurry (exchanged g) ≫ snd _ _ =
      O ◁ snd _ _ ≫ MonoidalClosed.uncurry g ≫ snd _ _ := by
  rw [exchanged, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- The exchange of parameters commutes with the restriction of the family. -/
theorem exchanged_comp {T' : SSet.{u}} (t : T' ⟶ T)
    (g : T ⟶ (ihom O).obj ((ihom A).obj ((ihom K).obj V) ⊗ N)) :
    exchanged (t ≫ g) = K ◁ t ≫ exchanged g := by
  refine hom_ext_total ?_ ?_
  · rw [total_exchanged, total_comp, total_comp, total_exchanged,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  · rw [uncurry_exchanged_snd, MonoidalClosed.uncurry_natural_left (K ◁ t), Category.assoc,
      uncurry_exchanged_snd, MonoidalClosed.uncurry_natural_left t, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd]

/-- The map to families with values `F` and projection `w` to `N`. -/
noncomputable abbrev ofTotal (F : A ⊗ (O ⊗ T) ⟶ V) (w : O ⊗ T ⟶ N) :
    T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N) :=
  MonoidalClosed.curry (lift (MonoidalClosed.curry F) w)

/-- The values of the map to families with given values. -/
theorem total_ofTotal (F : A ⊗ (O ⊗ T) ⟶ V) (w : O ⊗ T ⟶ N) : total (ofTotal F w) = F := by
  rw [total, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_fst,
    MonoidalClosed.uncurry_curry]

/-- The projection of the map to families with a given projection. -/
theorem uncurry_ofTotal_snd (F : A ⊗ (O ⊗ T) ⟶ V) (w : O ⊗ T ⟶ N) :
    MonoidalClosed.uncurry (ofTotal F w) ≫ snd _ _ = w := by
  rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- The member at a vertex of the diagram of families that a family of diagrams gives. -/
theorem lift_const_exchanged (v : K _⦋0⦌)
    (g : T ⟶ (ihom O).obj ((ihom A).obj ((ihom K).obj V) ⊗ N)) :
    lift (SSet.const v) (𝟙 T) ≫ exchanged g =
      g ≫ (ihom O).map ((ihom A).map (evalVertex V v) ▷ N) := by
  refine hom_ext_total ?_ ?_
  · rw [total_comp, total_exchanged, total_comp_map, comp_evalVertex, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  · rw [uncurry_comp_map_snd, MonoidalClosed.uncurry_natural_left, Category.assoc,
      uncurry_exchanged_snd, ← MonoidalCategory.whiskerLeft_comp_assoc,
      CartesianMonoidalCategory.lift_snd, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end RefinedNotions
