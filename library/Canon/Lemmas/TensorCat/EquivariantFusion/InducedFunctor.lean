/-
The induction functor to the equivariantization, a lax monoidal functor.
-/
import Canon.Lemmas.TensorCat.EquivariantFusion.Induced
import Canon.Lemmas.TensorCat.EquivariantFusion.Rigid
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The induction functor

Let `T` be an action of a finite group `G` on a preadditive monoidal category `C` with finite
biproducts, by additive functors. The induced objects `⨁ g, T_g X` are the values of a
functor from `C` to the equivariantization, which is lax monoidal: the comparison map
`ind X ⊗ ind Y ⟶ ind (X ⊗ Y)` is the projection onto the diagonal summands
`T_g X ⊗ T_g Y ≅ T_g (X ⊗ Y)`.

* `TensorCat.Equivariant.indFunctor T`: the functor; it is additive, linear and faithful.
* `TensorCat.Equivariant.indMulHom`, `TensorCat.Equivariant.indUnitHom`: the comparison maps
  in `C`, and `TensorCat.Equivariant.indFunctorLaxMonoidal` the lax monoidal structure.
* `TensorCat.Equivariant.indComul`: the inclusion of the diagonal summands, a section of the
  comparison map.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

namespace GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- The composition isomorphisms of the action, on the unit comparison maps. -/
@[reassoc]
theorem map_ε_comp_γ_app (g h : G) :
    (T.F g).map (ε (T.F h)) ≫ (T.γ g h).hom.app (𝟙_ C) = η (T.F g) ≫ ε (T.F (g * h)) := by
  rw [← cancel_mono (η (T.F (g * h))), Category.assoc, T.γ_app_unit, ← Functor.map_comp_assoc,
    Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
    Functor.Monoidal.ε_η, Category.comp_id]

end GroupAction

namespace Equivariant

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

omit [∀ g, (T.F g).Additive] in
/-- The structure morphism of the induced object, on the projections. -/
@[reassoc]
theorem indHom_π (X : C) (h g : G) :
    indHom T X h ≫ biproduct.π (indFamily T X) (h * g) =
      (T.F h).map (biproduct.π (indFamily T X) g) ≫ (T.γ h g).hom.app X := by
  unfold indHom
  rw [Preadditive.sum_comp, Finset.sum_eq_single g]
  · rw [Category.assoc, Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · intro g' _ hg'
    rw [Category.assoc, Category.assoc, biproduct.ι_π_ne _ fun h' => hg' (mul_left_cancel h'),
      comp_zero, comp_zero]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

/-- The morphism of induced objects given by a morphism of `C` is a morphism of equivariant
objects. -/
theorem isHom_indMap {X Y : C} (f : X ⟶ Y) :
    IsHom (ind T X) (ind T Y) (biproduct.map fun g => (T.F g).map f) := fun h => by
  change (T.F h).map (biproduct.map fun g => (T.F g).map f) ≫ indHom T Y h =
    indHom T X h ≫ biproduct.map fun g => (T.F g).map f
  refine map_biproduct_hom_ext (T.F h) (indFamily T X) fun g => ?_
  have h1 := (T.γ h g).hom.naturality f
  simp only [Functor.comp_map] at h1
  rw [← Functor.map_comp_assoc, biproduct.ι_map, Functor.map_comp, Category.assoc,
    map_ι_indHom, map_ι_indHom_assoc, biproduct.ι_map, reassoc_of% h1]

/-- The morphism of induced objects given by a morphism of `C`: its translates on the
summands. -/
noncomputable def indMap {X Y : C} (f : X ⟶ Y) : ind T X ⟶ ind T Y :=
  ⟨biproduct.map fun g => (T.F g).map f, isHom_indMap T f⟩

/-- The induction functor from `C` to the equivariantization. -/
noncomputable def indFunctor : C ⥤ Equivariant T where
  obj := ind T
  map f := indMap T f
  map_id X := Subtype.ext (biproduct.hom_ext' _ _ fun g => by
    change biproduct.ι (indFamily T X) g ≫ (biproduct.map fun g => (T.F g).map (𝟙 X)) =
      biproduct.ι (indFamily T X) g ≫ 𝟙 _
    rw [biproduct.ι_map, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  map_comp {X Y Z} f f' := Subtype.ext (biproduct.hom_ext' _ _ fun g => by
    change biproduct.ι (indFamily T X) g ≫ (biproduct.map fun g => (T.F g).map (f ≫ f')) =
      biproduct.ι (indFamily T X) g ≫ (biproduct.map fun g => (T.F g).map f) ≫
        biproduct.map fun g => (T.F g).map f'
    rw [biproduct.ι_map, biproduct.ι_map_assoc, biproduct.ι_map, Functor.map_comp,
      Category.assoc])

/-- The induction functor is additive. -/
instance indFunctor_additive : (indFunctor T).Additive where
  map_add {X Y f f'} := Subtype.ext (biproduct.hom_ext' _ _ fun g => by
    change biproduct.ι (indFamily T X) g ≫ (biproduct.map fun g => (T.F g).map (f + f')) =
      biproduct.ι (indFamily T X) g ≫ ((biproduct.map fun g => (T.F g).map f) +
        biproduct.map fun g => (T.F g).map f')
    rw [biproduct.ι_map, Preadditive.comp_add, biproduct.ι_map, biproduct.ι_map,
      Functor.map_add, Preadditive.add_comp])

/-- The induction functor is linear when the functors of the action are. -/
instance indFunctor_linear (k : Type w') [Semiring k] [Linear k C] [∀ g, (T.F g).Linear k] :
    (indFunctor T).Linear k where
  map_smul {X Y} f a := Subtype.ext (biproduct.hom_ext' _ _ fun g => by
    change biproduct.ι (indFamily T X) g ≫ (biproduct.map fun g => (T.F g).map (a • f)) =
      biproduct.ι (indFamily T X) g ≫ (a • biproduct.map fun g => (T.F g).map f)
    rw [biproduct.ι_map, Linear.comp_smul, biproduct.ι_map, Functor.map_smul,
      Linear.smul_comp])

/-- The induction functor is faithful. -/
instance indFunctor_faithful : (indFunctor T).Faithful where
  map_injective {X Y f f'} h := by
    have h1 : (T.F 1).map f = (T.F 1).map f' := by
      have h2 := congrArg (fun t : ind T X ⟶ ind T Y =>
        biproduct.ι (indFamily T X) 1 ≫ t.1 ≫ biproduct.π (indFamily T Y) 1) h
      change biproduct.ι (indFamily T X) 1 ≫ (biproduct.map fun g => (T.F g).map f) ≫
          biproduct.π (indFamily T Y) 1 =
        biproduct.ι (indFamily T X) 1 ≫ (biproduct.map fun g => (T.F g).map f') ≫
          biproduct.π (indFamily T Y) 1 at h2
      rwa [biproduct.ι_map_assoc, biproduct.ι_map_assoc, biproduct.ι_π_self, Category.comp_id,
        Category.comp_id] at h2
    exact (T.F 1).map_injective h1

/-- The comparison map of the induction functor for the tensor product, in `C`: the
projection onto the summands `T_g X ⊗ T_g Y`, followed by the comparison maps of the
functors of the action. -/
noncomputable def indMulHom (X Y : C) :
    (⨁ indFamily T X) ⊗ (⨁ indFamily T Y) ⟶ ⨁ indFamily T (X ⊗ Y) :=
  biproduct.lift fun g =>
    (biproduct.π (indFamily T X) g ⊗ₘ biproduct.π (indFamily T Y) g) ≫ μ (T.F g) X Y

omit [∀ g, (T.F g).Additive] in
/-- The comparison map of the induction functor followed by the projection onto a summand. -/
@[reassoc]
theorem indMulHom_π (X Y : C) (g : G) :
    indMulHom T X Y ≫ biproduct.π (indFamily T (X ⊗ Y)) g =
      (biproduct.π (indFamily T X) g ⊗ₘ biproduct.π (indFamily T Y) g) ≫ μ (T.F g) X Y :=
  biproduct.lift_π _ _

/-- The comparison map of the induction functor is a morphism of equivariant objects. -/
theorem isHom_indMulHom (X Y : C) :
    IsHom (ind T X ⊗ ind T Y) (ind T (X ⊗ Y)) (indMulHom T X Y) := fun h => by
  change (T.F h).map (indMulHom T X Y) ≫ indHom T (X ⊗ Y) h =
    (δ (T.F h) (⨁ indFamily T X) (⨁ indFamily T Y) ≫ (indHom T X h ⊗ₘ indHom T Y h)) ≫
      indMulHom T X Y
  refine biproduct.hom_ext _ _ fun g' => ?_
  obtain ⟨g, rfl⟩ : ∃ g, g' = h * g := ⟨h⁻¹ * g', by simp⟩
  rw [Category.assoc, indHom_π, ← Functor.map_comp_assoc, indMulHom_π, Category.assoc,
    Category.assoc, indMulHom_π, tensorHom_comp_tensorHom_assoc, indHom_π, indHom_π,
    ← tensorHom_comp_tensorHom_assoc, ← T.μ_comp_γ_app, δ_natural_assoc,
    Functor.Monoidal.δ_μ_assoc, Functor.map_comp, Category.assoc]

/-- The comparison map of the induction functor for the unit object, in `C`: the unit
comparison maps of the functors of the action. -/
noncomputable def indUnitHom : 𝟙_ C ⟶ ⨁ indFamily T (𝟙_ C) :=
  biproduct.lift fun g => ε (T.F g)

omit [∀ g, (T.F g).Additive] in
/-- The unit map of the induction functor followed by the projection onto a summand. -/
theorem indUnitHom_π (g : G) :
    indUnitHom T ≫ biproduct.π (indFamily T (𝟙_ C)) g = ε (T.F g) :=
  biproduct.lift_π _ _

/-- The unit map of the induction functor is a morphism of equivariant objects. -/
theorem isHom_indUnitHom : IsHom (𝟙_ (Equivariant T)) (ind T (𝟙_ C)) (indUnitHom T) :=
  fun h => by
  change (T.F h).map (indUnitHom T) ≫ indHom T (𝟙_ C) h = η (T.F h) ≫ indUnitHom T
  refine biproduct.hom_ext _ _ fun g' => ?_
  obtain ⟨g, rfl⟩ : ∃ g, g' = h * g := ⟨h⁻¹ * g', by simp⟩
  rw [Category.assoc, indHom_π, ← Functor.map_comp_assoc, indUnitHom_π, Category.assoc,
    indUnitHom_π, T.map_ε_comp_γ_app]

omit [∀ g, (T.F g).Additive] in
/-- The comparison maps of the induction functor are natural in the first variable. -/
theorem whiskerRight_indMulHom {X Y : C} (f : X ⟶ Y) (Z : C) :
    (biproduct.map fun g => (T.F g).map f) ▷ (⨁ indFamily T Z) ≫ indMulHom T Y Z =
      indMulHom T X Z ≫ biproduct.map fun g => (T.F g).map (f ▷ Z) := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, indMulHom_π, whiskerRight_comp_tensorHom_assoc, biproduct.map_π,
    ← tensorHom_comp_whiskerRight_assoc, μ_natural_left, Category.assoc, biproduct.map_π,
    indMulHom_π_assoc]

omit [∀ g, (T.F g).Additive] in
/-- The comparison maps of the induction functor are natural in the second variable. -/
theorem whiskerLeft_indMulHom (Z : C) {X Y : C} (f : X ⟶ Y) :
    (⨁ indFamily T Z) ◁ (biproduct.map fun g => (T.F g).map f) ≫ indMulHom T Z Y =
      indMulHom T Z X ≫ biproduct.map fun g => (T.F g).map (Z ◁ f) := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, indMulHom_π, whiskerLeft_comp_tensorHom_assoc, biproduct.map_π,
    ← tensorHom_comp_whiskerLeft_assoc, μ_natural_right, Category.assoc, biproduct.map_π,
    indMulHom_π_assoc]

omit [∀ g, (T.F g).Additive] in
/-- The comparison maps of the induction functor are associative. -/
theorem indMulHom_associativity (X Y Z : C) :
    indMulHom T X Y ▷ (⨁ indFamily T Z) ≫ indMulHom T (X ⊗ Y) Z ≫
        (biproduct.map fun g => (T.F g).map (α_ X Y Z).hom) =
      (α_ (⨁ indFamily T X) (⨁ indFamily T Y) (⨁ indFamily T Z)).hom ≫
        (⨁ indFamily T X) ◁ indMulHom T Y Z ≫ indMulHom T X (Y ⊗ Z) := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, Category.assoc, biproduct.map_π, indMulHom_π_assoc,
    whiskerRight_comp_tensorHom_assoc, indMulHom_π, ← tensorHom_comp_whiskerRight_assoc,
    Functor.LaxMonoidal.associativity, Category.assoc, Category.assoc, indMulHom_π,
    whiskerLeft_comp_tensorHom_assoc, indMulHom_π, ← tensorHom_comp_whiskerLeft_assoc,
    associator_naturality_assoc]

omit [∀ g, (T.F g).Additive] in
/-- The comparison maps of the induction functor are unital on the left. -/
theorem indMulHom_left_unitality (X : C) :
    (λ_ (⨁ indFamily T X)).hom =
      indUnitHom T ▷ (⨁ indFamily T X) ≫ indMulHom T (𝟙_ C) X ≫
        biproduct.map fun g => (T.F g).map (λ_ X).hom := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, Category.assoc, biproduct.map_π, indMulHom_π_assoc,
    whiskerRight_comp_tensorHom_assoc, indUnitHom_π, tensorHom_def', Category.assoc,
    ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]

omit [∀ g, (T.F g).Additive] in
/-- The comparison maps of the induction functor are unital on the right. -/
theorem indMulHom_right_unitality (X : C) :
    (ρ_ (⨁ indFamily T X)).hom =
      (⨁ indFamily T X) ◁ indUnitHom T ≫ indMulHom T X (𝟙_ C) ≫
        biproduct.map fun g => (T.F g).map (ρ_ X).hom := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, Category.assoc, biproduct.map_π, indMulHom_π_assoc,
    whiskerLeft_comp_tensorHom_assoc, indUnitHom_π, tensorHom_def, Category.assoc,
    ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality]

/-- The induction functor is lax monoidal. -/
noncomputable instance indFunctorLaxMonoidal : (indFunctor T).LaxMonoidal where
  ε := ⟨indUnitHom T, isHom_indUnitHom T⟩
  μ X Y := ⟨indMulHom T X Y, isHom_indMulHom T X Y⟩
  μ_natural_left f Z := Subtype.ext (whiskerRight_indMulHom T f Z)
  μ_natural_right Z f := Subtype.ext (whiskerLeft_indMulHom T Z f)
  associativity X Y Z := Subtype.ext (indMulHom_associativity T X Y Z)
  left_unitality X := Subtype.ext (indMulHom_left_unitality T X)
  right_unitality X := Subtype.ext (indMulHom_right_unitality T X)

/-- The inclusion of the diagonal summands `T_g (X ⊗ Y) ≅ T_g X ⊗ T_g Y` into the tensor
product of two induced objects, in `C`. -/
noncomputable def indComulHom (X Y : C) :
    ⨁ indFamily T (X ⊗ Y) ⟶ (⨁ indFamily T X) ⊗ (⨁ indFamily T Y) :=
  biproduct.desc fun g =>
    δ (T.F g) X Y ≫ (biproduct.ι (indFamily T X) g ⊗ₘ biproduct.ι (indFamily T Y) g)

omit [∀ g, (T.F g).Additive] in
/-- The inclusion of the diagonal summands on a summand. -/
@[reassoc]
theorem ι_indComulHom (X Y : C) (g : G) :
    biproduct.ι (indFamily T (X ⊗ Y)) g ≫ indComulHom T X Y =
      δ (T.F g) X Y ≫ (biproduct.ι (indFamily T X) g ⊗ₘ biproduct.ι (indFamily T Y) g) :=
  biproduct.ι_desc _ _

/-- The inclusion of the diagonal summands is a morphism of equivariant objects. -/
theorem isHom_indComulHom (X Y : C) :
    IsHom (ind T (X ⊗ Y)) (ind T X ⊗ ind T Y) (indComulHom T X Y) := fun h => by
  change (T.F h).map (indComulHom T X Y) ≫
      δ (T.F h) (⨁ indFamily T X) (⨁ indFamily T Y) ≫ (indHom T X h ⊗ₘ indHom T Y h) =
    indHom T (X ⊗ Y) h ≫ indComulHom T X Y
  refine map_biproduct_hom_ext (T.F h) (indFamily T (X ⊗ Y)) fun g => ?_
  rw [← Functor.map_comp_assoc, ι_indComulHom, Functor.map_comp, Category.assoc,
    ← δ_natural_assoc, tensorHom_comp_tensorHom, map_ι_indHom, map_ι_indHom,
    ← tensorHom_comp_tensorHom, map_ι_indHom_assoc, ι_indComulHom,
    reassoc_of% T.γ_app_tensor h g X Y]

/-- The inclusion of the diagonal summands into the tensor product of two induced objects,
as a morphism of equivariant objects. -/
noncomputable def indComul (X Y : C) :
    (indFunctor T).obj (X ⊗ Y) ⟶ (indFunctor T).obj X ⊗ (indFunctor T).obj Y :=
  ⟨indComulHom T X Y, isHom_indComulHom T X Y⟩

variable [MonoidalPreadditive C]

omit [∀ g, (T.F g).Additive] in
/-- The comparison map of the induction functor on a diagonal summand. -/
theorem ι_tensor_ι_indMulHom (X Y : C) (g : G) :
    (biproduct.ι (indFamily T X) g ⊗ₘ biproduct.ι (indFamily T Y) g) ≫ indMulHom T X Y =
      μ (T.F g) X Y ≫ biproduct.ι (indFamily T (X ⊗ Y)) g := by
  refine biproduct.hom_ext _ _ fun x => ?_
  rw [Category.assoc, indMulHom_π, tensorHom_comp_tensorHom_assoc]
  by_cases hx : g = x
  · subst hx
    rw [biproduct.ι_π_self, biproduct.ι_π_self, id_tensorHom_id, Category.id_comp,
      Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · rw [biproduct.ι_π_ne _ hx, MonoidalPreadditive.zero_tensor, zero_comp, Category.assoc,
      biproduct.ι_π_ne _ hx, comp_zero]

omit [∀ g, (T.F g).Additive] in
/-- The inclusion of the diagonal summands is a section of the comparison map. -/
theorem indComulHom_comp_indMulHom (X Y : C) :
    indComulHom T X Y ≫ indMulHom T X Y = 𝟙 _ := by
  refine biproduct.hom_ext' _ _ fun g => ?_
  rw [ι_indComulHom_assoc, ι_tensor_ι_indMulHom, Functor.Monoidal.δ_μ_assoc, Category.comp_id]

omit [∀ g, (T.F g).Additive] [MonoidalPreadditive C] in
/-- The comparison map followed by the inclusion of the diagonal summands is the projection
onto the diagonal summands. -/
theorem indMulHom_comp_indComulHom (X Y : C) :
    indMulHom T X Y ≫ indComulHom T X Y =
      ∑ g, (biproduct.π (indFamily T X) g ≫ biproduct.ι (indFamily T X) g) ⊗ₘ
        (biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g) := by
  calc indMulHom T X Y ≫ indComulHom T X Y
      = indMulHom T X Y ≫ (∑ g, biproduct.π (indFamily T (X ⊗ Y)) g ≫
          biproduct.ι (indFamily T (X ⊗ Y)) g) ≫ indComulHom T X Y := by
        rw [IsBilimit.total (biproduct.isBilimit (indFamily T (X ⊗ Y))), Category.id_comp]
    _ = _ := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun g _ => by
          rw [Category.assoc, ι_indComulHom, indMulHom_π_assoc, Functor.Monoidal.μ_δ_assoc,
            tensorHom_comp_tensorHom]

omit [∀ g, (T.F g).Additive] in
/-- The projection onto the diagonal summands of the tensor product of two induced objects
does not change a morphism that is balanced for the projections onto the summands. -/
theorem indMulHom_comp_indComulHom_comp_of_balanced (X Y : C) {Z : C}
    (P : (⨁ indFamily T X) ⊗ (⨁ indFamily T Y) ⟶ Z)
    (hP : ∀ g, (biproduct.π (indFamily T X) g ≫ biproduct.ι (indFamily T X) g) ▷
        (⨁ indFamily T Y) ≫ P =
      (⨁ indFamily T X) ◁ (biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g) ≫
        P) :
    indMulHom T X Y ≫ indComulHom T X Y ≫ P = P := by
  classical
  rw [← Category.assoc, indMulHom_comp_indComulHom, Preadditive.sum_comp]
  calc ∑ g, ((biproduct.π (indFamily T X) g ≫ biproduct.ι (indFamily T X) g) ⊗ₘ
          (biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g)) ≫ P
      = ∑ g, (biproduct.π (indFamily T X) g ≫ biproduct.ι (indFamily T X) g) ▷
          (⨁ indFamily T Y) ≫ P := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hP g, ← comp_whiskerRight_assoc,
          Category.assoc,
          biproduct.ι_π_assoc, dif_pos rfl, eqToHom_refl, Category.id_comp]
    _ = P := by
        rw [← Preadditive.sum_comp, ← sum_whiskerRight,
          IsBilimit.total (biproduct.isBilimit (indFamily T X)), id_whiskerRight,
          Category.id_comp]

/-- The point of the induced object of the unit object in the summand of `g`. -/
noncomputable def indPoint (g : G) : 𝟙_ C ⟶ ⨁ indFamily T (𝟙_ C) :=
  ε (T.F g) ≫ biproduct.ι (indFamily T (𝟙_ C)) g

/-- The coordinate of the induced object of the unit object in the summand of `g`. -/
noncomputable def indCopoint (g : G) : ⨁ indFamily T (𝟙_ C) ⟶ 𝟙_ C :=
  biproduct.π (indFamily T (𝟙_ C)) g ≫ η (T.F g)

omit [∀ g, (T.F g).Additive] [MonoidalPreadditive C] in
/-- The points span the induced object of the unit object. -/
theorem sum_indCopoint_comp_indPoint :
    ∑ g, indCopoint T g ≫ indPoint T g = 𝟙 (⨁ indFamily T (𝟙_ C)) := by
  rw [← IsBilimit.total (biproduct.isBilimit (indFamily T (𝟙_ C)))]
  exact Finset.sum_congr rfl fun g _ => by
    unfold indCopoint indPoint
    rw [Category.assoc, Functor.Monoidal.η_ε_assoc]

omit [∀ g, (T.F g).Additive] [MonoidalPreadditive C] in
/-- The points add up to the unit comparison map. -/
theorem sum_indPoint : ∑ g, indPoint T g = indUnitHom T := by
  refine biproduct.hom_ext _ _ fun x => ?_
  rw [Preadditive.sum_comp, indUnitHom_π, Finset.sum_eq_single x]
  · unfold indPoint
    rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · intro g _ hg
    unfold indPoint
    rw [Category.assoc, biproduct.ι_π_ne _ hg, comp_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [MonoidalPreadditive C] in
/-- The structure morphisms of the induced object of the unit object permute the points. -/
theorem map_indPoint_comp_indHom (x g : G) :
    (T.F x).map (indPoint T g) ≫ indHom T (𝟙_ C) x = η (T.F x) ≫ indPoint T (x * g) := by
  unfold indPoint
  rw [Functor.map_comp, Category.assoc, map_ι_indHom, T.map_ε_comp_γ_app_assoc]

omit [∀ g, (T.F g).Additive] [MonoidalPreadditive C] in
/-- The structure morphisms of the induced object of the unit object permute the
coordinates. -/
theorem indHom_comp_indCopoint (x g : G) :
    indHom T (𝟙_ C) x ≫ indCopoint T (x * g) = (T.F x).map (indCopoint T g) ≫ η (T.F x) := by
  unfold indCopoint
  rw [indHom_π_assoc, T.γ_app_unit, Functor.map_comp, Category.assoc]

omit [∀ g, (T.F g).Additive] in
/-- A point acts on the left of an induced object as the projection onto a summand. -/
theorem indPoint_whiskerRight_comp (Y : C) (g : G) :
    indPoint T g ▷ (⨁ indFamily T Y) ≫ indMulHom T (𝟙_ C) Y ≫
        (biproduct.map fun x => (T.F x).map (λ_ Y).hom) =
      (λ_ (⨁ indFamily T Y)).hom ≫ biproduct.π (indFamily T Y) g ≫
        biproduct.ι (indFamily T Y) g := by
  refine biproduct.hom_ext _ _ fun x => ?_
  rw [Category.assoc, Category.assoc, biproduct.map_π, indMulHom_π_assoc,
    whiskerRight_comp_tensorHom_assoc]
  unfold indPoint
  by_cases hx : g = x
  · subst hx
    rw [Category.assoc, biproduct.ι_π_self, Category.comp_id, tensorHom_def', Category.assoc,
      ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality, Category.assoc,
      Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · rw [Category.assoc, biproduct.ι_π_ne _ hx, comp_zero, MonoidalPreadditive.zero_tensor,
      zero_comp, Category.assoc, Category.assoc, biproduct.ι_π_ne _ hx, comp_zero, comp_zero]

omit [∀ g, (T.F g).Additive] in
/-- A point acts on the right of an induced object as the projection onto a summand. -/
theorem whiskerLeft_indPoint_comp (Y : C) (g : G) :
    (⨁ indFamily T Y) ◁ indPoint T g ≫ indMulHom T Y (𝟙_ C) ≫
        (biproduct.map fun x => (T.F x).map (ρ_ Y).hom) =
      (ρ_ (⨁ indFamily T Y)).hom ≫ biproduct.π (indFamily T Y) g ≫
        biproduct.ι (indFamily T Y) g := by
  refine biproduct.hom_ext _ _ fun x => ?_
  rw [Category.assoc, Category.assoc, biproduct.map_π, indMulHom_π_assoc,
    whiskerLeft_comp_tensorHom_assoc]
  unfold indPoint
  by_cases hx : g = x
  · subst hx
    rw [Category.assoc, biproduct.ι_π_self, Category.comp_id, tensorHom_def, Category.assoc,
      ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality, Category.assoc,
      Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · rw [Category.assoc, biproduct.ι_π_ne _ hx, comp_zero, MonoidalPreadditive.tensor_zero,
      zero_comp, Category.assoc, Category.assoc, biproduct.ι_π_ne _ hx, comp_zero, comp_zero]

end Equivariant

end TensorCat
