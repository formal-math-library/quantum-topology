import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.Category.ModuleCategory.Basic

/-!
# Right adjoints of module functors

The right adjoint of a module functor over a rigid monoidal category is a module functor, and
then the unit and the counit of the adjunction are compatible with the module structures.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

namespace Canon

universe v v₁ v₂ u u₁ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₁} [Category.{v₁} M]
  [MonoidalLeftAction C M] {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} [F.LeftLinear C] {U : N ⥤ M} (adj : F ⊣ U)

/-- The comparison `c ⊙ U n ⟶ U (c ⊙ n)` that the right adjoint inherits. -/
def rightAdjointμ (c : C) (n : N) : c ⊙ₗ U.obj n ⟶ U.obj (c ⊙ₗ n) :=
  adj.homEquiv _ _ (δₗ F c (U.obj n) ≫ c ⊴ₗ adj.counit.app n)

/-- The comparison of the right adjoint is compatible with the counit. -/
@[reassoc]
theorem map_rightAdjointμ (c : C) (n : N) :
    F.map (rightAdjointμ adj c n) ≫ adj.counit.app (c ⊙ₗ n) =
      δₗ F c (U.obj n) ≫ c ⊴ₗ adj.counit.app n :=
  (Adjunction.homEquiv_counit ..).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)

/-- The comparison of the right adjoint is natural in the acting object. -/
@[reassoc]
theorem rightAdjointμ_naturality_left {c c' : C} (f : c ⟶ c') (n : N) :
    f ⊵ₗ U.obj n ≫ rightAdjointμ adj c' n = rightAdjointμ adj c n ≫ U.map (f ⊵ₗ n) := by
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, map_rightAdjointμ,
    Adjunction.counit_naturality]
  rw [map_rightAdjointμ_assoc, δₗ_naturality_left_assoc, action_exchange]

/-- The comparison of the right adjoint is natural in the object acted on. -/
@[reassoc]
theorem rightAdjointμ_naturality_right (c : C) {n n' : N} (g : n ⟶ n') :
    c ⊴ₗ U.map g ≫ rightAdjointμ adj c n' = rightAdjointμ adj c n ≫ U.map (c ⊴ₗ g) := by
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, map_rightAdjointμ,
    Adjunction.counit_naturality]
  rw [map_rightAdjointμ_assoc, δₗ_naturality_right_assoc, ← actionHomRight_comp,
    ← actionHomRight_comp]
  erw [adj.counit_naturality]

/-- The comparison of the right adjoint is coherent with the associativity of the actions. -/
theorem rightAdjointμ_associativity (c c' : C) (n : N) :
    rightAdjointμ adj (c ⊗ c') n ≫ U.map (αₗ c c' n).hom =
      (αₗ c c' (U.obj n)).hom ≫ c ⊴ₗ rightAdjointμ adj c' n ≫ rightAdjointμ adj c (c' ⊙ₗ n) := by
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, map_rightAdjointμ,
    Adjunction.counit_naturality]
  rw [map_rightAdjointμ_assoc, δₗ_naturality_right_assoc, ← actionHomRight_comp,
    map_rightAdjointμ, actionHomRight_comp, ← δₗ_associativity_assoc]
  simp

/-- The comparison of the right adjoint is coherent with the unit of the actions. -/
theorem rightAdjointμ_unitality (n : N) :
    (λₗ (U.obj n)).hom = rightAdjointμ adj (𝟙_ C) n ≫ U.map (λₗ n).hom := by
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality]
  rw [map_rightAdjointμ_assoc]
  simp

variable [RigidCategory C]

/-- The zigzag identity for acting by an object and then by its dual. -/
theorem action_zigzag {P : Type*} [Category P] [MonoidalLeftAction C P] (c : C) (m : P) :
    (λₗ (c ⊙ₗ m : P)).inv ≫ η_ c cᘁ ⊵ₗ (c ⊙ₗ m : P) ≫ (αₗ c cᘁ (c ⊙ₗ m)).hom ≫
      c ⊴ₗ ((αₗ cᘁ c m).inv ≫ ε_ c cᘁ ⊵ₗ m ≫ (λₗ m).hom) = 𝟙 (c ⊙ₗ m) := by
  have h := (actionLeftAdjunction (M := P) c cᘁ).right_triangle_components m
  change ((λₗ (c ⊙ₗ m : P)).inv ≫ η_ c cᘁ ⊵ₗ (c ⊙ₗ m : P) ≫ (αₗ c cᘁ (c ⊙ₗ m)).hom) ≫
    c ⊴ₗ ((αₗ cᘁ c m).inv ≫ ε_ c cᘁ ⊵ₗ m ≫ (λₗ m).hom) = 𝟙 (c ⊙ₗ m) at h
  simpa only [Category.assoc] using h

/-- The inverse of the comparison of the right adjoint. -/
noncomputable def rightAdjointμInv (c : C) (n : N) : U.obj (c ⊙ₗ n) ⟶ c ⊙ₗ U.obj n :=
  (λₗ (U.obj (c ⊙ₗ n))).inv ≫ η_ c cᘁ ⊵ₗ U.obj (c ⊙ₗ n) ≫ (αₗ c cᘁ (U.obj (c ⊙ₗ n))).hom ≫
    c ⊴ₗ (rightAdjointμ adj cᘁ (c ⊙ₗ n) ≫ U.map ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom))

/-- The comparison of the right adjoint is invertible. -/
@[simps]
noncomputable def rightAdjointμIso (c : C) (n : N) : c ⊙ₗ U.obj n ≅ U.obj (c ⊙ₗ n) where
  hom := rightAdjointμ adj c n
  inv := rightAdjointμInv adj c n
  hom_inv_id := by
    have h : cᘁ ⊴ₗ rightAdjointμ adj c n ≫ rightAdjointμ adj cᘁ (c ⊙ₗ n) ≫
        U.map ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) =
          (αₗ cᘁ c (U.obj n)).inv ≫ ε_ c cᘁ ⊵ₗ U.obj n ≫ (λₗ (U.obj n)).hom := by
      rw [← cancel_epi (αₗ cᘁ c (U.obj n)).hom, Iso.hom_inv_id_assoc,
        ← reassoc_of% (rightAdjointμ_associativity adj cᘁ c n), ← U.map_comp,
        Iso.hom_inv_id_assoc, U.map_comp, ← rightAdjointμ_naturality_left_assoc,
        rightAdjointμ_unitality adj]
    rw [rightAdjointμInv, ← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
      tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp, h, action_zigzag]
  inv_hom_id := by
    rw [rightAdjointμInv]
    simp only [actionHomRight_comp, Category.assoc]
    rw [rightAdjointμ_naturality_right, ← reassoc_of% (rightAdjointμ_associativity adj c cᘁ
      (c ⊙ₗ n)), rightAdjointμ_naturality_left_assoc]
    have h : (λₗ (U.obj (c ⊙ₗ n))).inv ≫ rightAdjointμ adj (𝟙_ C) (c ⊙ₗ n) =
        U.map ((λₗ (c ⊙ₗ n : N)).inv) := by
      rw [Iso.inv_comp_eq, ← cancel_mono (U.map (λₗ (c ⊙ₗ n : N)).hom), Category.assoc,
        ← U.map_comp, Iso.inv_hom_id, U.map_id, Category.comp_id, rightAdjointμ_unitality adj]
    rw [reassoc_of% h, ← U.map_comp, ← U.map_comp, ← U.map_comp,
      action_zigzag, U.map_id]

/-- The right adjoint of a module functor as a module functor. -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinear : U.LeftLinear C :=
  leftLinearOfIso (rightAdjointμIso adj) (rightAdjointμ_naturality_left adj)
    (fun c _ _ g => rightAdjointμ_naturality_right adj c g) (rightAdjointμ_associativity adj)
    (rightAdjointμ_unitality adj)

/-- The unit is compatible with the module structures. -/
theorem unit_comp_rightAdjointμInv (c : C) (m : M) :
    adj.unit.app (c ⊙ₗ m) ≫ U.map (δₗ F c m) ≫ rightAdjointμInv adj c (F.obj m) =
      c ⊴ₗ adj.unit.app m := by
  rw [← cancel_mono (rightAdjointμIso adj c (F.obj m)).hom]
  simp only [Category.assoc, rightAdjointμIso_hom]
  rw [show rightAdjointμInv adj c (F.obj m) ≫ rightAdjointμ adj c (F.obj m) = 𝟙 _ from
    (rightAdjointμIso adj c (F.obj m)).inv_hom_id, Category.comp_id]
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality, map_rightAdjointμ]
  erw [Adjunction.left_triangle_components_assoc]
  erw [δₗ_naturality_right_assoc, ← actionHomRight_comp, adj.left_triangle_components]
  rw [actionHomRight_id, Category.comp_id]
  rfl

/-- The counit is compatible with the module structures. -/
theorem counit_app_actionObj (c : C) (n : N) :
    adj.counit.app (c ⊙ₗ n) =
      F.map (rightAdjointμInv adj c n) ≫ δₗ F c (U.obj n) ≫ c ⊴ₗ adj.counit.app n := by
  rw [← map_rightAdjointμ, ← F.map_comp_assoc,
    show rightAdjointμInv adj c n ≫ rightAdjointμ adj c n = 𝟙 _ from
      (rightAdjointμIso adj c n).inv_hom_id, F.map_id, Category.id_comp]

end Canon
