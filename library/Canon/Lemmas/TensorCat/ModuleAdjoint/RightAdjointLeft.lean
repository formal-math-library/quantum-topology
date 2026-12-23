/-
The right adjoint of a functor that commutes with left actions commutes with them, when the
acting category has right duals.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Yoneda

/-!
# The right adjoint of a left module functor

Let a monoidal category `C` act on the left on `M` and on `N`, let `F : M ⥤ N` be a functor
with lineators `δₗ F c m : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` and let `G` be a right adjoint of `F`.

* `rightAdjointμₗ adj c n : c ⊙ₗ G n ⟶ G (c ⊙ₗ n)` is the morphism that corresponds, under
  the adjunction, to `F (c ⊙ₗ G n) ⟶ c ⊙ₗ F (G n) ⟶ c ⊙ₗ n`, the lineator of `F` followed by
  the action of `c` on the counit. These morphisms make `G` a lax module functor
  (`rightAdjointLaxLeftLinear`), for which the unit and the counit of the adjunction are
  compatible with the lineators (`unit_comp_map_δₗ`, `map_rightAdjointμₗ_comp_counit`).
* If the lineators of `F` are isomorphisms and `c` has a right dual, then
  `rightAdjointμₗ adj c n` is an isomorphism (`isIso_rightAdjointμₗ`): composition with it
  is the chain of bijections
  `Hom (x, c ⊙ₗ G n) ≃ Hom (cᘁ ⊙ₗ x, G n) ≃ Hom (F (cᘁ ⊙ₗ x), n) ≃ Hom (cᘁ ⊙ₗ F x, n) ≃`
  `Hom (F x, c ⊙ₗ n) ≃ Hom (x, G (c ⊙ₗ n))`.
* Hence, when every object of `C` has a right dual, `G` commutes with the left actions
  (`rightAdjointLeftLinear`).

This is the left-action half of Lemma 2.2.13 of Douglas, Schommer-Pries and Snyder,
*Dualizable tensor categories*, for right adjoints.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

section Lax

variable [F.OplaxLeftLinear C]

/-- The lax structure morphism `c ⊙ₗ G n ⟶ G (c ⊙ₗ n)` of a right adjoint `G` of a functor
`F` with lineators: the morphism that corresponds under the adjunction to the lineator
`F (c ⊙ₗ G n) ⟶ c ⊙ₗ F (G n)` followed by the action of `c` on the counit. -/
def rightAdjointμₗ (c : C) (n : N) : c ⊙ₗ G.obj n ⟶ G.obj (c ⊙ₗ n) :=
  adj.homEquiv _ _ (δₗ F c (G.obj n) ≫ c ⊴ₗ adj.counit.app n)

/-- The counit of the adjunction is compatible with the lineators of `F` and the lax
structure of its right adjoint. -/
theorem map_rightAdjointμₗ_comp_counit (c : C) (n : N) :
    F.map (rightAdjointμₗ adj c n) ≫ adj.counit.app (c ⊙ₗ n) =
      δₗ F c (G.obj n) ≫ c ⊴ₗ adj.counit.app n :=
  (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

/-- A morphism `x ⟶ c ⊙ₗ G n` followed by the lax structure morphism corresponds under the
adjunction to its image under `F` followed by the lineator of `F` and the counit. -/
theorem comp_rightAdjointμₗ (c : C) (n : N) {x : M} (g : x ⟶ c ⊙ₗ G.obj n) :
    g ≫ rightAdjointμₗ adj c n =
      adj.homEquiv _ _ (F.map g ≫ δₗ F c (G.obj n) ≫ c ⊴ₗ adj.counit.app n) :=
  (adj.homEquiv_naturality_left g _).symm

/-- The unit of the adjunction is compatible with the lineators of `F` and the lax
structure of its right adjoint. -/
theorem unit_comp_map_δₗ (c : C) (m : M) :
    adj.unit.app (c ⊙ₗ m) ≫ G.map (δₗ F c m) =
      c ⊴ₗ adj.unit.app m ≫ rightAdjointμₗ adj c (F.obj m) := by
  refine Eq.trans ?_ (comp_rightAdjointμₗ adj c (F.obj m) (c ⊴ₗ adj.unit.app m)).symm
  refine Eq.trans (adj.homEquiv_unit _ _ _).symm (congrArg (adj.homEquiv _ _) ?_)
  have h := δₗ_naturality_right F c (adj.unit.app m)
  have h' := adj.left_triangle_components m
  dsimp only [Functor.id_obj, Functor.comp_obj] at h h' ⊢
  rw [reassoc_of% h, ← actionHomRight_comp, h', actionHomRight_id, Category.comp_id]

/-- The lax structure of the right adjoint is natural in the acting object. -/
theorem rightAdjointμₗ_naturality_left {c c' : C} (f : c ⟶ c') (n : N) :
    f ⊵ₗ G.obj n ≫ rightAdjointμₗ adj c' n = rightAdjointμₗ adj c n ≫ G.map (f ⊵ₗ n) := by
  refine (comp_rightAdjointμₗ adj c' n _).trans
    (Eq.trans (congrArg (adj.homEquiv _ _) ?_) (adj.homEquiv_naturality_right _ _))
  have h := action_exchange f (adj.counit.app n)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [δₗ_naturality_left_assoc, Category.assoc, h]

/-- The lax structure of the right adjoint is natural in the object acted on. -/
theorem rightAdjointμₗ_naturality_right (c : C) {n n' : N} (f : n ⟶ n') :
    c ⊴ₗ G.map f ≫ rightAdjointμₗ adj c n' = rightAdjointμₗ adj c n ≫ G.map (c ⊴ₗ f) := by
  refine (comp_rightAdjointμₗ adj c n' _).trans
    (Eq.trans (congrArg (adj.homEquiv _ _) ?_) (adj.homEquiv_naturality_right _ _))
  have h := adj.counit_naturality f
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [δₗ_naturality_right_assoc, Category.assoc, ← actionHomRight_comp, ← actionHomRight_comp,
    h]

/-- The lax structure of the right adjoint is compatible with the associators of the
actions. -/
theorem rightAdjointμₗ_associativity (c c' : C) (n : N) :
    rightAdjointμₗ adj (c ⊗ c') n ≫ G.map (αₗ c c' n).hom =
      (αₗ c c' (G.obj n)).hom ≫ c ⊴ₗ rightAdjointμₗ adj c' n ≫
        rightAdjointμₗ adj c (c' ⊙ₗ n) := by
  refine (adj.homEquiv_naturality_right _ _).symm.trans ?_
  rw [← Category.assoc, comp_rightAdjointμₗ]
  refine congrArg (adj.homEquiv _ _) ?_
  have h := map_rightAdjointμₗ_comp_counit adj c' n
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [δₗ_naturality_right_assoc, ← actionHomRight_comp, h, tensor_actionHomRight,
    actionHomRight_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, δₗ_associativity_assoc]

/-- The lax structure of the right adjoint is compatible with the unit isomorphisms of the
actions. -/
theorem rightAdjointμₗ_unitality (n : N) :
    (λₗ (G.obj n)).hom = rightAdjointμₗ adj (𝟙_ C) n ≫ G.map (λₗ n).hom := by
  refine Eq.trans ?_ (adj.homEquiv_naturality_right _ _)
  rw [← (adj.homEquiv _ _).symm_apply_eq, adj.homEquiv_counit]
  have h := actionUnitIso_hom_naturality (C := C) (adj.counit.app n)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [Category.assoc, ← h, δₗ_unitality_hom_assoc]

/-- The right adjoint of a functor with lineators `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` is a lax module
functor: it has structure morphisms `c ⊙ₗ G n ⟶ G (c ⊙ₗ n)`, natural, associative and
unital. -/
@[instance_reducible]
def rightAdjointLaxLeftLinear : G.LaxLeftLinear C where
  μₗ := rightAdjointμₗ adj
  μₗ_naturality_left := rightAdjointμₗ_naturality_left adj
  μₗ_naturality_right := rightAdjointμₗ_naturality_right adj
  μₗ_associativity := rightAdjointμₗ_associativity adj
  μₗ_unitality := rightAdjointμₗ_unitality adj

end Lax

section Strong

variable [F.LeftLinear C]

omit adj in
/-- A functor that commutes with the left actions carries the counit
`Y ⊙ₗ X ⊙ₗ m ⟶ m` of the adjunction between the actions of an object `X` and of its right
dual `Y` to the counit at the image of `m`. -/
theorem actionHomRight_δₗ_comp_counit (X Y : C) [ExactPairing X Y] (m : M) :
    Y ⊴ₗ δₗ F X m ≫ (αₗ Y X (F.obj m)).inv ≫ ε_ X Y ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom =
      μₗ F Y (X ⊙ₗ m) ≫ F.map ((αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom) := by
  rw [← cancel_epi (Y ⊴ₗ μₗ F X m), ← actionHomRight_comp_assoc, μₗ_comp_δₗ,
    actionHomRight_id, Category.id_comp]
  simp only [Functor.map_comp]
  rw [μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc, ← μₗ_unitality]

/-- Composition with the lax structure morphism `X ⊙ₗ G n ⟶ G (X ⊙ₗ n)` of the right
adjoint, for an object `X` with a right dual `Y`, is the chain of bijections
`Hom (x, X ⊙ₗ G n) ≃ Hom (Y ⊙ₗ x, G n) ≃ Hom (F (Y ⊙ₗ x), n) ≃ Hom (Y ⊙ₗ F x, n) ≃`
`Hom (F x, X ⊙ₗ n) ≃ Hom (x, G (X ⊙ₗ n))`. -/
theorem comp_rightAdjointμₗ_eq (X Y : C) [ExactPairing X Y] (n : N) {x : M}
    (g : x ⟶ X ⊙ₗ G.obj n) :
    g ≫ rightAdjointμₗ adj X n =
      adj.homEquiv _ _ ((actionLeftAdjunction N X Y).homEquiv _ _
        (μₗ F Y x ≫ (adj.homEquiv _ _).symm
          (((actionLeftAdjunction M X Y).homEquiv _ _).symm g))) := by
  rw [comp_rightAdjointμₗ]
  refine congrArg (adj.homEquiv _ _) ?_
  refine (Equiv.symm_apply_eq _).1 ?_
  have h2 : ((actionLeftAdjunction M X Y).homEquiv _ _).symm g =
      Y ⊴ₗ g ≫ (αₗ Y X (G.obj n)).inv ≫ ε_ X Y ⊵ₗ G.obj n ≫ (λₗ (G.obj n)).hom :=
    Adjunction.homEquiv_counit _ _ _ _
  have h3 : Y ⊴ₗ X ⊴ₗ adj.counit.app n ≫ (αₗ Y X n).inv ≫ ε_ X Y ⊵ₗ n ≫ (λₗ n).hom =
      ((αₗ Y X (F.obj (G.obj n))).inv ≫ ε_ X Y ⊵ₗ F.obj (G.obj n) ≫
        (λₗ (F.obj (G.obj n))).hom) ≫ adj.counit.app n :=
    (actionLeftAdjunction N X Y).counit.naturality (adj.counit.app n)
  refine Eq.trans (Adjunction.homEquiv_counit _ _ _ _) ?_
  rw [h2, adj.homEquiv_counit]
  change Y ⊴ₗ (F.map g ≫ δₗ F X (G.obj n) ≫ X ⊴ₗ adj.counit.app n) ≫
      (αₗ Y X n).inv ≫ ε_ X Y ⊵ₗ n ≫ (λₗ n).hom =
    μₗ F Y x ≫ F.map (Y ⊴ₗ g ≫ (αₗ Y X (G.obj n)).inv ≫ ε_ X Y ⊵ₗ G.obj n ≫
      (λₗ (G.obj n)).hom) ≫ adj.counit.app n
  have h4 := actionHomRight_δₗ_comp_counit (F := F) X Y (G.obj n)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h3 h4 ⊢
  rw [actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, h3]
  simp only [Category.assoc]
  rw [reassoc_of% h4, μₗ_naturality_right_assoc]
  simp only [Functor.map_comp, Category.assoc]

/-- The lax structure morphism `X ⊙ₗ G n ⟶ G (X ⊙ₗ n)` of the right adjoint of a functor
that commutes with the left actions is an isomorphism when `X` has a right dual. -/
theorem isIso_rightAdjointμₗ (X Y : C) [ExactPairing X Y] (n : N) :
    IsIso (rightAdjointμₗ adj X n) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro x
  let e : (x ⟶ X ⊙ₗ G.obj n) ≃ (x ⟶ G.obj (X ⊙ₗ n)) :=
    ((actionLeftAdjunction M X Y).homEquiv x (G.obj n)).symm.trans
      ((adj.homEquiv _ _).symm.trans
        (((μₗIso F Y x).symm.homFromEquiv (Z := n)).trans
          (((actionLeftAdjunction N X Y).homEquiv (F.obj x) n).trans
            (adj.homEquiv x (X ⊙ₗ n)))))
  have he : (fun g : x ⟶ X ⊙ₗ G.obj n => g ≫ rightAdjointμₗ adj X n) = e :=
    funext fun g => comp_rightAdjointμₗ_eq adj X Y n g
  rw [he]
  exact e.bijective

/-- Lemma 2.2.13 for right adjoints and left actions: if every object of `C` has a right
dual, then a right adjoint `G` of a functor `F` that commutes with the left actions of `C`
commutes with them as well, by the inverses of the lax structure morphisms
`rightAdjointμₗ adj c n`. -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinear [RightRigidCategory C] : G.LeftLinear C :=
  haveI : ∀ (c : C) (n : N), IsIso (rightAdjointμₗ adj c n) := fun c n =>
    isIso_rightAdjointμₗ adj c cᘁ n
  { __ := rightAdjointLaxLeftLinear (C := C) adj
    δₗ := fun c n => inv (rightAdjointμₗ adj c n)
    δₗ_naturality_left := fun f n => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (rightAdjointμₗ_naturality_left adj f n).symm
    δₗ_naturality_right := fun c _ _ f => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (rightAdjointμₗ_naturality_right adj c f).symm
    δₗ_associativity := fun c c' n => by
      rw [IsIso.inv_comp_eq, reassoc_of% rightAdjointμₗ_associativity adj c c' n,
        IsIso.hom_inv_id_assoc, ← actionHomRight_comp, IsIso.hom_inv_id, actionHomRight_id,
        Category.comp_id]
    δₗ_unitality_inv := fun n => by
      rw [IsIso.eq_comp_inv, Iso.inv_comp_eq, rightAdjointμₗ_unitality adj n, Category.assoc,
        ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id]
    μₗ_comp_δₗ := fun c n => IsIso.hom_inv_id _
    δₗ_comp_μₗ := fun c n => IsIso.inv_hom_id _ }

/-- The lineator of the right adjoint, as a module functor, is the inverse of the lax
structure morphism. -/
theorem δₗ_rightAdjointLeftLinear [RightRigidCategory C] (c : C) (n : N) :
    letI := rightAdjointLeftLinear (C := C) adj
    δₗ G c n ≫ rightAdjointμₗ adj c n = 𝟙 _ :=
  letI := rightAdjointLeftLinear (C := C) adj
  δₗ_comp_μₗ G c n

end Strong

end TensorCat
