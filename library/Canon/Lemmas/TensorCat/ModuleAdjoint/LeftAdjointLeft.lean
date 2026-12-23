/-
The left adjoint of a functor that commutes with left actions commutes with them, when the
acting category has left duals.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Yoneda

/-!
# The left adjoint of a left module functor

Let a monoidal category `C` act on the left on `M` and on `N`, let `G : N ⥤ M` be a functor
with lax structure morphisms `μₗ G c n : c ⊙ₗ G n ⟶ G (c ⊙ₗ n)` and let `F` be a left adjoint
of `G`.

* `leftAdjointδₗ adj c m : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` is the morphism that corresponds, under
  the adjunction, to `c ⊙ₗ m ⟶ c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m)`, the action of `c` on the unit
  followed by the structure morphism of `G`. These morphisms make `F` an oplax module
  functor (`leftAdjointOplaxLeftLinear`), for which the unit and the counit of the
  adjunction are compatible with the structure morphisms
  (`unit_comp_map_leftAdjointδₗ`, `map_μₗ_comp_counit`).
* If the structure morphisms of `G` are isomorphisms and `c` has a left dual, then
  `leftAdjointδₗ adj c m` is an isomorphism (`isIso_leftAdjointδₗ`): composition with it is
  the chain of bijections
  `Hom (c ⊙ₗ F m, y) ≃ Hom (F m, ᘁc ⊙ₗ y) ≃ Hom (m, G (ᘁc ⊙ₗ y)) ≃ Hom (m, ᘁc ⊙ₗ G y) ≃`
  `Hom (c ⊙ₗ m, G y) ≃ Hom (F (c ⊙ₗ m), y)`.
* Hence, when every object of `C` has a left dual, `F` commutes with the left actions
  (`leftAdjointLeftLinear`).

This is the left-action half of Lemma 2.2.13 of Douglas, Schommer-Pries and Snyder,
*Dualizable tensor categories*, for left adjoints.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

section Oplax

variable [G.LaxLeftLinear C]

/-- The oplax structure morphism `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of a left adjoint `F` of a lax
module functor `G`: the morphism that corresponds under the adjunction to the action of `c`
on the unit followed by the structure morphism `c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m)`. -/
def leftAdjointδₗ (c : C) (m : M) : F.obj (c ⊙ₗ m) ⟶ c ⊙ₗ F.obj m :=
  (adj.homEquiv _ _).symm (c ⊴ₗ adj.unit.app m ≫ μₗ G c (F.obj m))

/-- The unit of the adjunction is compatible with the structure morphisms of `G` and the
oplax structure of its left adjoint. -/
theorem unit_comp_map_leftAdjointδₗ (c : C) (m : M) :
    adj.unit.app (c ⊙ₗ m) ≫ G.map (leftAdjointδₗ adj c m) =
      c ⊴ₗ adj.unit.app m ≫ μₗ G c (F.obj m) :=
  (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The oplax structure morphism followed by a morphism `c ⊙ₗ F m ⟶ y` corresponds under
the adjunction to the action of `c` on the unit, the structure morphism of `G` and the
image of the morphism under `G`. -/
theorem leftAdjointδₗ_comp (c : C) (m : M) {y : N} (g : c ⊙ₗ F.obj m ⟶ y) :
    leftAdjointδₗ adj c m ≫ g =
      (adj.homEquiv _ _).symm (c ⊴ₗ adj.unit.app m ≫ μₗ G c (F.obj m) ≫ G.map g) :=
  (adj.homEquiv_naturality_right_symm _ g).symm.trans
    (congrArg (adj.homEquiv _ _).symm (Category.assoc _ _ _))

/-- The counit of the adjunction is compatible with the structure morphisms of `G` and the
oplax structure of its left adjoint. -/
theorem map_μₗ_comp_counit (c : C) (n : N) :
    F.map (μₗ G c n) ≫ adj.counit.app (c ⊙ₗ n) =
      leftAdjointδₗ adj c (G.obj n) ≫ c ⊴ₗ adj.counit.app n := by
  refine Eq.trans ?_ (leftAdjointδₗ_comp adj c (G.obj n) (c ⊴ₗ adj.counit.app n)).symm
  refine Eq.trans (adj.homEquiv_counit _ _ _).symm (congrArg (adj.homEquiv _ _).symm ?_)
  have h := μₗ_naturality_right G c (adj.counit.app n)
  have h' := adj.right_triangle_components n
  dsimp only [Functor.id_obj, Functor.comp_obj] at h h' ⊢
  rw [← h, ← actionHomRight_comp_assoc, h', actionHomRight_id, Category.id_comp]

/-- The oplax structure of the left adjoint is natural in the acting object. -/
theorem leftAdjointδₗ_naturality_left {c c' : C} (f : c ⟶ c') (m : M) :
    F.map (f ⊵ₗ m) ≫ leftAdjointδₗ adj c' m = leftAdjointδₗ adj c m ≫ f ⊵ₗ F.obj m := by
  refine Eq.trans (adj.homEquiv_naturality_left_symm _ _).symm
    (Eq.trans (congrArg (adj.homEquiv _ _).symm ?_) (leftAdjointδₗ_comp adj c m _).symm)
  have h := action_exchange f (adj.unit.app m)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [← μₗ_naturality_left, reassoc_of% h]

/-- The oplax structure of the left adjoint is natural in the object acted on. -/
theorem leftAdjointδₗ_naturality_right (c : C) {m m' : M} (f : m ⟶ m') :
    F.map (c ⊴ₗ f) ≫ leftAdjointδₗ adj c m' = leftAdjointδₗ adj c m ≫ c ⊴ₗ F.map f := by
  refine Eq.trans (adj.homEquiv_naturality_left_symm _ _).symm
    (Eq.trans (congrArg (adj.homEquiv _ _).symm ?_) (leftAdjointδₗ_comp adj c m _).symm)
  have h := adj.unit_naturality f
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [← μₗ_naturality_right, ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, h]

/-- The oplax structure of the left adjoint is compatible with the associators of the
actions. -/
theorem leftAdjointδₗ_associativity (c c' : C) (m : M) :
    leftAdjointδₗ adj (c ⊗ c') m ≫ (αₗ c c' (F.obj m)).hom =
      F.map (αₗ c c' m).hom ≫ leftAdjointδₗ adj c (c' ⊙ₗ m) ≫
        c ⊴ₗ leftAdjointδₗ adj c' m := by
  rw [leftAdjointδₗ_comp, leftAdjointδₗ_comp]
  refine Eq.trans (congrArg (adj.homEquiv _ _).symm ?_)
    (adj.homEquiv_naturality_left_symm _ _)
  have h := unit_comp_map_leftAdjointδₗ adj c' m
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [μₗ_associativity, ← μₗ_naturality_right, ← actionHomRight_comp_assoc, h,
    tensor_actionHomRight, actionHomRight_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The oplax structure of the left adjoint is compatible with the unit isomorphisms of the
actions. -/
theorem leftAdjointδₗ_unitality_inv (m : M) :
    (λₗ (F.obj m)).inv = F.map (λₗ m).inv ≫ leftAdjointδₗ adj (𝟙_ C) m := by
  refine Eq.trans ?_ (adj.homEquiv_naturality_left_symm _ _)
  rw [(adj.homEquiv _ _).eq_symm_apply, adj.homEquiv_unit]
  have h := actionUnitIso_inv_naturality (C := C) (adj.unit.app m)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [reassoc_of% h, μₗ_unitality_inv]

/-- The left adjoint of a lax module functor is an oplax module functor: it has structure
morphisms `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m`, natural, associative and unital. -/
@[instance_reducible]
def leftAdjointOplaxLeftLinear : F.OplaxLeftLinear C where
  δₗ := leftAdjointδₗ adj
  δₗ_naturality_left := leftAdjointδₗ_naturality_left adj
  δₗ_naturality_right := leftAdjointδₗ_naturality_right adj
  δₗ_associativity := leftAdjointδₗ_associativity adj
  δₗ_unitality_inv := leftAdjointδₗ_unitality_inv adj

end Oplax

section Strong

variable [G.LeftLinear C]

omit adj in
/-- A functor that commutes with the left actions carries the unit `x ⟶ X ⊙ₗ Y ⊙ₗ x` of
the adjunction between the actions of an object `X` and of its right dual `Y` to the unit
at the image of `x`. -/
theorem unit_comp_actionHomRight_μₗ (X Y : C) [ExactPairing X Y] (x : N) :
    ((λₗ (G.obj x)).inv ≫ η_ X Y ⊵ₗ G.obj x ≫ (αₗ X Y (G.obj x)).hom) ≫ X ⊴ₗ μₗ G Y x =
      G.map ((λₗ x).inv ≫ η_ X Y ⊵ₗ x ≫ (αₗ X Y x).hom) ≫ δₗ G X (Y ⊙ₗ x) := by
  rw [← cancel_mono (μₗ G X (Y ⊙ₗ x))]
  simp only [Functor.map_comp, Category.assoc, δₗ_comp_μₗ, Category.comp_id]
  rw [← μₗ_associativity, μₗ_naturality_left_assoc, μₗ_unitality_inv_assoc]

/-- Composition with the oplax structure morphism `F (Y ⊙ₗ m) ⟶ Y ⊙ₗ F m` of the left
adjoint, for an object `Y` with a left dual `X`, is the chain of bijections
`Hom (Y ⊙ₗ F m, y) ≃ Hom (F m, X ⊙ₗ y) ≃ Hom (m, G (X ⊙ₗ y)) ≃ Hom (m, X ⊙ₗ G y) ≃`
`Hom (Y ⊙ₗ m, G y) ≃ Hom (F (Y ⊙ₗ m), y)`. -/
theorem leftAdjointδₗ_comp_eq (X Y : C) [ExactPairing X Y] (m : M) {y : N}
    (g : Y ⊙ₗ F.obj m ⟶ y) :
    leftAdjointδₗ adj Y m ≫ g =
      (adj.homEquiv _ _).symm (((actionLeftAdjunction M X Y).homEquiv _ _).symm
        (adj.homEquiv _ _ ((actionLeftAdjunction N X Y).homEquiv _ _ g) ≫ δₗ G X y)) := by
  rw [leftAdjointδₗ_comp]
  refine congrArg (adj.homEquiv _ _).symm ?_
  refine (Equiv.eq_symm_apply _).2 ?_
  have h3 : adj.unit.app m ≫ (λₗ (G.obj (F.obj m))).inv ≫ η_ X Y ⊵ₗ G.obj (F.obj m) ≫
      (αₗ X Y (G.obj (F.obj m))).hom =
        ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫ X ⊴ₗ Y ⊴ₗ adj.unit.app m :=
    (actionLeftAdjunction M X Y).unit.naturality (adj.unit.app m)
  change ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫
      X ⊴ₗ (Y ⊴ₗ adj.unit.app m ≫ μₗ G Y (F.obj m) ≫ G.map g) =
    (adj.unit.app m ≫ G.map (((λₗ (F.obj m)).inv ≫ η_ X Y ⊵ₗ F.obj m ≫
      (αₗ X Y (F.obj m)).hom) ≫ X ⊴ₗ g)) ≫ δₗ G X y
  have h4 := unit_comp_actionHomRight_μₗ (G := G) X Y (F.obj m)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h3 h4 ⊢
  rw [actionHomRight_comp, actionHomRight_comp, ← Category.assoc, ← h3]
  simp only [Category.assoc] at h4 ⊢
  rw [reassoc_of% h4]
  simp only [Functor.map_comp, Category.assoc]
  rw [δₗ_naturality_right]

/-- The oplax structure morphism `F (Y ⊙ₗ m) ⟶ Y ⊙ₗ F m` of the left adjoint of a functor
that commutes with the left actions is an isomorphism when `Y` has a left dual. -/
theorem isIso_leftAdjointδₗ (X Y : C) [ExactPairing X Y] (m : M) :
    IsIso (leftAdjointδₗ adj Y m) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro y
  let e : (Y ⊙ₗ F.obj m ⟶ y) ≃ (F.obj (Y ⊙ₗ m) ⟶ y) :=
    ((actionLeftAdjunction N X Y).homEquiv (F.obj m) y).trans
      ((adj.homEquiv m (X ⊙ₗ y)).trans
        (((μₗIso G X y).symm.homToEquiv (Z := m)).trans
          (((actionLeftAdjunction M X Y).homEquiv m (G.obj y)).symm.trans
            (adj.homEquiv (Y ⊙ₗ m) y).symm)))
  have he : (fun g : Y ⊙ₗ F.obj m ⟶ y => leftAdjointδₗ adj Y m ≫ g) = e :=
    funext fun g => leftAdjointδₗ_comp_eq adj X Y m g
  rw [he]
  exact e.bijective

/-- Lemma 2.2.13 for left adjoints and left actions: if every object of `C` has a left
dual, then a left adjoint `F` of a functor `G` that commutes with the left actions of `C`
commutes with them as well, by the oplax structure morphisms `leftAdjointδₗ adj c m` and
their inverses. -/
@[instance_reducible]
noncomputable def leftAdjointLeftLinear [LeftRigidCategory C] : F.LeftLinear C :=
  haveI : ∀ (c : C) (m : M), IsIso (leftAdjointδₗ adj c m) := fun c m =>
    isIso_leftAdjointδₗ adj (ᘁc) c m
  { __ := leftAdjointOplaxLeftLinear (C := C) adj
    μₗ := fun c m => inv (leftAdjointδₗ adj c m)
    μₗ_naturality_left := fun f m => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (leftAdjointδₗ_naturality_left adj f m).symm
    μₗ_naturality_right := fun c _ _ f => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (leftAdjointδₗ_naturality_right adj c f).symm
    μₗ_associativity := fun c c' m => by
      rw [IsIso.inv_comp_eq, reassoc_of% leftAdjointδₗ_associativity adj c c' m,
        ← actionHomRight_comp_assoc, IsIso.hom_inv_id, actionHomRight_id, Category.id_comp,
        IsIso.hom_inv_id, Category.comp_id]
    μₗ_unitality := fun m => by
      rw [IsIso.eq_inv_comp, ← cancel_epi (F.map (λₗ m).inv), ← Category.assoc,
        ← leftAdjointδₗ_unitality_inv, Iso.inv_hom_id, ← F.map_comp, Iso.inv_hom_id, F.map_id]
    μₗ_comp_δₗ := fun c m => IsIso.inv_hom_id _
    δₗ_comp_μₗ := fun c m => IsIso.hom_inv_id _ }

end Strong

end TensorCat
