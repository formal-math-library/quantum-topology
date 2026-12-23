/-
The right action on a relative Deligne tensor product of a module category and a bimodule
category.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.Dual.RelativeGeneration
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.RelativeDeligne
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The right action on a relative Deligne tensor product

Let `M` be a right `B`-module category, `N` a `B`–`C`-bimodule category and let
`T : M × N → P` exhibit `P` as the relative Deligne tensor product of `M` and `N` over `B`.
The right action of `C` on `N` induces a right action of `C` on `P`, by the universal
property alone: for every object `c` of `C` the functor `(m, n) ↦ T (m, n ⊙ᵣ c)` is
balanced, hence of the form `R c ∘ T` for a right exact linear endofunctor `R c` of `P`, and
the associator and the unit isomorphism of the action of `C` on `N` induce a monoidal
structure on the functor `c ↦ R c` to the endofunctors of `P`, that is, a right action. This
is the mirror image of `Canon.Lemmas.TensorCat.Dual.CompositeLeftAction`.

* `TensorCat.BalancedFunctor.precompRightAction`,
  `TensorCat.BalancedFunctor.precompRightActionFunctor`: the balanced functors
  `(m, n) ↦ T (m, n ⊙ᵣ c)`, functorially in `c`.
* `TensorCat.RightActionLift C T`: endofunctors `R c` of `P` with isomorphisms
  `R c (T (m, n)) ≅ T (m, n ⊙ᵣ c)`, natural and compatible with the balancing;
  `TensorCat.IsRelativeDeligneProduct.nonempty_rightActionLift`: they exist.
* `TensorCat.RightActionLift.exists_monoidal`: the functor `c ↦ R c` of a lift is monoidal,
  with unit and tensor isomorphisms determined at the objects `T (m, n)`.
* `TensorCat.IsRelativeDeligneProduct.exists_rightAction`: `P` carries a right action of
  `C`, right exact linear in each variable, for which the functors `T (m, -)` are right
  `C`-linear, with lineators natural in `m` and compatible with the balancing.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {B C : Type u} [Category.{v} B] [MonoidalCategory B] [Category.{v} C]
  [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

attribute [local instance] endofunctorMonoidalCategory

namespace BalancedFunctor

/-- The balanced functor `(m, n) ↦ T (m, n ⊙ᵣ c)`, for a balanced functor `T` out of the
product of a right `B`-module category `M` and a `B`–`C`-bimodule category `N` and an object
`c` of `C`: its balancing `T (m ⊙ᵣ β, n ⊙ᵣ c) ≅ T (m, (β ⊙ₗ n) ⊙ᵣ c)` is the balancing of
`T` at `n ⊙ᵣ c` followed by the inverse of the middle associator of `N`. -/
def precompRightAction (T : BalancedFunctor k B M N P)
    (hN : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C N).obj c))
    (c : C) : BalancedFunctor k B M N P where
  functor := T.functor ⋙
    (Functor.whiskeringLeft N N P).obj ((MonoidalRightAction.curriedAction C N).obj c)
  isRightExactBilinear :=
    ⟨fun m => (hN c).comp (T.isRightExactBilinear.1 m),
      fun n => T.isRightExactBilinear.2 (n ⊙ᵣ c)⟩
  balancing m β n := T.balancing m β (n ⊙ᵣ c) ≪≫
    (T.functor.obj m).mapIso (BimoduleCategory.middleAssocIso β n c).symm
  balancing_naturality {m m' β β' n n'} f g h := by
    have h1 := T.balancing_naturality f g (h ⊵ᵣ c)
    have h2 : (g ⊙ₗₘ (h ⊵ᵣ c)) ≫ (BimoduleCategory.middleAssocIso β' n' c).inv =
        (BimoduleCategory.middleAssocIso β n c).inv ≫ ((g ⊙ₗₘ h) ⊵ᵣ c) := by
      have := BimoduleCategory.middleAssocIso_hom_naturality g h (𝟙 c)
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      simpa using this.symm
    have h3 := congrArg (T.functor.obj m').map h2
    simp only [Functor.map_comp] at h3
    change (T.functor.map (f ⊙ᵣₘ g)).app (n ⊙ᵣ c) ≫ (T.functor.obj (m' ⊙ᵣ β')).map (h ⊵ᵣ c) ≫
        (T.balancing m' β' (n' ⊙ᵣ c)).hom ≫
          (T.functor.obj m').map (BimoduleCategory.middleAssocIso β' n' c).inv =
      ((T.balancing m β (n ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv) ≫
        (T.functor.map f).app ((β ⊙ₗ n) ⊙ᵣ c) ≫ (T.functor.obj m').map ((g ⊙ₗₘ h) ⊵ᵣ c)
    rw [reassoc_of% h1, h3]
    simp only [Category.assoc, NatTrans.naturality_assoc]
  pentagon m β β' n := by
    have h1 := T.pentagon m β β' (n ⊙ᵣ c)
    have h2 := T.balancing_naturality_right m β (BimoduleCategory.middleAssocIso β' n c).inv
    have h3 : (αₗ β β' (n ⊙ᵣ c)).hom ≫ β ⊴ₗ (BimoduleCategory.middleAssocIso β' n c).inv ≫
          (BimoduleCategory.middleAssocIso β (β' ⊙ₗ n) c).inv =
        (BimoduleCategory.middleAssocIso (β ⊗ β') n c).inv ≫ (αₗ β β' n).hom ⊵ᵣ c := by
      have := BimoduleCategory.pentagon_left β β' n c
      rw [Iso.eq_inv_comp, ← reassoc_of% this]
      simp
    have h4 := congrArg (T.functor.obj m).map h3
    simp only [Functor.map_comp] at h4
    change (T.functor.map (αᵣ m β β').hom).app (n ⊙ᵣ c) ≫
        ((T.balancing (m ⊙ᵣ β) β' (n ⊙ᵣ c)).hom ≫
          (T.functor.obj (m ⊙ᵣ β)).map (BimoduleCategory.middleAssocIso β' n c).inv) ≫
        (T.balancing m β ((β' ⊙ₗ n) ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (BimoduleCategory.middleAssocIso β (β' ⊙ₗ n) c).inv =
      ((T.balancing m (β ⊗ β') (n ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (BimoduleCategory.middleAssocIso (β ⊗ β') n c).inv) ≫
        (T.functor.obj m).map ((αₗ β β' n).hom ⊵ᵣ c)
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h1, ← h4]
  triangle m n := by
    have h1 := T.triangle m (n ⊙ᵣ c)
    have h2 : (BimoduleCategory.middleAssocIso (𝟙_ B) n c).inv ≫ (λₗ n).hom ⊵ᵣ c =
        (λₗ (n ⊙ᵣ c)).hom := by
      rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
    have h3 := congrArg (T.functor.obj m).map h2
    simp only [Functor.map_comp] at h3
    change ((T.balancing m (𝟙_ B) (n ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (BimoduleCategory.middleAssocIso (𝟙_ B) n c).inv) ≫
        (T.functor.obj m).map ((λₗ n).hom ⊵ᵣ c) = (T.functor.map (ρᵣ m).hom).app (n ⊙ᵣ c)
    rw [Category.assoc, h3, h1]

/-- The balanced functors `(m, n) ↦ T (m, n ⊙ᵣ c)` as a functor of the object `c` of `C`: a
morphism `g : c ⟶ c'` is sent to the balanced transformation with components
`T (m, n ⊴ᵣ g)`. -/
def precompRightActionFunctor (T : BalancedFunctor k B M N P)
    (hN : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C N).obj c)) :
    C ⥤ BalancedFunctor k B M N P where
  obj c := T.precompRightAction hN c
  map {c c'} g :=
    { natTrans := Functor.whiskerLeft T.functor
        ((Functor.whiskeringLeft N N P).map ((MonoidalRightAction.curriedAction C N).map g))
      comm := fun m β n => by
        have h1 := T.balancing_naturality_right m β (n ⊴ᵣ g)
        have h2 : β ⊴ₗ (n ⊴ᵣ g) ≫ (BimoduleCategory.middleAssocIso β n c').inv =
            (BimoduleCategory.middleAssocIso β n c).inv ≫ (β ⊙ₗ n) ⊴ᵣ g := by
          have := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 β) (𝟙 n) g
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          simpa using this.symm
        have h3 := congrArg (T.functor.obj m).map h2
        simp only [Functor.map_comp] at h3
        change ((T.balancing m β (n ⊙ᵣ c)).hom ≫
              (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv) ≫
            (T.functor.obj m).map ((β ⊙ₗ n) ⊴ᵣ g) =
          (T.functor.obj (m ⊙ᵣ β)).map (n ⊴ᵣ g) ≫ (T.balancing m β (n ⊙ᵣ c')).hom ≫
            (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c').inv
        rw [reassoc_of% h1, h3, Category.assoc] }
  map_id c := by
    apply Hom.ext
    ext m n
    change (T.functor.obj m).map (n ⊴ᵣ 𝟙 c) = 𝟙 _
    rw [MonoidalRightAction.actionHomRight_id, CategoryTheory.Functor.map_id]
  map_comp {c c' c''} g g' := by
    apply Hom.ext
    ext m n
    change (T.functor.obj m).map (n ⊴ᵣ (g ≫ g')) =
      (T.functor.obj m).map (n ⊴ᵣ g) ≫ (T.functor.obj m).map (n ⊴ᵣ g')
    rw [MonoidalRightAction.actionHomRight_comp, Functor.map_comp]

end BalancedFunctor

variable (C) in
/-- A lift of the right action of `C` on `N` along a balanced functor `T : M × N → P`: a
family of right exact linear endofunctors `R c` of `P`, functorial in the object `c` of `C`,
with isomorphisms `φ : R c (T (m, n)) ≅ T (m, n ⊙ᵣ c)` that are natural in `m`, `n` and `c`
and compatible with the balancing of `T` and the middle associator of `N`. -/
structure RightActionLift (T : BalancedFunctor k B M N P) where
  /-- The endofunctors `R c` of `P`, as a functor of `c`. -/
  R : C ⥤ P ⥤ P
  /-- The comparison isomorphisms `R c (T (m, n)) ≅ T (m, n ⊙ᵣ c)`. -/
  φ (c : C) (m : M) (n : N) :
    (R.obj c).obj ((T.functor.obj m).obj n) ≅ (T.functor.obj m).obj (n ⊙ᵣ c)
  isRightExactLinear (c : C) : IsRightExactLinear k (R.obj c)
  φ_naturality_left (c : C) {m m' : M} (f : m ⟶ m') (n : N) :
    (R.obj c).map ((T.functor.map f).app n) ≫ (φ c m' n).hom =
      (φ c m n).hom ≫ (T.functor.map f).app (n ⊙ᵣ c)
  φ_naturality_middle (c : C) (m : M) {n n' : N} (g : n ⟶ n') :
    (R.obj c).map ((T.functor.obj m).map g) ≫ (φ c m n').hom =
      (φ c m n).hom ≫ (T.functor.obj m).map (g ⊵ᵣ c)
  φ_naturality_right {c c' : C} (g : c ⟶ c') (m : M) (n : N) :
    (R.map g).app ((T.functor.obj m).obj n) ≫ (φ c' m n).hom =
      (φ c m n).hom ≫ (T.functor.obj m).map (n ⊴ᵣ g)
  φ_balancing (c : C) (m : M) (β : B) (n : N) :
    (R.obj c).map (T.balancing m β n).hom ≫ (φ c m (β ⊙ₗ n)).hom =
      (φ c (m ⊙ᵣ β) n).hom ≫ (T.balancing m β (n ⊙ᵣ c)).hom ≫
        (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv

attribute [reassoc] RightActionLift.φ_naturality_left RightActionLift.φ_naturality_middle
  RightActionLift.φ_naturality_right RightActionLift.φ_balancing

namespace RightActionLift

variable {T : BalancedFunctor k B M N P} (S : RightActionLift C T)

/-- The inverses of the comparison isomorphisms of a lift are natural in `m`. -/
@[reassoc]
theorem φ_inv_naturality_left (c : C) {m m' : M} (f : m ⟶ m') (n : N) :
    (S.φ c m n).inv ≫ (S.R.obj c).map ((T.functor.map f).app n) =
      (T.functor.map f).app (n ⊙ᵣ c) ≫ (S.φ c m' n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, S.φ_naturality_left]

/-- The inverses of the comparison isomorphisms of a lift are natural in `n`. -/
@[reassoc]
theorem φ_inv_naturality_middle (c : C) (m : M) {n n' : N} (g : n ⟶ n') :
    (S.φ c m n).inv ≫ (S.R.obj c).map ((T.functor.obj m).map g) =
      (T.functor.obj m).map (g ⊵ᵣ c) ≫ (S.φ c m n').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, S.φ_naturality_middle]

/-- The inverses of the comparison isomorphisms of a lift are natural in `c`. -/
@[reassoc]
theorem φ_inv_naturality_right {c c' : C} (g : c ⟶ c') (m : M) (n : N) :
    (S.φ c m n).inv ≫ (S.R.map g).app ((T.functor.obj m).obj n) =
      (T.functor.obj m).map (n ⊴ᵣ g) ≫ (S.φ c' m n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, S.φ_naturality_right]

/-- The inverses of the comparison isomorphisms of a lift are compatible with the balancing
of `T` and the middle associator of `N`. -/
@[reassoc]
theorem φ_inv_balancing (c : C) (m : M) (β : B) (n : N) :
    (S.φ c (m ⊙ᵣ β) n).inv ≫ (S.R.obj c).map (T.balancing m β n).hom =
      (T.balancing m β (n ⊙ᵣ c)).hom ≫
        (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
          (S.φ c m (β ⊙ₗ n)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc,
    S.φ_balancing]

/-- The comparison isomorphisms of a lift are natural in `m` and `n` jointly. -/
theorem φ_naturality (c : C) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (S.R.obj c).map ((T.functor.map f).app n ≫ (T.functor.obj m').map g) ≫
        (S.φ c m' n').hom =
      (S.φ c m n).hom ≫ (T.functor.map f).app (n ⊙ᵣ c) ≫ (T.functor.obj m').map (g ⊵ᵣ c) := by
  rw [Functor.map_comp, Category.assoc, S.φ_naturality_middle,
    reassoc_of% S.φ_naturality_left c f n]

/-- The inverses of the comparison isomorphisms of a lift are natural in `m` and `n`
jointly. -/
theorem φ_inv_naturality (c : C) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (S.φ c m n).inv ≫
        (S.R.obj c).map ((T.functor.map f).app n ≫ (T.functor.obj m').map g) =
      (T.functor.map f).app (n ⊙ᵣ c) ≫ (T.functor.obj m').map (g ⊵ᵣ c) ≫
        (S.φ c m' n').inv := by
  rw [Functor.map_comp, S.φ_inv_naturality_left_assoc, S.φ_inv_naturality_middle]

/-- The unit isomorphism of a lift of the right action: `𝟭 ≅ R 𝟙`, determined by its
components at the objects `T (m, n)`, which are given by the unit isomorphism of the action
on `N`. -/
theorem exists_unitIso (hT : IsRelativeDeligneProduct k T) :
    ∃ ε : 𝟭 P ≅ S.R.obj (𝟙_ C), ∀ (m : M) (n : N),
      ε.hom.app ((T.functor.obj m).obj n) =
        (T.functor.obj m).map (ρᵣ[C] n).inv ≫ (S.φ (𝟙_ C) m n).inv := by
  refine hT.exists_iso hT.abelian isRightExactLinear_id (S.isRightExactLinear _)
    (fun m n => (T.functor.obj m).mapIso (ρᵣ n).symm ≪≫ (S.φ (𝟙_ C) m n).symm) ?_ ?_
  · intro m m' n n' f g
    have h1 : (ρᵣ[C] n).inv ≫ g ⊵ᵣ (𝟙_ C) = g ≫ (ρᵣ[C] n').inv :=
      MonoidalRightAction.actionUnitIso_inv_naturality g
    have h2 := congrArg (T.functor.obj m').map h1
    simp only [Functor.map_comp] at h2
    simp only [Functor.id_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Functor.map_comp, S.φ_inv_naturality_left_assoc, S.φ_inv_naturality_middle,
      NatTrans.naturality_assoc, reassoc_of% h2]
  · intro m β n
    have h1 := T.balancing_naturality_right m β (ρᵣ[C] n).inv
    have h2 : β ⊴ₗ (ρᵣ[C] n).inv ≫ (BimoduleCategory.middleAssocIso β n (𝟙_ C)).inv =
        (ρᵣ[C] (β ⊙ₗ n)).inv := by
      rw [Iso.comp_inv_eq, Iso.eq_inv_comp, ← BimoduleCategory.triangle_right β n,
        Category.assoc, MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
    have h3 := congrArg (T.functor.obj m).map h2
    simp only [Functor.map_comp] at h3
    simp only [Functor.id_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      S.φ_inv_balancing, reassoc_of% h1, reassoc_of% h3]

/-- The tensor isomorphisms of a lift of the right action: `R c ⋙ R c' ≅ R (c ⊗ c')`,
determined by their components at the objects `T (m, n)`, which are given by the associator
of the action on `N`. -/
theorem exists_tensorIso (hT : IsRelativeDeligneProduct k T) (c c' : C) :
    ∃ μ : S.R.obj c ⋙ S.R.obj c' ≅ S.R.obj (c ⊗ c'), ∀ (m : M) (n : N),
      μ.hom.app ((T.functor.obj m).obj n) =
        (S.R.obj c').map (S.φ c m n).hom ≫ (S.φ c' m (n ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (αᵣ n c c').inv ≫ (S.φ (c ⊗ c') m n).inv := by
  refine hT.exists_iso hT.abelian ((S.isRightExactLinear c).comp (S.isRightExactLinear c'))
    (S.isRightExactLinear _)
    (fun m n => (S.R.obj c').mapIso (S.φ c m n) ≪≫ S.φ c' m (n ⊙ᵣ c) ≪≫
      (T.functor.obj m).mapIso (αᵣ n c c').symm ≪≫ (S.φ (c ⊗ c') m n).symm) ?_ ?_
  · intro m m' n n' f g
    have e1 := S.φ_naturality c f g
    have e2 := S.φ_naturality c' f (g ⊵ᵣ c)
    have e3 := S.φ_inv_naturality (c ⊗ c') f g
    have e4 : (T.functor.obj m').map ((g ⊵ᵣ c) ⊵ᵣ c') ≫ (T.functor.obj m').map (αᵣ n' c c').inv =
        (T.functor.obj m').map (αᵣ n c c').inv ≫ (T.functor.obj m').map (g ⊵ᵣ (c ⊗ c')) := by
      rw [← Functor.map_comp, ← Functor.map_comp, MonoidalRightAction.actionHomLeft_tensor,
        Iso.inv_hom_id_assoc]
    have e5 := (T.functor.map f).naturality (αᵣ n c c').inv
    dsimp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [← Functor.map_comp_assoc, e1, Functor.map_comp_assoc, reassoc_of% e2, reassoc_of% e4]
    simp only [Category.assoc]
    rw [e3, reassoc_of% e5]
  · intro m β n
    have b1 := S.φ_balancing c m β n
    have b2 := S.φ_naturality_middle c' m (BimoduleCategory.middleAssocIso β n c).inv
    have b3 := S.φ_balancing c' m β (n ⊙ᵣ c)
    have b4 := S.φ_inv_balancing (c ⊗ c') m β n
    have b5 := T.balancing_naturality_right m β (αᵣ n c c').inv
    have b6 : (BimoduleCategory.middleAssocIso β (n ⊙ᵣ c) c').inv ≫
          (BimoduleCategory.middleAssocIso β n c).inv ⊵ᵣ c' ≫ (αᵣ (β ⊙ₗ n) c c').inv =
        β ⊴ₗ (αᵣ n c c').inv ≫ (BimoduleCategory.middleAssocIso β n (c ⊗ c')).inv := by
      have := BimoduleCategory.pentagon_right β n c c'
      rw [← cancel_epi ((BimoduleCategory.middleAssocIso β n (c ⊗ c')).hom ≫
        β ⊴ₗ (αᵣ n c c').hom)]
      conv_lhs => rw [this]
      simp
    have b7 := congrArg (T.functor.obj m).map b6
    simp only [Functor.map_comp] at b7
    dsimp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [← Functor.map_comp_assoc, b1, Functor.map_comp_assoc, Functor.map_comp_assoc,
      reassoc_of% b2, reassoc_of% b3, reassoc_of% b7]
    simp only [Category.assoc]
    rw [b4, reassoc_of% b5]

/-- The functor `c ↦ R c` of a lift of the right action along a relative Deligne tensor
product is monoidal, from `C` to the endofunctors of `P` with composition as tensor product:
its unit and tensor isomorphisms are those of `exists_unitIso` and `exists_tensorIso`, and
the laws hold because they hold at the objects `T (m, n)`, where they are the laws of the
action of `C` on `N`. -/
theorem exists_monoidal (hT : IsRelativeDeligneProduct k T) :
    ∃ _ : S.R.Monoidal,
      (∀ (m : M) (n : N), (Functor.LaxMonoidal.ε S.R).app ((T.functor.obj m).obj n) =
          (T.functor.obj m).map (ρᵣ[C] n).inv ≫ (S.φ (𝟙_ C) m n).inv) ∧
      ∀ (c c' : C) (m : M) (n : N),
        (Functor.LaxMonoidal.μ S.R c c').app ((T.functor.obj m).obj n) =
          (S.R.obj c').map (S.φ c m n).hom ≫ (S.φ c' m (n ⊙ᵣ c)).hom ≫
            (T.functor.obj m).map (αᵣ n c c').inv ≫ (S.φ (c ⊗ c') m n).inv := by
  obtain ⟨ε, hε⟩ := S.exists_unitIso hT
  choose μ hμ using S.exists_tensorIso hT
  have hR := S.isRightExactLinear
  have ext : ∀ {H H' : P ⥤ P}, IsRightExactLinear k H → IsRightExactLinear k H' →
      ∀ {γ γ' : H ⟶ H'}, (∀ (m : M) (n : N),
        γ.app ((T.functor.obj m).obj n) = γ'.app ((T.functor.obj m).obj n)) → γ = γ' :=
    fun hH hH' _ _ h => hT.natTrans_ext hT.abelian hH hH' h
  let core : S.R.CoreMonoidal :=
    { εIso := ε
      μIso := μ
      μIso_hom_natural_left := fun {c₁ c₂} f c' => by
        refine ext ((hR c₁).comp (hR c')) (hR _) fun m n => ?_
        have a1 := S.φ_naturality_right f m n
        have a2 := S.φ_naturality_middle c' m (n ⊴ᵣ f)
        have a3 := S.φ_inv_naturality_right (f ▷ c') m n
        have a4 : (T.functor.obj m).map ((n ⊴ᵣ f) ⊵ᵣ c') ≫ (T.functor.obj m).map (αᵣ n c₂ c').inv =
            (T.functor.obj m).map (αᵣ n c₁ c').inv ≫ (T.functor.obj m).map (n ⊴ᵣ (f ▷ c')) := by
          rw [← Functor.map_comp, ← Functor.map_comp,
            MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
        simp only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerRight_app, hμ]
        rw [← Functor.map_comp_assoc, a1, Functor.map_comp_assoc, reassoc_of% a2,
          reassoc_of% a4]
        simp only [Category.assoc]
        rw [a3]
      μIso_hom_natural_right := fun {c₁ c₂} c' f => by
        refine ext ((hR c').comp (hR c₁)) (hR _) fun m n => ?_
        have r1 := (S.R.map f).naturality (S.φ c' m n).hom
        have r2 := S.φ_naturality_right f m (n ⊙ᵣ c')
        have r3 := S.φ_inv_naturality_right (c' ◁ f) m n
        have r4 : (T.functor.obj m).map ((n ⊙ᵣ c') ⊴ᵣ f) ≫
              (T.functor.obj m).map (αᵣ n c' c₂).inv =
            (T.functor.obj m).map (αᵣ n c' c₁).inv ≫ (T.functor.obj m).map (n ⊴ᵣ (c' ◁ f)) := by
          rw [← Functor.map_comp, ← Functor.map_comp,
            MonoidalRightAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
        simp only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app, hμ]
        rw [← reassoc_of% r1, reassoc_of% r2, reassoc_of% r4]
        simp only [Category.assoc]
        rw [r3]
      associativity := fun c₁ c₂ c₃ => by
        refine ext (((hR c₁).comp (hR c₂)).comp (hR c₃)) (hR _) fun m n => ?_
        have s1 := (μ c₂ c₃).hom.naturality (S.φ c₁ m n).hom
        have s2 := S.φ_naturality_middle c₃ m (αᵣ n c₁ c₂).inv
        have s3 := S.φ_inv_naturality_right (α_ c₁ c₂ c₃).hom m n
        have s4 : (αᵣ n c₁ c₂).inv ⊵ᵣ c₃ ≫ (αᵣ n (c₁ ⊗ c₂) c₃).inv ≫ n ⊴ᵣ (α_ c₁ c₂ c₃).hom =
            (αᵣ (n ⊙ᵣ c₁) c₂ c₃).inv ≫ (αᵣ n c₁ (c₂ ⊗ c₃)).inv := by
          have := MonoidalRightAction.actionHom_associator c₁ c₂ c₃ n
          rw [← cancel_mono (αᵣ n c₁ (c₂ ⊗ c₃)).hom, ← cancel_mono (αᵣ (n ⊙ᵣ c₁) c₂ c₃).hom]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [this, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft]
        have s5 := congrArg (T.functor.obj m).map s4
        simp only [Functor.map_comp] at s5
        rw [hμ c₂ c₃ m (n ⊙ᵣ c₁)] at s1
        simp only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerRight_app,
          endofunctorMonoidalCategory_whiskerLeft_app,
          endofunctorMonoidalCategory_associator_hom_app, hμ]
        rw [← reassoc_of% s1]
        simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc,
          Iso.inv_hom_id_assoc]
        rw [reassoc_of% s2, s3, reassoc_of% s5]
        exact (Category.id_comp _).symm
      left_unitality := fun c => by
        refine ext (isRightExactLinear_id.comp (hR c)) (hR _) fun m n => ?_
        have u1 := S.φ_naturality_middle c m (ρᵣ[C] n).inv
        have u2 := S.φ_inv_naturality_right (λ_ c).hom m n
        have u3 : (ρᵣ[C] n).inv ⊵ᵣ c ≫ (αᵣ n (𝟙_ C) c).inv ≫ n ⊴ᵣ (λ_ c).hom = 𝟙 _ := by
          rw [MonoidalRightAction.actionHom_leftUnitor, Iso.inv_hom_id_assoc,
            MonoidalRightAction.inv_hom_actionHomLeft]
        have u4 := congrArg (T.functor.obj m).map u3
        simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at u4
        simp only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerRight_app,
          endofunctorMonoidalCategory_leftUnitor_hom_app, hμ, hε]
        simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
        rw [reassoc_of% u1, u2, reassoc_of% u4, Iso.hom_inv_id]
        rfl
      right_unitality := fun c => by
        refine ext ((hR c).comp isRightExactLinear_id) (hR _) fun m n => ?_
        have v1 := ε.hom.naturality (S.φ c m n).hom
        have v2 := S.φ_inv_naturality_right (ρ_ c).hom m n
        have v3 : (ρᵣ[C] (n ⊙ᵣ c)).inv ≫ (αᵣ n c (𝟙_ C)).inv ≫ n ⊴ᵣ (ρ_ c).hom = 𝟙 _ := by
          rw [MonoidalRightAction.actionHom_rightUnitor, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
        have v4 := congrArg (T.functor.obj m).map v3
        simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at v4
        rw [hε m (n ⊙ᵣ c)] at v1
        simp only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app,
          endofunctorMonoidalCategory_rightUnitor_hom_app, hμ, Category.assoc]
        rw [← reassoc_of% v1]
        simp only [Iso.inv_hom_id_assoc]
        rw [v2, reassoc_of% v4, Iso.hom_inv_id]
        rfl }
  exact ⟨core.toMonoidal, hε, hμ⟩

end RightActionLift

namespace IsRelativeDeligneProduct

/-- Let `T : M × N → P` be a relative Deligne tensor product over `B` of a right `B`-module
category `M` and a `B`–`C`-bimodule category `N`. The balanced functors
`(m, n) ↦ T (m, n ⊙ᵣ c)` are induced by right exact linear endofunctors `R c` of `P`,
functorial in `c`: the right action of `C` on `N` lifts along `T`. -/
theorem nonempty_rightActionLift {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T)
    (hN : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C N).obj c)) :
    Nonempty (RightActionLift C T) := by
  obtain ⟨ab, hab⟩ := hT.abelian
  subst hab
  have hE := hT.isEquivalence P
  let E := T.postcompFunctor P
  let 𝒯 := T.precompRightActionFunctor hN
  let ℛ : C ⥤ (rightExactLinear k P P).FullSubcategory := 𝒯 ⋙ E.inv
  let ψ : ℛ ⋙ E ≅ 𝒯 := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft 𝒯 E.asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  exact ⟨{
    R := ℛ ⋙ (rightExactLinear k P P).ι
    φ := fun c m n => ((BalancedFunctor.functorIso (ψ.app c)).app m).app n
    isRightExactLinear := fun c => (ℛ.obj c).property
    φ_naturality_left := fun c {m m'} f n =>
      congrArg (fun t => t.app n) ((ψ.hom.app c).natTrans.naturality f)
    φ_naturality_middle := fun c m {n n'} g => ((ψ.hom.app c).natTrans.app m).naturality g
    φ_naturality_right := fun {c c'} g m n =>
      congrArg (fun t : (ℛ ⋙ E).obj c ⟶ 𝒯.obj c' => (t.natTrans.app m).app n)
        (ψ.hom.naturality g)
    φ_balancing := fun c m β n => (ψ.hom.app c).comm m β n }⟩

variable [Preadditive C] [Linear k C]

/-- Let `T : M × N → P` exhibit `P` as a relative Deligne tensor product over `B` of a right
`B`-module category `M` and a `B`–`C`-bimodule category `N`, every object of `P` being a
quotient of an object `T (m, n)`. If the right action of `C` on `N` is right exact and
linear in each variable, then `P` carries a right action of `C`, right exact and linear in
each variable, and the functors `T (m, -)` carry right `C`-linear structures, such that the
lineators `T (m, n ⊙ᵣ c) ⟶ T (m, n) ⊙ᵣ c` are natural in `m` and compatible with the
balancing of `T` and the middle associator of `N`. -/
theorem exists_rightAction {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T)
    (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π)
    (hC : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›)
    (hN : IsRightExactBilinear k (MonoidalRightAction.curriedAction C N)) :
    ∃ (_ : MonoidalRightAction C P) (_ : ∀ m : M, Functor.RightLinear (T.functor.obj m) C),
      IsRightExactBilinear k (MonoidalRightAction.curriedAction C P) ∧
      (∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
        (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
          δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c) ∧
      ∀ (m : M) (β : B) (n : N) (c : C),
        (T.balancing m β (n ⊙ᵣ c)).hom ≫
            (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
              δᵣ (T.functor.obj m) (β ⊙ₗ n) c =
          δᵣ (T.functor.obj (m ⊙ᵣ β)) n c ≫ (T.balancing m β n).hom ⊵ᵣ c := by
  obtain ⟨S⟩ := hT.nonempty_rightActionLift (C := C) hN.1
  obtain ⟨mon, hε, hμ⟩ := S.exists_monoidal hT
  let act : MonoidalRightAction C P :=
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor S.R
  have hα : ∀ (m : M) (n : N) (c c' : C), (αᵣ ((T.functor.obj m).obj n) c c').hom =
      (S.φ (c ⊗ c') m n).hom ≫ (T.functor.obj m).map (αᵣ n c c').hom ≫
        (S.φ c' m (n ⊙ᵣ c)).inv ≫ (S.R.obj c').map (S.φ c m n).inv := by
    intro m n c c'
    change (Functor.Monoidal.μIso S.R c c').inv.app _ = _
    rw [← cancel_epi ((Functor.Monoidal.μIso S.R c c').hom.app _), Iso.hom_inv_id_app]
    change _ = (Functor.LaxMonoidal.μ S.R c c').app _ ≫ _
    rw [hμ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Iso.map_hom_inv_id]
    rfl
  have hρ : ∀ (m : M) (n : N), (ρᵣ[C] ((T.functor.obj m).obj n)).hom =
      (S.φ (𝟙_ C) m n).hom ≫ (T.functor.obj m).map (ρᵣ[C] n).hom := by
    intro m n
    change (Functor.Monoidal.εIso S.R).inv.app _ = _
    rw [← cancel_epi ((Functor.Monoidal.εIso S.R).hom.app _), Iso.hom_inv_id_app]
    change _ = (Functor.LaxMonoidal.ε S.R).app _ ≫ _
    rw [hε]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id]
    rfl
  let lin : ∀ m : M, Functor.RightLinear (T.functor.obj m) C := fun m =>
    rightLinearOfLineator (T.functor.obj m) (fun n c => (S.φ c m n).symm)
      (fun n {c c'} f => (S.φ_inv_naturality_right f m n).symm)
      (fun {n n'} g c => (S.φ_inv_naturality_middle c m g).symm)
      (fun n c c' => by
        rw [hα]
        simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]
        rfl)
      (fun n => by
        rw [hρ]
        simp only [Iso.symm_hom, Iso.inv_hom_id_assoc])
  refine ⟨act, lin, ⟨fun c => S.isRightExactLinear c, fun p => ?_⟩,
    fun {m m'} f n c => (S.φ_inv_naturality_left c f n).symm,
    fun m β n c => (S.φ_inv_balancing c m β n).symm⟩
  refine hT.isRightExactLinear_flip_obj hgen hC hT.abelian S.R S.isRightExactLinear
    (fun m n => ?_) p
  exact IsRightExactLinear.of_iso
    (NatIso.ofComponents (fun c => (S.φ c m n).symm)
      (fun {c c'} f => (S.φ_inv_naturality_right f m n).symm))
    ((hN.2 n).comp (T.isRightExactBilinear.1 m))

end IsRelativeDeligneProduct

end TensorCat
