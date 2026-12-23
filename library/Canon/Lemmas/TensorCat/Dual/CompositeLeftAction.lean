/-
The left action on a relative Deligne tensor product of a bimodule category and a module
category.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.RelativeGeneration
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.RelativeDeligne

/-!
# The left action on a relative Deligne tensor product

Let `M` be an `A`–`B`-bimodule category, `N` a left `B`-module category and let
`T : M × N → P` exhibit `P` as the relative Deligne tensor product of `M` and `N` over `B`.
The left action of `A` on `M` induces a left action of `A` on `P`, by the universal property
alone: for every object `a` of `A` the functor `(m, n) ↦ T (a ⊙ₗ m, n)` is balanced, hence
of the form `L a ∘ T` for a right exact linear endofunctor `L a` of `P`, and the associator
and the unit isomorphism of the action of `A` on `M` induce those of `a ↦ L a`.

* `TensorCat.BalancedFunctor.precompLeftAction`,
  `TensorCat.BalancedFunctor.precompLeftActionFunctor`: the balanced functors
  `(m, n) ↦ T (a ⊙ₗ m, n)`, functorially in `a`.
* `TensorCat.leftActionOfFunctor`: a left action from a functor `L : A ⥤ P ⥤ P` with
  coherent isomorphisms `L (a ⊗ a') ≅ L a ∘ L a'` and `L 𝟙 ≅ 𝟭`.
* `TensorCat.LeftActionLift A T`: endofunctors `L a` of `P` with isomorphisms
  `L a (T (m, n)) ≅ T (a ⊙ₗ m, n)`, natural and compatible with the balancing;
  `TensorCat.IsRelativeDeligneProduct.nonempty_leftActionLift`: they exist.
* `TensorCat.LeftActionLift.leftAction`: the action of `A` on `P` that a lift defines.
* `TensorCat.IsRelativeDeligneProduct.exists_leftAction`: `P` carries a left action of `A`,
  right exact linear in each variable, for which the functors `T (-, n)` are left
  `A`-linear, with lineators natural in `n` and compatible with the balancing.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

namespace BalancedFunctor

variable [MonoidalLeftAction A M] [BimoduleCategory A B M]

/-- The balanced functor `(m, n) ↦ T (a ⊙ₗ m, n)`, for a balanced functor `T` out of the
product of an `A`–`B`-bimodule category `M` and a left `B`-module category `N` and an object
`a` of `A`: its balancing is the inverse of the middle associator of `M` followed by the
balancing of `T` at `a ⊙ₗ m`. -/
def precompLeftAction (T : BalancedFunctor k B M N P)
    (hM : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A M).obj a)) (a : A) :
    BalancedFunctor k B M N P where
  functor := (MonoidalLeftAction.curriedAction A M).obj a ⋙ T.functor
  isRightExactBilinear :=
    ⟨fun m => T.isRightExactBilinear.1 (a ⊙ₗ m),
      fun n => (hM a).comp (T.isRightExactBilinear.2 n)⟩
  balancing m β n :=
    (T.functor.mapIso (BimoduleCategory.middleAssocIso a m β).symm).app n ≪≫
      T.balancing (a ⊙ₗ m) β n
  balancing_naturality {m m' β β' n n'} f g h := by
    change (T.functor.map (a ⊴ₗ (f ⊙ᵣₘ g))).app n ≫ (T.functor.obj (a ⊙ₗ (m' ⊙ᵣ β'))).map h ≫
        (T.functor.map (BimoduleCategory.middleAssocIso a m' β').inv).app n' ≫
          (T.balancing (a ⊙ₗ m') β' n').hom =
      ((T.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n ≫
          (T.balancing (a ⊙ₗ m) β n).hom) ≫
        (T.functor.map (a ⊴ₗ f)).app (β ⊙ₗ n) ≫ (T.functor.obj (a ⊙ₗ m')).map (g ⊙ₗₘ h)
    have h1 : a ⊴ₗ (f ⊙ᵣₘ g) ≫ (BimoduleCategory.middleAssocIso a m' β').inv =
        (BimoduleCategory.middleAssocIso a m β).inv ≫ ((a ⊴ₗ f) ⊙ᵣₘ g) := by
      have h2 := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) f g
      rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom] at h2
      rw [Iso.eq_inv_comp, ← Category.assoc, ← h2, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [Category.assoc, ← T.balancing_naturality (a ⊴ₗ f) g h,
      (T.functor.map (BimoduleCategory.middleAssocIso a m' β').inv).naturality_assoc h,
      ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, h1,
      CategoryTheory.Functor.map_comp, NatTrans.comp_app_assoc]
  pentagon m β β' n := by
    change (T.functor.map (a ⊴ₗ (αᵣ m β β').hom)).app n ≫
        ((T.functor.map (BimoduleCategory.middleAssocIso a (m ⊙ᵣ β) β').inv).app n ≫
          (T.balancing (a ⊙ₗ (m ⊙ᵣ β)) β' n).hom) ≫
        (T.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app (β' ⊙ₗ n) ≫
          (T.balancing (a ⊙ₗ m) β (β' ⊙ₗ n)).hom =
      ((T.functor.map (BimoduleCategory.middleAssocIso a m (β ⊗ β')).inv).app n ≫
          (T.balancing (a ⊙ₗ m) (β ⊗ β') n).hom) ≫
        (T.functor.obj (a ⊙ₗ m)).map (αₗ β β' n).hom
    have h1 := T.balancing_naturality (BimoduleCategory.middleAssocIso a m β).inv (𝟙 β') (𝟙 n)
    rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp, MonoidalRightAction.actionHom_id] at h1
    have h2 : a ⊴ₗ (αᵣ m β β').hom ≫ (BimoduleCategory.middleAssocIso a (m ⊙ᵣ β) β').inv ≫
        (BimoduleCategory.middleAssocIso a m β).inv ⊵ᵣ β' =
        (BimoduleCategory.middleAssocIso a m (β ⊗ β')).inv ≫ (αᵣ (a ⊙ₗ m) β β').hom := by
      have h3 := BimoduleCategory.pentagon_right a m β β'
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, h3]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    simp only [Category.assoc]
    rw [← T.pentagon (a ⊙ₗ m) β β' n, ← reassoc_of% h1, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Category.assoc,
      h2]
  triangle m n := by
    change ((T.functor.map (BimoduleCategory.middleAssocIso a m (𝟙_ B)).inv).app n ≫
        (T.balancing (a ⊙ₗ m) (𝟙_ B) n).hom) ≫ (T.functor.obj (a ⊙ₗ m)).map (λₗ n).hom =
      (T.functor.map (a ⊴ₗ (ρᵣ m).hom)).app n
    rw [Category.assoc, T.triangle, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
      ← BimoduleCategory.triangle_right a m, Iso.inv_hom_id_assoc]

/-- The balanced functors `(m, n) ↦ T (a ⊙ₗ m, n)` as a functor of the object `a` of `A`. -/
def precompLeftActionFunctor (T : BalancedFunctor k B M N P)
    (hM : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A M).obj a)) :
    A ⥤ BalancedFunctor k B M N P where
  obj a := T.precompLeftAction hM a
  map {a a'} f :=
    { natTrans := Functor.whiskerRight ((MonoidalLeftAction.curriedAction A M).map f) T.functor
      comm := fun m β n => by
        change ((T.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n ≫
            (T.balancing (a ⊙ₗ m) β n).hom) ≫ (T.functor.map (f ⊵ₗ m)).app (β ⊙ₗ n) =
          (T.functor.map (f ⊵ₗ (m ⊙ᵣ β))).app n ≫
            (T.functor.map (BimoduleCategory.middleAssocIso a' m β).inv).app n ≫
              (T.balancing (a' ⊙ₗ m) β n).hom
        have h1 := T.balancing_naturality (f ⊵ₗ m) (𝟙 β) (𝟙 n)
        rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
          Category.id_comp, MonoidalRightAction.actionHom_id] at h1
        have h2 : (BimoduleCategory.middleAssocIso a m β).inv ≫ (f ⊵ₗ m) ⊵ᵣ β =
            f ⊵ₗ (m ⊙ᵣ β) ≫ (BimoduleCategory.middleAssocIso a' m β).inv := by
          have h3 := BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 β)
          rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
            MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
            MonoidalLeftAction.actionHom_id] at h3
          rw [Iso.inv_comp_eq, ← Category.assoc, ← h3, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        rw [Category.assoc, ← h1, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
          ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h2] }
  map_id a := by
    apply Hom.ext
    ext m n
    change (T.functor.map (𝟙 a ⊵ₗ m)).app n = 𝟙 _
    rw [MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id]
    rfl
  map_comp {a a' a''} f g := by
    apply Hom.ext
    ext m n
    change (T.functor.map ((f ≫ g) ⊵ₗ m)).app n =
      (T.functor.map (f ⊵ₗ m)).app n ≫ (T.functor.map (g ⊵ₗ m)).app n
    rw [MonoidalLeftAction.comp_actionHomLeft, CategoryTheory.Functor.map_comp]
    rfl

end BalancedFunctor

/-- A left action of a monoidal category `A` on a category `P` from a functor
`L : A ⥤ P ⥤ P` with natural isomorphisms `L (a ⊗ a') ≅ L a ∘ L a'` and `L 𝟙 ≅ 𝟭`, natural
in `a` and in `a'`, that satisfy the pentagon and the two triangles: `a ⊙ₗ p = L a p`. -/
@[reducible]
def leftActionOfFunctor (L : A ⥤ P ⥤ P) (α : ∀ a a' : A, L.obj (a ⊗ a') ≅ L.obj a' ⋙ L.obj a)
    (υ : L.obj (𝟙_ A) ≅ 𝟭 P)
    (naturality_left : ∀ {a b : A} (f : a ⟶ b) (a' : A) (p : P),
      (L.map (f ▷ a')).app p ≫ (α b a').hom.app p =
        (α a a').hom.app p ≫ (L.map f).app ((L.obj a').obj p))
    (naturality_right : ∀ (a : A) {a' b' : A} (g : a' ⟶ b') (p : P),
      (L.map (a ◁ g)).app p ≫ (α a b').hom.app p =
        (α a a').hom.app p ≫ (L.obj a).map ((L.map g).app p))
    (pentagon : ∀ (a₁ a₂ a₃ : A) (p : P),
      (L.map (α_ a₁ a₂ a₃).hom).app p ≫ (α a₁ (a₂ ⊗ a₃)).hom.app p ≫
          (L.obj a₁).map ((α a₂ a₃).hom.app p) =
        (α (a₁ ⊗ a₂) a₃).hom.app p ≫ (α a₁ a₂).hom.app ((L.obj a₃).obj p))
    (triangle_left : ∀ (a : A) (p : P),
      (L.map (λ_ a).hom).app p = (α (𝟙_ A) a).hom.app p ≫ υ.hom.app ((L.obj a).obj p))
    (triangle_right : ∀ (a : A) (p : P),
      (L.map (ρ_ a).hom).app p = (α a (𝟙_ A)).hom.app p ≫ (L.obj a).map (υ.hom.app p)) :
    MonoidalLeftAction A P where
  actionObj a p := (L.obj a).obj p
  actionHomLeft f p := (L.map f).app p
  actionHomRight a _ _ f := (L.obj a).map f
  actionAssocIso a a' p := (α a a').app p
  actionUnitIso p := υ.app p
  actionHom_def f g := rfl
  actionHomRight_id a p := (L.obj a).map_id p
  id_actionHomLeft a p := by
    rw [L.map_id]
    rfl
  actionHom_comp {c c' c'' d d' d''} f₁ f₂ g₁ g₂ := by
    rw [L.map_comp, NatTrans.comp_app, (L.obj c'').map_comp, Category.assoc, Category.assoc,
      (L.map f₂).naturality_assoc]
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄ d₁ d₂} f g h := by
    change ((L.map (f ⊗ₘ g)).app d₁ ≫ (L.obj (c₂ ⊗ c₄)).map h) ≫ (α c₂ c₄).hom.app d₂ =
      (α c₁ c₃).hom.app d₁ ≫ (L.map f).app ((L.obj c₃).obj d₁) ≫
        (L.obj c₂).map ((L.map g).app d₁ ≫ (L.obj c₄).map h)
    have h1 := (α c₂ c₄).hom.naturality h
    rw [Functor.comp_map] at h1
    rw [Category.assoc, h1, tensorHom_def, L.map_comp, NatTrans.comp_app, Category.assoc,
      reassoc_of% naturality_right c₂ g d₁, reassoc_of% naturality_left f c₃ d₁,
      (L.obj c₂).map_comp]
  actionUnitIso_hom_naturality {d d'} f := (υ.hom.naturality f).symm
  whiskerLeft_actionHomLeft c {c' c''} f d := by
    change (L.map (c ◁ f)).app d =
      (α c c').hom.app d ≫ (L.obj c).map ((L.map f).app d) ≫ (α c c'').inv.app d
    rw [← Category.assoc, ← naturality_right, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  whiskerRight_actionHomLeft {c c'} c'' f d := by
    change (L.map (f ▷ c'')).app d =
      (α c c'').hom.app d ≫ (L.map f).app ((L.obj c'').obj d) ≫ (α c' c'').inv.app d
    rw [← Category.assoc, ← naturality_left, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  associator_actionHom := pentagon
  leftUnitor_actionHom := triangle_left
  rightUnitor_actionHom := triangle_right

variable (A) in
/-- A lift of the left action of `A` on `M` along a balanced functor `T : M × N → P`: a
family of right exact linear endofunctors `L a` of `P`, functorial in the object `a` of `A`,
with isomorphisms `φ : L a (T (m, n)) ≅ T (a ⊙ₗ m, n)` that are natural in `a`, `m` and `n`
and compatible with the balancing of `T` and the middle associator of `M`. -/
structure LeftActionLift [MonoidalLeftAction A M] [BimoduleCategory A B M]
    (T : BalancedFunctor k B M N P) where
  /-- The endofunctors `L a` of `P`, as a functor of `a`. -/
  L : A ⥤ P ⥤ P
  /-- The comparison isomorphisms `L a (T (m, n)) ≅ T (a ⊙ₗ m, n)`. -/
  φ (a : A) (m : M) (n : N) :
    (L.obj a).obj ((T.functor.obj m).obj n) ≅ (T.functor.obj (a ⊙ₗ m)).obj n
  isRightExactLinear (a : A) : IsRightExactLinear k (L.obj a)
  φ_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (n : N) :
    (L.map f).app ((T.functor.obj m).obj n) ≫ (φ a' m n).hom =
      (φ a m n).hom ≫ (T.functor.map (f ⊵ₗ m)).app n
  φ_naturality_middle (a : A) {m m' : M} (f : m ⟶ m') (n : N) :
    (L.obj a).map ((T.functor.map f).app n) ≫ (φ a m' n).hom =
      (φ a m n).hom ≫ (T.functor.map (a ⊴ₗ f)).app n
  φ_naturality_right (a : A) (m : M) {n n' : N} (g : n ⟶ n') :
    (L.obj a).map ((T.functor.obj m).map g) ≫ (φ a m n').hom =
      (φ a m n).hom ≫ (T.functor.obj (a ⊙ₗ m)).map g
  φ_balancing (a : A) (m : M) (β : B) (n : N) :
    (L.obj a).map (T.balancing m β n).hom ≫ (φ a m (β ⊙ₗ n)).hom =
      (φ a (m ⊙ᵣ β) n).hom ≫
        (T.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n ≫
          (T.balancing (a ⊙ₗ m) β n).hom

attribute [reassoc] LeftActionLift.φ_naturality_left LeftActionLift.φ_naturality_middle
  LeftActionLift.φ_naturality_right LeftActionLift.φ_balancing

/-- Two right exact linear functors `H`, `H'` out of a relative Deligne tensor product are
isomorphic as soon as their values at the objects `m ⊠ n` are isomorphic, naturally in `m`
and in `n` separately and compatibly with the balancing. -/
theorem IsRelativeDeligneProduct.exists_iso_of_naturality {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T) {L : Type u} [Category.{v} L] [Preadditive L]
    [Linear k L] (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((T.functor.obj m).obj n) ≅ H'.obj ((T.functor.obj m).obj n))
    (hθ₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((T.functor.map f).app n) ≫ (θ m' n).hom =
        (θ m n).hom ≫ H'.map ((T.functor.map f).app n))
    (hθ₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((T.functor.obj m).map g) ≫ (θ m n').hom =
        (θ m n).hom ≫ H'.map ((T.functor.obj m).map g))
    (hbal : ∀ (m : M) (β : B) (n : N),
      H.map (T.balancing m β n).hom ≫ (θ m (β ⊙ₗ n)).hom =
        (θ (m ⊙ᵣ β) n).hom ≫ H'.map (T.balancing m β n).hom) :
    ∃ φ : H ≅ H', ∀ (m : M) (n : N), φ.hom.app ((T.functor.obj m).obj n) = (θ m n).hom :=
  hT.exists_iso hL hH hH' θ (fun {m m' n n'} f g => by
    rw [H.map_comp, H'.map_comp, Category.assoc, hθ₂, ← Category.assoc, hθ₁, Category.assoc])
    hbal

namespace LeftActionLift

variable [MonoidalLeftAction A M] [BimoduleCategory A B M] {T : BalancedFunctor k B M N P}
  (S : LeftActionLift A T)

/-- The inverses of the comparison isomorphisms of a lift are natural in `a`. -/
@[reassoc]
theorem φ_inv_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (n : N) :
    (T.functor.map (f ⊵ₗ m)).app n ≫ (S.φ a' m n).inv =
      (S.φ a m n).inv ≫ (S.L.map f).app ((T.functor.obj m).obj n) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.φ_naturality_left]

/-- The inverses of the comparison isomorphisms of a lift are natural in `m`. -/
@[reassoc]
theorem φ_inv_naturality_middle (a : A) {m m' : M} (f : m ⟶ m') (n : N) :
    (T.functor.map (a ⊴ₗ f)).app n ≫ (S.φ a m' n).inv =
      (S.φ a m n).inv ≫ (S.L.obj a).map ((T.functor.map f).app n) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.φ_naturality_middle]

/-- The inverses of the comparison isomorphisms of a lift are natural in `n`. -/
@[reassoc]
theorem φ_inv_naturality_right (a : A) (m : M) {n n' : N} (g : n ⟶ n') :
    (T.functor.obj (a ⊙ₗ m)).map g ≫ (S.φ a m n').inv =
      (S.φ a m n).inv ≫ (S.L.obj a).map ((T.functor.obj m).map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.φ_naturality_right]

/-- The inverses of the comparison isomorphisms of a lift are compatible with the balancing
of `T` and the middle associator of `M`. -/
@[reassoc]
theorem φ_inv_balancing (a : A) (m : M) (β : B) (n : N) :
    (T.balancing (a ⊙ₗ m) β n).hom ≫ (S.φ a m (β ⊙ₗ n)).inv =
      (T.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
        (S.φ a (m ⊙ᵣ β) n).inv ≫ (S.L.obj a).map (T.balancing m β n).hom := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, S.φ_balancing, Iso.inv_hom_id_assoc,
    ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The associator of the lifted action: `L (a ⊗ a') ≅ L a ∘ L a'`, determined by its
components at the objects `T (m, n)`. -/
theorem exists_assocIso (hT : IsRelativeDeligneProduct k T) (a a' : A) :
    ∃ e : S.L.obj (a ⊗ a') ≅ S.L.obj a' ⋙ S.L.obj a, ∀ (m : M) (n : N),
      e.hom.app ((T.functor.obj m).obj n) =
        (S.φ (a ⊗ a') m n).hom ≫ (T.functor.map (αₗ a a' m).hom).app n ≫
          (S.φ a (a' ⊙ₗ m) n).inv ≫ (S.L.obj a).map (S.φ a' m n).inv := by
  refine hT.exists_iso_of_naturality hT.abelian (S.isRightExactLinear _)
    ((S.isRightExactLinear a').comp (S.isRightExactLinear a))
    (fun m n => S.φ (a ⊗ a') m n ≪≫ (T.functor.mapIso (αₗ a a' m)).app n ≪≫
      (S.φ a (a' ⊙ₗ m) n).symm ≪≫ (S.L.obj a).mapIso (S.φ a' m n).symm) ?_ ?_ ?_
  · intro m m' f n
    change (S.L.obj (a ⊗ a')).map ((T.functor.map f).app n) ≫ (S.φ (a ⊗ a') m' n).hom ≫
        (T.functor.map (αₗ a a' m').hom).app n ≫ (S.φ a (a' ⊙ₗ m') n).inv ≫
          (S.L.obj a).map (S.φ a' m' n).inv =
      ((S.φ (a ⊗ a') m n).hom ≫ (T.functor.map (αₗ a a' m).hom).app n ≫
        (S.φ a (a' ⊙ₗ m) n).inv ≫ (S.L.obj a).map (S.φ a' m n).inv) ≫
          (S.L.obj a).map ((S.L.obj a').map ((T.functor.map f).app n))
    have h1 : (a ⊗ a') ⊴ₗ f ≫ (αₗ a a' m').hom = (αₗ a a' m).hom ≫ a ⊴ₗ a' ⊴ₗ f := by
      rw [MonoidalLeftAction.tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [S.φ_naturality_middle_assoc, ← NatTrans.comp_app_assoc,
      ← CategoryTheory.Functor.map_comp, h1, CategoryTheory.Functor.map_comp,
      NatTrans.comp_app_assoc, S.φ_inv_naturality_middle_assoc]
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
    rw [S.φ_inv_naturality_middle]
  · intro m n n' g
    change (S.L.obj (a ⊗ a')).map ((T.functor.obj m).map g) ≫ (S.φ (a ⊗ a') m n').hom ≫
        (T.functor.map (αₗ a a' m).hom).app n' ≫ (S.φ a (a' ⊙ₗ m) n').inv ≫
          (S.L.obj a).map (S.φ a' m n').inv =
      ((S.φ (a ⊗ a') m n).hom ≫ (T.functor.map (αₗ a a' m).hom).app n ≫
        (S.φ a (a' ⊙ₗ m) n).inv ≫ (S.L.obj a).map (S.φ a' m n).inv) ≫
          (S.L.obj a).map ((S.L.obj a').map ((T.functor.obj m).map g))
    rw [S.φ_naturality_right_assoc, (T.functor.map (αₗ a a' m).hom).naturality_assoc,
      S.φ_inv_naturality_right_assoc]
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
    rw [S.φ_inv_naturality_right]
  · intro m β n
    change (S.L.obj (a ⊗ a')).map (T.balancing m β n).hom ≫ (S.φ (a ⊗ a') m (β ⊙ₗ n)).hom ≫
        (T.functor.map (αₗ a a' m).hom).app (β ⊙ₗ n) ≫ (S.φ a (a' ⊙ₗ m) (β ⊙ₗ n)).inv ≫
          (S.L.obj a).map (S.φ a' m (β ⊙ₗ n)).inv =
      ((S.φ (a ⊗ a') (m ⊙ᵣ β) n).hom ≫ (T.functor.map (αₗ a a' (m ⊙ᵣ β)).hom).app n ≫
        (S.φ a (a' ⊙ₗ (m ⊙ᵣ β)) n).inv ≫ (S.L.obj a).map (S.φ a' (m ⊙ᵣ β) n).inv) ≫
          (S.L.obj a).map ((S.L.obj a').map (T.balancing m β n).hom)
    have h1 := T.balancing_naturality (αₗ a a' m).hom (𝟙 β) (𝟙 n)
    rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp, MonoidalRightAction.actionHom_id] at h1
    have h2 : (BimoduleCategory.middleAssocIso (a ⊗ a') m β).inv ≫ (αₗ a a' m).hom ⊵ᵣ β ≫
        (BimoduleCategory.middleAssocIso a (a' ⊙ₗ m) β).hom ≫
          a ⊴ₗ (BimoduleCategory.middleAssocIso a' m β).hom = (αₗ a a' (m ⊙ᵣ β)).hom := by
      rw [Iso.inv_comp_eq, BimoduleCategory.pentagon_left]
    have h3 : ∀ {X : P} (R : (T.functor.obj (a ⊙ₗ a' ⊙ₗ m ⊙ᵣ β)).obj n ⟶ X),
        (T.functor.map (BimoduleCategory.middleAssocIso (a ⊗ a') m β).inv).app n ≫
          (T.functor.map ((αₗ a a' m).hom ⊵ᵣ β)).app n ≫
            (T.functor.map (BimoduleCategory.middleAssocIso a (a' ⊙ₗ m) β).hom).app n ≫
              (T.functor.map (a ⊴ₗ (BimoduleCategory.middleAssocIso a' m β).hom)).app n ≫ R =
          (T.functor.map (αₗ a a' (m ⊙ᵣ β)).hom).app n ≫ R := by
      intro X R
      rw [← h2]
      simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [S.φ_balancing_assoc, ← reassoc_of% h1, S.φ_inv_balancing_assoc,
      ← (S.L.obj a).map_comp, S.φ_inv_balancing, (S.L.obj a).map_comp, (S.L.obj a).map_comp,
      ← S.φ_inv_naturality_middle_assoc, h3]
    simp only [Category.assoc]

/-- The unit isomorphism of the lifted action: `L 𝟙 ≅ 𝟭`, determined by its components at
the objects `T (m, n)`. -/
theorem exists_unitIso (hT : IsRelativeDeligneProduct k T) :
    ∃ e : S.L.obj (𝟙_ A) ≅ 𝟭 P, ∀ (m : M) (n : N),
      e.hom.app ((T.functor.obj m).obj n) =
        (S.φ (𝟙_ A) m n).hom ≫ (T.functor.map (λₗ m).hom).app n := by
  refine hT.exists_iso_of_naturality hT.abelian (S.isRightExactLinear _) isRightExactLinear_id
    (fun m n => S.φ (𝟙_ A) m n ≪≫ (T.functor.mapIso (λₗ m)).app n) ?_ ?_ ?_
  · intro m m' f n
    change (S.L.obj (𝟙_ A)).map ((T.functor.map f).app n) ≫ (S.φ (𝟙_ A) m' n).hom ≫
        (T.functor.map (λₗ m').hom).app n =
      ((S.φ (𝟙_ A) m n).hom ≫ (T.functor.map (λₗ m).hom).app n) ≫ (T.functor.map f).app n
    rw [S.φ_naturality_middle_assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      MonoidalLeftAction.actionUnitIso_hom_naturality (C := A)]
  · intro m n n' g
    change (S.L.obj (𝟙_ A)).map ((T.functor.obj m).map g) ≫ (S.φ (𝟙_ A) m n').hom ≫
        (T.functor.map (λₗ m).hom).app n' =
      ((S.φ (𝟙_ A) m n).hom ≫ (T.functor.map (λₗ m).hom).app n) ≫ (T.functor.obj m).map g
    rw [S.φ_naturality_right_assoc, Category.assoc, (T.functor.map (λₗ m).hom).naturality]
  · intro m β n
    change (S.L.obj (𝟙_ A)).map (T.balancing m β n).hom ≫ (S.φ (𝟙_ A) m (β ⊙ₗ n)).hom ≫
        (T.functor.map (λₗ m).hom).app (β ⊙ₗ n) =
      ((S.φ (𝟙_ A) (m ⊙ᵣ β) n).hom ≫ (T.functor.map (λₗ (m ⊙ᵣ β)).hom).app n) ≫
        (T.balancing m β n).hom
    have h1 := T.balancing_naturality (λₗ[A] m).hom (𝟙 β) (𝟙 n)
    rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp, MonoidalRightAction.actionHom_id] at h1
    rw [S.φ_balancing_assoc, ← h1, ← NatTrans.comp_app_assoc,
      ← CategoryTheory.Functor.map_comp, ← BimoduleCategory.triangle_left m β,
      Iso.inv_hom_id_assoc, Category.assoc]

/-- The associator `L (a ⊗ a') ≅ L a ∘ L a'` of the lifted action. -/
noncomputable def assocIso (hT : IsRelativeDeligneProduct k T) (a a' : A) :
    S.L.obj (a ⊗ a') ≅ S.L.obj a' ⋙ S.L.obj a :=
  (S.exists_assocIso hT a a').choose

/-- The associator of the lifted action at an object `T (m, n)`. -/
theorem assocIso_hom_app (hT : IsRelativeDeligneProduct k T) (a a' : A) (m : M) (n : N) :
    (S.assocIso hT a a').hom.app ((T.functor.obj m).obj n) =
      (S.φ (a ⊗ a') m n).hom ≫ (T.functor.map (αₗ a a' m).hom).app n ≫
        (S.φ a (a' ⊙ₗ m) n).inv ≫ (S.L.obj a).map (S.φ a' m n).inv :=
  (S.exists_assocIso hT a a').choose_spec m n

/-- The unit isomorphism `L 𝟙 ≅ 𝟭` of the lifted action. -/
noncomputable def unitIso (hT : IsRelativeDeligneProduct k T) : S.L.obj (𝟙_ A) ≅ 𝟭 P :=
  (S.exists_unitIso hT).choose

/-- The unit isomorphism of the lifted action at an object `T (m, n)`. -/
theorem unitIso_hom_app (hT : IsRelativeDeligneProduct k T) (m : M) (n : N) :
    (S.unitIso hT).hom.app ((T.functor.obj m).obj n) =
      (S.φ (𝟙_ A) m n).hom ≫ (T.functor.map (λₗ m).hom).app n :=
  (S.exists_unitIso hT).choose_spec m n

/-- The associator of the lifted action is natural in the first acting object. -/
theorem assocIso_naturality_left (hT : IsRelativeDeligneProduct k T) {a b : A} (f : a ⟶ b)
    (a' : A) (p : P) :
    (S.L.map (f ▷ a')).app p ≫ (S.assocIso hT b a').hom.app p =
      (S.assocIso hT a a').hom.app p ≫ (S.L.map f).app ((S.L.obj a').obj p) := by
  have h : S.L.map (f ▷ a') ≫ (S.assocIso hT b a').hom =
      (S.assocIso hT a a').hom ≫ Functor.whiskerLeft (S.L.obj a') (S.L.map f) := by
    refine hT.natTrans_ext hT.abelian (S.isRightExactLinear _)
      ((S.isRightExactLinear a').comp (S.isRightExactLinear b)) fun m n => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, S.assocIso_hom_app,
      S.assocIso_hom_app, S.φ_naturality_left_assoc, ← NatTrans.comp_app_assoc,
      ← CategoryTheory.Functor.map_comp, MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app_assoc,
      S.φ_inv_naturality_left_assoc, (S.L.map f).naturality]
  exact congrArg (fun t => t.app p) h

/-- The associator of the lifted action is natural in the second acting object. -/
theorem assocIso_naturality_right (hT : IsRelativeDeligneProduct k T) (a : A) {a' b' : A}
    (g : a' ⟶ b') (p : P) :
    (S.L.map (a ◁ g)).app p ≫ (S.assocIso hT a b').hom.app p =
      (S.assocIso hT a a').hom.app p ≫ (S.L.obj a).map ((S.L.map g).app p) := by
  have h : S.L.map (a ◁ g) ≫ (S.assocIso hT a b').hom =
      (S.assocIso hT a a').hom ≫ Functor.whiskerRight (S.L.map g) (S.L.obj a) := by
    refine hT.natTrans_ext hT.abelian (S.isRightExactLinear _)
      ((S.isRightExactLinear b').comp (S.isRightExactLinear a)) fun m n => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, S.assocIso_hom_app,
      S.assocIso_hom_app, S.φ_naturality_left_assoc, ← NatTrans.comp_app_assoc,
      ← CategoryTheory.Functor.map_comp, MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app_assoc,
      S.φ_inv_naturality_middle_assoc, ← (S.L.obj a).map_comp, ← (S.L.obj a).map_comp,
      S.φ_inv_naturality_left]
  exact congrArg (fun t => t.app p) h

/-- The pentagon for the associator of the lifted action. -/
theorem assocIso_pentagon (hT : IsRelativeDeligneProduct k T) (a₁ a₂ a₃ : A) (p : P) :
    (S.L.map (α_ a₁ a₂ a₃).hom).app p ≫ (S.assocIso hT a₁ (a₂ ⊗ a₃)).hom.app p ≫
        (S.L.obj a₁).map ((S.assocIso hT a₂ a₃).hom.app p) =
      (S.assocIso hT (a₁ ⊗ a₂) a₃).hom.app p ≫
        (S.assocIso hT a₁ a₂).hom.app ((S.L.obj a₃).obj p) := by
  have h : (S.L.map (α_ a₁ a₂ a₃).hom ≫ (S.assocIso hT a₁ (a₂ ⊗ a₃)).hom ≫
      Functor.whiskerRight (S.assocIso hT a₂ a₃).hom (S.L.obj a₁) :
        S.L.obj ((a₁ ⊗ a₂) ⊗ a₃) ⟶ S.L.obj a₃ ⋙ S.L.obj a₂ ⋙ S.L.obj a₁) =
      (S.assocIso hT (a₁ ⊗ a₂) a₃).hom ≫
        Functor.whiskerLeft (S.L.obj a₃) (S.assocIso hT a₁ a₂).hom := by
    refine hT.natTrans_ext hT.abelian (S.isRightExactLinear _)
      ((S.isRightExactLinear a₃).comp
        ((S.isRightExactLinear a₂).comp (S.isRightExactLinear a₁))) fun m n => ?_
    have h1 := (S.assocIso hT a₁ a₂).hom.naturality (S.φ a₃ m n).inv
    rw [S.assocIso_hom_app hT a₁ a₂, Functor.comp_map] at h1
    have h2 : (α_ a₁ a₂ a₃).hom ⊵ₗ m ≫ (αₗ a₁ (a₂ ⊗ a₃) m).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ m).hom =
        (αₗ (a₁ ⊗ a₂) a₃ m).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ m)).hom :=
      MonoidalLeftAction.associator_actionHom a₁ a₂ a₃ m
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, S.assocIso_hom_app hT a₁ (a₂ ⊗ a₃), S.assocIso_hom_app hT a₂ a₃,
      S.assocIso_hom_app hT (a₁ ⊗ a₂) a₃]
    simp only [Category.assoc]
    rw [h1, S.φ_naturality_left_assoc, ← (S.L.obj a₁).map_comp, Iso.inv_hom_id_assoc,
      (S.L.obj a₁).map_comp, ← S.φ_inv_naturality_middle_assoc, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, Category.assoc, h2, (S.L.obj a₁).map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, CategoryTheory.Functor.map_comp,
      NatTrans.comp_app]
  exact congrArg (fun t => t.app p) h

/-- The triangle for the left unitor of `A` and the unit isomorphism of the lifted action. -/
theorem unitIso_triangle_left (hT : IsRelativeDeligneProduct k T) (a : A) (p : P) :
    (S.L.map (λ_ a).hom).app p =
      (S.assocIso hT (𝟙_ A) a).hom.app p ≫ (S.unitIso hT).hom.app ((S.L.obj a).obj p) := by
  have h : S.L.map (λ_ a).hom = ((S.assocIso hT (𝟙_ A) a).hom ≫
      Functor.whiskerLeft (S.L.obj a) (S.unitIso hT).hom : S.L.obj (𝟙_ A ⊗ a) ⟶ S.L.obj a) := by
    refine hT.natTrans_ext hT.abelian (S.isRightExactLinear _) (S.isRightExactLinear a)
      fun m n => ?_
    have h1 := (S.unitIso hT).hom.naturality (S.φ a m n).inv
    rw [S.unitIso_hom_app hT (a ⊙ₗ m) n, Functor.id_map] at h1
    rw [NatTrans.comp_app, Functor.whiskerLeft_app, S.assocIso_hom_app]
    simp only [Category.assoc]
    rw [h1, Category.assoc, Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc,
      ← CategoryTheory.Functor.map_comp, ← MonoidalLeftAction.leftUnitor_actionHom,
      ← S.φ_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg (fun t => t.app p) h

/-- The triangle for the right unitor of `A` and the unit isomorphism of the lifted action. -/
theorem unitIso_triangle_right (hT : IsRelativeDeligneProduct k T) (a : A) (p : P) :
    (S.L.map (ρ_ a).hom).app p =
      (S.assocIso hT a (𝟙_ A)).hom.app p ≫ (S.L.obj a).map ((S.unitIso hT).hom.app p) := by
  have h : S.L.map (ρ_ a).hom = ((S.assocIso hT a (𝟙_ A)).hom ≫
      Functor.whiskerRight (S.unitIso hT).hom (S.L.obj a) : S.L.obj (a ⊗ 𝟙_ A) ⟶ S.L.obj a) := by
    refine hT.natTrans_ext hT.abelian (S.isRightExactLinear _) (S.isRightExactLinear a)
      fun m n => ?_
    rw [NatTrans.comp_app, Functor.whiskerRight_app, S.assocIso_hom_app, S.unitIso_hom_app]
    simp only [Category.assoc]
    rw [← (S.L.obj a).map_comp, Iso.inv_hom_id_assoc, ← S.φ_inv_naturality_middle,
      ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
      ← MonoidalLeftAction.rightUnitor_actionHom, ← S.φ_naturality_left_assoc, Iso.hom_inv_id,
      Category.comp_id]
  exact congrArg (fun t => t.app p) h

/-- The left action of `A` on a relative Deligne tensor product `P` defined by a lift `S` of
the left action of `A` on `M`: `a ⊙ₗ p = L a p`. -/
@[reducible]
noncomputable def leftAction (hT : IsRelativeDeligneProduct k T) : MonoidalLeftAction A P :=
  leftActionOfFunctor S.L (S.assocIso hT) (S.unitIso hT) (S.assocIso_naturality_left hT)
    (S.assocIso_naturality_right hT) (S.assocIso_pentagon hT) (S.unitIso_triangle_left hT)
    (S.unitIso_triangle_right hT)

/-- The lifted action is right exact linear in the acting object: the functor `a ↦ L a p` is
right exact linear for every object `p` of `P`, because it is so for the objects `T (m, n)`,
of which every object of `P` is a quotient. -/
theorem isRightExactLinear_flip_obj [Preadditive A] [Linear k A]
    (hT : IsRelativeDeligneProduct k T)
    (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π)
    (hA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›)
    (hM : ∀ m : M, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A M).flip.obj m))
    (p : P) : IsRightExactLinear k (S.L.flip.obj p) :=
  hT.isRightExactLinear_flip_obj hgen hA hT.abelian S.L S.isRightExactLinear
    (fun m n => IsRightExactLinear.of_iso
      (NatIso.ofComponents (fun a => (S.φ a m n).symm)
        (fun f => S.φ_inv_naturality_left f m n))
      ((hM m).comp (T.isRightExactBilinear.2 n))) p

end LeftActionLift

namespace IsRelativeDeligneProduct

variable [MonoidalLeftAction A M] [BimoduleCategory A B M]

/-- Let `T : M × N → P` be a relative Deligne tensor product over `B` of an `A`–`B`-bimodule
category `M` and a left `B`-module category `N`. The balanced functors
`(m, n) ↦ T (a ⊙ₗ m, n)` are induced by right exact linear endofunctors `L a` of `P`,
functorial in `a`: the left action of `A` on `M` lifts along `T`. -/
theorem nonempty_leftActionLift {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T)
    (hM : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A M).obj a)) :
    Nonempty (LeftActionLift A T) := by
  obtain ⟨ab, hab⟩ := hT.abelian
  subst hab
  have hE := hT.isEquivalence P
  let E := T.postcompFunctor P
  let 𝒯 := T.precompLeftActionFunctor hM
  let 𝕃 : A ⥤ (rightExactLinear k P P).FullSubcategory := 𝒯 ⋙ E.inv
  let ψ : 𝕃 ⋙ E ≅ 𝒯 := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft 𝒯 E.asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  exact ⟨{
    L := 𝕃 ⋙ (rightExactLinear k P P).ι
    φ := fun a m n => ((BalancedFunctor.functorIso (ψ.app a)).app m).app n
    isRightExactLinear := fun a => (𝕃.obj a).property
    φ_naturality_left := fun {a a'} f m n =>
      congrArg (fun t : (𝕃 ⋙ E).obj a ⟶ 𝒯.obj a' => (t.natTrans.app m).app n)
        (ψ.hom.naturality f)
    φ_naturality_middle := fun a {m m'} f n =>
      congrArg (fun t => t.app n) ((ψ.hom.app a).natTrans.naturality f)
    φ_naturality_right := fun a m {n n'} g => ((ψ.hom.app a).natTrans.app m).naturality g
    φ_balancing := fun a m β n => (ψ.hom.app a).comm m β n }⟩

/-- Let `T : M × N → P` be a relative Deligne tensor product over `B` of an `A`–`B`-bimodule
category `M`, on which `A` acts by right exact linear functors in each variable, and a left
`B`-module category `N`, and assume that every object of `P` is a quotient of an object
`T (m, n)`. Then `A` acts on `P` from the left, by right exact linear functors in each
variable, so that the functors `T (-, n)` are left `A`-linear, with lineators
`T (a ⊙ₗ m, n) ≅ a ⊙ₗ T (m, n)` that are natural in `n` and compatible with the balancing of
`T` and the middle associator of `M`. -/
theorem exists_leftAction [Preadditive A] [Linear k A] {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T)
    (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π)
    (hA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›)
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M)) :
    ∃ (_ : MonoidalLeftAction A P)
      (_ : ∀ n : N, Functor.LeftLinear (T.functor.flip.obj n) A),
      IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P) ∧
      (∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
        (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
          δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g) ∧
      ∀ (a : A) (m : M) (β : B) (n : N),
        (T.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (T.functor.flip.obj (β ⊙ₗ n)) a m =
          (T.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
            δₗ (T.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (T.balancing m β n).hom := by
  obtain ⟨S⟩ := hT.nonempty_leftActionLift hM.1
  let act : MonoidalLeftAction A P := S.leftAction hT
  refine ⟨act, fun n => leftLinearOfLineator (T.functor.flip.obj n)
    (fun a m => (S.φ a m n).symm) (fun {a a'} f m => S.φ_inv_naturality_left f m n)
    (fun a {m m'} f => S.φ_inv_naturality_middle a f n) (fun a a' m => ?_) (fun m => ?_),
    ⟨fun a => S.isRightExactLinear a, fun p => S.isRightExactLinear_flip_obj hT hgen hA hM.2 p⟩,
    fun a m {n n'} g => S.φ_inv_naturality_right a m g,
    fun a m β n => S.φ_inv_balancing a m β n⟩
  · change (S.φ (a ⊗ a') m n).inv ≫ (S.assocIso hT a a').hom.app ((T.functor.obj m).obj n) =
      (T.functor.map (αₗ a a' m).hom).app n ≫ (S.φ a (a' ⊙ₗ m) n).inv ≫
        (S.L.obj a).map (S.φ a' m n).inv
    rw [S.assocIso_hom_app, Iso.inv_hom_id_assoc]
  · change (S.φ (𝟙_ A) m n).inv ≫ (S.unitIso hT).hom.app ((T.functor.obj m).obj n) =
      (T.functor.map (λₗ m).hom).app n
    rw [S.unitIso_hom_app, Iso.inv_hom_id_assoc]

end IsRelativeDeligneProduct

end TensorCat
