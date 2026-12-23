/-
An action transported along an equivalence of categories.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.TensorCat.ModuleCategory

/-!
# Transport of a module category along an equivalence

Let `A` act on `N` from the left and let `G : M ⥤ N` be an equivalence of categories.

* `TensorCat.transportAction G`: the action of `A` on `M` with `G (a ⊙ₗ m) ≅ a ⊙ₗ G m`.
* `TensorCat.transportLeftLinear G`: with it `G` is a module functor.
* `TensorCat.transportLinearOver l`: if `G` commutes with the actions through a monoidal
  functor `U : X ⥤ A`, then the action of `X` on `M` is the restriction of the transported one.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

open scoped MonoidalLeftAction

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction A N] (G : M ⥤ N) [G.IsEquivalence]

/-- The object of `M` that `G` takes to `a ⊙ₗ G m`. -/
noncomputable def transportObj (a : A) (m : M) : M :=
  G.objPreimage (a ⊙ₗ G.obj m)

/-- The comparison `G (a ⊙ₗ m) ≅ a ⊙ₗ G m`. -/
noncomputable def transportIso (a : A) (m : M) :
    G.obj (transportObj G a m) ≅ a ⊙ₗ G.obj m :=
  G.objObjPreimageIso _

/-- A morphism read in `M`. -/
noncomputable def transportHom {a a' : A} {m m' : M} (φ : a ⊙ₗ G.obj m ⟶ a' ⊙ₗ G.obj m') :
    transportObj G a m ⟶ transportObj G a' m' :=
  G.preimage ((transportIso G a m).hom ≫ φ ≫ (transportIso G a' m').inv)

/-- `G` takes a transported morphism to the given one between the comparisons. -/
@[simp]
theorem map_transportHom {a a' : A} {m m' : M} (φ : a ⊙ₗ G.obj m ⟶ a' ⊙ₗ G.obj m') :
    G.map (transportHom G φ) = (transportIso G a m).hom ≫ φ ≫ (transportIso G a' m').inv :=
  G.map_preimage _

/-- The associator in `M`. -/
noncomputable def transportAssoc (a a' : A) (m : M) :
    transportObj G (a ⊗ a') m ≅ transportObj G a (transportObj G a' m) :=
  G.preimageIso (transportIso G (a ⊗ a') m ≪≫ αₗ a a' (G.obj m) ≪≫
    { hom := a ⊴ₗ (transportIso G a' m).inv
      inv := a ⊴ₗ (transportIso G a' m).hom } ≪≫
    (transportIso G a (transportObj G a' m)).symm)

/-- The unit isomorphism in `M`. -/
noncomputable def transportUnit (m : M) : transportObj G (𝟙_ A) m ≅ m :=
  G.preimageIso (transportIso G (𝟙_ A) m ≪≫ λₗ (G.obj m))

/-- `G` takes the transported associator to that of `N`, between the comparisons. -/
@[simp]
theorem map_transportAssoc_hom (a a' : A) (m : M) :
    G.map (transportAssoc G a a' m).hom = (transportIso G (a ⊗ a') m).hom ≫
      (αₗ a a' (G.obj m)).hom ≫ a ⊴ₗ (transportIso G a' m).inv ≫
        (transportIso G a (transportObj G a' m)).inv := by
  simp [transportAssoc]

/-- `G` takes the inverse transported associator to that of `N`, between the comparisons. -/
@[simp]
theorem map_transportAssoc_inv (a a' : A) (m : M) :
    G.map (transportAssoc G a a' m).inv = (transportIso G a (transportObj G a' m)).hom ≫
      a ⊴ₗ (transportIso G a' m).hom ≫ (αₗ a a' (G.obj m)).inv ≫
        (transportIso G (a ⊗ a') m).inv := by
  simp [transportAssoc]

/-- `G` takes the transported unitor to that of `N`, after the comparison. -/
@[simp]
theorem map_transportUnit_hom (m : M) :
    G.map (transportUnit G m).hom = (transportIso G (𝟙_ A) m).hom ≫ (λₗ (G.obj m)).hom := by
  simp [transportUnit]

/-- `G` takes the inverse transported unitor to that of `N`, before the comparison. -/
@[simp]
theorem map_transportUnit_inv (m : M) :
    G.map (transportUnit G m).inv = (λₗ (G.obj m)).inv ≫ (transportIso G (𝟙_ A) m).inv := by
  simp [transportUnit]

/-- The action of `A` on `M` transported from `N` along `G`. -/
@[reducible]
noncomputable def transportAction : MonoidalLeftAction A M where
  actionObj := transportObj G
  actionHomLeft f m := transportHom G (f ⊵ₗ G.obj m)
  actionHomRight a _ _ g := transportHom G (a ⊴ₗ G.map g)
  actionHom f g := transportHom G (f ⊙ₗₘ G.map g)
  actionAssocIso := transportAssoc G
  actionUnitIso := transportUnit G
  actionHom_def f g := G.map_injective (by simp [MonoidalLeftAction.actionHom_def])
  actionHomRight_id a m := G.map_injective (by simp)
  id_actionHomLeft a m := G.map_injective (by simp)
  actionHom_comp f₁ f₂ g₁ g₂ := G.map_injective (by simp)
  actionAssocIso_hom_naturality f g h := G.map_injective (by
    simp [MonoidalLeftAction.actionHom_def]
    rw [MonoidalLeftAction.action_exchange_assoc]
    simp [MonoidalCategory.tensorHom_def])
  actionUnitIso_hom_naturality g := G.map_injective (by simp)
  whiskerLeft_actionHomLeft a _ _ f m := G.map_injective (by simp)
  whiskerRight_actionHomLeft a f m := G.map_injective (by
    simp
    rw [MonoidalLeftAction.action_exchange_assoc]
    simp)
  associator_actionHom a b c m := G.map_injective (by simp)
  leftUnitor_actionHom a m := G.map_injective (by simp)
  rightUnitor_actionHom a m := G.map_injective (by simp)

/-- `G` is a module functor from the transported action. -/
@[reducible]
noncomputable def transportLeftLinear :
    letI := transportAction G (A := A)
    G.LeftLinear A :=
  letI := transportAction G (A := A)
  leftLinearOfLineator G (fun a m => transportIso G a m)
    (fun f m => by
      change G.map (transportHom G _) ≫ _ = _
      simp)
    (fun a _ _ g => by
      change G.map (transportHom G _) ≫ _ = _
      simp)
    (fun a a' m => by
      change _ = G.map (transportAssoc G a a' m).hom ≫
        (transportIso G a (transportObj G a' m)).hom ≫ _
      simp)
    (fun m => by
      change _ = G.map (transportUnit G m).hom
      simp)

/-- The transported action is linear when the action on `N` and `G` are. -/
theorem actionLinear_transportAction {k : Type w} [Semiring k] [Preadditive A] [Linear k A]
    [Preadditive M] [Linear k M] [Preadditive N] [Linear k N] [G.Additive] [G.Linear k]
    [ActionLinear k A N] :
    letI := transportAction G (A := A)
    ActionLinear k A M :=
  letI := transportAction G (A := A)
  { add_actionHomLeft := fun f g m => G.map_injective (by
      change G.map (transportHom G _) = G.map (transportHom G _ + transportHom G _)
      simp [ActionLinear.add_actionHomLeft (k := k)])
    actionHomRight_add := fun a _ _ f g => G.map_injective (by
      change G.map (transportHom G _) = G.map (transportHom G _ + transportHom G _)
      simp [ActionLinear.actionHomRight_add (k := k)])
    smul_actionHomLeft := fun r _ _ f m => G.map_injective (by
      change G.map (transportHom G _) = G.map (r • transportHom G _)
      simp [ActionLinear.smul_actionHomLeft (k := k)])
    actionHomRight_smul := fun r a _ _ f => G.map_injective (by
      change G.map (transportHom G _) = G.map (r • transportHom G _)
      simp [ActionLinear.actionHomRight_smul (k := k)]) }

section LinearOver

variable {X : Type u₄} [Category.{v₄} X] [MonoidalCategory X] [MonoidalLeftAction X M]
  {U : X ⥤ A} [U.Monoidal] (l : LeftLinearOver U G)

open Functor.OplaxMonoidal

/-- When `G` commutes with the actions through `U`, the action of `X` on `M` is the restriction
along `U` of the transported action. -/
noncomputable def transportLinearOver :
    letI := transportAction G (A := A)
    LeftLinearOver U (𝟭 M) :=
  letI := transportAction G (A := A)
  { iso := fun x m => G.preimageIso (l.iso x m ≪≫ (transportIso G (U.obj x) m).symm)
    naturality_left := fun {x x'} f m => G.map_injective (by
      change G.map (f ⊵ₗ m ≫ _) = G.map (_ ≫ transportHom G (U.map f ⊵ₗ G.obj m))
      simp [reassoc_of% (l.naturality_left f m)])
    naturality_right := fun x {m m'} g => G.map_injective (by
      change G.map (x ⊴ₗ g ≫ _) = G.map (_ ≫ transportHom G (U.obj x ⊴ₗ G.map g))
      simp [reassoc_of% (l.naturality_right x g)])
    associativity := fun x x' m => G.map_injective (by
      change G.map (_ ≫ transportHom G (δ U x x' ⊵ₗ G.obj m) ≫
          (transportAssoc G (U.obj x) (U.obj x') m).hom) =
        G.map ((αₗ x x' m).hom ≫ _ ≫ transportHom G (U.obj x ⊴ₗ G.map _))
      simp [reassoc_of% (l.associativity x x' m)])
    unitality := fun m => G.map_injective (by
      change G.map (_ ≫ transportHom G (η U ⊵ₗ G.obj m) ≫ (transportUnit G m).hom) =
        G.map (λₗ m).hom
      simp [l.unitality m]) }

end LinearOver

end TensorCat
