/-
The relative Deligne tensor product: the unit laws and uniqueness up to equivalence.
-/
import Canon.Lemmas.TensorCat.DeligneUnique
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.RelativeDeligne
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The relative Deligne tensor product: unit laws and uniqueness

This file proves the two basic facts about universal balanced functors
(`TensorCat.IsRelativeDeligneProduct`).

* Unit laws: the action functors `C × N → N` and `M × C → M` are universal balanced
  functors, so that `C ⊠_C N ≃ N` and `M ⊠_C C ≃ M`
  (`TensorCat.isRelativeDeligneProduct_ofLeftAction`,
  `TensorCat.isRelativeDeligneProduct_ofRightAction`).
* Uniqueness: a universal balanced functor followed by a right exact linear functor `G` is
  again universal exactly when `G` is an equivalence, and any two universal balanced
  functors out of `M × N` differ by a right exact linear equivalence of their targets
  (`TensorCat.IsRelativeDeligneProduct.exists_equivalence`). The uniqueness of the Deligne
  tensor product itself is in `Canon.Lemmas.TensorCat.DeligneUnique`; this file adds that its
  universal property is preserved by right exact linear equivalences
  (`TensorCat.IsDeligneTensorProduct.postcomp_of_isEquivalence`).

* Restriction: a balanced functor on `M' × N'` composed with a right module functor
  `M ⥤ M'` and a left module functor `N ⥤ N'` has a balancing, made of the two lineators and
  the given balancing (`TensorCat.BalancedFunctor.restrictBalancing`), which is natural and
  satisfies the pentagon and the triangle. This is what makes the relative Deligne tensor
  product functorial in the two module categories.

The sections are independent layers: the computations at the unit object of a module
category, their packaging for balanced functors, the unit laws, precomposition with a right
exact linear equivalence, the Deligne tensor product followed by an equivalence, uniqueness of
the relative product, and restriction along module functors.
-/

section

/-!
## Functors on a module category and the unit object

Let a monoidal category `C` act on `N` from the left. A family of morphisms
`η c n : G (c ⊙ₗ n) ⟶ G' (c ⊙ₗ n)` that is natural and compatible with the associator of
the action comes from a single natural transformation `G ⟶ G'`, read off at `c = 𝟙_ C`.
Dually, a functor of two variables `F` on `C × N` with a balancing
`F (c ⊗ c', n) ≅ F (c, c' ⊙ₗ n)` is determined by its restriction `F (𝟙_ C, -)`.

These are the computations behind the unit law `C ⊠_C N ≃ N` for the relative tensor product
of module categories. They are stated for Mathlib's `MonoidalLeftAction` alone; the mirror
statements for `MonoidalRightAction` are in the second half of the file.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace LeftActionUnit

open scoped MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C N]
  {L : Type u₃} [Category.{v₃} L]

section descent

variable {G G' : N ⥤ L} (η : ∀ (c : C) (n : N), G.obj (c ⊙ₗ n) ⟶ G'.obj (c ⊙ₗ n))

/-- The component at `n` of the transformation `G ⟶ G'` read off at the unit object from a
family `η c n : G (c ⊙ₗ n) ⟶ G' (c ⊙ₗ n)`: conjugate `η (𝟙_ C) n` by the unitor of the
action. -/
def descApp (n : N) : G.obj n ⟶ G'.obj n :=
  G.map (λₗ[C] n).inv ≫ η (𝟙_ C) n ≫ G'.map (λₗ[C] n).hom

/-- `descApp η` is natural as soon as `η (𝟙_ C)` is natural in the module variable. -/
theorem descApp_naturality
    (hη : ∀ {n n' : N} (f : n ⟶ n'),
      G.map ((𝟙_ C) ⊴ₗ f) ≫ η (𝟙_ C) n' = η (𝟙_ C) n ≫ G'.map ((𝟙_ C) ⊴ₗ f))
    {n n' : N} (f : n ⟶ n') :
    G.map f ≫ descApp η n' = descApp η n ≫ G'.map f := by
  have e1 : G.map f ≫ G.map (λₗ[C] n').inv = G.map (λₗ[C] n).inv ≫ G.map ((𝟙_ C) ⊴ₗ f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, MonoidalLeftAction.actionUnitIso_inv_naturality]
  have e2 : G'.map ((𝟙_ C) ⊴ₗ f) ≫ G'.map (λₗ[C] n').hom = G'.map (λₗ[C] n).hom ≫ G'.map f := by
    rw [← Functor.map_comp, ← Functor.map_comp, MonoidalLeftAction.actionUnitIso_hom_naturality]
  simp only [descApp, Category.assoc]
  rw [reassoc_of% e1, reassoc_of% hη f, e2]

/-- `descApp η` gives `η` back on the objects `c ⊙ₗ n`, when `η` is natural in the acting
variable and commutes with the associator of the action. -/
theorem descApp_action
    (hη : ∀ {c c' : C} (g : c ⟶ c') (n : N),
      G.map (g ⊵ₗ n) ≫ η c' n = η c n ≫ G'.map (g ⊵ₗ n))
    (hα : ∀ (c c' : C) (n : N),
      G.map (αₗ c c' n).hom ≫ η c (c' ⊙ₗ n) = η (c ⊗ c') n ≫ G'.map (αₗ c c' n).hom)
    (c : C) (n : N) :
    descApp η (c ⊙ₗ n) = η c n := by
  have h1 := hα (𝟙_ C) c n
  have h2 := hη (λ_ c).hom n
  have e1 : G.map (λₗ[C] (c ⊙ₗ n)).inv = G.map (inv ((λ_ c).hom ⊵ₗ n)) ≫
      G.map (αₗ (𝟙_ C) c n).hom := by
    rw [← Functor.map_comp]
    congr 1
    rw [IsIso.eq_inv_comp, MonoidalLeftAction.leftUnitor_actionHom]
    simp
  have e2 : G'.map (αₗ (𝟙_ C) c n).hom ≫ G'.map (λₗ[C] (c ⊙ₗ n)).hom =
      G'.map ((λ_ c).hom ⊵ₗ n) := by
    rw [← Functor.map_comp, MonoidalLeftAction.leftUnitor_actionHom]
  simp only [descApp]
  rw [e1, Category.assoc, reassoc_of% h1, e2, ← h2, ← Category.assoc, ← Functor.map_comp]
  simp

/-- A natural transformation `θ : G ⟶ G'` is determined by its components at the objects
`𝟙_ C ⊙ₗ n`. -/
theorem natTrans_ext_of_unit {θ θ' : G ⟶ G'}
    (h : ∀ n : N, θ.app ((𝟙_ C) ⊙ₗ n) = θ'.app ((𝟙_ C) ⊙ₗ n)) : θ = θ' := by
  ext n
  have n1 := θ.naturality (λₗ[C] n).hom
  have n2 := θ'.naturality (λₗ[C] n).hom
  rw [← cancel_epi (G.map (λₗ[C] n).hom), n1, n2, h]

end descent

section restriction

variable (F : C ⥤ N ⥤ L)
  (β : ∀ (c c' : C) (n : N), (F.obj (c ⊗ c')).obj n ≅ (F.obj c).obj (c' ⊙ₗ n))

/-- The comparison `F (𝟙_ C, c ⊙ₗ n) ≅ F (c, n)` built from a balancing `β` of `F`: undo the
balancing of `c` and remove the unit object with the left unitor of `C`. -/
def unitIso (c : C) (n : N) : (F.obj (𝟙_ C)).obj (c ⊙ₗ n) ≅ (F.obj c).obj n :=
  (β (𝟙_ C) c n).symm ≪≫ (F.mapIso (λ_ c)).app n

variable {F β}

/-- The morphism underlying `unitIso`. -/
theorem unitIso_hom (c : C) (n : N) :
    (unitIso F β c n).hom = (β (𝟙_ C) c n).inv ≫ (F.map (λ_ c).hom).app n := rfl

variable
  (hβ : ∀ {c₁ c₂ c₃ c₄ : C} {n n' : N} (f : c₁ ⟶ c₂) (g : c₃ ⟶ c₄) (h : n ⟶ n'),
    (F.map (f ⊗ₘ g)).app n ≫ (F.obj (c₂ ⊗ c₄)).map h ≫ (β c₂ c₄ n').hom =
      (β c₁ c₃ n).hom ≫ (F.map f).app (c₃ ⊙ₗ n) ≫ (F.obj c₂).map (g ⊙ₗₘ h))

include hβ

/-- `unitIso` is natural in the module variable, for a natural balancing. -/
theorem unitIso_naturality_right (c : C) {n n' : N} (h : n ⟶ n') :
    (F.obj (𝟙_ C)).map (c ⊴ₗ h) ≫ (unitIso F β c n').hom =
      (unitIso F β c n).hom ≫ (F.obj c).map h := by
  have h1 := hβ (𝟙 (𝟙_ C)) (𝟙 c) h
  simp only [tensorHom_id, id_whiskerRight, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, MonoidalLeftAction.id_actionHom] at h1
  have k1 : (F.obj (𝟙_ C)).map (c ⊴ₗ h) ≫ (β (𝟙_ C) c n').inv =
      (β (𝟙_ C) c n).inv ≫ (F.obj ((𝟙_ C) ⊗ c)).map h := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  rw [unitIso_hom, unitIso_hom, reassoc_of% k1, Category.assoc, NatTrans.naturality]

/-- `unitIso` is natural in the acting variable, for a natural balancing. -/
theorem unitIso_naturality_left {c c' : C} (g : c ⟶ c') (n : N) :
    (F.obj (𝟙_ C)).map (g ⊵ₗ n) ≫ (unitIso F β c' n).hom =
      (unitIso F β c n).hom ≫ (F.map g).app n := by
  have h1 := hβ (𝟙 (𝟙_ C)) g (𝟙 n)
  simp only [id_tensorHom, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    MonoidalLeftAction.actionHom_id] at h1
  have h2 : (F.map ((𝟙_ C) ◁ g)).app n ≫ (F.map (λ_ c').hom).app n =
      (F.map (λ_ c).hom).app n ≫ (F.map g).app n := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      leftUnitor_naturality]
  have k1 : (F.obj (𝟙_ C)).map (g ⊵ₗ n) ≫ (β (𝟙_ C) c' n).inv =
      (β (𝟙_ C) c n).inv ≫ (F.map ((𝟙_ C) ◁ g)).app n := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  rw [unitIso_hom, unitIso_hom, reassoc_of% k1, Category.assoc, h2]

/-- `unitIso` carries the associator of the action to the balancing, for a natural balancing
that satisfies the pentagon. -/
theorem unitIso_comm
    (hpent : ∀ (c c' c'' : C) (n : N),
      (F.map (α_ c c' c'').inv).app n ≫ (β (c ⊗ c') c'' n).hom ≫ (β c c' (c'' ⊙ₗ n)).hom =
        (β c (c' ⊗ c'') n).hom ≫ (F.obj c).map (αₗ c' c'' n).hom)
    (c c' : C) (n : N) :
    (F.obj (𝟙_ C)).map (αₗ c c' n).hom ≫ (unitIso F β c (c' ⊙ₗ n)).hom =
      (unitIso F β (c ⊗ c') n).hom ≫ (β c c' n).hom := by
  have h1 := hpent (𝟙_ C) c c' n
  have h2 := hβ (λ_ c).hom (𝟙 c') (𝟙 n)
  simp only [tensorHom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft, Category.comp_id] at h2
  have h3 : (F.map (α_ (𝟙_ C) c c').inv).app n ≫ (F.map ((λ_ c).hom ▷ c')).app n =
      (F.map (λ_ (c ⊗ c')).hom).app n := by
    rw [← NatTrans.comp_app, ← Functor.map_comp]
    congr 2
    simp
  have k1 : (F.obj (𝟙_ C)).map (αₗ c c' n).hom ≫ (β (𝟙_ C) c (c' ⊙ₗ n)).inv =
      (β (𝟙_ C) (c ⊗ c') n).inv ≫ (F.map (α_ (𝟙_ C) c c').inv).app n ≫
        (β ((𝟙_ C) ⊗ c) c' n).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h1, Iso.inv_hom_id_assoc]
  rw [unitIso_hom, unitIso_hom, reassoc_of% k1, Category.assoc, ← h2, reassoc_of% h3]

end restriction

end LeftActionUnit

namespace RightActionUnit

open scoped MonoidalRightAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M]
  {L : Type u₃} [Category.{v₃} L]

section descent

variable {G G' : M ⥤ L} (η : ∀ (m : M) (c : C), G.obj (m ⊙ᵣ c) ⟶ G'.obj (m ⊙ᵣ c))

/-- The component at `m` of the transformation `G ⟶ G'` read off at the unit object from a
family `η m c : G (m ⊙ᵣ c) ⟶ G' (m ⊙ᵣ c)`: conjugate `η m (𝟙_ C)` by the unitor of the
action. -/
def descApp (m : M) : G.obj m ⟶ G'.obj m :=
  G.map (ρᵣ[C] m).inv ≫ η m (𝟙_ C) ≫ G'.map (ρᵣ[C] m).hom

/-- `descApp η` is natural as soon as `η - (𝟙_ C)` is natural in the module variable. -/
theorem descApp_naturality
    (hη : ∀ {m m' : M} (f : m ⟶ m'),
      G.map (f ⊵ᵣ (𝟙_ C)) ≫ η m' (𝟙_ C) = η m (𝟙_ C) ≫ G'.map (f ⊵ᵣ (𝟙_ C)))
    {m m' : M} (f : m ⟶ m') :
    G.map f ≫ descApp η m' = descApp η m ≫ G'.map f := by
  have e1 : G.map f ≫ G.map (ρᵣ[C] m').inv = G.map (ρᵣ[C] m).inv ≫ G.map (f ⊵ᵣ (𝟙_ C)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, MonoidalRightAction.actionUnitIso_inv_naturality]
  have e2 : G'.map (f ⊵ᵣ (𝟙_ C)) ≫ G'.map (ρᵣ[C] m').hom = G'.map (ρᵣ[C] m).hom ≫ G'.map f := by
    rw [← Functor.map_comp, ← Functor.map_comp, MonoidalRightAction.actionUnitIso_hom_naturality]
  simp only [descApp, Category.assoc]
  rw [reassoc_of% e1, reassoc_of% hη f, e2]

/-- `descApp η` gives `η` back on the objects `m ⊙ᵣ c`, when `η` is natural in the acting
variable and commutes with the associator of the action. -/
theorem descApp_action
    (hη : ∀ (m : M) {c c' : C} (g : c ⟶ c'),
      G.map (m ⊴ᵣ g) ≫ η m c' = η m c ≫ G'.map (m ⊴ᵣ g))
    (hα : ∀ (m : M) (c c' : C),
      G.map (αᵣ m c c').inv ≫ η m (c ⊗ c') = η (m ⊙ᵣ c) c' ≫ G'.map (αᵣ m c c').inv)
    (m : M) (c : C) :
    descApp η (m ⊙ᵣ c) = η m c := by
  have h1 := hα m c (𝟙_ C)
  have h2 := hη m (ρ_ c).hom
  have e1 : G.map (ρᵣ[C] (m ⊙ᵣ c)).inv = G.map (inv (m ⊴ᵣ (ρ_ c).hom)) ≫
      G.map (αᵣ m c (𝟙_ C)).hom := by
    rw [← Functor.map_comp]
    congr 1
    rw [IsIso.eq_inv_comp, MonoidalRightAction.actionHom_rightUnitor]
    simp
  have e2 : G'.map (αᵣ m c (𝟙_ C)).hom ≫ G'.map (ρᵣ[C] (m ⊙ᵣ c)).hom =
      G'.map (m ⊴ᵣ (ρ_ c).hom) := by
    rw [← Functor.map_comp, MonoidalRightAction.actionHom_rightUnitor]
  have h3 : G.map (αᵣ m c (𝟙_ C)).hom ≫ η (m ⊙ᵣ c) (𝟙_ C) =
      η m (c ⊗ 𝟙_ C) ≫ G'.map (αᵣ m c (𝟙_ C)).hom := by
    have e3 : G.map (αᵣ m c (𝟙_ C)).hom ≫ G.map (αᵣ m c (𝟙_ C)).inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    have e4 : G'.map (αᵣ m c (𝟙_ C)).inv ≫ G'.map (αᵣ m c (𝟙_ C)).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    calc G.map (αᵣ m c (𝟙_ C)).hom ≫ η (m ⊙ᵣ c) (𝟙_ C)
        = G.map (αᵣ m c (𝟙_ C)).hom ≫ (η (m ⊙ᵣ c) (𝟙_ C) ≫ G'.map (αᵣ m c (𝟙_ C)).inv) ≫
            G'.map (αᵣ m c (𝟙_ C)).hom := by
          rw [Category.assoc, e4, Category.comp_id]
      _ = η m (c ⊗ 𝟙_ C) ≫ G'.map (αᵣ m c (𝟙_ C)).hom := by
          rw [← h1, Category.assoc, reassoc_of% e3]
  simp only [descApp]
  rw [e1, Category.assoc, reassoc_of% h3, e2, ← h2, ← Category.assoc, ← Functor.map_comp]
  simp

/-- A natural transformation `θ : G ⟶ G'` is determined by its components at the objects
`m ⊙ᵣ 𝟙_ C`. -/
theorem natTrans_ext_of_unit {θ θ' : G ⟶ G'}
    (h : ∀ m : M, θ.app (m ⊙ᵣ (𝟙_ C)) = θ'.app (m ⊙ᵣ (𝟙_ C))) : θ = θ' := by
  ext m
  have n1 := θ.naturality (ρᵣ[C] m).hom
  have n2 := θ'.naturality (ρᵣ[C] m).hom
  rw [← cancel_epi (G.map (ρᵣ[C] m).hom), n1, n2, h]

end descent

section restriction

variable (F : M ⥤ C ⥤ L)
  (β : ∀ (m : M) (c c' : C), (F.obj (m ⊙ᵣ c)).obj c' ≅ (F.obj m).obj (c ⊗ c'))

/-- The comparison `F (m ⊙ᵣ c, 𝟙_ C) ≅ F (m, c)` built from a balancing `β` of `F`: balance
`c` and remove the unit object with the right unitor of `C`. -/
def unitIso (m : M) (c : C) : (F.obj (m ⊙ᵣ c)).obj (𝟙_ C) ≅ (F.obj m).obj c :=
  β m c (𝟙_ C) ≪≫ (F.obj m).mapIso (ρ_ c)

variable {F β}

/-- The morphism underlying `unitIso`. -/
theorem unitIso_hom (m : M) (c : C) :
    (unitIso F β m c).hom = (β m c (𝟙_ C)).hom ≫ (F.obj m).map (ρ_ c).hom := rfl

variable
  (hβ : ∀ {m m' : M} {c₁ c₂ c₃ c₄ : C} (f : m ⟶ m') (g : c₁ ⟶ c₂) (h : c₃ ⟶ c₄),
    (F.map (f ⊙ᵣₘ g)).app c₃ ≫ (F.obj (m' ⊙ᵣ c₂)).map h ≫ (β m' c₂ c₄).hom =
      (β m c₁ c₃).hom ≫ (F.map f).app (c₁ ⊗ c₃) ≫ (F.obj m').map (g ⊗ₘ h))

include hβ

/-- `unitIso` is natural in the acting variable, for a natural balancing. -/
theorem unitIso_naturality_right (m : M) {c c' : C} (g : c ⟶ c') :
    (F.map (m ⊴ᵣ g)).app (𝟙_ C) ≫ (unitIso F β m c').hom =
      (unitIso F β m c).hom ≫ (F.obj m).map g := by
  have h1 := hβ (𝟙 m) g (𝟙 (𝟙_ C))
  simp only [tensorHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    MonoidalRightAction.id_actionHom] at h1
  rw [unitIso_hom, unitIso_hom, reassoc_of% h1, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, rightUnitor_naturality]

/-- `unitIso` is natural in the module variable, for a natural balancing. -/
theorem unitIso_naturality_left {m m' : M} (f : m ⟶ m') (c : C) :
    (F.map (f ⊵ᵣ c)).app (𝟙_ C) ≫ (unitIso F β m' c).hom =
      (unitIso F β m c).hom ≫ (F.map f).app c := by
  have h1 := hβ f (𝟙 c) (𝟙 (𝟙_ C))
  simp only [tensorHom_id, id_whiskerRight, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id, MonoidalRightAction.actionHom_id] at h1
  rw [unitIso_hom, unitIso_hom, reassoc_of% h1, Category.assoc, NatTrans.naturality]

/-- `unitIso` carries the associator of the action to the balancing, for a natural balancing
that satisfies the pentagon. -/
theorem unitIso_comm
    (hpent : ∀ (m : M) (c c' c'' : C),
      (F.map (αᵣ m c c').hom).app c'' ≫ (β (m ⊙ᵣ c) c' c'').hom ≫ (β m c (c' ⊗ c'')).hom =
        (β m (c ⊗ c') c'').hom ≫ (F.obj m).map (α_ c c' c'').hom)
    (m : M) (c c' : C) :
    (F.map (αᵣ m c c').inv).app (𝟙_ C) ≫ (unitIso F β m (c ⊗ c')).hom =
      (unitIso F β (m ⊙ᵣ c) c').hom ≫ (β m c c').hom := by
  have h1 := hpent m c c' (𝟙_ C)
  have h2 := hβ (𝟙 m) (𝟙 c) (ρ_ c').hom
  simp only [id_tensorHom, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id] at h2
  have h3 : (F.obj m).map (α_ c c' (𝟙_ C)).hom ≫ (F.obj m).map (c ◁ (ρ_ c').hom) =
      (F.obj m).map (ρ_ (c ⊗ c')).hom := by
    rw [← Functor.map_comp]
    congr 1
    simp
  have e1 : (F.map (αᵣ m c c').inv).app (𝟙_ C) ≫ (F.map (αᵣ m c c').hom).app (𝟙_ C) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl
  rw [unitIso_hom, unitIso_hom, Category.assoc, h2, ← h3, ← reassoc_of% h1, reassoc_of% e1]

end restriction

end RightActionUnit

end TensorCat


end

section

/-!
## Balanced functors out of a product with the acting category

Let a monoidal category `C` act on `N` from the left. The action `C × N → N` is a
`C`-balanced functor (`TensorCat.BalancedFunctor.ofLeftAction`), and composition with it is
an equivalence from right exact linear functors `N ⥤ L` to `C`-balanced functors
`C × N → L`, for every `k`-linear target `L`: a balanced functor `F` is recovered from
`F (𝟙_ C, -)`. The same holds for a right action `M × C → M`
(`TensorCat.BalancedFunctor.ofRightAction`) and `F (-, 𝟙_ C)`.

These are the unit laws `C ⊠_C N ≃ N` and `M ⊠_C C ≃ M` for the relative tensor product of
module categories, at the level of the categories of balanced functors.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace BalancedFunctor

section leftUnit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N))

/-- Composition with the action functor `C × N → N` sends a transformation `θ` of functors
on `N` to the family `θ (c ⊙ₗ n)`. -/
theorem ofLeftAction_postcompFunctor_map_app {G G' : (rightExactLinear k N L).FullSubcategory}
    (θ : G ⟶ G') (c : C) (n : N) :
    ((((ofLeftAction k C N h).postcompFunctor L).map θ).natTrans.app c).app n =
      θ.hom.app (c ⊙ₗ n) := rfl

/-- Composition with the action functor `C × N → N` is faithful: a transformation of
functors on `N` is determined by its components at the objects `c ⊙ₗ n`. -/
instance ofLeftAction_postcompFunctor_faithful :
    ((ofLeftAction k C N h).postcompFunctor L).Faithful where
  map_injective {G G'} θ θ' e := by
    apply ObjectProperty.hom_ext
    refine LeftActionUnit.natTrans_ext_of_unit (C := C) fun n => ?_
    rw [← ofLeftAction_postcompFunctor_map_app h θ, ← ofLeftAction_postcompFunctor_map_app h θ', e]

/-- The components of a balanced transformation between two composites with the action
functor `C × N → N`, as morphisms `G (c ⊙ₗ n) ⟶ G' (c ⊙ₗ n)`. -/
def ofLeftActionComponent {G G' : (rightExactLinear k N L).FullSubcategory}
    (η : ((ofLeftAction k C N h).postcompFunctor L).obj G ⟶
      ((ofLeftAction k C N h).postcompFunctor L).obj G') (c : C) (n : N) :
    G.obj.obj (c ⊙ₗ n) ⟶ G'.obj.obj (c ⊙ₗ n) :=
  (η.natTrans.app c).app n

/-- `ofLeftActionComponent` is natural in the module variable. -/
theorem ofLeftActionComponent_naturality_right {G G' : (rightExactLinear k N L).FullSubcategory}
    (η : ((ofLeftAction k C N h).postcompFunctor L).obj G ⟶
      ((ofLeftAction k C N h).postcompFunctor L).obj G') (c : C) {n n' : N} (f : n ⟶ n') :
    G.obj.map (c ⊴ₗ f) ≫ ofLeftActionComponent h η c n' =
      ofLeftActionComponent h η c n ≫ G'.obj.map (c ⊴ₗ f) :=
  (η.natTrans.app c).naturality f

/-- `ofLeftActionComponent` is natural in the acting variable. -/
theorem ofLeftActionComponent_naturality_left {G G' : (rightExactLinear k N L).FullSubcategory}
    (η : ((ofLeftAction k C N h).postcompFunctor L).obj G ⟶
      ((ofLeftAction k C N h).postcompFunctor L).obj G') {c c' : C} (g : c ⟶ c') (n : N) :
    G.obj.map (g ⊵ₗ n) ≫ ofLeftActionComponent h η c' n =
      ofLeftActionComponent h η c n ≫ G'.obj.map (g ⊵ₗ n) :=
  congrArg (fun t => t.app n) (η.natTrans.naturality g)

/-- `ofLeftActionComponent` commutes with the associator of the action: this is the
compatibility of a balanced transformation with the balancings. -/
theorem ofLeftActionComponent_comm {G G' : (rightExactLinear k N L).FullSubcategory}
    (η : ((ofLeftAction k C N h).postcompFunctor L).obj G ⟶
      ((ofLeftAction k C N h).postcompFunctor L).obj G') (c c' : C) (n : N) :
    G.obj.map (αₗ c c' n).hom ≫ ofLeftActionComponent h η c (c' ⊙ₗ n) =
      ofLeftActionComponent h η (c ⊗ c') n ≫ G'.obj.map (αₗ c c' n).hom :=
  η.comm c c' n

/-- Composition with the action functor `C × N → N` is full: a balanced transformation
between two composites comes from the transformation read off at the unit object. -/
instance ofLeftAction_postcompFunctor_full :
    ((ofLeftAction k C N h).postcompFunctor L).Full where
  map_surjective {G G'} η := by
    refine ⟨ObjectProperty.homMk
      { app := LeftActionUnit.descApp (ofLeftActionComponent h η)
        naturality := fun n n' f => LeftActionUnit.descApp_naturality _
          (fun f => ofLeftActionComponent_naturality_right h η (𝟙_ C) f) f }, ?_⟩
    apply Hom.ext
    ext c n
    exact LeftActionUnit.descApp_action _ (ofLeftActionComponent_naturality_left h η)
      (ofLeftActionComponent_comm h η) c n

/-- A balanced functor `F` on `C × N` is isomorphic, as a balanced functor, to the action
`C × N → N` followed by its restriction `F (𝟙_ C, -)` to the unit object. -/
def ofLeftActionPostcompIso (F : BalancedFunctor k C C N L) :
    (ofLeftAction k C N h).postcomp (F.functor.obj (𝟙_ C)) (F.isRightExactBilinear.1 (𝟙_ C)) ≅
      F :=
  isoMk
    (NatIso.ofComponents (fun c => NatIso.ofComponents
      (fun n => LeftActionUnit.unitIso F.functor F.balancing c n)
      (fun {n n'} f => LeftActionUnit.unitIso_naturality_right F.balancing_naturality c f))
      (fun {c c'} g => by
        ext n
        exact LeftActionUnit.unitIso_naturality_left F.balancing_naturality g n))
    (fun c c' n => LeftActionUnit.unitIso_comm F.balancing_naturality F.pentagon c c' n)

/-- Composition with the action functor `C × N → N` is essentially surjective: a balanced
functor `F` on `C × N` is isomorphic to the composite of the action with `F (𝟙_ C, -)`. -/
instance ofLeftAction_postcompFunctor_essSurj :
    ((ofLeftAction k C N h).postcompFunctor L).EssSurj where
  mem_essImage F :=
    ⟨⟨F.functor.obj (𝟙_ C), F.isRightExactBilinear.1 (𝟙_ C)⟩, ⟨ofLeftActionPostcompIso h F⟩⟩

/-- The left unit law for balanced functors: composition with the action functor
`C × N → N` is an equivalence from the right exact linear functors `N ⥤ L` to the
`C`-balanced functors `C × N → L`, for every `k`-linear category `L`. -/
theorem ofLeftAction_postcompFunctor_isEquivalence :
    ((ofLeftAction k C N h).postcompFunctor L).IsEquivalence where

end leftUnit

section rightUnit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M))

/-- Composition with the action functor `M × C → M` sends a transformation `θ` of functors
on `M` to the family `θ (m ⊙ᵣ c)`. -/
theorem ofRightAction_postcompFunctor_map_app
    {G G' : (rightExactLinear k M L).FullSubcategory} (θ : G ⟶ G') (m : M) (c : C) :
    ((((ofRightAction k C M h).postcompFunctor L).map θ).natTrans.app m).app c =
      θ.hom.app (m ⊙ᵣ c) := rfl

/-- Composition with the action functor `M × C → M` is faithful: a transformation of
functors on `M` is determined by its components at the objects `m ⊙ᵣ c`. -/
instance ofRightAction_postcompFunctor_faithful :
    ((ofRightAction k C M h).postcompFunctor L).Faithful where
  map_injective {G G'} θ θ' e := by
    apply ObjectProperty.hom_ext
    refine RightActionUnit.natTrans_ext_of_unit (C := C) fun m => ?_
    rw [← ofRightAction_postcompFunctor_map_app h θ,
      ← ofRightAction_postcompFunctor_map_app h θ', e]

/-- The components of a balanced transformation between two composites with the action
functor `M × C → M`, as morphisms `G (m ⊙ᵣ c) ⟶ G' (m ⊙ᵣ c)`. -/
def ofRightActionComponent {G G' : (rightExactLinear k M L).FullSubcategory}
    (η : ((ofRightAction k C M h).postcompFunctor L).obj G ⟶
      ((ofRightAction k C M h).postcompFunctor L).obj G') (m : M) (c : C) :
    G.obj.obj (m ⊙ᵣ c) ⟶ G'.obj.obj (m ⊙ᵣ c) :=
  (η.natTrans.app m).app c

/-- `ofRightActionComponent` is natural in the acting variable. -/
theorem ofRightActionComponent_naturality_right
    {G G' : (rightExactLinear k M L).FullSubcategory}
    (η : ((ofRightAction k C M h).postcompFunctor L).obj G ⟶
      ((ofRightAction k C M h).postcompFunctor L).obj G') (m : M) {c c' : C} (g : c ⟶ c') :
    G.obj.map (m ⊴ᵣ g) ≫ ofRightActionComponent h η m c' =
      ofRightActionComponent h η m c ≫ G'.obj.map (m ⊴ᵣ g) :=
  (η.natTrans.app m).naturality g

/-- `ofRightActionComponent` is natural in the module variable. -/
theorem ofRightActionComponent_naturality_left
    {G G' : (rightExactLinear k M L).FullSubcategory}
    (η : ((ofRightAction k C M h).postcompFunctor L).obj G ⟶
      ((ofRightAction k C M h).postcompFunctor L).obj G') {m m' : M} (f : m ⟶ m') (c : C) :
    G.obj.map (f ⊵ᵣ c) ≫ ofRightActionComponent h η m' c =
      ofRightActionComponent h η m c ≫ G'.obj.map (f ⊵ᵣ c) :=
  congrArg (fun t => t.app c) (η.natTrans.naturality f)

/-- `ofRightActionComponent` commutes with the associator of the action: this is the
compatibility of a balanced transformation with the balancings. -/
theorem ofRightActionComponent_comm {G G' : (rightExactLinear k M L).FullSubcategory}
    (η : ((ofRightAction k C M h).postcompFunctor L).obj G ⟶
      ((ofRightAction k C M h).postcompFunctor L).obj G') (m : M) (c c' : C) :
    G.obj.map (αᵣ m c c').inv ≫ ofRightActionComponent h η m (c ⊗ c') =
      ofRightActionComponent h η (m ⊙ᵣ c) c' ≫ G'.obj.map (αᵣ m c c').inv :=
  η.comm m c c'

/-- Composition with the action functor `M × C → M` is full: a balanced transformation
between two composites comes from the transformation read off at the unit object. -/
instance ofRightAction_postcompFunctor_full :
    ((ofRightAction k C M h).postcompFunctor L).Full where
  map_surjective {G G'} η := by
    refine ⟨ObjectProperty.homMk
      { app := RightActionUnit.descApp (ofRightActionComponent h η)
        naturality := fun m m' f => RightActionUnit.descApp_naturality _
          (fun f => ofRightActionComponent_naturality_left h η f (𝟙_ C)) f }, ?_⟩
    apply Hom.ext
    ext m c
    exact RightActionUnit.descApp_action _ (ofRightActionComponent_naturality_right h η)
      (ofRightActionComponent_comm h η) m c

/-- A balanced functor `F` on `M × C` is isomorphic, as a balanced functor, to the action
`M × C → M` followed by its restriction `F (-, 𝟙_ C)` to the unit object. -/
def ofRightActionPostcompIso (F : BalancedFunctor k C M C L) :
    (ofRightAction k C M h).postcomp (F.functor.flip.obj (𝟙_ C))
        (F.isRightExactBilinear.2 (𝟙_ C)) ≅ F :=
  isoMk
    (NatIso.ofComponents (fun m => NatIso.ofComponents
      (fun c => RightActionUnit.unitIso F.functor F.balancing m c)
      (fun {c c'} g => RightActionUnit.unitIso_naturality_right F.balancing_naturality m g))
      (fun {m m'} f => by
        ext c
        exact RightActionUnit.unitIso_naturality_left F.balancing_naturality f c))
    (fun m c c' => RightActionUnit.unitIso_comm F.balancing_naturality F.pentagon m c c')

/-- Composition with the action functor `M × C → M` is essentially surjective: a balanced
functor `F` on `M × C` is isomorphic to the composite of the action with `F (-, 𝟙_ C)`. -/
instance ofRightAction_postcompFunctor_essSurj :
    ((ofRightAction k C M h).postcompFunctor L).EssSurj where
  mem_essImage F :=
    ⟨⟨F.functor.flip.obj (𝟙_ C), F.isRightExactBilinear.2 (𝟙_ C)⟩,
      ⟨ofRightActionPostcompIso h F⟩⟩

/-- The right unit law for balanced functors: composition with the action functor
`M × C → M` is an equivalence from the right exact linear functors `M ⥤ L` to the
`C`-balanced functors `M × C → L`, for every `k`-linear category `L`. -/
theorem ofRightAction_postcompFunctor_isEquivalence :
    ((ofRightAction k C M h).postcompFunctor L).IsEquivalence where

end rightUnit

end BalancedFunctor

end TensorCat


end

section

/-!
## Unit laws for the relative Deligne tensor product

A monoidal category `C` acting on an abelian category `N` from the left exhibits `N` as the
relative Deligne tensor product of `C` and `N` over `C`, through the action functor
`C × N → N`; likewise a right action `M × C → M` exhibits `M` as the product of `M` and `C`
over `C`. These are the laws `C ⊠_C N ≃ N` and `M ⊠_C C ≃ M`, which make the regular
bimodule category a unit for the composition of bimodule categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- The left unit law `C ⊠_C N ≃ N`: the action functor `C × N → N` of a left `C`-module
category `N` that is abelian, the action being right exact and linear in each variable,
exhibits `N` as a relative Deligne tensor product of `C` and `N` over `C`. -/
theorem isRelativeDeligneProduct_ofLeftAction {N : Type u} [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction C N]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N))
    (hN : ∃ a : Abelian N, a.toPreadditive = ‹Preadditive N›) :
    IsRelativeDeligneProduct k (BalancedFunctor.ofLeftAction k C N h) where
  abelian := hN
  isEquivalence _ _ _ _ := BalancedFunctor.ofLeftAction_postcompFunctor_isEquivalence h

/-- The right unit law `M ⊠_C C ≃ M`: the action functor `M × C → M` of a right `C`-module
category `M` that is abelian, the action being right exact and linear in each variable,
exhibits `M` as a relative Deligne tensor product of `M` and `C` over `C`. -/
theorem isRelativeDeligneProduct_ofRightAction {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction C M]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M))
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›) :
    IsRelativeDeligneProduct k (BalancedFunctor.ofRightAction k C M h) where
  abelian := hM
  isEquivalence _ _ _ _ := BalancedFunctor.ofRightAction_postcompFunctor_isEquivalence h

end TensorCat


end

section

/-!
## Precomposition with a right exact linear equivalence

A right exact linear functor `G : P ⥤ P'` induces, for every linear category `L`, a functor
from the category of right exact linear functors `P' ⥤ L` to the category of right exact
linear functors `P ⥤ L` (`TensorCat.precompRightExactLinear`). These functors are
equivalences when `G` is an equivalence.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Precomposition with a right exact linear equivalence is an equivalence between the
categories of right exact linear functors. -/
theorem precompRightExactLinear_isEquivalence (G : P ⥤ P') [G.IsEquivalence]
    (hG : IsRightExactLinear k G) (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    (precompRightExactLinear G hG L).IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
  full := Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
  essSurj :=
    ⟨fun H => ⟨⟨G.inv ⋙ H.obj,
      (IsRightExactLinear.inverse G.asEquivalence hG).comp H.property⟩,
      ⟨ObjectProperty.isoMk _ ((Functor.associator G G.inv H.obj).symm ≪≫
        Functor.isoWhiskerRight G.asEquivalence.unitIso.symm H.obj ≪≫ H.obj.leftUnitor)⟩⟩⟩

end TensorCat


end

section

/-!
## The Deligne tensor product followed by an equivalence

The universal property of a right exact bilinear functor `T : M × N → P` passes to the
composite `G ∘ T` with a right exact linear equivalence `G : P ⥤ P'`. The converse and the
uniqueness of the Deligne tensor product are in `Canon.Lemmas.TensorCat.DeligneUnique`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

namespace IsDeligneTensorProduct

/-- A universal right exact bilinear functor followed by a right exact linear equivalence
is universal. -/
theorem postcomp_of_isEquivalence {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T)
    (G : P ⥤ P') [G.IsEquivalence] (hG : IsRightExactLinear k G) :
    IsDeligneTensorProduct k (T ⋙ (Functor.whiskeringRight N P P').obj G) where
  isRightExactBilinear := h.isRightExactBilinear.postcomp hG
  abelian := by
    obtain ⟨a, ha⟩ := h.abelian
    subst ha
    have : HasFiniteProducts P' :=
      ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence G.inv⟩
    exact ⟨abelianOfEquivalence G.inv, rfl⟩
  isEquivalence L _ _ _ := by
    have := h.isEquivalence L
    have := precompRightExactLinear_isEquivalence G hG L
    exact Functor.isEquivalence_of_iso
      (postcompBilinearCompIso T h.isRightExactBilinear G hG L).symm

end IsDeligneTensorProduct

end TensorCat

end

section

/-!
## Uniqueness of the relative Deligne tensor product

Let `B : M × N → P` be a universal `C`-balanced functor. The universal property is invariant
under isomorphism of balanced functors, and for a right exact linear functor `G : P ⥤ P'`
the composite `G ∘ B` is again universal exactly when `G` is an equivalence. Hence two
relative Deligne tensor products of the same module categories are equivalent, by an
equivalence that carries one universal balanced functor to the other.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

namespace BalancedFunctor

/-- Isomorphic balanced functors have isomorphic composites with a right exact linear
functor. -/
def postcompIso {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    {B B' : BalancedFunctor k C M N P} (φ : B ≅ B') (G : P ⥤ L) (hG : IsRightExactLinear k G) :
    B.postcomp G hG ≅ B'.postcomp G hG :=
  isoMk (Functor.isoWhiskerRight (functorIso φ) ((Functor.whiskeringRight N P L).obj G))
    fun m c n => by
      change G.map (B.balancing m c n).hom ≫ G.map ((φ.hom.natTrans.app m).app (c ⊙ₗ n)) =
        G.map ((φ.hom.natTrans.app (m ⊙ᵣ c)).app n) ≫ G.map (B'.balancing m c n).hom
      rw [← G.map_comp, ← G.map_comp, φ.hom.comm]

/-- Isomorphic balanced functors have isomorphic postcomposition functors. -/
def postcompFunctorIsoOfIso {B B' : BalancedFunctor k C M N P} (φ : B ≅ B') (L : Type u)
    [Category.{v} L] [Preadditive L] [Linear k L] :
    B.postcompFunctor L ≅ B'.postcompFunctor L :=
  NatIso.ofComponents (fun H => postcompIso φ H.obj H.property) fun {H H'} θ => by
    apply Hom.ext
    ext m n
    exact (θ.hom.naturality ((φ.hom.natTrans.app m).app n)).symm

/-- Postcomposition with `G ∘ B` is precomposition with `G` followed by postcomposition
with `B`. -/
def postcompPostcompFunctorIso (B : BalancedFunctor k C M N P) (G : P ⥤ P')
    (hG : IsRightExactLinear k G) (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    (B.postcomp G hG).postcompFunctor L ≅
      precompRightExactLinear G hG L ⋙ B.postcompFunctor L :=
  NatIso.ofComponents
    (fun H => isoMk (Iso.refl _) fun m c n => by
      change H.obj.map (G.map (B.balancing m c n).hom) ≫ 𝟙 _ =
        𝟙 _ ≫ H.obj.map (G.map (B.balancing m c n).hom)
      rw [Category.comp_id, Category.id_comp])
    fun {H H'} θ => by
      apply Hom.ext
      ext m n
      change θ.hom.app (G.obj ((B.functor.obj m).obj n)) ≫ 𝟙 _ =
        𝟙 _ ≫ θ.hom.app (G.obj ((B.functor.obj m).obj n))
      rw [Category.comp_id, Category.id_comp]

end BalancedFunctor

namespace IsRelativeDeligneProduct

/-- The universal property of the relative Deligne tensor product is invariant under
isomorphism of balanced functors. -/
theorem of_iso {B B' : BalancedFunctor k C M N P} (φ : B ≅ B')
    (h : IsRelativeDeligneProduct k B) : IsRelativeDeligneProduct k B' where
  abelian := h.abelian
  isEquivalence L _ _ _ := by
    have := h.isEquivalence L
    exact Functor.isEquivalence_of_iso (BalancedFunctor.postcompFunctorIsoOfIso φ L)

/-- A universal balanced functor followed by a right exact linear equivalence is
universal. -/
theorem postcomp_of_isEquivalence {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) (G : P ⥤ P') [G.IsEquivalence]
    (hG : IsRightExactLinear k G) : IsRelativeDeligneProduct k (B.postcomp G hG) where
  abelian := by
    obtain ⟨a, ha⟩ := h.abelian
    subst ha
    have : HasFiniteProducts P' :=
      ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence G.inv⟩
    exact ⟨abelianOfEquivalence G.inv, rfl⟩
  isEquivalence L _ _ _ := by
    have := h.isEquivalence L
    have := precompRightExactLinear_isEquivalence G hG L
    exact Functor.isEquivalence_of_iso (B.postcompPostcompFunctorIso G hG L).symm

/-- If a universal balanced functor followed by a right exact linear functor `G` is again
universal, then `G` is an equivalence. -/
theorem isEquivalence_of_postcomp {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) (G : P ⥤ P') (hG : IsRightExactLinear k G)
    (h' : IsRelativeDeligneProduct k (B.postcomp G hG)) : G.IsEquivalence := by
  have key : ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L],
      (precompRightExactLinear G hG L).IsEquivalence := by
    intro L _ _ _
    have := h.isEquivalence L
    have := h'.isEquivalence L
    have : (precompRightExactLinear G hG L ⋙ B.postcompFunctor L).IsEquivalence :=
      Functor.isEquivalence_of_iso (B.postcompPostcompFunctorIso G hG L)
    exact Functor.isEquivalence_of_comp_right _ (B.postcompFunctor L)
  obtain ⟨a, ha⟩ := h.abelian
  obtain ⟨a', ha'⟩ := h'.abelian
  subst ha ha'
  have := key P
  have := key P'
  exact isEquivalence_of_precompRightExactLinear G hG inferInstance inferInstance inferInstance

/-- The relative Deligne tensor product is unique up to equivalence: two universal balanced
functors out of `M × N` differ by a right exact linear equivalence of their targets. -/
theorem exists_equivalence {B : BalancedFunctor k C M N P} {B' : BalancedFunctor k C M N P'}
    (h : IsRelativeDeligneProduct k B) (h' : IsRelativeDeligneProduct k B') :
    ∃ (e : P ≌ P') (he : IsRightExactLinear k e.functor),
      Nonempty (B.postcomp e.functor he ≅ B') := by
  obtain ⟨a', ha'⟩ := h'.abelian
  subst ha'
  have := h.isEquivalence P'
  let G := (B.postcompFunctor P').objPreimage B'
  let φ : B.postcomp G.obj G.property ≅ B' := (B.postcompFunctor P').objObjPreimageIso B'
  have hG : G.obj.IsEquivalence :=
    h.isEquivalence_of_postcomp G.obj G.property (h'.of_iso φ.symm)
  exact ⟨G.obj.asEquivalence, G.property, ⟨φ⟩⟩

end IsRelativeDeligneProduct

end TensorCat


end


section

/-!
## Restriction of a balanced functor along module functors

Let `B : M' × N' → L` be a `C`-balanced functor, `F : M ⥤ M'` a functor that commutes with the
right actions of `C` and `G : N ⥤ N'` one that commutes with the left actions (Mathlib's
`Functor.RightLinear` and `Functor.LeftLinear`). Then `(m, n) ↦ B (F m, G n)` is balanced by

`B (F (m ⊙ᵣ c), G n) ≅ B (F m ⊙ᵣ c, G n) ≅ B (F m, c ⊙ₗ G n) ≅ B (F m, G (c ⊙ₗ n))`,

the lineator of `F`, the balancing of `B` and the lineator of `G`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [MonoidalLeftAction C N]
variable {M' : Type u} [Category.{v} M'] [MonoidalRightAction C M']
variable {N' : Type u} [Category.{v} N'] [MonoidalLeftAction C N']

/-- The lineator `δᵣ` of a functor that commutes with right actions is natural in both
variables at once. -/
theorem δᵣ_naturality_actionHom (F : M ⥤ M') [F.RightLinear C] {m m' : M} {c c' : C}
    (f : m ⟶ m') (g : c ⟶ c') :
    F.map (f ⊙ᵣₘ g) ≫ δᵣ F m' c' = δᵣ F m c ≫ (F.map f ⊙ᵣₘ g) := by
  rw [MonoidalRightAction.actionHom_def, F.map_comp, Category.assoc, δᵣ_naturality_right,
    δᵣ_naturality_left_assoc, MonoidalRightAction.actionHom_def]

/-- The lineator `μₗ` of a functor that commutes with left actions is natural in both
variables at once. -/
theorem μₗ_naturality_actionHom (G : N ⥤ N') [G.LeftLinear C] {c c' : C} {n n' : N}
    (g : c ⟶ c') (h : n ⟶ n') :
    (g ⊙ₗₘ G.map h) ≫ μₗ G c' n' = μₗ G c n ≫ G.map (g ⊙ₗₘ h) := by
  rw [MonoidalLeftAction.actionHom_def, Category.assoc, μₗ_naturality_right,
    μₗ_naturality_left_assoc, ← G.map_comp, ← MonoidalLeftAction.actionHom_def]

namespace BalancedFunctor

variable [Preadditive M'] [Linear k M'] [Preadditive N'] [Linear k N']
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The balancing of the restriction of a balanced functor `B` on `M' × N'` along a right
module functor `F : M ⥤ M'` and a left module functor `G : N ⥤ N'`: the composite
`B (F (m ⊙ᵣ c), G n) ≅ B (F m ⊙ᵣ c, G n) ≅ B (F m, c ⊙ₗ G n) ≅ B (F m, G (c ⊙ₗ n))` of
the lineator of `F`, the balancing of `B` and the lineator of `G`. -/
noncomputable def restrictBalancing (B : BalancedFunctor k C M' N' L) (F : M ⥤ M')
    [F.RightLinear C] (G : N ⥤ N') [G.LeftLinear C] (m : M) (c : C) (n : N) :
    (B.functor.obj (F.obj (m ⊙ᵣ c))).obj (G.obj n) ≅
      (B.functor.obj (F.obj m)).obj (G.obj (c ⊙ₗ n)) :=
  (B.functor.mapIso (Functor.RightLinear.μᵣIso F m c).symm).app (G.obj n) ≪≫
    B.balancing (F.obj m) c (G.obj n) ≪≫
      (B.functor.obj (F.obj m)).mapIso (Functor.LeftLinear.μₗIso G c n)

theorem restrictBalancing_hom (B : BalancedFunctor k C M' N' L) (F : M ⥤ M')
    [F.RightLinear C] (G : N ⥤ N') [G.LeftLinear C] (m : M) (c : C) (n : N) :
    (B.restrictBalancing F G m c n).hom =
      (B.functor.map (δᵣ F m c)).app (G.obj n) ≫ (B.balancing (F.obj m) c (G.obj n)).hom ≫
        (B.functor.obj (F.obj m)).map (μₗ G c n) :=
  rfl

/-- The restricted balancing is natural in the three variables. -/
theorem restrictBalancing_naturality (B : BalancedFunctor k C M' N' L) (F : M ⥤ M')
    [F.RightLinear C] (G : N ⥤ N') [G.LeftLinear C] {m m' : M} {c c' : C} {n n' : N}
    (f : m ⟶ m') (g : c ⟶ c') (h : n ⟶ n') :
    (B.functor.map (F.map (f ⊙ᵣₘ g))).app (G.obj n) ≫
        (B.functor.obj (F.obj (m' ⊙ᵣ c'))).map (G.map h) ≫
          (B.restrictBalancing F G m' c' n').hom =
      (B.restrictBalancing F G m c n).hom ≫
        (B.functor.map (F.map f)).app (G.obj (c ⊙ₗ n)) ≫
          (B.functor.obj (F.obj m')).map (G.map (g ⊙ₗₘ h)) := by
  rw [restrictBalancing_hom, restrictBalancing_hom]
  have h1 : (B.functor.obj (F.obj (m' ⊙ᵣ c'))).map (G.map h) ≫
      (B.functor.map (δᵣ F m' c')).app (G.obj n') =
      (B.functor.map (δᵣ F m' c')).app (G.obj n) ≫
        (B.functor.obj (F.obj m' ⊙ᵣ c')).map (G.map h) :=
    (B.functor.map (δᵣ F m' c')).naturality (G.map h)
  have h2 : (B.functor.map (F.map (f ⊙ᵣₘ g))).app (G.obj n) ≫
      (B.functor.map (δᵣ F m' c')).app (G.obj n) =
      (B.functor.map (δᵣ F m c)).app (G.obj n) ≫
        (B.functor.map (F.map f ⊙ᵣₘ g)).app (G.obj n) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, δᵣ_naturality_actionHom, Functor.map_comp,
      NatTrans.comp_app]
  have h3 := B.balancing_naturality (F.map f) g (G.map h)
  have h4 : (B.functor.obj (F.obj m')).map (g ⊙ₗₘ G.map h) ≫
      (B.functor.obj (F.obj m')).map (μₗ G c' n') =
      (B.functor.obj (F.obj m')).map (μₗ G c n) ≫
        (B.functor.obj (F.obj m')).map (G.map (g ⊙ₗₘ h)) := by
    rw [← Functor.map_comp, μₗ_naturality_actionHom, Functor.map_comp]
  have h5 : (B.functor.map (F.map f)).app (c ⊙ₗ G.obj n) ≫
      (B.functor.obj (F.obj m')).map (μₗ G c n) =
      (B.functor.obj (F.obj m)).map (μₗ G c n) ≫
        (B.functor.map (F.map f)).app (G.obj (c ⊙ₗ n)) :=
    ((B.functor.map (F.map f)).naturality (μₗ G c n)).symm
  calc
    _ = (B.functor.map (F.map (f ⊙ᵣₘ g))).app (G.obj n) ≫
          ((B.functor.obj (F.obj (m' ⊙ᵣ c'))).map (G.map h) ≫
            (B.functor.map (δᵣ F m' c')).app (G.obj n')) ≫
              (B.balancing (F.obj m') c' (G.obj n')).hom ≫
                (B.functor.obj (F.obj m')).map (μₗ G c' n') := by
      simp only [Category.assoc]
    _ = ((B.functor.map (F.map (f ⊙ᵣₘ g))).app (G.obj n) ≫
          (B.functor.map (δᵣ F m' c')).app (G.obj n)) ≫
            (B.functor.obj (F.obj m' ⊙ᵣ c')).map (G.map h) ≫
              (B.balancing (F.obj m') c' (G.obj n')).hom ≫
                (B.functor.obj (F.obj m')).map (μₗ G c' n') := by
      rw [h1]
      simp only [Category.assoc]
    _ = (B.functor.map (δᵣ F m c)).app (G.obj n) ≫
          ((B.functor.map (F.map f ⊙ᵣₘ g)).app (G.obj n) ≫
            (B.functor.obj (F.obj m' ⊙ᵣ c')).map (G.map h) ≫
              (B.balancing (F.obj m') c' (G.obj n')).hom) ≫
                (B.functor.obj (F.obj m')).map (μₗ G c' n') := by
      rw [h2]
      simp only [Category.assoc]
    _ = (B.functor.map (δᵣ F m c)).app (G.obj n) ≫
          (B.balancing (F.obj m) c (G.obj n)).hom ≫
            (B.functor.map (F.map f)).app (c ⊙ₗ G.obj n) ≫
              ((B.functor.obj (F.obj m')).map (g ⊙ₗₘ G.map h) ≫
                (B.functor.obj (F.obj m')).map (μₗ G c' n')) := by
      rw [h3]
      simp only [Category.assoc]
    _ = (B.functor.map (δᵣ F m c)).app (G.obj n) ≫
          (B.balancing (F.obj m) c (G.obj n)).hom ≫
            ((B.functor.map (F.map f)).app (c ⊙ₗ G.obj n) ≫
              (B.functor.obj (F.obj m')).map (μₗ G c n)) ≫
                (B.functor.obj (F.obj m')).map (G.map (g ⊙ₗₘ h)) := by
      rw [h4]
      simp only [Category.assoc]
    _ = _ := by
      rw [h5]
      simp only [Category.assoc]

/-- The restricted balancing satisfies the pentagon. -/
theorem restrictBalancing_pentagon (B : BalancedFunctor k C M' N' L) (F : M ⥤ M')
    [F.RightLinear C] (G : N ⥤ N') [G.LeftLinear C] (m : M) (c c' : C) (n : N) :
    (B.functor.map (F.map (αᵣ m c c').hom)).app (G.obj n) ≫
        (B.restrictBalancing F G (m ⊙ᵣ c) c' n).hom ≫
          (B.restrictBalancing F G m c (c' ⊙ₗ n)).hom =
      (B.restrictBalancing F G m (c ⊗ c') n).hom ≫
        (B.functor.obj (F.obj m)).map (G.map (αₗ c c' n).hom) := by
  simp only [restrictBalancing_hom]
  -- the lineator of `F` at `(m, c)` moves to the left of the lineator of `G` at `(c', n)`
  have ha : (B.functor.obj (F.obj (m ⊙ᵣ c))).map (μₗ G c' n) ≫
      (B.functor.map (δᵣ F m c)).app (G.obj (c' ⊙ₗ n)) =
      (B.functor.map (δᵣ F m c)).app (c' ⊙ₗ G.obj n) ≫
        (B.functor.obj (F.obj m ⊙ᵣ c)).map (μₗ G c' n) :=
    (B.functor.map (δᵣ F m c)).naturality (μₗ G c' n)
  -- and to the left of the first balancing
  have hb : (B.balancing (F.obj (m ⊙ᵣ c)) c' (G.obj n)).hom ≫
      (B.functor.map (δᵣ F m c)).app (c' ⊙ₗ G.obj n) =
      (B.functor.map (δᵣ F m c ⊵ᵣ c')).app (G.obj n) ≫
        (B.balancing (F.obj m ⊙ᵣ c) c' (G.obj n)).hom := by
    have h := B.balancing_naturality (δᵣ F m c) (𝟙 c') (𝟙 (G.obj n))
    simpa using h.symm
  -- associativity of the lineator of `F`
  have hc : (B.functor.map (F.map (αᵣ m c c').hom)).app (G.obj n) ≫
      (B.functor.map (δᵣ F (m ⊙ᵣ c) c')).app (G.obj n) ≫
        (B.functor.map (δᵣ F m c ⊵ᵣ c')).app (G.obj n) =
      (B.functor.map (δᵣ F m (c ⊗ c'))).app (G.obj n) ≫
        (B.functor.map (αᵣ (F.obj m) c c').hom).app (G.obj n) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      ← NatTrans.comp_app, ← Functor.map_comp, δᵣ_associativity]
  -- the lineator of `G` at `(c', n)` moves to the right of the second balancing
  have hd : (B.functor.obj (F.obj m ⊙ᵣ c)).map (μₗ G c' n) ≫
      (B.balancing (F.obj m) c (G.obj (c' ⊙ₗ n))).hom =
      (B.balancing (F.obj m) c (c' ⊙ₗ G.obj n)).hom ≫
        (B.functor.obj (F.obj m)).map (c ⊴ₗ μₗ G c' n) := by
    have h := B.balancing_naturality (𝟙 (F.obj m)) (𝟙 c) (μₗ G c' n)
    simpa using h
  -- associativity of the lineator of `G`
  have he : (B.functor.obj (F.obj m)).map (αₗ c c' (G.obj n)).hom ≫
      (B.functor.obj (F.obj m)).map (c ⊴ₗ μₗ G c' n) ≫
        (B.functor.obj (F.obj m)).map (μₗ G c (c' ⊙ₗ n)) =
      (B.functor.obj (F.obj m)).map (μₗ G (c ⊗ c') n) ≫
        (B.functor.obj (F.obj m)).map (G.map (αₗ c c' n).hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, μₗ_associativity]
  have hp := B.pentagon (F.obj m) c c' (G.obj n)
  calc
    _ = (B.functor.map (F.map (αᵣ m c c').hom)).app (G.obj n) ≫
          (B.functor.map (δᵣ F (m ⊙ᵣ c) c')).app (G.obj n) ≫
            (B.balancing (F.obj (m ⊙ᵣ c)) c' (G.obj n)).hom ≫
              ((B.functor.obj (F.obj (m ⊙ᵣ c))).map (μₗ G c' n) ≫
                (B.functor.map (δᵣ F m c)).app (G.obj (c' ⊙ₗ n))) ≫
                  (B.balancing (F.obj m) c (G.obj (c' ⊙ₗ n))).hom ≫
                    (B.functor.obj (F.obj m)).map (μₗ G c (c' ⊙ₗ n)) := by
      simp only [Category.assoc]
    _ = (B.functor.map (F.map (αᵣ m c c').hom)).app (G.obj n) ≫
          (B.functor.map (δᵣ F (m ⊙ᵣ c) c')).app (G.obj n) ≫
            ((B.balancing (F.obj (m ⊙ᵣ c)) c' (G.obj n)).hom ≫
              (B.functor.map (δᵣ F m c)).app (c' ⊙ₗ G.obj n)) ≫
                ((B.functor.obj (F.obj m ⊙ᵣ c)).map (μₗ G c' n) ≫
                  (B.balancing (F.obj m) c (G.obj (c' ⊙ₗ n))).hom) ≫
                    (B.functor.obj (F.obj m)).map (μₗ G c (c' ⊙ₗ n)) := by
      rw [ha]
      simp only [Category.assoc]
    _ = ((B.functor.map (F.map (αᵣ m c c').hom)).app (G.obj n) ≫
          (B.functor.map (δᵣ F (m ⊙ᵣ c) c')).app (G.obj n) ≫
            (B.functor.map (δᵣ F m c ⊵ᵣ c')).app (G.obj n)) ≫
              (B.balancing (F.obj m ⊙ᵣ c) c' (G.obj n)).hom ≫
                (B.balancing (F.obj m) c (c' ⊙ₗ G.obj n)).hom ≫
                  (B.functor.obj (F.obj m)).map (c ⊴ₗ μₗ G c' n) ≫
                    (B.functor.obj (F.obj m)).map (μₗ G c (c' ⊙ₗ n)) := by
      rw [hb, hd]
      simp only [Category.assoc]
    _ = (B.functor.map (δᵣ F m (c ⊗ c'))).app (G.obj n) ≫
          ((B.functor.map (αᵣ (F.obj m) c c').hom).app (G.obj n) ≫
            (B.balancing (F.obj m ⊙ᵣ c) c' (G.obj n)).hom ≫
              (B.balancing (F.obj m) c (c' ⊙ₗ G.obj n)).hom) ≫
                (B.functor.obj (F.obj m)).map (c ⊴ₗ μₗ G c' n) ≫
                  (B.functor.obj (F.obj m)).map (μₗ G c (c' ⊙ₗ n)) := by
      rw [hc]
      simp only [Category.assoc]
    _ = (B.functor.map (δᵣ F m (c ⊗ c'))).app (G.obj n) ≫
          (B.balancing (F.obj m) (c ⊗ c') (G.obj n)).hom ≫
            ((B.functor.obj (F.obj m)).map (αₗ c c' (G.obj n)).hom ≫
              (B.functor.obj (F.obj m)).map (c ⊴ₗ μₗ G c' n) ≫
                (B.functor.obj (F.obj m)).map (μₗ G c (c' ⊙ₗ n))) := by
      rw [hp]
      simp only [Category.assoc]
    _ = _ := by
      rw [he]
      simp only [Category.assoc]

/-- The restricted balancing satisfies the triangle. -/
theorem restrictBalancing_triangle (B : BalancedFunctor k C M' N' L) (F : M ⥤ M')
    [F.RightLinear C] (G : N ⥤ N') [G.LeftLinear C] (m : M) (n : N) :
    (B.restrictBalancing F G m (𝟙_ C) n).hom ≫
        (B.functor.obj (F.obj m)).map (G.map (λₗ n).hom) =
      (B.functor.map (F.map (ρᵣ m).hom)).app (G.obj n) := by
  rw [restrictBalancing_hom]
  have h1 : (B.functor.obj (F.obj m)).map (μₗ G (𝟙_ C) n) ≫
      (B.functor.obj (F.obj m)).map (G.map (λₗ n).hom) =
      (B.functor.obj (F.obj m)).map (λₗ (G.obj n)).hom := by
    rw [← Functor.map_comp, ← μₗ_unitality]
  have h2 := B.triangle (F.obj m) (G.obj n)
  have h3 : (B.functor.map (δᵣ F m (𝟙_ C))).app (G.obj n) ≫
      (B.functor.map (ρᵣ (F.obj m)).hom).app (G.obj n) =
      (B.functor.map (F.map (ρᵣ m).hom)).app (G.obj n) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, δᵣ_unitality_hom]
  simp only [Category.assoc]
  rw [h1, h2, h3]

end BalancedFunctor

end TensorCat

end
