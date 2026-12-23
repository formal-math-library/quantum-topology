/-
Equivalences of categories of left modules induced by left translation.
-/
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Left translation of modules

Let `A` and `A'` be algebras of a monoidal category `C` and `h` an object with an isomorphism
`φ : A' ⊗ h ≅ h ⊗ A` compatible with the units and the products. Tensoring with `h` on the
left is then a functor from left `A`-modules to left `A'`-modules which commutes with the
right action of `C`, and an equivalence when tensoring with `h` is one.

* `TensorCat.LeftTranslation.functor`: the functor, with `TensorCat.LeftTranslation.rightLinear`.
* `TensorCat.LeftTranslation.isEquivalence_functor`: it is an equivalence.
-/

universe v u w

open CategoryTheory MonoidalCategory MonoidalRightAction
open scoped MonObj

namespace TensorCat

namespace LeftTranslation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' : C} [MonObj A] [MonObj A']
  {h : C}

/-- The isomorphism `A' ⊗ h ≅ h ⊗ A` respects the units and the products. -/
structure IsIntertwiner (φ : A' ⊗ h ≅ h ⊗ A) : Prop where
  /-- Compatibility with the units. -/
  unit : η[A'] ▷ h ≫ φ.hom = (λ_ h).hom ≫ (ρ_ h).inv ≫ h ◁ η[A]
  /-- Compatibility with the products. -/
  mul : μ[A'] ▷ h ≫ φ.hom =
    (α_ A' A' h).hom ≫ A' ◁ φ.hom ≫ (α_ A' h A).inv ≫ φ.hom ▷ A ≫ (α_ h A A).hom ≫ h ◁ μ[A]

/-- The intertwiner on an object `X`. -/
def interchange (φ : A' ⊗ h ≅ h ⊗ A) (X : C) : A' ⊗ h ⊗ X ≅ h ⊗ A ⊗ X :=
  (α_ A' h X).symm ≪≫ whiskerRightIso φ X ≪≫ α_ h A X

omit [MonObj A] [MonObj A'] in
/-- The intertwiner on objects is natural. -/
theorem interchange_naturality (φ : A' ⊗ h ≅ h ⊗ A) {X Y : C} (f : X ⟶ Y) :
    A' ◁ h ◁ f ≫ (interchange φ Y).hom = (interchange φ X).hom ≫ h ◁ A ◁ f := by
  simp only [interchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

/-- The unit passes the intertwiner on an object. -/
theorem interchange_unit {φ : A' ⊗ h ≅ h ⊗ A} (hφ : IsIntertwiner φ) (X : C) :
    η[A'] ▷ (h ⊗ X) ≫ (interchange φ X).hom =
      (λ_ (h ⊗ X)).hom ≫ h ◁ ((λ_ X).inv ≫ η[A] ▷ X) := by
  simp only [interchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hφ.unit]
  monoidal

/-- The product passes the intertwiner on an object. -/
theorem interchange_mul {φ : A' ⊗ h ≅ h ⊗ A} (hφ : IsIntertwiner φ) (X : C) :
    μ[A'] ▷ (h ⊗ X) ≫ (interchange φ X).hom =
      (α_ A' A' (h ⊗ X)).hom ≫ A' ◁ (interchange φ X).hom ≫ (interchange φ (A ⊗ X)).hom ≫
        h ◁ ((α_ A A X).inv ≫ μ[A] ▷ X) := by
  simp only [interchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hφ.mul]
  monoidal

/-- The action of `A'` on `h ⊗ X` for a left `A`-module `X`. -/
@[instance_reducible]
def translateObj {φ : A' ⊗ h ≅ h ⊗ A} (hφ : IsIntertwiner φ) (N : Mod C A) :
    ModObj A' (h ⊗ N.X) where
  smul := (interchange φ N.X).hom ≫ h ◁ γ[A, N.X]
  one_smul := by
    change η[A'] ▷ (h ⊗ N.X) ≫ (interchange φ N.X).hom ≫ h ◁ γ[A, N.X] = (λ_ (h ⊗ N.X)).hom
    rw [← Category.assoc, interchange_unit hφ, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
      show η[A] ▷ N.X ≫ γ[A, N.X] = (λ_ N.X).hom from ModObj.one_smul_self A N.X]
    simp
  mul_smul := by
    change μ[A'] ▷ (h ⊗ N.X) ≫ (interchange φ N.X).hom ≫ h ◁ γ[A, N.X] =
      (α_ A' A' (h ⊗ N.X)).hom ≫ A' ◁ ((interchange φ N.X).hom ≫ h ◁ γ[A, N.X]) ≫
        (interchange φ N.X).hom ≫ h ◁ γ[A, N.X]
    have hm : h ◁ μ[A] ▷ N.X ≫ h ◁ γ[A, N.X] =
        h ◁ (α_ A A N.X).hom ≫ h ◁ A ◁ γ[A, N.X] ≫ h ◁ γ[A, N.X] := by
      simp only [← MonoidalCategory.whiskerLeft_comp]
      rw [show μ[A] ▷ N.X ≫ γ[A, N.X] = (α_ A A N.X).hom ≫ A ◁ γ[A, N.X] ≫ γ[A, N.X]
        from ModObj.mul_smul_self A N.X]
    rw [← Category.assoc, interchange_mul hφ]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hm, whiskerLeft_inv_hom_assoc, reassoc_of% (interchange_naturality φ γ[A, N.X])]
    rfl

/-- The functor `N ↦ h ⊗ N` from left `A`-modules to left `A'`-modules. -/
def functor {φ : A' ⊗ h ≅ h ⊗ A} (hφ : IsIntertwiner φ) : Mod C A ⥤ Mod C A' where
  obj N := { X := h ⊗ N.X, mod := translateObj hφ N }
  map {N N'} f := Mod.Hom.mk' (h ◁ f.hom) (by
    change ((interchange φ N.X).hom ≫ h ◁ γ[A, N.X]) ≫ h ◁ f.hom =
      A' ◁ h ◁ f.hom ≫ (interchange φ N'.X).hom ≫ h ◁ γ[A, N'.X]
    rw [reassoc_of% (interchange_naturality φ f.hom), Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      show γ[A, N.X] ≫ f.hom = A ◁ f.hom ≫ γ[A, N'.X] from f.isModHom.smul_hom])
  map_id N := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id h N.X)
  map_comp f g := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_comp h f.hom g.hom)

variable {φ : A' ⊗ h ≅ h ⊗ A} (hφ : IsIntertwiner φ)

omit [MonObj A] [MonObj A'] in
/-- The interchange commutes with the right action. -/
theorem interchange_tensor (φ : A' ⊗ h ≅ h ⊗ A) (X d : C) :
    (α_ A' (h ⊗ X) d).inv ≫ (interchange φ X).hom ▷ d ≫ (α_ h (A ⊗ X) d).hom ≫
        h ◁ (α_ A X d).hom =
      A' ◁ (α_ h X d).hom ≫ (interchange φ (X ⊗ d)).hom := by
  simp only [interchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  monoidal

/-- The associativity isomorphism, as a map of translated modules. -/
def lineator (N : Mod C A) (d : C) :
    (functor hφ).obj N ⊙ᵣ d ≅ (functor hφ).obj (N ⊙ᵣ d) :=
  let f : (functor hφ).obj N ⊙ᵣ d ⟶ (functor hφ).obj (N ⊙ᵣ d) :=
    Mod.Hom.mk' (α_ h N.X d).hom (by
      change ((α_ A' (h ⊗ N.X) d).inv ≫ ((interchange φ N.X).hom ≫ h ◁ γ[A, N.X]) ▷ d) ≫
          (α_ h N.X d).hom =
        A' ◁ (α_ h N.X d).hom ≫ (interchange φ (N.X ⊗ d)).hom ≫
          h ◁ ((α_ A N.X d).inv ≫ γ[A, N.X] ▷ d)
      rw [← reassoc_of% (interchange_tensor φ N.X d), ← MonoidalCategory.whiskerLeft_comp,
        Iso.hom_inv_id_assoc]
      simp)
  { hom := f
    inv := Mod.Hom.mk' (α_ h N.X d).inv (by
      have main : ∀ {P Q : C} (p : A' ⊗ P ⟶ P) (q : A' ⊗ Q ⟶ Q) (i : P ≅ Q),
          p ≫ i.hom = A' ◁ i.hom ≫ q → q ≫ i.inv = A' ◁ i.inv ≫ p := fun p q i hi => by
        rw [Iso.comp_inv_eq, Category.assoc, hi, whiskerLeft_inv_hom_assoc]
      exact main _ _ (α_ h N.X d) f.isModHom.smul_hom)
    hom_inv_id := Mod.hom_ext _ _ (α_ h N.X d).hom_inv_id
    inv_hom_id := Mod.hom_ext _ _ (α_ h N.X d).inv_hom_id }

/-- Left translation commutes with the right action of `C`. -/
@[instance_reducible]
def rightLinear : (functor hφ).RightLinear C where
  μᵣ N d := (lineator hφ N d).hom
  δᵣ N d := (lineator hφ N d).inv
  μᵣ_naturality_right N _ _ f := Mod.hom_ext _ _ (by
    change (h ⊗ N.X) ◁ f ≫ (α_ h N.X _).hom = (α_ h N.X _).hom ≫ h ◁ N.X ◁ f
    simp)
  μᵣ_naturality_left f d := Mod.hom_ext _ _ (by
    change (h ◁ f.hom) ▷ d ≫ (α_ h _ d).hom = (α_ h _ d).hom ≫ h ◁ (f.hom ▷ d)
    simp)
  μᵣ_associativity N d d' := Mod.hom_ext _ _ (by
    change (α_ h N.X (d ⊗ d')).hom ≫ h ◁ (α_ N.X d d').inv =
      (α_ (h ⊗ N.X) d d').inv ≫ (α_ h N.X d).hom ▷ d' ≫ (α_ h (N.X ⊗ d) d').hom
    monoidal)
  μᵣ_unitality N := Mod.hom_ext _ _ (by
    change (ρ_ (h ⊗ N.X)).hom = (α_ h N.X (𝟙_ C)).hom ≫ h ◁ (ρ_ N.X).hom
    monoidal)
  δᵣ_naturality_right N _ _ f := Mod.hom_ext _ _ (by
    change h ◁ N.X ◁ f ≫ (α_ h N.X _).inv = (α_ h N.X _).inv ≫ (h ⊗ N.X) ◁ f
    simp)
  δᵣ_naturality_left f d := Mod.hom_ext _ _ (by
    change h ◁ (f.hom ▷ d) ≫ (α_ h _ d).inv = (α_ h _ d).inv ≫ (h ◁ f.hom) ▷ d
    simp)
  δᵣ_associativity N d d' := Mod.hom_ext _ _ (by
    change (α_ h N.X (d ⊗ d')).inv ≫ (α_ (h ⊗ N.X) d d').inv =
      h ◁ (α_ N.X d d').inv ≫ (α_ h (N.X ⊗ d) d').inv ≫ (α_ h N.X d).inv ▷ d'
    monoidal)
  δᵣ_unitality_inv N := Mod.hom_ext _ _ (by
    change (ρ_ (h ⊗ N.X)).inv = h ◁ (ρ_ N.X).inv ≫ (α_ h N.X (𝟙_ C)).inv
    monoidal)
  μᵣ_comp_δᵣ N d := (lineator hφ N d).hom_inv_id
  δᵣ_comp_μᵣ N d := (lineator hφ N d).inv_hom_id

/-- Left translation is faithful. -/
theorem faithful_functor [(tensorLeft h).Faithful] : (functor hφ).Faithful :=
  ⟨fun {_ _} _ _ hfg => Mod.hom_ext _ _ ((tensorLeft h).map_injective (congrArg Mod.Hom.hom hfg))⟩

/-- Left translation is full. -/
theorem full_functor [(tensorLeft h).Full] [(tensorLeft h).Faithful] : (functor hφ).Full := by
  refine ⟨fun {N N'} f => ?_⟩
  obtain ⟨f₀, hf₀⟩ := (tensorLeft h).map_surjective
    (X := N.X) (Y := N'.X) f.hom
  change h ◁ f₀ = f.hom at hf₀
  have hf : ((interchange φ N.X).hom ≫ h ◁ γ[A, N.X]) ≫ h ◁ f₀ =
      A' ◁ h ◁ f₀ ≫ (interchange φ N'.X).hom ≫ h ◁ γ[A, N'.X] := by
    rw [hf₀]
    exact f.isModHom.smul_hom
  refine ⟨Mod.Hom.mk' f₀ ?_, Mod.hom_ext _ _ hf₀⟩
  apply (tensorLeft h).map_injective
  change h ◁ (γ[A, N.X] ≫ f₀) = h ◁ (A ◁ f₀ ≫ γ[A, N'.X])
  rw [← cancel_epi (interchange φ N.X).hom]
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [← Category.assoc, hf, reassoc_of% (interchange_naturality φ f₀)]

/-- Left translation reaches every module when tensoring with `h` is an equivalence. -/
theorem essSurj_functor [(tensorLeft h).IsEquivalence] : (functor hφ).EssSurj := by
  refine ⟨fun P => ?_⟩
  let X : C := (tensorLeft h).objPreimage P.X
  let e : h ⊗ X ≅ P.X := (tensorLeft h).objObjPreimageIso P.X
  let act : A ⊗ X ⟶ X := (tensorLeft h).preimage
    ((interchange φ X).inv ≫ A' ◁ e.hom ≫ γ[A', P.X] ≫ e.inv)
  have hact : h ◁ act = (interchange φ X).inv ≫ A' ◁ e.hom ≫ γ[A', P.X] ≫ e.inv :=
    (tensorLeft h).map_preimage _
  have hact' : (interchange φ X).hom ≫ h ◁ act = A' ◁ e.hom ≫ γ[A', P.X] ≫ e.inv := by
    rw [hact, Iso.hom_inv_id_assoc]
  have h1 : η[A] ▷ X ≫ act = (λ_ X).hom := by
    apply (tensorLeft h).map_injective
    change h ◁ (η[A] ▷ X ≫ act) = h ◁ (λ_ X).hom
    have key := congrArg (fun t => (λ_ (h ⊗ X)).inv ≫ t ≫ h ◁ act) (interchange_unit hφ X)
    simp only [Category.assoc, hact', Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp] at key
    rw [← whisker_exchange_assoc, reassoc_of% (show η[A'] ▷ P.X ≫ γ[A', P.X] = (λ_ P.X).hom from
      ModObj.one_smul_self A' P.X)] at key
    simp only [← Category.assoc, leftUnitor_naturality,
      Iso.inv_hom_id] at key
    have key' : h ◁ ((λ_ X).inv ≫ η[A] ▷ X ≫ act) = 𝟙 (h ⊗ X) := by
      rw [← Category.assoc (λ_ X).inv, ← key]
      simp
    rw [← cancel_epi (h ◁ (λ_ X).inv), ← MonoidalCategory.whiskerLeft_comp, key',
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have h2 : μ[A] ▷ X ≫ act = (α_ A A X).hom ≫ A ◁ act ≫ act := by
    have key := congrArg (fun t => t ≫ h ◁ act) (interchange_mul hφ X)
    simp only [Category.assoc, hact', ← MonoidalCategory.whiskerLeft_comp] at key
    rw [← whisker_exchange_assoc, reassoc_of% (show μ[A'] ▷ P.X ≫ γ[A', P.X] =
      (α_ A' A' P.X).hom ≫ A' ◁ γ[A', P.X] ≫ γ[A', P.X] from
        ModObj.mul_smul_self A' P.X), associator_naturality_right_assoc] at key
    have key2 : A' ◁ A' ◁ e.hom ≫ A' ◁ γ[A', P.X] ≫ γ[A', P.X] ≫ e.inv =
        A' ◁ (interchange φ X).hom ≫ (interchange φ (A ⊗ X)).hom ≫ h ◁ (A ◁ act ≫ act) := by
      simp only [MonoidalCategory.whiskerLeft_comp]
      rw [← reassoc_of% (interchange_naturality φ act), hact',
        ← whiskerLeft_comp_assoc A' (interchange φ X).hom, hact']
      simp
    rw [key2, cancel_epi] at key
    apply (tensorLeft h).map_injective
    change h ◁ (μ[A] ▷ X ≫ act) = h ◁ ((α_ A A X).hom ≫ A ◁ act ≫ act)
    simp only [cancel_epi] at key
    rw [← cancel_epi (h ◁ (α_ A A X).inv), ← MonoidalCategory.whiskerLeft_comp, ← key,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc]
  let N : Mod C A := { X := X, mod := { smul := act, one_smul := h1, mul_smul := h2 } }
  have he : ((interchange φ X).hom ≫ h ◁ act) ≫ e.hom = A' ◁ e.hom ≫ γ[A', P.X] := by
    rw [hact']
    simp
  let f : (functor hφ).obj N ⟶ P := Mod.Hom.mk' e.hom he
  let f' : P ⟶ (functor hφ).obj N := Mod.Hom.mk' e.inv (by
    change γ[A', P.X] ≫ e.inv = A' ◁ e.inv ≫ (interchange φ X).hom ≫ h ◁ act
    rw [hact', ← whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])
  exact ⟨N, ⟨⟨f, f', Mod.hom_ext _ _ e.hom_inv_id, Mod.hom_ext _ _ e.inv_hom_id⟩⟩⟩

/-- Left translation is an equivalence when tensoring with `h` is one. -/
theorem isEquivalence_functor [(tensorLeft h).IsEquivalence] : (functor hφ).IsEquivalence :=
  { faithful := faithful_functor hφ
    full := full_functor hφ
    essSurj := essSurj_functor hφ }

section Linear

variable {k : Type w} [Semiring k] [Preadditive C] [MonoidalPreadditive C]

/-- Left translation is additive. -/
theorem additive_functor : (functor hφ).Additive :=
  ⟨fun {_ _ f g} => Mod.hom_ext _ _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)⟩

/-- Left translation is linear. -/
theorem linear_functor [Linear k C] [MonoidalLinear k C] :
    letI := additive_functor hφ
    (functor hφ).Linear k :=
  letI := additive_functor hφ
  ⟨fun {_ _} f r => Mod.hom_ext _ _ (MonoidalLinear.whiskerLeft_smul h r f.hom)⟩

end Linear

end LeftTranslation

end TensorCat
