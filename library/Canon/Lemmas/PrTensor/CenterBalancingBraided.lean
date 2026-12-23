/-
The balancing of the action functor of a central right action is compatible with its
monoidal structure in the second pair of variables.
-/
import Canon.Lemmas.PrTensor.CenterAction
import Canon.Lemmas.PrTensor.TwistedAction

/-!
# The balancing of a central action and the tensor product: the second variable

Let `Ρ : A ⥤ Center M` be a monoidal functor to the Drinfeld centre of a monoidal category
`M`, so that `A` acts on `M` from the right by `m ⊙ᵣ a = m ⊗ Ρ a` and the action functor
`(m, a) ↦ m ⊙ᵣ a` is monoidal (`PrTensorLemmas.actFunctorMonoidal`). Let `A` act on itself
from the left through an endofunctor `Φ ≅ 𝟭 A`. The balancing
`(m ⊙ᵣ a) ⊙ᵣ d ≅ m ⊙ᵣ (Φ a ⊗ d)` (`PrTensorLemmas.twistedBalancing`) is compatible with
the tensor products of `M` and `A` in the second pair of variables, through an isomorphism
`a ⊗ d₁ ≅ d₁ ⊗ a` whose inverse `Ρ` carries to the braiding of the Drinfeld centre:
`PrTensorLemmas.twistedBalancing_tensor_right`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalRightAction

universe v₁ v₂ u₁ u₂

section Lax

variable {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (F : A ⥤ D) [F.LaxMonoidal]

/-- Let `F` be a lax monoidal functor and `s : a ⊗ d₁ ≅ d₁ ⊗ a` an isomorphism whose inverse
`F` carries, through its tensor constraints, to a morphism `β : F d₁ ⊗ F a ⟶ F a ⊗ F d₁`.
Crossing `F d₁` over `F a` by `β`, multiplying `F d₁` with `F d₂` and then `F a` with the
product, and applying `F` to the passage of `a` across `d₁` by the conjugate `b` of `s` by an
isomorphism `φ : Φ ≅ 𝟭 A`, is multiplying `F a` with `F d₂`, applying `F` to `φ⁻¹`, and
multiplying `F d₁` with the result. -/
theorem whiskerRight_comp_μ_comp_map_conj (Φ : A ⥤ A) (φ : Φ ≅ 𝟭 A) (a d₁ d₂ : A)
    (s : a ⊗ d₁ ≅ d₁ ⊗ a) (β : F.obj d₁ ⊗ F.obj a ⟶ F.obj a ⊗ F.obj d₁)
    (hs : μ F d₁ a ≫ F.map s.inv = β ≫ μ F a d₁) (b : Φ.obj a ⊗ d₁ ⟶ d₁ ⊗ Φ.obj a)
    (hb : b = (φ.hom.app a ▷ d₁) ≫ s.hom ≫ (d₁ ◁ φ.inv.app a)) :
    (α_ (F.obj d₁) (F.obj a) (F.obj d₂)).inv ≫ β ▷ F.obj d₂ ≫
        (α_ (F.obj a) (F.obj d₁) (F.obj d₂)).hom ≫ F.obj a ◁ μ F d₁ d₂ ≫ μ F a (d₁ ⊗ d₂) ≫
          F.map (φ.inv.app a ▷ (d₁ ⊗ d₂)) ≫
            F.map ((α_ (Φ.obj a) d₁ d₂).inv ≫ b ▷ d₂ ≫ (α_ d₁ (Φ.obj a) d₂).hom) =
      F.obj d₁ ◁ (μ F a d₂ ≫ F.map (φ.inv.app a ▷ d₂)) ≫ μ F d₁ (Φ.obj a ⊗ d₂) := by
  have hG : φ.inv.app a ▷ (d₁ ⊗ d₂) ≫ (α_ (Φ.obj a) d₁ d₂).inv ≫ b ▷ d₂ ≫
      (α_ d₁ (Φ.obj a) d₂).hom =
      (α_ a d₁ d₂).inv ≫ s.hom ▷ d₂ ≫ (α_ d₁ a d₂).hom ≫ d₁ ◁ (φ.inv.app a ▷ d₂) := by
    subst hb
    simp
  have hkey : β ≫ μ F a d₁ ≫ F.map s.hom = μ F d₁ a := by
    rw [← reassoc_of% hs, ← F.map_comp, s.inv_hom_id, F.map_id, Category.comp_id]
  rw [← F.map_comp, hG, F.map_comp, F.map_comp, F.map_comp,
    Functor.LaxMonoidal.associativity_inv_assoc, Iso.hom_inv_id_assoc, ← μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hkey,
    Functor.LaxMonoidal.associativity_assoc, Iso.inv_hom_id_assoc, ← μ_natural_right,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Lax

section Center

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]

/-- The tensor constraint `actCenterμ` of the action of the Drinfeld centre is natural in its
last variable for every morphism `g : Y ⟶ w` of `M`, whatever the object `Y`: the composite
on the right is the formula of `actCenterμ` with `Y` in the place of the last object. -/
theorem whiskerLeft_whiskerLeft_comp_actCenterμ (m : M) (z : Center M) (m' : M)
    (w : Center M) {Y : M} (g : Y ⟶ w.1) :
    (m ⊗ z.1) ◁ (m' ◁ g) ≫ actCenterμ m z m' w =
      (α_ m z.1 (m' ⊗ Y)).hom ≫ m ◁ (α_ z.1 m' Y).inv ≫ m ◁ (z.2.β m').hom ▷ Y ≫
        m ◁ (α_ m' z.1 Y).hom ≫ (α_ m m' (z.1 ⊗ Y)).inv ≫ (m ⊗ m') ◁ (z.1 ◁ g) := by
  have h : z.1 ◁ m' ◁ g ≫ (α_ z.1 m' w.1).inv ≫ (z.2.β m').hom ▷ w.1 ≫ (α_ m' z.1 w.1).hom =
      (α_ z.1 m' Y).inv ≫ (z.2.β m').hom ▷ Y ≫ (α_ m' z.1 Y).hom ≫ m' ◁ z.1 ◁ g := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
  unfold actCenterμ
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, Category.assoc, h]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right]

/-- The tensor constraint `actCenterμ` of the action of the Drinfeld centre at a tensor
product `c₂ ⊗ X` in its third variable: the half-braiding of `z` crosses `c₂`, as in the
tensor constraint at `c₂`, and then `X`. -/
theorem actCenterμ_tensor_comp_associator (c₁ c₂ : M) (z y : Center M) (X : M) :
    actCenterμ c₁ z (c₂ ⊗ X) y ≫ (α_ c₁ c₂ X).inv ▷ (z.1 ⊗ y.1) ≫
        (α_ (c₁ ⊗ c₂) X (z.1 ⊗ y.1)).hom =
      (c₁ ⊗ z.1) ◁ (α_ c₂ X y.1).hom ≫ (α_ c₁ z.1 (c₂ ⊗ (X ⊗ y.1))).hom ≫
        c₁ ◁ (α_ z.1 c₂ (X ⊗ y.1)).inv ≫ c₁ ◁ (z.2.β c₂).hom ▷ (X ⊗ y.1) ≫
          c₁ ◁ (α_ c₂ z.1 (X ⊗ y.1)).hom ≫ (α_ c₁ c₂ (z.1 ⊗ (X ⊗ y.1))).inv ≫
            (c₁ ⊗ c₂) ◁ ((α_ z.1 X y.1).inv ≫ (z.2.β X).hom ▷ y.1 ≫ (α_ X z.1 y.1).hom) := by
  unfold actCenterμ
  rw [HalfBraiding.monoidal]
  monoidal

/-- The compatibility of a balancing with the tensor constraint `actCenterμ` of the action
of the Drinfeld centre, for arbitrary morphisms of `M` in the places of the tensor
constraints of a central functor: if crossing `z` over `X` and then applying `n`, `r₁`,
`r₂`, `r₃` is applying `g₁`, `g₂` and then `m₁`, then the same holds after the tensor
constraints of the action at `c₁` and `c₂`. The two sides are bracketed as the action of a
central functor presents them. -/
theorem whiskerLeft_comp_actCenterμ_of_halfBraiding (c₁ c₂ : M) (z y w : Center M)
    {X U V T' T'' T : M} (g₁ : X ⊗ y.1 ⟶ U) (g₂ : U ⟶ w.1) (m₁ : z.1 ⊗ w.1 ⟶ T)
    (n : z.1 ⊗ y.1 ⟶ V) (i : V ⟶ V) (r₁ : X ⊗ V ⟶ T') (r₂ : T' ⟶ T'') (r₃ : T'' ⟶ T)
    (hi : i = 𝟙 V)
    (h : (α_ z.1 X y.1).inv ≫ (z.2.β X).hom ▷ y.1 ≫ (α_ X z.1 y.1).hom ≫ X ◁ n ≫
      r₁ ≫ r₂ ≫ r₃ = z.1 ◁ (g₁ ≫ g₂) ≫ m₁) :
    (c₁ ⊗ z.1) ◁ (((α_ c₂ X y.1).hom ≫ c₂ ◁ g₁) ≫ c₂ ◁ g₂) ≫ actCenterμ c₁ z c₂ w ≫
        (c₁ ⊗ c₂) ◁ m₁ =
      (actCenterμ c₁ z (c₂ ⊗ X) y ≫ (c₁ ⊗ c₂ ⊗ X) ◁ n) ≫
        ((α_ c₁ c₂ X).inv ▷ V ≫ ((c₁ ⊗ c₂) ⊗ X) ◁ i) ≫
          (((α_ (c₁ ⊗ c₂) X V).hom ≫ (c₁ ⊗ c₂) ◁ r₁) ≫ (c₁ ⊗ c₂) ◁ r₂) ≫
            𝟙 (c₁ ⊗ c₂) ▷ T'' ≫ (c₁ ⊗ c₂) ◁ r₃ := by
  subst hi
  have h' := congrArg (fun t => (c₁ ⊗ c₂) ◁ t) h
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h'
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight,
    Category.id_comp, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc,
    reassoc_of% (actCenterμ_tensor_comp_associator c₁ c₂ z y X)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h', ← MonoidalCategory.whiskerLeft_comp_assoc (c₁ ⊗ z.1) (c₂ ◁ g₁),
    ← MonoidalCategory.whiskerLeft_comp c₂,
    reassoc_of% (whiskerLeft_whiskerLeft_comp_actCenterμ c₁ z c₂ w (g₁ ≫ g₂))]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Center

section

variable {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M] (Ρ : A ⥤ Center M) [Ρ.Monoidal]
  (Φ : A ⥤ A) (φ : Φ ≅ 𝟭 A)

/-- The balancing of the action functor `(m, a) ↦ m ⊗ Ρ a` is compatible with the tensor
product in the second pair of variables: moving `a` from `c₂` to `d₂` inside
`(c₁ ⊙ᵣ d₁) ⊗ (c₂ ⊙ᵣ d₂)` is moving it inside `(c₁ ⊗ c₂) ⊙ᵣ (d₁ ⊗ d₂)` and then passing it
across `d₁` with `b`, the conjugate by `φ` of an isomorphism `s : a ⊗ d₁ ≅ d₁ ⊗ a` whose
inverse `Ρ` carries to the braiding of `Ρ d₁` and `Ρ a` in the Drinfeld centre. -/
theorem twistedBalancing_tensor_right (c₁ c₂ : M) (a d₁ d₂ : A) (s : a ⊗ d₁ ≅ d₁ ⊗ a)
    (hs : μ Ρ d₁ a ≫ Ρ.map s.inv = (β_ (Ρ.obj d₁) (Ρ.obj a)).hom ≫ μ Ρ a d₁)
    (b : Φ.obj a ⊗ d₁ ⟶ d₁ ⊗ Φ.obj a)
    (hb : b = (φ.hom.app a ▷ d₁) ≫ s.hom ≫ (d₁ ◁ φ.inv.app a)) :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    ((c₁ ⊙ᵣ d₁) ◁ (twistedBalancing Φ φ c₂ a d₂).hom) ≫
        μ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip)
          (c₁, d₁) (c₂, Φ.obj a ⊗ d₂) =
      μ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip)
          (c₁, d₁) (c₂ ⊙ᵣ a, d₂) ≫
        (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
          (Prod.mkHom (α_ c₁ c₂ (Ρ.obj a).1).inv (𝟙 (d₁ ⊗ d₂))) ≫
          (twistedBalancing Φ φ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (Φ.obj a) d₁ d₂).inv ≫
                (b ▷ d₂) ≫ (α_ d₁ (Φ.obj a) d₂).hom)) := by
  let _ := centralRightAction Ρ
  have hα (m : M) (a a' : A) : (αᵣ m a a').inv =
      (α_ m (Ρ.obj a).1 (Ρ.obj a').1).hom ≫ m ◁ (μ Ρ a a').f :=
    ((α_ m (Ρ.obj a).1 (Ρ.obj a').1).hom ≫=
      congrArg (m ◁ ·) (Category.id_comp (μ Ρ a a').f) :)
  rw [actFunctorMonoidal_μ, actFunctorMonoidal_μ, twistedBalancing_hom, twistedBalancing_hom,
    hα, hα]
  have hA := congrArg Center.Hom.f
    (whiskerRight_comp_μ_comp_map_conj Ρ Φ φ a d₁ d₂ s _ hs b hb)
  simp only [Center.comp_f, Center.associator_inv_f, Center.associator_hom_f,
    Center.whiskerRight_f, Center.whiskerLeft_f] at hA
  exact whiskerLeft_comp_actCenterμ_of_halfBraiding c₁ c₂ (Ρ.obj d₁) (Ρ.obj d₂)
    (Ρ.obj (Φ.obj a ⊗ d₂)) (μ Ρ a d₂).f (Ρ.map (φ.inv.app a ▷ d₂)).f
    (μ Ρ d₁ (Φ.obj a ⊗ d₂)).f (μ Ρ d₁ d₂).f (Ρ.map (𝟙 (d₁ ⊗ d₂))).f (μ Ρ a (d₁ ⊗ d₂)).f
    (Ρ.map (φ.inv.app a ▷ (d₁ ⊗ d₂))).f
    (Ρ.map ((α_ (Φ.obj a) d₁ d₂).inv ≫ b ▷ d₂ ≫ (α_ d₁ (Φ.obj a) d₂).hom)).f
    (congrArg Center.Hom.f (Ρ.map_id (d₁ ⊗ d₂))) hA

end

end PrTensorLemmas
