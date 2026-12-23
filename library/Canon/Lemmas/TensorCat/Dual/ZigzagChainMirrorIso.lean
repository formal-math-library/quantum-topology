/-
The universal property of the chain functor of the second zigzag among the functors of two
variables that are balanced for the actions of the second zigzag.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataExtension
import Canon.Lemmas.TensorCat.Dual.ZigzagChainMirror

/-!
# The universal property of the chain functor of the second zigzag

For a monoidal category `C`, every functor of two variables `Γ` on `(C × Cᴹᵒᵖ) × (Cᴹᵒᵖ × C)`
with a balancing for the actions of `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` of the second zigzag is the chain
functor `TensorCat.chainMirrorData C`, with its balancing, followed by the functor
`d ↦ Γ ((𝟙, 𝟙), (𝟙, d))` (`TensorCat.BalancedData.nonempty_chainMirrorDataIso`). This is an
instance of the extension of isomorphisms from a section
(`TensorCat.BalancedData.exists_iso_of_section`). The corresponding statement for the first
zigzag is `TensorCat.BalancedData.chainDataIso`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u v₁ u₁

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction

/-! The universal property of the chain functor is an instance of
`BalancedData.exists_iso_of_section`: every object `(y, z)` of `C × Cᴹᵒᵖ` is the base object
`(𝟙, 𝟙)` acted on by `(𝟙, y, z)`, every object `(z', u)` of `Cᴹᵒᵖ × C` is `(z', u, 𝟙)` acting
on the base object `(𝟙, 𝟙)`, and `(z', u, 𝟙)` takes the base object `(𝟙, 𝟙)` to
`(z' ⊗ u, 𝟙)`. The isomorphisms are built from unitors; their compatibilities are equations
between morphisms of `C × Cᴹᵒᵖ` and `Cᴹᵒᵖ × C`, proved componentwise by the coherence theorem. -/

/-- Every object `(y, z)` of `C × Cᴹᵒᵖ` is the base object `(𝟙, 𝟙)` acted on by
`(𝟙, y, z)`. -/
def chainMirrorBaseIso (i : C × Cᴹᵒᵖ) :
    (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊙ᵣ (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj i ≅ i :=
  Iso.prod (whiskerRightIso (λ_ (𝟙_ C)) i.1 ≪≫ λ_ i.1) (λ_ i.2)

/-- The isomorphism `(𝟙, 𝟙) ⊙ᵣ (𝟙, y, z) ≅ (y, z)` is natural. -/
theorem chainMirrorBaseIso_naturality {i i' : C × Cᴹᵒᵖ} (f : i ⟶ i') :
    (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊴ᵣ (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).map f ≫ (chainMirrorBaseIso i').hom =
      (chainMirrorBaseIso i).hom ≫ f := by
  refine Prod.ext ?_ ?_
  · change ((𝟙 (𝟙_ C) ▷ 𝟙_ C) ⊗ₘ f.1) ≫ ((λ_ (𝟙_ C)).hom ▷ i'.1 ≫ (λ_ i'.1).hom) =
      ((λ_ (𝟙_ C)).hom ▷ i.1 ≫ (λ_ i.1).hom) ≫ f.1
    monoidal
  · change (𝟙_ Cᴹᵒᵖ ◁ f.2) ≫ (λ_ i'.2).hom = (λ_ i.2).hom ≫ f.2
    monoidal

/-- At the base object, the isomorphism `(𝟙, 𝟙) ⊙ᵣ (𝟙, 𝟙, 𝟙) ≅ (𝟙, 𝟙)` is the unitor of the
action. -/
theorem chainMirrorBaseIso_unit :
    (chainMirrorBaseIso (𝟙_ C, 𝟙_ Cᴹᵒᵖ)).hom =
      (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊴ᵣ (Iso.refl (𝟙_ (Cᴹᵒᵖ × (C × Cᴹᵒᵖ)))).hom ≫
        (ρᵣ[Cᴹᵒᵖ × (C × Cᴹᵒᵖ)] (𝟙_ C, 𝟙_ Cᴹᵒᵖ)).hom := by
  refine Prod.ext ?_ ?_
  · change (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
      ((𝟙 (𝟙_ C) ▷ 𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((ρ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom)
    monoidal
  · change (λ_ (𝟙_ Cᴹᵒᵖ)).hom = (𝟙_ Cᴹᵒᵖ ◁ 𝟙 (𝟙_ Cᴹᵒᵖ)) ≫ (ρ_ (𝟙_ Cᴹᵒᵖ)).hom
    monoidal

/-- Every object `(z', u)` of `Cᴹᵒᵖ × C` is `(z', u, 𝟙)` acting on the base object
`(𝟙, 𝟙)`. -/
def chainMirrorTargetIso (j : Cᴹᵒᵖ × C) :
    j ≅ ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).obj j ⊙ₗ (𝟙_ Cᴹᵒᵖ, 𝟙_ C) :=
  Iso.prod (ρ_ j.1).symm ((ρ_ j.2).symm ≪≫ (ρ_ (j.2 ⊗ 𝟙_ C)).symm)

/-- The isomorphism `(z', u) ≅ (z', u, 𝟙) ⊙ₗ (𝟙, 𝟙)` is natural. -/
theorem chainMirrorTargetIso_naturality {j j' : Cᴹᵒᵖ × C} (f : j ⟶ j') :
    f ≫ (chainMirrorTargetIso j').hom =
      (chainMirrorTargetIso j).hom ≫
        ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).map f ⊵ₗ (𝟙_ Cᴹᵒᵖ, 𝟙_ C) := by
  refine Prod.ext ?_ ?_
  · change f.1 ≫ (ρ_ j'.1).inv = (ρ_ j.1).inv ≫ f.1 ▷ 𝟙_ Cᴹᵒᵖ
    monoidal
  · change f.2 ≫ ((ρ_ j'.2).inv ≫ (ρ_ (j'.2 ⊗ 𝟙_ C)).inv) =
      ((ρ_ j.2).inv ≫ (ρ_ (j.2 ⊗ 𝟙_ C)).inv) ≫ ((f.2 ▷ 𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))
    monoidal

/-- The object `(z', u, 𝟙)` takes the base object `(𝟙, 𝟙)` of `C × Cᴹᵒᵖ` to
`(z' ⊗ u, 𝟙)`. -/
def chainMirrorSectionIso (j : Cᴹᵒᵖ × C) :
    (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊙ᵣ ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).obj j ≅
      (Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj (((unmopFunctor C).prod (𝟭 C) ⋙ tensor C).obj j) :=
  Iso.prod (whiskerRightIso (ρ_ j.1.unmop) j.2) (λ_ (𝟙_ Cᴹᵒᵖ))

/-- The isomorphism `(𝟙, 𝟙) ⊙ᵣ (z', u, 𝟙) ≅ (z' ⊗ u, 𝟙)` is natural. -/
theorem chainMirrorSectionIso_naturality {j j' : Cᴹᵒᵖ × C} (f : j ⟶ j') :
    (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊴ᵣ ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).map f ≫
        (chainMirrorSectionIso j').hom =
      (chainMirrorSectionIso j).hom ≫
        (Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map (((unmopFunctor C).prod (𝟭 C) ⋙ tensor C).map f) := by
  refine Prod.ext ?_ ?_
  · change ((f.1.unmop ▷ 𝟙_ C) ⊗ₘ f.2) ≫ (ρ_ j'.1.unmop).hom ▷ j'.2 =
      (ρ_ j.1.unmop).hom ▷ j.2 ≫ (f.1.unmop ⊗ₘ f.2)
    monoidal
  · change (𝟙_ Cᴹᵒᵖ ◁ 𝟙 (𝟙_ Cᴹᵒᵖ)) ≫ (λ_ (𝟙_ Cᴹᵒᵖ)).hom =
      (λ_ (𝟙_ Cᴹᵒᵖ)).hom ≫ 𝟙 (𝟙_ Cᴹᵒᵖ)
    monoidal

/-- The comparison of the two ways to write `(𝟙, c, 𝟙)` from the object `(c, 𝟙)`. -/
def chainMirrorLoopIso (c : C) :
    ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).obj
        ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c) ⊙ₗ
          (𝟙_ Cᴹᵒᵖ, 𝟙_ C)) ≅
      (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c) :=
  Iso.prod (λ_ (𝟙_ Cᴹᵒᵖ)) (Iso.prod (ρ_ (c ⊗ 𝟙_ C) ≪≫ ρ_ c) (Iso.refl (𝟙_ Cᴹᵒᵖ)))

/-- At the object `(𝟙, c, 𝟙) ⊙ₗ (𝟙, 𝟙)`, the isomorphism `(z', u) ≅ (z', u, 𝟙) ⊙ₗ (𝟙, 𝟙)` is
the action of the comparison of the two ways to write `(𝟙, c, 𝟙)`. -/
theorem chainMirrorTargetIso_loop (c : C) :
    (chainMirrorTargetIso
        ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c) ⊙ₗ
          (𝟙_ Cᴹᵒᵖ, 𝟙_ C))).hom =
      (chainMirrorLoopIso c).inv ⊵ₗ (𝟙_ Cᴹᵒᵖ, 𝟙_ C) := by
  refine Prod.ext ?_ ?_
  · change (ρ_ (𝟙_ Cᴹᵒᵖ ⊗ 𝟙_ Cᴹᵒᵖ)).inv = (λ_ (𝟙_ Cᴹᵒᵖ)).inv ▷ 𝟙_ Cᴹᵒᵖ
    monoidal
  · change (ρ_ ((c ⊗ 𝟙_ C) ⊗ 𝟙_ C)).inv ≫ (ρ_ (((c ⊗ 𝟙_ C) ⊗ 𝟙_ C) ⊗ 𝟙_ C)).inv =
      (((ρ_ c).inv ≫ (ρ_ (c ⊗ 𝟙_ C)).inv) ▷ 𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)
    monoidal

/-- The object `c` is the product that the section assigns to `(𝟙, c, 𝟙)` acting on the base
object. -/
def chainMirrorProductIso (c : C) :
    c ≅ ((unmopFunctor C).prod (𝟭 C) ⋙ tensor C).obj
      ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c) ⊙ₗ
        (𝟙_ Cᴹᵒᵖ, 𝟙_ C)) :=
  (⊗𝟙 : c ≅ (𝟙_ C ⊗ 𝟙_ C) ⊗ ((c ⊗ 𝟙_ C) ⊗ 𝟙_ C))

/-- The isomorphism `c ≅ (𝟙 ⊗ 𝟙) ⊗ ((c ⊗ 𝟙) ⊗ 𝟙)` is the composite of the isomorphisms that
move `(𝟙, c, 𝟙)` around the base objects. -/
theorem chainMirrorProductIso_eq (c : C) :
    (Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map (chainMirrorProductIso c).hom =
      (chainMirrorBaseIso ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c)).inv ≫
        (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊴ᵣ (chainMirrorLoopIso c).inv ≫
          (chainMirrorSectionIso
            ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c) ⊙ₗ
              (𝟙_ Cᴹᵒᵖ, 𝟙_ C))).hom := by
  refine Prod.ext ?_ ?_
  · change (⊗𝟙 : c ≅ (𝟙_ C ⊗ 𝟙_ C) ⊗ ((c ⊗ 𝟙_ C) ⊗ 𝟙_ C)).hom =
      ((λ_ c).inv ≫ (λ_ (𝟙_ C)).inv ▷ c) ≫
        (((ρ_ (𝟙_ C)).inv ▷ 𝟙_ C) ⊗ₘ ((ρ_ c).inv ≫ (ρ_ (c ⊗ 𝟙_ C)).inv)) ≫
          (ρ_ (𝟙_ C ⊗ 𝟙_ C)).hom ▷ ((c ⊗ 𝟙_ C) ⊗ 𝟙_ C)
    monoidal
  · change 𝟙 (𝟙_ Cᴹᵒᵖ) = (λ_ (𝟙_ Cᴹᵒᵖ)).inv ≫ (𝟙_ Cᴹᵒᵖ ◁ 𝟙 (𝟙_ Cᴹᵒᵖ)) ≫
      (λ_ (𝟙_ Cᴹᵒᵖ)).hom
    monoidal

/-- The object `(𝟙, c, 𝟙)` takes the base object `(𝟙, 𝟙)` of `Cᴹᵒᵖ × C` to the value at the
chain functor on `((c, 𝟙), (𝟙, 𝟙))` of the section `d ↦ (𝟙, d)`. -/
def chainMirrorTargetMoveIso (c : C) :
    (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c) ⊙ₗ
        ((𝟙_ Cᴹᵒᵖ, 𝟙_ C) : Cᴹᵒᵖ × C) ≅
      (chainMirrorSection C).obj
        (((chainMirrorFunctor C).obj ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c)).obj (𝟙_ Cᴹᵒᵖ, 𝟙_ C)) :=
  Iso.prod (λ_ (𝟙_ Cᴹᵒᵖ)) (⊗𝟙 : (c ⊗ 𝟙_ C) ⊗ 𝟙_ C ≅ (𝟙_ C ⊗ c) ⊗ (𝟙_ C ⊗ 𝟙_ C))

/-- The isomorphism from `(𝟙, c, 𝟙) ⊙ₗ (𝟙, 𝟙)` to the value of the section is natural in
`c`. -/
theorem chainMirrorTargetMoveIso_naturality {c c' : C} (f : c ⟶ c') :
    (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).map ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map f) ⊵ₗ
          ((𝟙_ Cᴹᵒᵖ, 𝟙_ C) : Cᴹᵒᵖ × C) ≫ (chainMirrorTargetMoveIso c').hom =
      (chainMirrorTargetMoveIso c).hom ≫
        (chainMirrorSection C).map
          (((chainMirrorFunctor C).map ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map f)).app
            (𝟙_ Cᴹᵒᵖ, 𝟙_ C)) := by
  refine Prod.ext ?_ ?_
  · change (𝟙 (𝟙_ Cᴹᵒᵖ) ▷ 𝟙_ Cᴹᵒᵖ) ≫ (λ_ (𝟙_ Cᴹᵒᵖ)).hom =
      (λ_ (𝟙_ Cᴹᵒᵖ)).hom ≫ 𝟙 (𝟙_ Cᴹᵒᵖ)
    monoidal
  · change ((f ▷ 𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫
        (⊗𝟙 : (c' ⊗ 𝟙_ C) ⊗ 𝟙_ C ≅ (𝟙_ C ⊗ c') ⊗ (𝟙_ C ⊗ 𝟙_ C)).hom =
      (⊗𝟙 : (c ⊗ 𝟙_ C) ⊗ 𝟙_ C ≅ (𝟙_ C ⊗ c) ⊗ (𝟙_ C ⊗ 𝟙_ C)).hom ≫
        ((𝟙 (𝟙_ C) ⊗ₘ f) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)))
    monoidal

namespace BalancedData

variable {L : Type u₁} [Category.{v₁} L]
  (Γ : BalancedData (Cᴹᵒᵖ × (C × Cᴹᵒᵖ)) (C × Cᴹᵒᵖ) (Cᴹᵒᵖ × C) L)

/-- Every functor of two variables `Γ` on `(C × Cᴹᵒᵖ) × (Cᴹᵒᵖ × C)` with a balancing for the
actions of the second zigzag is the chain functor `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`,
with its balancing, followed by the functor `d ↦ Γ ((𝟙, 𝟙), (𝟙, d))`. -/
theorem nonempty_chainMirrorDataIso :
    Nonempty (Γ.Iso ((chainMirrorData C).postcomp
      (chainMirrorSection C ⋙ Γ.functor.obj (𝟙_ C, 𝟙_ Cᴹᵒᵖ)))) := by
  have hθ : ∀ {c c' : C} (f : c ⟶ c'),
      (Γ.functor.map ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map f)).app (𝟙_ Cᴹᵒᵖ, 𝟙_ C) ≫
          (Γ.functor.map (chainMirrorBaseIso ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c')).inv).app
              (𝟙_ Cᴹᵒᵖ, 𝟙_ C) ≫
            (Γ.balancing (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj
              ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c')) (𝟙_ Cᴹᵒᵖ, 𝟙_ C)).hom ≫
              (Γ.functor.obj (𝟙_ C, 𝟙_ Cᴹᵒᵖ)).map (chainMirrorTargetMoveIso c').hom =
        ((Γ.functor.map (chainMirrorBaseIso ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c)).inv).app
              (𝟙_ Cᴹᵒᵖ, 𝟙_ C) ≫
            (Γ.balancing (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj
              ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c)) (𝟙_ Cᴹᵒᵖ, 𝟙_ C)).hom ≫
              (Γ.functor.obj (𝟙_ C, 𝟙_ Cᴹᵒᵖ)).map (chainMirrorTargetMoveIso c).hom) ≫
          (Γ.functor.obj (𝟙_ C, 𝟙_ Cᴹᵒᵖ)).map ((chainMirrorSection C).map
            (((chainMirrorFunctor C).map ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map f)).app
              (𝟙_ Cᴹᵒᵖ, 𝟙_ C))) := by
    intro c c' f
    have ha : (Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map f ≫
          (chainMirrorBaseIso ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c')).inv =
        (chainMirrorBaseIso ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c)).inv ≫ (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊴ᵣ
          (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).map ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).map f) := by
      rw [Iso.comp_inv_eq, Category.assoc, chainMirrorBaseIso_naturality,
        Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ha, Functor.map_comp,
      NatTrans.comp_app_assoc, Γ.balancing_naturality_middle_assoc, ← Functor.map_comp,
      ← Functor.map_comp, chainMirrorTargetMoveIso_naturality]
  let Ψ : BalancedData (Cᴹᵒᵖ × (C × Cᴹᵒᵖ)) (C × Cᴹᵒᵖ) (Cᴹᵒᵖ × C) L :=
    (chainMirrorData C).postcomp (chainMirrorSection C ⋙ Γ.functor.obj (𝟙_ C, 𝟙_ Cᴹᵒᵖ))
  let θc : Prod.sectL C (𝟙_ Cᴹᵒᵖ) ⋙ Γ.functor.flip.obj (𝟙_ Cᴹᵒᵖ, 𝟙_ C) ≅
      Prod.sectL C (𝟙_ Cᴹᵒᵖ) ⋙ Ψ.functor.flip.obj (𝟙_ Cᴹᵒᵖ, 𝟙_ C) :=
    NatIso.ofComponents (fun c =>
      (Γ.functor.mapIso (chainMirrorBaseIso ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c)).symm).app
          (𝟙_ Cᴹᵒᵖ, 𝟙_ C) ≪≫
        Γ.balancing (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj
          ((Prod.sectL C (𝟙_ Cᴹᵒᵖ)).obj c)) (𝟙_ Cᴹᵒᵖ, 𝟙_ C) ≪≫
          (Γ.functor.obj (𝟙_ C, 𝟙_ Cᴹᵒᵖ)).mapIso (chainMirrorTargetMoveIso c))
      (fun f => hθ f)
  have hs : ∀ m w : C × Cᴹᵒᵖ, ∃ m' : C × Cᴹᵒᵖ,
      Nonempty ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj m ⊗
        (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj w ≅
          (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj m') := fun m w =>
    ⟨m ⊗ w, ⟨Iso.prod (λ_ (𝟙_ Cᴹᵒᵖ)) (Iso.refl (m ⊗ w))⟩⟩
  have hX : ∀ x : Cᴹᵒᵖ × (C × Cᴹᵒᵖ), ∃ (w : C × Cᴹᵒᵖ) (x₂ : Cᴹᵒᵖ × (C × Cᴹᵒᵖ)),
      Nonempty ((Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj w ⊗ x₂ ≅ x) ∧
      (∃ w' : C × Cᴹᵒᵖ, Nonempty ((𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊙ᵣ
          (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj w' ≅ (𝟙_ C, 𝟙_ Cᴹᵒᵖ) ⊙ᵣ x₂) ∧
        ∀ n : Cᴹᵒᵖ × C, ∃ n' : Cᴹᵒᵖ × C,
          Nonempty (((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).obj n' ≅
            (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj w' ⊗
              ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).obj n)) ∧
      (∀ n : Cᴹᵒᵖ × C, ∃ n' : Cᴹᵒᵖ × C,
        Nonempty (((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).obj n' ≅
          x₂ ⊗ ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))).obj n)) ∧
      ∀ m : C × Cᴹᵒᵖ, ∃ m' : C × Cᴹᵒᵖ,
        Nonempty (x₂ ⊗ (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj m' ≅
          (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ)).obj m ⊗ x₂) := fun x =>
    ⟨x.2, (x.1, (𝟙_ C, 𝟙_ Cᴹᵒᵖ)),
      ⟨Iso.prod (λ_ x.1) (Iso.prod (ρ_ x.2.1) (ρ_ x.2.2))⟩,
      ⟨(x.1.unmop, 𝟙_ Cᴹᵒᵖ),
        ⟨Iso.prod (⊗𝟙 : (𝟙_ C ⊗ 𝟙_ C) ⊗ x.1.unmop ≅ (x.1.unmop ⊗ 𝟙_ C) ⊗ 𝟙_ C)
          (Iso.refl (𝟙_ Cᴹᵒᵖ ⊗ 𝟙_ Cᴹᵒᵖ))⟩,
        fun n => ⟨(n.1, x.1.unmop ⊗ n.2),
          ⟨Iso.prod (λ_ n.1).symm (Iso.prod (Iso.refl (x.1.unmop ⊗ n.2))
            (λ_ (𝟙_ Cᴹᵒᵖ)).symm)⟩⟩⟩,
      fun n => ⟨(x.1 ⊗ n.1, n.2),
        ⟨Iso.prod (Iso.refl (x.1 ⊗ n.1)) (Iso.prod (λ_ n.2).symm (λ_ (𝟙_ Cᴹᵒᵖ)).symm)⟩⟩,
      fun m => ⟨m, ⟨Iso.prod (ρ_ x.1 ≪≫ (λ_ x.1).symm)
        (Iso.prod (λ_ m.1 ≪≫ (ρ_ m.1).symm) (λ_ m.2 ≪≫ (ρ_ m.2).symm))⟩⟩⟩
  obtain ⟨θ, -⟩ := exists_iso_of_section Γ Ψ (Prod.sectR (𝟙_ Cᴹᵒᵖ) (C × Cᴹᵒᵖ))
    ((𝟭 Cᴹᵒᵖ).prod (Prod.sectL C (𝟙_ Cᴹᵒᵖ))) (Prod.sectL C (𝟙_ Cᴹᵒᵖ))
    ((unmopFunctor C).prod (𝟭 C) ⋙ tensor C) chainMirrorBaseIso
    chainMirrorBaseIso_naturality (Iso.refl _) chainMirrorBaseIso_unit chainMirrorTargetIso
    chainMirrorTargetIso_naturality chainMirrorSectionIso chainMirrorSectionIso_naturality
    chainMirrorLoopIso chainMirrorTargetIso_loop chainMirrorProductIso
    chainMirrorProductIso_eq hs hX θc
  exact ⟨θ⟩

end BalancedData

end TensorCat
