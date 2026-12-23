import Canon.Comodule.Monoidal

/-!
# Products of representations that depend on a degree

The kernels of Hecke operators on a component of a stack of bundles multiply like representations,
but the second factor acts on another component. So their products are those of representations up
to automorphisms that depend on the component, and they are associative if the degree of the first
factor is added to it.

## Main definition

* `MainEquivalence.ShiftedProducts`
-/

universe u

open CategoryTheory MonoidalCategory

namespace MainEquivalence

/-- **Products that depend on a degree**: for each degree `b` natural automorphisms of the products
of two representations. They are associative if the degree of the first factor is added to `b` for
the products of the others. -/
structure ShiftedProducts {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] {Γ : Type*}
    [AddCommGroup Γ] (deg : Γ → ObjectProperty (FDComod k A)) where
  /-- The automorphisms. -/
  iso (b : Γ) (V W : FDComod k A) : V ⊗ W ≅ V ⊗ W
  natural (b : Γ) {V V' W W' : FDComod k A} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ (iso b V' W').hom = (iso b V W).hom ≫ (f ⊗ₘ g)
  assoc (b : Γ) {v : Γ} {V : FDComod k A} (hV : deg v V) (W W' : FDComod k A) :
    (iso b (V ⊗ W) W').hom ≫ (iso b V W).hom ▷ W' = (α_ V W W').hom ≫
      (iso b V (W ⊗ W')).hom ≫ V ◁ (iso (b + v) W W').hom ≫ (α_ V W W').inv

end MainEquivalence
