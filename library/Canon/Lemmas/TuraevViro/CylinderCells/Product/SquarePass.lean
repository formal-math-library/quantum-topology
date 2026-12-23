/-
Strands that pass the squares of a product.
-/
import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.StringNet.PassThread
import Canon.Lemmas.StringNet.WordPairing

/-!
# Strands that pass the squares of a product

In the product of a surface with an interval, a vector at the square over an edge is a strand that
passes the strand across the edge.

## Main definitions

* `TuraevViro.prismLabel`: the colours of the edges of a prism.
* `TuraevViro.squarePass`: a vector at a square, as a strand that passes another one.
* `TuraevViro.passedVertex`: a vertex of the surface, with strands that pass its legs.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet Function

namespace TuraevViro

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D V E F : Type} [Finite D]
  (N : CombinatorialMapB D V E F) (X : E → C) (a : V → C) (X' : E → C)

/-- The colours of the edges of the prism over the face `f`: `X` at the bottom, `X'` at the top and
`a` over the vertices. -/
def prismLabel (f : F) : {x // N.face x = f} × Bool ⊕ {x // N.face x = f} → C
  | .inl (x, false) => X (N.edge x)
  | .inl (x, true) => X' (N.edge x)
  | .inr x => a (N.vert x)

variable [RightRigidCategory C] (o : Orientation N)

/-- The word of the square over the side `x`, seen from outside the prism: the edge at the bottom,
the vertical edge where `x` starts, the edge at the top and the vertical edge where `x` ends. -/
abbrev squareWord (x : D) : C :=
  listObj (fun c : C => c) [signed (!o.1 x) (X (N.edge x)), a (N.vert x), leg N o X' x,
    (a (N.vert ((N.rot⁻¹ * N.flip) x)))ᘁ]

variable [PivotalCategoryB C]

/-- A vector at the square over the side `x`, as a vertical strand that passes the strand across
`x`. -/
def squarePass (x : D) (q : 𝟙_ C ⟶ squareWord N X a X' o x) :
    ((a (N.vert x))ᘁ : C) ⊗ leg N o X x ⟶
      leg N o X' x ⊗ ((a (N.vert ((N.rot⁻¹ * N.flip) x)))ᘁ : C) :=
  _ ◁ contractLeg (signedDualityBack (o.1 x) (X (N.edge x))).evaluation q ≫ (α_ _ _ _).inv ≫
    ε_ (a (N.vert x)) _ ▷ _ ≫ (λ_ _).hom ≫ leg N o X' x ◁ (ρ_ _).hom

/-- The vertex in the face `f`, with a strand that passes the leg across the side `x` by `T x` and
is closed around the vertex. -/
noncomputable def passedVertex (b : {s : F → D // ∀ f, N.face (s f) = f}) (f : F)
    (T : ∀ x, ((a (N.vert x))ᘁ : C) ⊗ leg N o X x ⟶
      leg N o X' x ⊗ ((a (N.vert ((N.rot⁻¹ * N.flip) x)))ᘁ : C))
    (u : 𝟙_ C ⟶ boundaryWord N o b.1 X f) : 𝟙_ C ⟶ boundaryWord N o b.1 X' f :=
  pivotalCoevaluation (a (N.vert (b.1 f))) ≫ _ ◁ ((λ_ _).inv ≫ u ▷ a (N.vert (b.1 f))) ≫
    passThread (A := leg N o X) (P := fun x => ((a (N.vert x))ᘁ : C)) (N.rot⁻¹ * N.flip) T _ (b.1 f)
      (eqToHom (congrArg (fun x => (a (N.vert x))ᘁ ⊗ a (N.vert (b.1 f)))
        (iterate_minimalPeriod (f := ⇑(N.rot⁻¹ * N.flip)) (x := b.1 f))) ≫ ε_ _ _)

end TuraevViro
