import Canon.Other.Proofs.HigherCategory.Morita.Composite

/-!
# Good relative tensor products

A monoidal quasicategory has good relative tensor products when the two-sided bar constructions
have colimits and tensoring with an object preserves them. An `E_n`-monoidal quasicategory has
them when the monoidal quasicategories in its directions do.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

/-- The `i`-th direction of `(Δ^op)^n`, the other indices being `[1]`. -/
def lineThrough (i : Fin n) : MultiSimplex 1 ⥤ MultiSimplex n :=
  Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0 ⋙ Functor.pi' fun j ↦
    if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj ⦋1⦌

/-- The cellular maps into `k`, among all maps. -/
def cellularOver (k : MultiSimplex n) : ObjectProperty (Over k) :=
  fun ψ ↦ IsCellular ψ.hom

/-- The category of cellular maps into `k`. -/
abbrev CellularOver (k : MultiSimplex n) : Type :=
  (cellularOver k).FullSubcategory

/-- The bar index as cellular maps into `k`. -/
def barInclusion {k : MultiSimplex n} (φ : one n ⟶ k) : BarIndex φ ⥤ CellularOver k :=
  ObjectProperty.lift _ ((barShape φ).ι ⋙ wideSubcategoryInclusion (activeOver k))
    fun ψ ↦ ψ.property.1

/-- The multi-simplex `[2]` in one direction. -/
abbrev two : MultiSimplex 1 := fun _ ↦ ⦋2⦌

/-- The long edge of `[2]`. -/
abbrev longEdge : one 1 ⟶ two := endsMap two

end MultiSimplex

open MultiSimplex

/-- The two-sided bar construction of a cellular algebra over `[2]`, that is of an algebra with a
right and a left module, as a diagram in the underlying quasicategory. -/
def barDiagram {F : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}}
    (s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) F) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex longEdge)ᵒᵖ) ⟶ F.obj (op (one 1)) :=
  NerveSection.pushforwardNerve
    (G := ((barShape longEdge).ι).op ⋙ activeProjection two)
    (s.pullback (nerveMap (barInclusion longEdge).op))
    (Functor.whiskerLeft ((barShape longEdge).ι).op (endsTransform two))

/-- The criterion for good relative tensor products, in a diagram on `Δ^op`: the bar construction
of every algebra with a right and a left module has a colimit, and such a colimit stays one after
tensoring with an object on either side. As the Segal map at `[2]` has an inverse only up to
equivalence, tensoring with an object is read through the cocones in the value at `[2]` which are
invertible in the other factor. -/
def HasBarColimits (F : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) F,
    s.PreservesCocartesian (MultiSimplex.inert 1) →
      (∃ η : (SSet.coconeSpace_o (barDiagram s)) _⦋0⦌, SSet.IsColimitCocone_o η) ∧
      ∀ (c c' : Cell two), c ≠ c' → ∀ (d : _ ⟶ F.obj (op two)) (w : (F.obj (op two)) _⦋0⦌)
        (θ : SSet.Homotopy d (SSet.const w)),
        SSet.Subcomplex.range (θ.h ≫ F.map (cellMap c).op) ≤ SSet.core _ →
        (∃ e : SSet.Homotopy (barDiagram s) (d ≫ F.map (cellMap c').op), e.IsInvertible) →
        SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map d (F.map (cellMap c').op)).app _
          (SSet.coconeSpace_o.ofHomotopy θ)) →
        SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map d (F.map longEdge.op)).app _
          (SSet.coconeSpace_o.ofHomotopy θ))

/-- A monoidal quasicategory has good relative tensor products: for every algebra with a right
and a left module the two-sided bar construction has a colimit, and tensoring with any object
preserves this colimit, from either side.


-/
def HasGoodRelativeTensorProducts (C : EnMonoidalQuasicategory.{u} 1) : Prop :=
  HasBarColimits C.diagram

/-- An `E_n`-monoidal quasicategory has good relative tensor products if the monoidal
quasicategory in each of its `n` directions has them; one direction then suffices, as the `n`
tensor products are equivalent.


-/
def HasGoodEnRelativeTensorProducts {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) : Prop :=
  ∀ i : Fin n, HasBarColimits ((lineThrough i).op ⋙ C.diagram)

end Canon
