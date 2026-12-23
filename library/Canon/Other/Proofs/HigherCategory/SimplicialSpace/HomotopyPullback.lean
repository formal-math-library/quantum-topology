import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Homotopy fibre products and unions of components of simplicial sets

Spaces are simplicial sets, and the base of a homotopy fibre product is a Kan complex. The homotopy
fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` is then modelled by the strict fibre product of `X × Y`
with the path space of `Z`: an `l`-simplex is a simplex of `X`, a simplex of `Y` and a family of
paths in `Z` joining their images.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon

variable {X Y Z W : SSet.{u}}

/-- The `l`-simplices of the simplicial homotopy fibre product over a Kan complex `Z`: simplices
`x`, `y` and a family of paths `γ : Δ[l] ⊗ Δ[1] ⟶ Z` which is `f x` at time `0` and `g y` at time
`1`.


-/
@[ext]
structure HomotopyFiberProductSimplex [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z)
    (l : SimplexCategoryᵒᵖ) where
  /-- The component in the first factor. -/
  fst : X.obj l
  /-- The component in the second factor. -/
  snd : Y.obj l
  /-- The family of paths. -/
  path : SSet.stdSimplex.obj l.unop ⊗ Δ[1] ⟶ Z
  path_zero : SSet.ι₀ ≫ path = SSet.yonedaEquiv.symm (f.app l fst)
  path_one : SSet.ι₁ ≫ path = SSet.yonedaEquiv.symm (g.app l snd)

/-- The homotopy fibre product of simplicial sets `X ×ₕ Y` over a Kan complex `Z`, modelled by
the simplicial set of simplices of `X`, of `Y` and of paths in `Z` between their images.


-/
def homotopyFiberProduct [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{u} where
  obj l := HomotopyFiberProductSimplex f g l
  map {l l'} a := ↾fun s ↦
    { fst := X.map a s.fst
      snd := Y.map a s.snd
      path := SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ s.path
      path_zero := by
        rw [SSet.ι₀_comp_assoc, s.path_zero, NatTrans.naturality_apply]
        exact SSet.yonedaEquiv_symm_naturality_left a.unop _
      path_one := by
        rw [SSet.ι₁_comp_assoc, s.path_one, NatTrans.naturality_apply]
        exact SSet.yonedaEquiv_symm_naturality_left a.unop _ }
  map_id l := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ HomotopyFiberProductSimplex.ext ?_ ?_ ?_ <;> simp
    exact (congrArg (· ▷ Δ[1] ≫ s.path) (SSet.stdSimplex.map_id _)).trans
      (by rw [id_whiskerRight]; exact Category.id_comp _)
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ HomotopyFiberProductSimplex.ext ?_ ?_ ?_ <;> simp
    exact (congrArg (· ▷ Δ[1] ≫ s.path) (SSet.stdSimplex.map_comp b.unop a.unop)).trans
      (by rw [comp_whiskerRight]; exact Category.assoc _ _ _)

/-- The canonical map into the homotopy fibre product given by a commutative square: it uses
constant paths. -/
def homotopyFiberProduct.lift [SSet.KanComplex Z] {f : X ⟶ Z} {g : Y ⟶ Z} (p : W ⟶ X) (q : W ⟶ Y)
    (w : p ≫ f = q ≫ g) : W ⟶ homotopyFiberProduct f g where
  app l := ↾fun x ↦
    { fst := p.app l x
      snd := q.app l x
      path := CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm ((p ≫ f).app l x)
      path_zero := rfl
      path_one := by simp [w] }
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact NatTrans.naturality_apply p a x
    · exact NatTrans.naturality_apply q a x
    · change CartesianMonoidalCategory.fst _ _ ≫
        SSet.yonedaEquiv.symm ((p ≫ f).app l' (W.map a x)) =
        SSet.stdSimplex.map a.unop ▷ Δ[1] ≫
          CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm ((p ≫ f).app l x)
      rw [whiskerRight_fst_assoc, NatTrans.naturality_apply]
      exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
        (SSet.yonedaEquiv_symm_naturality_left a.unop _).symm

/-- A commutative square `p ≫ f = q ≫ g` is a homotopy pullback square when the canonical map to
the homotopy fibre product is a weak equivalence.


-/
def IsHomotopyPullback [SSet.KanComplex Z] {f : X ⟶ Z} {g : Y ⟶ Z} (p : W ⟶ X) (q : W ⟶ Y)
    (w : p ≫ f = q ≫ g) : Prop :=
  IsWeakEquivalence (homotopyFiberProduct.lift p q w)

/-- The union of a set `S` of connected components, as a subcomplex: the simplices all of whose
vertices lie in the components in `S`.

-/
def componentsSubcomplex (X : SSet.{u}) (S : Set (SSet.π₀ X)) : X.Subcomplex where
  obj l := {x | ∀ i : Fin (l.unop.len + 1),
    SSet.π₀.mk (X.map (SimplexCategory.const ⦋0⦌ l.unop i).op x) ∈ S}
  map {l l'} a x hx i := by
    have : a ≫ (SimplexCategory.const ⦋0⦌ l'.unop i).op =
        (SimplexCategory.const ⦋0⦌ l.unop (a.unop.toOrderHom i)).op := rfl
    simpa [← Functor.map_comp_apply, this] using hx (a.unop.toOrderHom i)

end Canon
