/-
The composites and the identity 2-morphisms of the proofs are the official ones of Segal spaces.
-/
import Canon.Lemmas.Links3.Proofs.HigherCat.MappingSpace
import Canon.Other.Proofs.HigherCategory.SegalSpace.Adjoint
import Canon.Published3.SegalSpace.Composition

/-!
# Composites and identity 2-morphisms in a multi-simplicial space

The proofs say that a triangle of an `(n + 1)`-uple simplicial space exhibits an arrow as a
composite of two others by its faces.  The official compositions are the points of a space of
triangles with fixed corners that have the given sides.  Both are the same triangles.

The proofs take for the identity 2-morphism of an arrow `f` the degenerate element of `X_{1, 1}`
on `f`.  It is the official identity arrow of the object `f` of a mapping space.

## Main results

* `Published3.Links.SegalComposition.compositionEquiv`: the compositions correspond one to one.
* `Published3.Links.SegalComposition.objMap_identityCell`: the identity 2-morphisms agree.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace Published3.Links.SegalComposition

open Canon.MultiSimplicialSpace (Hom Simplices IsComposite face identityCell sliceMap)
open SegalSpace MappingSpace

variable {n : ℕ}

section Composition

variable {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}

variable (X) in
/-- The simplices of the first direction in the two ways of splitting off the first index. -/
def simplexEquiv (a : ℕ) :
    Simplices (n := n) X a ≃ ((X.curry _⦋a⦌).obj (op (zeroIndex n))) _⦋0⦌ where
  toFun := (((sliceIso X).hom.app (op ⦋a⦌)).app (op (zeroIndex n))).app (op ⦋0⦌)
  invFun := (((sliceIso X).inv.app (op ⦋a⦌)).app (op (zeroIndex n))).app (op ⦋0⦌)
  left_inv := sliceIso_hom_inv_apply _ _
  right_inv := sliceIso_inv_hom_apply _ _

/-- The faces of a simplex correspond. -/
theorem simplexEquiv_face {a : ℕ} (i : Fin (a + 2)) (σ : Simplices (n := n) X (a + 1)) :
    simplexEquiv X a (face (X := X) i σ) =
      ((X.curry.map (SimplexCategory.δ i).op).app (op (zeroIndex n))).app (op ⦋0⦌)
        (simplexEquiv X (a + 1) σ) :=
  congrArg (fun α => (α.app (op (zeroIndex n))).app (op ⦋0⦌) σ)
    ((sliceIso X).hom.naturality (SimplexCategory.δ i).op)

/-- A triangle whose first two sides are arrows from `x` to `y` and from `y` to `z` is a chain
through `x`, `y` and `z`. -/
theorem simplexEquiv_mem_level (f : (Hom (X := X) x y).Object) (g : (Hom (X := X) y z).Object)
    (σ : Simplices (n := n) X 2) (hf : face (X := X) 2 σ = f.1) (hg : face (X := X) 0 σ = g.1) :
    simplexEquiv X 2 σ ∈ (chainSpace.level X ![x, y, z] (op (zeroIndex n))).obj (op ⦋0⦌) := by
  have hf' := (mem_level_zero_iff _ _ _).1 (objMap (homIso x y).hom f).2
  have hg' := (mem_level_zero_iff _ _ _).1 (objMap (homIso y z).hom g).2
  have h : ∀ (i : Fin 3) (j : Fin 2) (l : Fin 3) (e : Simplices (n := n) X 1),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ l = SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.δ i →
      face (X := X) i σ = e →
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op).app (op (zeroIndex n))).app (op ⦋0⦌)
        (simplexEquiv X 2 σ) =
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex n))).app (op ⦋0⦌)
        (simplexEquiv X 1 e) := by
    rintro i j l e hl rfl
    rw [simplexEquiv_face, hl, op_comp, X.curry.map_comp]
    rfl
  refine (mem_level_zero_iff _ _ _).2 fun l => ?_
  fin_cases l
  · exact (h 2 0 0 f.1 (by decide) hf).trans (hf' 0)
  · exact (h 2 1 1 f.1 (by decide) hf).trans (hf' 1)
  · exact (h 0 1 2 g.1 (by decide) hg).trans (hg' 1)

/-- **Compositions agree**: the triangles that exhibit `h` as a composite of `f` and `g` in the
proofs are the official compositions of `f` and `g` with result `h`. -/
def compositionEquiv (f : (Hom (X := X) x y).Object) (g : (Hom (X := X) y z).Object)
    (h : (Hom (X := X) x z).Object) :
    {σ : Simplices (n := n) X 2 // IsComposite f g h σ} ≃
      Composition (objMap (homIso x y).hom f) (objMap (homIso y z).hom g)
        (objMap (homIso x z).hom h) where
  toFun σ := ⟨⟨simplexEquiv X 2 σ.1, simplexEquiv_mem_level f g σ.1 σ.2.1 σ.2.2.1⟩,
    Subtype.ext ((simplexEquiv_face 2 σ.1).symm.trans (congrArg (simplexEquiv X 1) σ.2.1)),
    Subtype.ext ((simplexEquiv_face 0 σ.1).symm.trans (congrArg (simplexEquiv X 1) σ.2.2.1)),
    Subtype.ext ((simplexEquiv_face 1 σ.1).symm.trans (congrArg (simplexEquiv X 1) σ.2.2.2))⟩
  invFun k := ⟨(simplexEquiv X 2).symm k.1.1,
    (simplexEquiv X 1).injective ((simplexEquiv_face 2 _).trans
      ((congrArg _ ((simplexEquiv X 2).apply_symm_apply k.1.1)).trans
        (congrArg Subtype.val k.2.1))),
    (simplexEquiv X 1).injective ((simplexEquiv_face 0 _).trans
      ((congrArg _ ((simplexEquiv X 2).apply_symm_apply k.1.1)).trans
        (congrArg Subtype.val k.2.2.1))),
    (simplexEquiv X 1).injective ((simplexEquiv_face 1 _).trans
      ((congrArg _ ((simplexEquiv X 2).apply_symm_apply k.1.1)).trans
        (congrArg Subtype.val k.2.2.2)))⟩
  left_inv σ := Subtype.ext ((simplexEquiv X 2).symm_apply_apply σ.1)
  right_inv k := Subtype.ext (Subtype.ext ((simplexEquiv X 2).apply_symm_apply k.1.1))

end Composition

/-- **Identity 2-morphisms agree**: the degenerate element of `X_{1, 1}` on an arrow `f`, which is
the identity 2-morphism of `f` in the proofs, is the official identity arrow of `f`, as an object of
the mapping space from `x` to `y`. -/
theorem objMap_identityCell {X : NUpleSimplicialSpace.{u} (n + 2)} {x y : X.Obj}
    (f : (Hom (X := X) x y).Object) :
    objMap (sliceMap ((sliceIso X).hom.app (op ⦋1⦌)) (op ⦋1⦌) ≫
        (sliceIso (X.curry _⦋1⦌)).hom.app (op ⦋1⦌)) (identityCell (X := X) f) =
      objMap (chainSpace.ι ![objMap (homIso x y).hom f, objMap (homIso x y).hom f] ≫
          (curryMap (chainSpace.ι ![x, y])).app (op ⦋1⦌))
        (mappingSpace.id (mappingSpace X x y) (objMap (homIso x y).hom f)) := by
  change (X.map _ ≫ X.map _ ≫ X.map _).app (op ⦋0⦌) f.1 =
    (X.map _ ≫ X.map _ ≫ X.map _).app (op ⦋0⦌) f.1
  rw [← X.map_comp, ← X.map_comp, ← X.map_comp, ← X.map_comp]
  refine congrArg (fun φ => (X.map φ).app (op ⦋0⦌) f.1) (Quiver.Hom.unop_inj (funext fun i => ?_))
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _

end Published3.Links.SegalComposition
