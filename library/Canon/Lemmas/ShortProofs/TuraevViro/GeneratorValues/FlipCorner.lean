/-
The vertex of a triangle with its corners in any order and its first side anywhere.
-/
import Canon.Lemmas.StateSum.Recoupling
import Canon.Lemmas.StateSum.TriangleAction
import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# The vertices of triangles and of a quadrilateral

A state of an ordered triangle gives a vertex, a morphism from the unit object into the product
of the objects of its three sides.  Turning this vertex by one side exchanges the corners
cyclically, and the contraction of the vertices of two triangles along a common side is the tree
of the two states.  So the two ways to cut a quadrilateral give the two bracketings of a tree.

## Main definitions

* `HasPivotalTurns`: turning is bending with the duality data of the edges.
* `cornerVertex`: the vertex of a state.
* `quadVertex`: the vertex of a tree on three sides of a quadrilateral, closed by the fourth.

## Main results

* `cornerVertex_reverse`: the vertex of the reversed order from the covector.
* `turnEquiv_cornerVertex`: turning is the cyclic exchange of the corners.
* `cornerVertex_comp_contractLeg`: two triangles contracted along a side.
* `turnEquiv_quadVertex`: the other cut, read from the following side.
-/

open CategoryTheory MonoidalCategory StringNet StateSum

universe u u₁ v₁ w

namespace ShortProofs.TuraevViroExtended

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {V : Type w}
  (O : EdgeObjects tr V)

/-- The vertex of a state of the triangle with the corners `x`, `y`, `z`: the vector with the
strand of the side `x z` turned to the end. -/
def cornerVertex {x y z : V} (hxz : x ≠ z) (t : O.TriState x y z) :
    𝟙_ C ⟶ O.obj y z ⊗ (O.obj x y ⊗ (O.obj z x ⊗ 𝟙_ C)) :=
  (O.dual x z hxz).η ≫ t.1 ▷ O.obj z x ≫ (α_ _ _ _).hom ≫
    O.obj y z ◁ O.obj x y ◁ (ρ_ (O.obj z x)).inv

/-- The vertex of a morphism from the side `w y` of a quadrilateral into the product of the
other three. -/
def quadVertex {x y z w : V} (hwy : w ≠ y)
    (f : O.obj w y ⟶ O.obj x y ⊗ (O.obj z x ⊗ O.obj w z)) :
    𝟙_ C ⟶ O.obj x y ⊗ (O.obj z x ⊗ (O.obj w z ⊗ (O.obj y w ⊗ 𝟙_ C))) :=
  (O.dual w y hwy).η ≫ f ▷ O.obj y w ≫ (α_ _ _ _).hom ≫
    O.obj x y ◁ ((α_ _ _ _).hom ≫ O.obj z x ◁ O.obj w z ◁ (ρ_ (O.obj y w)).inv)

section Mate

variable {O} {T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z} (hT : O.IsEquivariant T)

include hT

/-- The mate of a vertex along its first leg is the vector of the cyclically exchanged state. -/
theorem contractLeg_cornerVertex {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    contractLeg (O.dual y z hyz).ε (cornerVertex O hxz (T x y z hxy hxz hyz)) =
      (T z x y hxz.symm hyz.symm hxy).1 ≫ O.obj x y ◁ (ρ_ (O.obj z x)).inv := by
  rw [← hT.first z x y hxz.symm hyz.symm hxy, ← hT.last x z y hxz hxy hyz.symm]
  simp only [EdgeObjects.swapFirst, EdgeObjects.swapLast, O.dual_symm x z hxz,
    O.dual_symm y z hyz, TraceDual.unbendR, TraceDual.bendL, TraceDual.symm, contractLeg,
    cornerVertex]
  monoidal

/-- **Two triangles contracted along a side** are the tree of their states. -/
theorem cornerVertex_comp_contractLeg {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwz : w ≠ z) (hwy : w ≠ y) :
    cornerVertex O hwy (T w z y hwz hwy hyz.symm) ≫
        contractLeg (O.dual y z hyz).ε (cornerVertex O hxz (T x y z hxy hxz hyz)) ▷
          (O.obj w z ⊗ (O.obj y w ⊗ 𝟙_ C)) ≫
        (α_ _ _ _).hom ≫ O.obj x y ◁ (ρ_ _).hom ▷ _ =
      quadVertex O hwy ((T w z y hwz hwy hyz.symm).1 ≫
        (T z x y hxz.symm hyz.symm hxy).1 ▷ O.obj w z ≫ (α_ _ _ _).hom) := by
  rw [contractLeg_cornerVertex hT hxy hxz hyz]
  simp only [cornerVertex, quadVertex]
  calc
    _ = (O.dual w y hwy).η ⊗≫
        ((T w z y hwz hwy hyz.symm).1 ≫ (T z x y hxz.symm hyz.symm hxy).1 ▷ O.obj w z) ▷
          O.obj y w ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

/-- The vertex of the reversed order is the covector with its two strands turned to the
beginning. -/
theorem cornerVertex_reverse {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    cornerVertex O hxz.symm (T z y x hyz.symm hxz.symm hxy.symm) =
      (O.dual x y hxy).η' ≫ O.obj y x ◁ ((λ_ (O.obj x y)).inv ≫
        (O.dual y z hyz).η' ▷ O.obj x y ≫ (α_ _ _ _).hom ≫
        O.obj z y ◁ (T x y z hxy hxz hyz).2 ≫ O.obj z y ◁ (ρ_ (O.obj x z)).inv) := by
  have h := EdgeObjects.coevaluation_transpose (O.dual x z hxz) (O.dual y z hyz) (O.dual x y hxy)
    (T z y x hyz.symm hxz.symm hxy.symm).1
  have ht : (O.dual y z hyz).bendL ((O.dual x z hxz).unbendR ((O.dual x y hxy).bendL
      (T z y x hyz.symm hxz.symm hxy.symm).1)) = (T x y z hxy hxz hyz).2 := by
    rw [← hT.last x y z hxy hxz hyz, ← hT.first x z y hxz hxy hyz.symm,
      ← hT.last z x y hxz.symm hyz.symm hxy]
    rfl
  rw [ht] at h
  simp only [cornerVertex, O.dual_symm x z hxz, TraceDual.symm]
  calc
    _ = ((O.dual x z hxz).η' ⊗≫ (T z y x hyz.symm hxz.symm hxy.symm).1 ▷ O.obj x z ⊗≫
          𝟙 ((O.obj y x ⊗ O.obj z y) ⊗ O.obj x z)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← h]
      monoidal

end Mate

section Turn

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Turning a first leg around a vertex is bending it with the duality data of its edge. -/
def HasPivotalTurns : Prop :=
  ∀ (x y : V) (h : x ≠ y) (W : C) (ψ : 𝟙_ C ⟶ O.obj x y ⊗ W),
    turnEquiv (O.obj x y) W ψ =
      (O.dual x y h).η' ≫ contractLeg (O.dual x y h).ε ψ ▷ O.obj x y

variable {O} {T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z} (hT : O.IsEquivariant T)
  (hO : HasPivotalTurns O)

include hT hO

/-- **Turning a vertex by one side** exchanges the corners cyclically. -/
theorem turnEquiv_cornerVertex {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    turnEquiv (O.obj y z) _ (cornerVertex O hxz (T x y z hxy hxz hyz)) ≫
        (α_ _ _ _).hom ≫ O.obj x y ◁ ((ρ_ _).hom ▷ _ ≫ O.obj z x ◁ (ρ_ _).inv) =
      cornerVertex O hyz.symm (T z x y hxz.symm hyz.symm hxy) := by
  rw [hO y z hyz, contractLeg_cornerVertex hT hxy hxz hyz]
  simp only [cornerVertex, O.dual_symm y z hyz, TraceDual.symm]
  monoidal

/-- **The other cut of a quadrilateral**: its tree, read from the following side, is the
contraction of the two triangles at the other diagonal. -/
theorem turnEquiv_quadVertex {x y z w : V} (hxy : x ≠ y) (hzx : z ≠ x) (hzw : z ≠ w)
    (hwx : w ≠ x) (hwy : w ≠ y) :
    turnEquiv (O.obj x y) _ (quadVertex O hwy ((T w x y hwx hwy hxy).1 ≫
          O.obj x y ◁ (T w z x hzw.symm hwx hzx).1)) ≫
        (α_ _ _ _).hom ≫ O.obj z x ◁ ((α_ _ _ _).hom ≫
          O.obj w z ◁ ((ρ_ _).hom ▷ _ ≫ O.obj y w ◁ (ρ_ _).inv)) =
      cornerVertex O hxy.symm (T y w x hwy.symm hxy.symm hwx) ≫
        contractLeg (O.dual x w hwx.symm).ε
            (cornerVertex O hzw (T z x w hzx hzw hwx.symm)) ▷
          (O.obj y w ⊗ (O.obj x y ⊗ 𝟙_ C)) ≫
        (α_ _ _ _).hom ≫ O.obj z x ◁ (ρ_ _).hom ▷ _ := by
  have hq : quadVertex O hwy ((T w x y hwx hwy hxy).1 ≫
      O.obj x y ◁ (T w z x hzw.symm hwx hzx).1) =
      cornerVertex O hwy (T w x y hwx hwy hxy) ≫ (𝟙 (O.obj x y) ⊗ₘ
        ((T w z x hzw.symm hwx hzx).1 ▷ (O.obj y w ⊗ 𝟙_ C) ≫ (α_ _ _ _).hom)) := by
    simp only [quadVertex, cornerVertex, id_tensorHom]
    calc
      _ = (O.dual w y hwy).η ⊗≫ ((T w x y hwx hwy hxy).1 ▷ O.obj y w) ⊗≫
          O.obj x y ◁ (T w z x hzw.symm hwx hzx).1 ▷ O.obj y w ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal
  rw [hq, turnEquiv_comp_tensorHom, contractLeg_cornerVertex hT hzx hzw hwx.symm,
    ← turnEquiv_cornerVertex hT hO hwx hwy hxy, tensorHom_id]
  monoidal

end Turn

end ShortProofs.TuraevViroExtended
