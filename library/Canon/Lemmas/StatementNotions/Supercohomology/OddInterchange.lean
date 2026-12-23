import Canon.Lemmas.StatementNotions.Supercohomology.OddTensors

/-!
# The interchange of odd 2-morphisms

The interchanges of a linear Gray category with a fermion are natural for the 2-morphisms of both
parities.

## Main definitions

* `StatementNotions.OddHom.ofEven`: 2-morphisms as 2-morphisms of parity zero.

## Main results

* `StatementNotions.OddHom.interchange_left`: the interchanges are natural.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {i j l m : ι}

namespace OddHom

section Even

variable {x y : X.toGrayCat.hom i j} {f g h : x ⟶ y}

/-- A 2-morphism, as one of parity zero. -/
def ofEven (η : f ⟶ g) : OddHom (X := X) (F := F) ⟨f⟩ ⟨g⟩ where
  parity := 0
  arrow := η ≫ (ρ_ g).inv ≫ g ◁ lineOne X F y

theorem cell_ofEven (η : f ⟶ g) :
    (ofEven (F := F) η).cell = Cells.cell η * left g (Cells.cell (lineOne X F y)) := by
  rw [cell, ofEven, Cells.cell_comp, Cells.cell_comp, cell_rightUnitor_inv, one_mul, left_cell]

/-- A 2-morphism of parity zero, followed by another one. -/
theorem cell_ofEven_comp {h : OddArrow X F x y} (η : f ⟶ g) (θ : OddHom ⟨g⟩ h) :
    ((ofEven η).comp θ).cell = Cells.cell η * θ.cell := by
  rw [cell_comp, cell_ofEven, mul_assoc]
  exact congrArg (_ * ·) (lineOne_comp (add_comm _ _) θ.arrow)

/-- A 2-morphism with a parity, followed by one of parity zero. -/
theorem cell_comp_ofEven {f : OddArrow X F x y} (η : OddHom f ⟨g⟩) (θ : g ⟶ h) :
    (η.comp (ofEven θ)).cell = η.cell * right (lineAt X F y η.parity) (Cells.cell θ) := by
  have h' := lineOne_mul X F y (add_comm 0 η.parity)
  rw [cell_comp, cell_ofEven, map_mul, mul_assoc, ← left_right_apply, ← map_mul]
  exact (congrArg (fun t => _ * (_ * left h t)) h').trans (by rw [map_one, mul_one])

end Even

end OddHom

variable {x y : X.toGrayCat.hom i j} {b b' : X.toGrayCat.hom j l}

/-- A line passes an object and a 1-morphism, in either order. -/
theorem lineBraiding_linePass (y : X.toGrayCat.hom i j) (g : b ⟶ b') (s : ZMod 2) :
    right (((X.toGrayCat.left y).map b b').obj g) (cell (lineBraiding X F y b s).hom) *
        cell (linePass X F (((X.toGrayCat.left y).map b b').obj g) s).hom =
      cross X.toGrayCat (lineAt X F y s) g *
        left (((X.toGrayCat.left y).map b b').obj g) (cell (lineBraiding X F y b' s).hom) := by
  have h := congrArg (tensorLeft X.toGrayCat y)
    ((centralCore X.central).half_natural (F.line s) g)
  rw [map_mul, map_mul] at h
  rw [cell_lineBraiding, cell_lineBraiding, cell_linePass, ← tensorLeft_crossInv]
  refine (congrArg (· * _) (mapFun_right _ _ _).symm).trans (h.trans ?_)
  refine congrArg₂ (· * ·) ?_ (mapFun_left _ _ _)
  rw [tensorLeft_cross]
  exact (cross_castEnd_left _ _ _).symm

/-- The interchange of a 1-morphism with the source and the target of a 2-morphism. -/
theorem interchange_line {f f' : x ⟶ y} {s : ZMod 2} (θ : f ⟶ f' ≫ lineAt X F y s) (g : b ⟶ b') :
    right (((X.toGrayCat.left y).map b b').obj g) (tensorRight X.toGrayCat b (cell θ) *
          left (((X.toGrayCat.right b).map x y).obj f') (cell (lineBraiding X F y b s).hom)) *
        left (((X.toGrayCat.right b).map x y).obj f')
          (cell (linePass X F (((X.toGrayCat.left y).map b b').obj g) s).hom) *
        right (lineAt X F (X.toGrayCat.tensor y b') s) (cross X.toGrayCat f' g) =
      cross X.toGrayCat f g * left (((X.toGrayCat.left x).map b b').obj g)
        (tensorRight X.toGrayCat b' (cell θ) *
          left (((X.toGrayCat.right b').map x y).obj f') (cell (lineBraiding X F y b' s).hom)) := by
  have h := cross_natural_left X.toGrayCat θ g
  have e := exchange (X.toGrayCat.interchange f' g).hom (lineBraiding X F y b' s).hom
  rw [← cross, left_comp_apply, left_comp_apply] at e
  rw [map_mul, map_mul, ← mul_assoc, ← h, cross_comp_left, ← left_right_apply, mul_assoc,
    mul_assoc, ← mul_assoc (left _ _) (left _ _) (right _ _), ← map_mul, lineBraiding_linePass,
    map_mul, mul_assoc, e]
  simp only [mul_assoc]

/-- The interchange is natural in the first 2-morphism with a parity. -/
theorem OddHom.interchange_left {f f' : OddArrow X F x y} (θ : OddHom f f') (g : b ⟶ b') :
    ((θ.tensorRight b).whiskerRight (((X.toGrayCat.left y).map b b').obj g)).comp
        (ofEven (X.toGrayCat.interchange f'.toHom g).hom) =
      (ofEven (X.toGrayCat.interchange f.toHom g).hom).comp
        ((θ.tensorRight b').whiskerLeft (((X.toGrayCat.left x).map b b').obj g)) :=
  OddHom.ext (add_comm _ _) <| by
    rw [cell_comp_ofEven, cell_ofEven_comp, cell_whiskerLeft, cell_whiskerRight, cell_tensorRight,
      cell_tensorRight]
    exact interchange_line θ.arrow g

end StatementNotions
