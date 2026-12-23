/-
The axioms of a trifunctor over strings of arrows.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Triangles
import Canon.Lemmas.StatementNotions.SegalTricategory.ArrowString

/-!
# The axioms of a trifunctor over strings of arrows

The axioms of a trifunctor say that diagrams of 3-morphisms commute. If all the cells lie over a
string of arrows in the target, then so do both sides of an axiom, and they are equal.

* `StatementNotions.AlgebraicTrifunctor.Comparison`: 2-morphisms from the images of the arrows of a
  string in the source to those of a string in the target, with the comparisons of the trifunctor
  over the latter.
* `StatementNotions.AlgebraicTrifunctor.over`: a pasting lies over a string if its cells do so.
* `StatementNotions.AlgebraicTrifunctor.Comparison.AssocOver`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.LeftOver`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.RightOver`: the cells of a trifunctor lie over a
  string.
-/

universe w v u x w' v' u' x' w₁ v₁ u₁

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory

/-- A pasting lies over a string if its cells do so. Here this is shown for the constraints of the
two tricategories, of the trifunctor and of the strings, and looked up among the hypotheses for
other cells. -/
theorem over {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b z : B} {x : a ⟶ z} {y : b ⟶ z}
    {u u' : a ⟶ b} (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x) (t : u ⟶ u') (h : TriangleComm n n' t := by
        try simp only [bicategoricalComp, BicategoricalCoherence.iso, compIso3, compIso33,
          compIso13, compHomIso, compNat, pasteNat, AlgebraicTricategory.idNat,
          Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.trans_inv,
          Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Iso.prod_hom, Iso.prod_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
          PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
        with_reducible_and_instances repeat' first
          | apply TriangleComm.comp
          | exact TriangleComm.associator_hom _ _ _
          | exact TriangleComm.associator_inv _ _ _
          | exact TriangleComm.leftUnitor_hom _
          | exact TriangleComm.leftUnitor_inv _
          | exact TriangleComm.rightUnitor_hom _
          | exact TriangleComm.rightUnitor_inv _
          | exact TriangleComm.refl _
          | exact assocNat_triangleComm _ _ _ _ _
          | exact lNat_triangleComm _ _ _
          | exact rNat_triangleComm _ _ _
          | exact StatementNotions.AlgebraicTrifunctor.rCounitIso_triangleComm _ _ _
          | exact StatementNotions.AlgebraicTrifunctor.rUnitIso_triangleComm _ _ _
          | exact StatementNotions.AlgebraicTrifunctor.χNat_triangleComm _ _ _ _
          | exact StatementNotions.AlgebraicTrifunctor.ιNat_triangleComm _ _
          | exact compTensorator_triangleComm _ _ _ _ _
          | exact compIdIso_triangleComm _ _ _
          | exact Pseudofunctor.mapComp_triangleComm _ _ _ _
          | exact Pseudofunctor.mapId_triangleComm _ _ _
          | apply TriangleComm.whiskerLeft
          | apply TriangleComm.whiskerRight
          | apply map₂_triangleComm
          | apply Pseudofunctor.map₂_triangleComm
          | apply_assumption -exfalso -symm
          | apply TriangleComm.inv) : TriangleComm n n' t :=
  h

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)} (χ : CompComparison F)
  (ι : UnitComparison F) {n : ℕ} {v : Fin (n + 1) → S.Obj}

/-- 2-morphisms from the images of the arrows of a string to those of a string in the target, with
the comparisons of a trifunctor over the latter. -/
structure Comparison (σ : ArrowString S.associator S.leftUnitor S.rightUnitor v)
    (τ : ArrowString T.associator T.leftUnitor T.rightUnitor fun i => obj (v i)) where
  /-- The 2-morphisms. -/
  app {i j : Fin (n + 1)} (ij : i ≤ j) : (F (v i) (v j)).obj (σ.arr i j ij) ⟶ τ.arr i j ij
  /-- The comparison of composites lies over the string. -/
  χ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    χApp χ (σ.arr i j ij) (σ.arr j k jk) ≫ (F (v i) (v k)).map (σ.χ ij jk) ≫ app (ij.trans jk) ≅
      τ.fold ij jk (app ij) (app jk)
  /-- The comparison of identities lies over the string. -/
  ι (i : Fin (n + 1)) : ιApp ι (v i) ≫ (F (v i) (v i)).map (σ.ι i) ≫ app (le_refl i) ≅ τ.ι i

variable {χ ι} {σ : ArrowString S.associator S.leftUnitor S.rightUnitor v}
  {τ : ArrowString T.associator T.leftUnitor T.rightUnitor fun i => obj (v i)}

namespace Comparison

variable (c : Comparison χ ι σ τ)

section Cells

variable {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) {A : S.Hom (v i) (v j)}
  {B : S.Hom (v j) (v k)} {C : S.Hom (v k) (v l)} (x : A ⟶ σ.arr i j ij) (y : B ⟶ σ.arr j k jk)
  (z : C ⟶ σ.arr k l kl)

/-- The end of the image of an arrow over the string. -/
abbrev img : (F (v i) (v j)).obj A ⟶ τ.arr i j ij :=
  (F (v i) (v j)).map x ≫ c.app ij

/-- The triangle of the comparison of composites. -/
abbrev comp :=
  χTri χ (c.χ ij jk) x y

/-- The triangle of the image of the associator. -/
abbrev assoc :=
  (F (v i) (v l)).mapTri (σ.assoc ij jk kl x y z) (c.app (ij.trans (jk.trans kl)))

/-- The triangle of the path at which a cell `ω` starts. -/
abbrev assocStart :=
  compTri (tensorTri (τ.χ (ij.trans jk) kl) (c.comp ij jk x y) (λ_ (c.img kl z)))
    (compTri (c.comp (ij.trans jk) kl (σ.fold ij jk x y) z) (c.assoc ij jk kl x y z))

/-- The triangle of the path at which a cell `ω` ends. -/
abbrev assocEnd :=
  compTri (τ.assoc ij jk kl (c.img ij x) (c.img jk y) (c.img kl z))
    (compTri (tensorTri (τ.χ ij (jk.trans kl)) (λ_ (c.img ij x)) (c.comp jk kl y z))
      (c.comp ij (jk.trans kl) x (σ.fold jk kl y z)))

/-- The triangle of the path at which a cell `γ` ends. -/
abbrev leftEnd :=
  compTri (tensorTri (τ.χ le_rfl ij) (c.ι i) (λ_ (c.img ij x)))
    (compTri (c.comp le_rfl ij (σ.ι i) x)
      ((F (v i) (v j)).mapTri (leftTri S.leftUnitor (σ.γ ij) x) (c.app ij)))

/-- The triangle of the path at which a cell `δ` starts. -/
abbrev rightStart :=
  compTri (tensorTri (τ.χ ij le_rfl) (λ_ (c.img ij x)) (c.ι j))
    (compTri (c.comp ij le_rfl x (σ.ι j))
      ((F (v i) (v j)).mapTri (rightTri S.rightUnitor (σ.δ ij) x) (c.app ij)))

end Cells

/-- The cells `ω` lie over the string. -/
def AssocOver (ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d),
    AssocCell χ f g h) : Prop :=
  ∀ {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) {A : S.Hom (v i) (v j)}
    {B : S.Hom (v j) (v k)} {C : S.Hom (v k) (v l)} (x : A ⟶ σ.arr i j ij) (y : B ⟶ σ.arr j k jk)
    (z : C ⟶ σ.arr k l kl),
    TriangleComm (c.assocStart ij jk kl x y z) (c.assocEnd ij jk kl x y z) (ω A B C).hom

/-- The cells `γ` lie over the string. -/
def LeftOver (γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f) : Prop :=
  ∀ {i j : Fin (n + 1)} (ij : i ≤ j) {A : S.Hom (v i) (v j)} (x : A ⟶ σ.arr i j ij),
    TriangleComm (leftTri T.leftUnitor (τ.γ ij) (c.img ij x)) (c.leftEnd ij x) (γ A).hom

/-- The cells `δ` lie over the string. -/
def RightOver (δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f) : Prop :=
  ∀ {i j : Fin (n + 1)} (ij : i ≤ j) {A : S.Hom (v i) (v j)} (x : A ⟶ σ.arr i j ij),
    TriangleComm (c.rightStart ij x) (rightTri T.rightUnitor (τ.δ ij) (c.img ij x)) (δ A).hom

end Comparison

end StatementNotions.AlgebraicTrifunctor
