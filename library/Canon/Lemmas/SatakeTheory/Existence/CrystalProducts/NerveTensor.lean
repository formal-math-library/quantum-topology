import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.Operators.MonoidalModuleAction

/-!
# Natural tensor triples in a category

Let a category `D` map to a symmetric monoidal infinity-category, and a category `B` over `D` to its
objects.  Natural arrows of `D` that are tensor triples there make the functor of the product the
tensor product of the functors of the factors, in the monoidal homotopy category.

## Main definitions and results

* `SatakeTheory.nerveToColours`: a map from a nerve as a functor to the monoidal homotopy category.
* `SatakeTheory.nonempty_nerveToColours_tensor_iso`: the natural isomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {A B D : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} D]

/-- Edges with the simplices of a commuting square of a category give a commuting square of
classes. -/
theorem homMk_comp_eq_of_nerve {Y : SSet.{u + 1}} (m : nerve D ⟶ Y) {a b c d : D} {f : a ⟶ b}
    {g : b ⟶ d} {f' : a ⟶ c} {g' : c ⟶ d} (h : f ≫ g = f' ≫ g') {x y z w : Y _⦋0⦌}
    {e₁ : Edge x y} {e₂ : Edge y w} {e₃ : Edge x z} {e₄ : Edge z w}
    (h₁ : e₁.edge = m.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (h₂ : e₂.edge = m.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (h₃ : e₃.edge = m.app (op ⦋1⦌) (ComposableArrows.mk₁ f'))
    (h₄ : e₄.edge = m.app (op ⦋1⦌) (ComposableArrows.mk₁ g')) :
    HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated =
      HomotopyCategory.homMk e₃.toTruncated ≫ HomotopyCategory.homMk e₄.toTruncated := by
  obtain rfl : x = m.app (op ⦋0⦌) (nerveEquiv.symm a) := e₁.src_eq.symm.trans
    ((congrArg (Y.δ 1) h₁).trans ((nerve.edgeMk f).map m).src_eq)
  obtain rfl : y = m.app (op ⦋0⦌) (nerveEquiv.symm b) := e₁.tgt_eq.symm.trans
    ((congrArg (Y.δ 0) h₁).trans ((nerve.edgeMk f).map m).tgt_eq)
  obtain rfl : z = m.app (op ⦋0⦌) (nerveEquiv.symm c) := e₃.tgt_eq.symm.trans
    ((congrArg (Y.δ 0) h₃).trans ((nerve.edgeMk f').map m).tgt_eq)
  obtain rfl : w = m.app (op ⦋0⦌) (nerveEquiv.symm d) := e₂.tgt_eq.symm.trans
    ((congrArg (Y.δ 0) h₂).trans ((nerve.edgeMk g).map m).tgt_eq)
  obtain rfl : e₁ = (nerve.edgeMk f).map m := Edge.ext h₁
  obtain rfl : e₂ = (nerve.edgeMk g).map m := Edge.ext h₂
  obtain rfl : e₃ = (nerve.edgeMk f').map m := Edge.ext h₃
  obtain rfl : e₄ = (nerve.edgeMk g').map m := Edge.ext h₄
  let F := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map m)
  exact (F.map_comp f g).symm.trans ((congrArg F.map h).trans (F.map_comp f' g'))

variable (C : SymmetricMonoidalInfinityCategory.{u + 1})

/-- A map from the nerve of a category to the underlying infinity-category, as a functor to the
monoidal homotopy category. -/
def nerveToColours (l : nerve B ⟶ (underlying C.proj : SSet.{u + 1})) :
    B ⥤ Colours (isOperatorCategory_homotopyIndex C) :=
  nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map l) ⋙ underlyingToColours C

variable {C} {m : nerve D ⟶ C.total} {l : nerve B ⟶ (underlying C.proj : SSet.{u + 1})}
  {S : B ⥤ D} (hl : l ≫ (underlying C.proj).ι = nerveMap S ≫ m)

/-- The edge of an arrow to an object of `B`. -/
def edgeTo {a : D} {b : B} (f : a ⟶ S.obj b) :
    Edge (m.app (op ⦋0⦌) (nerveEquiv.symm a)) (l.app (op ⦋0⦌) (nerveEquiv.symm b)).1 :=
  Edge.mk (m.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ((nerve.edgeMk f).map m).src_eq
    (((nerve.edgeMk f).map m).tgt_eq.trans <|
      (congrArg (m.app (op ⦋0⦌)) (nerveMap_app_mk₀ S b)).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) (nerveEquiv.symm b)).symm)

/-- The classes of the edges are natural. -/
theorem comp_opClass_edgeTo {a a' : D} {b b' : B} {f : a ⟶ S.obj b} {f' : a' ⟶ S.obj b'}
    {u : a ⟶ a'} {v : b ⟶ b'} (h : u ≫ f' = f ≫ S.map v) :
    HomotopyCategory.homMk ((nerve.edgeMk u).map m).toTruncated ≫ opClass C (edgeTo hl f') =
      opClass C (edgeTo hl f) ≫ ((nerveToColours C l).map v).1 :=
  homMk_comp_eq_of_nerve m h (e₁ := (nerve.edgeMk u).map m) (e₂ := edgeTo hl f')
    (e₃ := edgeTo hl f) (e₄ := ((nerve.edgeMk v).map l).map (underlying C.proj).ι) rfl rfl rfl
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌)) (ComposableArrows.mk₁ v)).trans
      (congrArg (m.app (op ⦋1⦌)) (CategoryTheory.nerveMap_app_mk₁ S v)))

variable {S₂ : A ⥤ D} {R₀ R₁ R : A ⥤ B} (r₀ : S₂ ⟶ R₀ ⋙ S) (r₁ : S₂ ⟶ R₁ ⋙ S) (t : S₂ ⟶ R ⋙ S)

/-- **Natural tensor triples give tensor products of functors** to the monoidal homotopy
category. -/
theorem nonempty_nerveToColours_tensor_iso
    (h : ∀ a, C.IsTensorTriple (edgeTo hl (r₀.app a)) (edgeTo hl (r₁.app a))
      (edgeTo hl (t.app a))) :
    Nonempty (R ⋙ nerveToColours C l ≅
      (R₀ ⋙ nerveToColours C l).prod' (R₁ ⋙ nerveToColours C l) ⋙ tensor _) :=
  ⟨NatIso.ofComponents (fun a => tripleIso (h a)) fun {a a'} φ =>
    tripleIso_natural (h a) (h a')
      (HomotopyCategory.homMk ((nerve.edgeMk (S₂.map φ)).map m).toTruncated)
      (comp_opClass_edgeTo hl (r₀.naturality φ)) (comp_opClass_edgeTo hl (r₁.naturality φ))
      (comp_opClass_edgeTo hl (t.naturality φ))⟩

end SatakeTheory

end
