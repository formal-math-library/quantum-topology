/-
Trifunctors from the nerve of a category to an ordered monoid.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Ordered
import Canon.Lemmas.StatementNotions.HomotopyBicategory.NerveSimplices
import Canon.Lemmas.StatementNotions.Trifunctor.SegalSpace
import Canon.Lemmas.StatementNotions.Trifunctor.ThinTarget
import Canon.StatementNotions.Dicategory.Tricategory
import Canon.StatementNotions.HomotopyTricategory

/-!
# Trifunctors from the nerve of a category to an ordered monoid

In the tricategory of a preordered monoid `M` the 1-morphisms are the elements of `M`. A function to
`M` on the morphisms of a category `C` is a trifunctor from the nerve of `C`, in the first of three
directions, to this tricategory if it takes composites to products, up to inequalities in both
directions.

## Main definitions

* `StatementNotions.NerveValues.chain`: the chain of morphisms of a string of arrows.
* `StatementNotions.NerveValues.trifunctor`: the trifunctor of a function.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FieldTheoryResults

namespace StatementNotions.NerveValues

/-- The nerve of a category in the first of three directions. -/
abbrev nerveThree (C : Type u) [SmallCategory C] : NUpleSimplicialSpace.{u} 3 :=
  (discreteSpace.obj (nerve C)).extension.extension

section Chains

variable {C : Type u} [SmallCategory C] {hV : IsNFoldSegal (nerveThree C)}
  {s t : LabelledSimplex (nerveThree C).Obj}

/-- The chain of morphisms of a string of arrows in the nerve of a category. -/
def chain (τ : (homotopyTricategory hV).obj (op s)) : ComposableArrows C s.len :=
  objMap (hoPullbackFunctor.fst _ _ : simplexSpace (n := 2) (nerveThree C) s.vert ⟶ _)
    (show HomotopyBicategory (n := 0) (simplexSpace (n := 2) (nerveThree C) s.vert) _ from τ).obj

/-- Restriction of strings restricts their chains. -/
theorem chain_map (f : s ⟶ t) (τ : (homotopyTricategory hV).obj (op t)) :
    chain (((homotopyTricategory hV).map f.op).obj τ) = (nerve C).map f.1.op (chain τ) :=
  nerve_simplexMap f _

/-- A map to a constant space is constant along 1-morphisms. -/
theorem objMap_eq_of_hom {W : NUpleSimplicialSpace.{u} 2} {hW : IsNFoldSegal W} {S : Type u}
    (φ : W ⟶ constSpace 2 S) {a b : HomotopyBicategory (n := 0) W hW} (g : a ⟶ b) :
    objMap φ a.obj = objMap φ b.obj :=
  eq_of_simplex (K := op (zeroIndex 1)) (v := ![objMap φ a.obj, objMap φ b.obj])
    (objMap (homSpaceMap (n := 1) φ a.obj b.obj) (HomotopyBicategory.Hom.arrow (n := 0) g)) 0 1

/-- Strings with a morphism between them have the same chain. -/
theorem chain_eq_of_hom {τ τ' : (homotopyTricategory hV).obj (op s)} (g : τ ⟶ τ') :
    chain τ = chain τ' :=
  objMap_eq_of_hom (hW := isNFoldSegal_simplexSpace hV s.vert) (S := (nerve C) _⦋s.len⦌)
    (hoPullbackFunctor.fst _ _) g

end Chains

open Ordered

variable {C : Type} [SmallCategory C] {M : Type} [Monoid M] [Preorder M] [MulLeftMono M]
  [MulRightMono M]

/-- Parallel inequalities are equal. -/
theorem isThin (a b : ZeroCell (Ordered.dicategory M)) :
    IsThin (HomBicategory (Ordered.dicategory M) a b) where
  hom_eq f g := Subtype.ext (val_eq f g rfl rfl)
  hom₂_eq _ _ := Subsingleton.elim _ _

instance (a b : (Ordered.dicategory M).tricategory.Obj) :
    IsThin ((Ordered.dicategory M).tricategory.Hom a b) :=
  isThin (M := M) a b

/-- Two 1-morphisms whose elements bound each other are equivalent. -/
theorem equivalent_of_rel {a b : ZeroCell (Ordered.dicategory M)}
    {D E : HomBicategory (Ordered.dicategory M) a b}
    (h : AntisymmRel (· ≤ ·) (element D) (element E)) : Bicategory.Equivalent _ D E :=
  have := isThin (M := M) a b
  ⟨homOfLE h.1, homOfLE h.2, ⟨IsThin.iso _ _⟩, ⟨IsThin.iso _ _⟩⟩

/-- The trifunctor of a function that takes composites to products, up to inequalities in both
directions. -/
def trifunctor (hV : IsNFoldSegal (nerveThree C)) (φ : ∀ {a b : C}, (a ⟶ b) → M)
    (map_id : ∀ a : C, AntisymmRel (· ≤ ·) 1 (φ (𝟙 a)))
    (map_comp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      AntisymmRel (· ≤ ·) (φ f * φ g) (φ (f ≫ g))) :
    Trifunctor (homotopyTricategory hV) (Ordered.dicategory M).tricategory :=
  .ofThinEquivalent (Trifunctor.isSegal_homotopyTricategory hV) (fun _ => (⟨⟨⟩⟩ : Discrete PUnit))
    (fun _ _ _ ij τ => ofElement _ _ (φ ((chain τ).map (CategoryTheory.homOfLE ij))))
    (fun s _ _ ij _ _ g => homOfLE (congrArg (fun σ : ComposableArrows C s.len =>
      φ (σ.map (CategoryTheory.homOfLE ij))) (chain_eq_of_hom g)).le)
    (fun s m θ _ _ ij τ => congrArg (ofElement _ _) (congrArg (fun σ : ComposableArrows C m =>
      φ (σ.map (CategoryTheory.homOfLE ij)))
        (chain_map (s := ⟨m, s.vert ∘ θ⟩) ⟨SimplexCategory.mkHom θ, fun _ => rfl⟩ τ)))
    (fun _ _ _ _ ij jk τ => equivalent_of_rel (congrArg φ ((chain τ).map_comp
      (CategoryTheory.homOfLE ij) (CategoryTheory.homOfLE jk)) ▸ map_comp _ _))
    fun _ i τ => equivalent_of_rel (congrArg φ ((chain τ).map_id i) ▸ map_id _)

end StatementNotions.NerveValues
