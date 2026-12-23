/-
The Segal condition for the tricategory of a 3-fold Segal space.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.Products
import Canon.StatementNotions.HomotopyTricategory
import Canon.StatementNotions.Trifunctor
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Segal condition for the tricategory of a 3-fold Segal space

* `StatementNotions.Trifunctor.isSegal_homotopyTricategory`: this tricategory satisfies it.
-/

universe u v w

open CategoryTheory Bicategory HigherCat CobordismLurie

namespace StatementNotions.Trifunctor

theorem isProduct_of {ι : Type} {A : Type u} [Bicategory.{u, u} A] {B : ι → Type u}
    [∀ i, Bicategory.{u, u} (B i)] (F : ∀ i, A ⥤ᵖ B i)
    (h : ∀ a b, (Functor.pi' fun i => (F i).mapFunctor a b).IsEquivalence)
    (h' : ∀ b : ∀ i, B i, ∃ a, ∀ i, Equivalent _ ((F i).obj a) (b i)) :
    IsProduct (A := .of A) (B := fun i => .of (B i)) F :=
  ⟨h, h'⟩

/-- Maps of 2-fold Segal spaces that are together a weak equivalence with the product are so on
homotopy 2-categories. -/
theorem isProduct_homotopyBicategories {J : Type w} [Category.{v} J]
    {T : J ⥤ NUpleSimplicialSpace.{u} 2} {hT : ∀ j, IsNFoldSegal (T.obj j)} {j : J} {ι : Type}
    [Finite ι] {k : ι → J} (f : ∀ i, j ⟶ k i)
    (h : ∀ K, IsWeakEquivalence (Limits.Pi.lift fun i => (T.map (f i)).app K)) :
    IsProduct fun i => (homotopyBicategories (n := 0) T hT).map (f i) :=
  isProduct_of
    (fun i => homotopyBicategoryMap (n := 0) (hX := hT j) (hY := hT (k i)) (T.map (f i)))
    (isEquivalence_pi'_mapFunctor (n := 0) _ h) (exists_equivalent_obj _ h)

/-- The Segal condition in terms of the diagram itself. -/
theorem isSegal_of {O : Type w} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{u, u, u}}
    (h : ∀ s : LabelledSimplex O, IsProduct fun i => D.map (Quiver.Hom.op (V := LabelledSimplex O)
      (X := ⟨1, s.vert ∘ (SimplexCategory.mkOfSucc i).toOrderHom⟩) (Y := s)
      ⟨SimplexCategory.mkHom (SimplexCategory.mkOfSucc i).toOrderHom, fun _ => rfl⟩)) :
    IsSegal D := h

/-- The tricategory of a 3-fold Segal space satisfies the Segal condition. -/
theorem isSegal_homotopyTricategory {V : NUpleSimplicialSpace.{u} 3} (hV : IsNFoldSegal V) :
    IsSegal (homotopyTricategory hV) :=
  isSegal_of fun s => isProduct_homotopyBicategories _
    (isWeakEquivalence_pi_lift_simplexMap (n := 2) hV s.vert (fun i => .ofStrictMono
      (SimplexCategory.mkOfSucc i).toOrderHom (Fin.strictMono_iff_lt_succ.2 fun
        | 0 => i.castSucc_lt_succ)) fun _ => ⟨rfl, rfl⟩)

end StatementNotions.Trifunctor
