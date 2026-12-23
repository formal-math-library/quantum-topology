/-
The diagrams of restrictions of algebras.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraPaths

/-!
# The diagrams of restrictions of algebras

The diagram of a restriction of a single algebra with `n` compatible multiplications is the
restriction of its diagram.

## Main results

* `PrTensor.AlgebraPoints.algebraDiagram_map`
-/

universe v w w'

open CategoryTheory Simplicial MonoidalCategory Opposite Published2.DuskinNerve
open InfinityCat HigherCat HigherCat.Bridge
open ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj)

namespace PrTensor.AlgebraPoints

variable {B : Type v} [Bicategory.{w, w'} B]

/-- Restrictions of the 1-cells at a place of the chains. -/
theorem eval_comap_eq {S T A A' : SSet.{max v w w'}} {l l' : SimplexCategory}
    {D : Diagram S (Chains B l)} {D' : Diagram T (Chains B l')} {s : T ⟶ S} {a : Fin (l.len + 1)}
    {a' : Fin (l'.len + 1)} (h : Chains.eval a' D' = (Chains.eval a D).comap s) {f : A' ⟶ A}
    {u : A' ⟶ T} {v : A ⟶ S} (hu : u ≫ s = f ≫ v) :
    Chains.eval a' (D'.comap u) = (Chains.eval a (D.comap v)).comap f :=
  (congrArg (Diagram.comap u) h).trans (congrArg (fun φ => Diagram.comap φ (Chains.eval a D)) hu)

variable {n : ℕ} {K K' : Fin (n + 1 + 1) → SimplexCategory} {I I' : Fin n → SimplexCategory}
  {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ))
  (γ : I ≅ algebraIndex K) (δ : ⦋0⦌ ≅ mapLength K) (γ' : I' ≅ algebraIndex K')
  (δ' : ⦋0⦌ ≅ mapLength K')

/-- **The diagram of a restriction of an algebra** is the restriction of its diagram. -/
theorem algebraDiagram_map (hK : chainLength K = ⦋0⦌) (w : K' ⟶ K) (y : (X.obj (op K)) _⦋0⦌) :
    algebraDiagram j γ' δ' ((X.map w.op).app _ y) =
      restrictObj (shapeMap (γ'.hom ≫ (initFunctor n).map ((takeFunctor (n + 1) 1).map w) ≫ γ.inv))
        (algebraDiagram j γ δ y) := by
  have h := eval_pointDiagram_map j (e := (shapeIso γ δ).hom) (e' := (shapeIso γ' δ').hom)
    (s := (shapeIso γ' δ').hom ≫ chainDomainMap w ≫ (shapeIso γ δ).inv) (w := w) (by simp) y 0
  have h₀ : ((dropFunctor (n + 1) 1).map w 0).toOrderHom 0 = 0 := by
    have : ∀ (l : SimplexCategory) (_ : l = ⦋0⦌) (i : Fin (l.len + 1)), i = 0 := by
      rintro _ rfl i
      exact Subsingleton.elim (α := Fin 1) _ _
    exact this _ hK _
  rw [h₀] at h
  refine congrArg Diagrams.mk (eval_comap_eq h ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have h₁ := chainDomainMap_comp_inv_comp_fst.{max v w w'} γ δ w
    have h₂ : inclAt (NDelta.over.{max v w w'} I') (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        (shapeIso γ' δ').hom ≫ CartesianMonoidalCategory.fst _ _ = shapeMap γ'.hom := rfl
    simp only [Category.assoc] at h₁ ⊢
    rw [h₁, ← Category.assoc (shapeIso γ' δ').hom, ← Category.assoc (inclAt _ _), h₂]
    exact ((NDelta.overFunctor.{max v w w'} n).map_comp _ _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end PrTensor.AlgebraPoints
