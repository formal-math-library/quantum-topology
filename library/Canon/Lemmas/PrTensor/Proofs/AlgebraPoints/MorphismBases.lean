/-
The maps of pointed finite sets below the highest morphisms between algebras.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.TransformationDiagrams
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MorphismDiagrams

/-!
# Morphisms between algebras lie over identities

Let `B` be a bicategory over the category of pointed finite sets.  The 1-cells of the diagrams of
points of a space of algebras in the rows of `B` lie over maps of pointed finite sets that depend on
the multi-index alone.  The 1-cells of the transformations of morphisms between algebras lie over
identities.

## Main results

* `PrTensor.AlgebraPoints.mk₁_baseMap_pointDiagram`: the maps below the diagrams of points.
* `PrTensor.AlgebraPoints.mk₁_baseMap_app_eq`: the maps below the transformations of morphisms.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial Opposite MonoidalCategory Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory (fst)
open InfinityCat HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram

namespace PrTensor.AlgebraPoints

/-- An arrow that is a degenerate edge of the nerve is an identity. -/
theorem mk₁_eq_id_of_eq_σ {C : Type*} [Category C] {x y : C} {f : x ⟶ y} {v : (nerve C) _⦋0⦌}
    (h : ComposableArrows.mk₁ f = (nerve C).σ 0 v) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 x) := by
  obtain ⟨v, rfl⟩ := ComposableArrows.mk₀_surjective v
  obtain rfl : x = v := congrArg (fun F : ComposableArrows C 1 => F.obj 0) h
  exact h.trans (nerve.σ₀_mk₀_eq x)

variable {B : Type v} [Bicategory.{w, w'} B]
  {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal ((rowsProj P).app l)) {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (hι : IsAlgRowsEmbedding (rowsProj P) ι)

include hπ hι

/-- The 1-cells of the diagrams of points lie over maps of pointed finite sets that depend on the
multi-index alone. -/
theorem mk₁_baseMap_pointDiagram {K : Fin (n + 1 + 1) → SimplexCategory} {S : SSet.{max v w w'}}
    (s : S ⟶ chainDomain n 1 K) (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) {a b : S _⦋0⦌}
    (e : SSet.Edge a b) :
    ComposableArrows.mk₁ (baseMap P (Functor.obj ((pointDiagram (ι.app (1 : ℕ)) s y).map e) 0)) =
      (s ≫ fst _ _ ≫ valueBase (1 : ℕ) _).app _ e.edge := by
  have key (l : (Fin 1 → SimplexCategory)ᵒᵖ) (v : S ⟶ duskinNerve (Chains B (l.unop 0))) :
      ComposableArrows.mk₁ (baseMap P (Functor.obj ((Diagram.homEquiv.symm v).map e) 0)) =
        ((rowsProj P).app l).app _ (v.app _ e.edge) := by
    obtain ⟨X, rfl⟩ := Diagram.homEquiv.surjective v
    rw [Equiv.symm_apply_apply]
    exact (rowsProj_app_cellEdge P l _).symm.trans (congrArg _ (toHom_app_edge X e).symm)
  refine Eq.trans (key (op ((dropFunctor (n + 1) 1).obj K))
    (s ≫ pointValue (((ι.app (1 : ℕ)).app (op K)).app _ y))) ?_
  exact congrArg (fun φ => (s ≫ φ).app _ e.edge) (pointValue_comp_proj hπ hι y)

variable {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} (j : X ⟶ Y.obj (1 : ℕ))
  {Z : MultiSimplicialSpace.{max v w w'} 2} (c : CellSpace X Z) {I : Fin n → SimplexCategory}
  (φ : Frame c.index I) {x y : Z.Object} {z : (Hom x y).Object}
  {A A' : Diagrams (NDelta.over.{max v w w'} I) B} {σ : A ⟶ A'}

/-- The 1-cells of the transformation of a morphism lie over identities. -/
theorem mk₁_baseMap_app_eq
    (hσ : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z) = arrowDiagram σ)
    (s : (NDelta.over.{max v w w'} I) _⦋0⦌) :
    ComposableArrows.mk₁ (baseMap P (σ.app s)) =
      ComposableArrows.mk₁ (𝟙 (P.obj (A.as.obj s)).as) := by
  obtain ⟨h₀, h₁, h₂⟩ := Supplements.map_heq_of_curry hσ s
  have key {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : f ≍ f')
      {v : NFin.{max v w w'} _⦋0⦌}
      (hf : ComposableArrows.mk₁ (baseMap P f) = NFin.{max v w w'}.σ 0 v) :
      ComposableArrows.mk₁ (baseMap P f') = ComposableArrows.mk₁ (𝟙 (P.obj a').as) := by
    subst ha hb h
    exact mk₁_eq_id_of_eq_σ hf
  let γ := φ.algebra.app ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))
  let δ := φ.map.app ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))
  have hv : (shapeIso γ δ).hom ≫ fst _ _ ≫ valueBase (1 : ℕ) _ =
      fst _ _ ≫ shapeMap γ.hom ≫ valueBase (1 : ℕ) _ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.tensorHom_fst _ _)).trans (Category.assoc _ _ _))
  refine key h₀ h₁ h₂ (v := (shapeMap γ.hom ≫ valueBase (1 : ℕ) _).app _ s) ?_
  refine (mk₁_baseMap_pointDiagram hπ hι (shapeIso γ δ).hom
    ((j.app _).app _ ((c.hom x y).point z)) (prodEdge (.id s) edge₁)).trans ?_
  refine (congrArg (fun ψ => ψ.app _ (prodEdge (.id s) edge₁).edge) hv).trans ?_
  exact SSet.σ_naturality_apply (shapeMap γ.hom ≫ valueBase (1 : ℕ) _) 0 s

end PrTensor.AlgebraPoints
