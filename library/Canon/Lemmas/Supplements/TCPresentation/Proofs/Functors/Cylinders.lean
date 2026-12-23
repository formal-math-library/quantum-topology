/-
Cylinders of invertible modifications.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges

/-!
# Cylinders of invertible modifications

An invertible modification between transformations of diagrams of families is a diagram on a
cylinder whose 1-cells along the cylinder are trivial.  It is constant at the ends of the
transformations and over the parts of the shape where the modification is an identity.

## Main results

* `Supplements.isUnitCell_id`: identities are equivalences over identities.
* `Supplements.exists_cylinder`: the diagram of an invertible modification.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat HigherCat HigherCat.Bridge Published2.DuskinNerve
open CartesianMonoidalCategory (fst)
open MonoidalCategoryStruct (tensorObj whiskerRight)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Chains
open ComparisonTheorems.TCPresentation.Diagrams (restrictFunctor)

namespace Supplements

section Diagrams

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

/-- Diagrams of chains of length zero are constant. -/
theorem constDiagram_eval (D : Diagram K (Chains B ⦋0⦌)) :
    constDiagram ⦋0⦌ (eval (l := ⦋0⦌) 0 D) = D :=
  eval_bijective.injective rfl

/-- A diagram on a cylinder that is constant over a map is constant over the projections followed by
this map. -/
theorem exists_comap_whiskerRight_eq {L A : SSet.{u}} {Z : Diagram (tensorObj L Δ[1]) B}
    {φ : tensorObj K A ⟶ L} {ψ : K ⟶ L} (hφ : φ = fst K A ≫ ψ) {V : Diagram K B}
    (h : Z.comap (whiskerRight ψ Δ[1]) = V.comap (fst K Δ[1])) :
    ∃ Z' : Diagram (tensorObj K A) B,
      Z.comap (whiskerRight φ Δ[1]) = Z'.comap (fst (tensorObj K A) Δ[1]) := by
  subst hφ
  refine ⟨V.comap (fst K A), ?_⟩
  rw [MonoidalCategory.comp_whiskerRight]
  exact (congrArg (Diagram.comap (whiskerRight (fst K A) Δ[1])) h).trans
    (congrArg (fun φ => Diagram.comap φ V) (CartesianMonoidalCategory.whiskerRight_fst _ _))

end Diagrams

variable {k : Type w} [Field k] {l : SimplexCategory}

/-- The identities are equivalences over identities. -/
theorem isUnitCell_id (a : Chains (RexOp.{w} k) l) : IsUnitCell (𝟙 a) :=
  ⟨isEquivalenceEdge_cellEdge (Bicategory.leftUnitor (𝟙 a)) (Bicategory.leftUnitor (𝟙 a)), rfl⟩

/-- The constant chain of a 1-cell that is equal to an identity is an equivalence over an
identity. -/
theorem isUnitCell_const {x y z : RexOp.{w} k} {f : x ⟶ y} (hx : x = z) (hy : y = z)
    (h : f ≍ 𝟙 z) : IsUnitCell (Chains.const l f) := by
  subst hx hy h
  exact isUnitCell_id _

variable {K : SSet.{w + 2}} {X Y : Diagrams K (RexOp.{w} k)} {σ τ : X ⟶ Y}

/-- The 1-cells of a diagram on a cylinder at the vertices where it is constant. -/
theorem isUnitCell_map_of_comap {L : SSet.{w + 2}} {W : Diagram (tensorObj L Δ[1]) (RexOp.{w} k)}
    {g : K ⟶ L} (h : W.comap (whiskerRight g Δ[1]) = X.as.comap (fst _ _)) (x : K _⦋0⦌) :
    IsUnitCell ((constDiagram l W).map (prodEdge (.id (g.app _ x)) edge₁)) := by
  have hE : ((prodEdge (.id x) edge₁).map (whiskerRight g Δ[1])).edge =
      (prodEdge (.id (g.app _ x)) edge₁).edge := Prod.ext (σ_naturality_apply g 0 x) rfl
  refine isUnitCell_const (z := X.as.obj x) ?_ ?_ (((W.map_heq hE).symm.trans
    (congr_arg_heq (fun Z => Diagram.map Z (prodEdge (.id x) edge₁)) h)).trans
      (heq_of_eq (X.as.map_id x)))
  · exact congrArg (fun Z => Diagram.obj Z (x, stdSimplex.obj₀Equiv.symm 0)) h
  · exact congrArg (fun Z => Diagram.obj Z (x, stdSimplex.obj₀Equiv.symm 1)) h

/-- An invertible modification between two transformations is a diagram on a cylinder with trivial
1-cells, constant at the ends of the transformations and over the parts where the modification is an
identity. -/
theorem exists_cylinder (β : σ ≅ τ) {H H' : Diagram (tensorObj K Δ[1]) (RexOp.{w} k)}
    (hH : curry H = arrowDiagram σ) (hH' : curry H' = arrowDiagram τ) :
    ∃ Z : Diagram (tensorObj (tensorObj K Δ[1]) Δ[1]) (Chains (RexOp.{w} k) ⦋0⦌),
      Z.comap ι₀ = constDiagram ⦋0⦌ H ∧ Z.comap ι₁ = constDiagram ⦋0⦌ H' ∧
      (∀ x, IsUnitCell (Z.map (prodEdge (.id x) edge₁))) ∧
      Z.comap (whiskerRight ι₀ Δ[1]) = (constDiagram ⦋0⦌ X.as).comap (fst _ _) ∧
      Z.comap (whiskerRight ι₁ Δ[1]) = (constDiagram ⦋0⦌ Y.as).comap (fst _ _) ∧
      ∀ {A : SSet.{w + 2}} (g : A ⟶ K),
        H.comap (whiskerRight g Δ[1]) = H'.comap (whiskerRight g Δ[1]) →
        (∃ h, (restrictFunctor g X Y).map β.hom = eqToHom h) →
          Z.comap (whiskerRight (whiskerRight g Δ[1]) Δ[1]) =
            (constDiagram ⦋0⦌ (H.comap (whiskerRight g Δ[1]))).comap (fst _ _) := by
  have hF : ∀ {i j : Fin ((⦋1⦌ : SimplexCategory).len + 1)} (u : i ⟶ j),
      IsIso ((ComposableArrows.mk₁ β.hom).map u) := fun {i j} u => by
    obtain rfl | h := eq_or_ne i j
    · rw [Subsingleton.elim u (𝟙 i), CategoryTheory.Functor.map_id]
      infer_instance
    · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt (lt_of_le_of_ne (leOfHom u) h)
      exact inferInstanceAs (IsIso β.hom)
  obtain ⟨W, h₁, h₂, h₃, h₄⟩ := exists_diagram_of_isIso (l := ⦋1⦌) hF (z := ![H, H']) fun i => by
    fin_cases i
    exacts [hH, hH']
  refine ⟨constDiagram ⦋0⦌ W, congrArg (constDiagram ⦋0⦌) (h₁ 0),
    congrArg (constDiagram ⦋0⦌) (h₁ 1), ?_, congrArg (constDiagram ⦋0⦌) h₂,
    congrArg (constDiagram ⦋0⦌) h₃, fun g hg hβ =>
      congrArg (constDiagram ⦋0⦌) (h₄ g (fun i => ?_) (mk₁_comp_appFunctor hβ))⟩
  · rintro ⟨x, t⟩
    obtain ⟨p, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases p
    exacts [isUnitCell_map_of_comap h₂ x, isUnitCell_map_of_comap h₃ x]
  · fin_cases i
    exacts [rfl, hg.symm]

end Supplements
