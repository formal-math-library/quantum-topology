/-
Restrictions of the diagrams of points of a space of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges

/-!
# Restrictions of the diagrams of points

Points of a space of algebras with the same restriction in one of the three directions have diagrams
that agree at an end of the algebras, at an end of the maps or at a place of the chains.

## Main definitions and results

* `Supplements.triple`, `Supplements.tripleMap`: multi-indices with three entries and their
  maps.
* `Supplements.pointDiagram_map`: the diagram of a restriction of a point.
* `Supplements.eval_eq_of_reindex`, `comap_inclAt_eq`, `comap_endMap_eq`: diagrams that agree.
-/

universe u v v' v''

noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory Opposite Published2.DuskinNerve
open InfinityCat HigherCat HigherCat.Bridge
open Canon (MultiSimplex)
open ComparisonTheorems.TCPresentation

namespace Supplements

/-- The multi-index with three given entries. -/
abbrev triple (a b c : SimplexCategory) : MultiSimplex 3 :=
  (MultiSimplex.cons 2).obj (a, (MultiSimplex.cons 1).obj (b,
    (MultiSimplex.cons 0).obj (c, MultiSimplex.zero 0)))

/-- The map of multi-indices with three given entries. -/
abbrev tripleMap {a b c a' b' c' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c) :
    triple a' b' c' ⟶ triple a b c :=
  (MultiSimplex.cons 2).map (X := (a', _)) (Y := (a, _)) (f,
    (MultiSimplex.cons 1).map (X := (b', _)) (Y := (b, _)) (g,
      (MultiSimplex.cons 0).map (X := (c', _)) (Y := (c, _)) (h, 𝟙 _)))

section Points

variable {B : Type v} [Bicategory.{v', v''} B] {X : NUpleSimplicialSpace.{max v v' v''} (1 + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) 1).obj (1 : ℕ)) {K K' : Fin (1 + 1 + 1) → SimplexCategory}

/-- The diagram of a point of a space over that of the first power of the rows. -/
abbrev pointDiagram (y : (X.obj (op K)) _⦋0⦌) : Diagram (cellShape K) (Chains B (K 2)) :=
  cellDiagram ((j.app (op K)).app _ y)

/-- The diagram of a restriction of a point. -/
theorem pointDiagram_map (w : K' ⟶ K) (y : (X.obj (op K)) _⦋0⦌) :
    pointDiagram j ((X.map w.op).app _ y) =
      Chains.reindex (w 2) ((pointDiagram j y).comap (cellShapeMap w)) :=
  (congrArg cellDiagram (congrArg (fun f : X.obj (op K) ⟶ _ => f.app (op ⦋0⦌) y)
    (j.naturality w.op))).trans (cellDiagram_map w _)

variable {j} in
/-- Points with equal restrictions have diagrams with equal restrictions. -/
theorem reindex_pointDiagram_eq {w : K' ⟶ K} {y y' : (X.obj (op K)) _⦋0⦌}
    (h : (X.map w.op).app _ y = (X.map w.op).app _ y') :
    Chains.reindex (w 2) ((pointDiagram j y).comap (cellShapeMap w)) =
      Chains.reindex (w 2) ((pointDiagram j y').comap (cellShapeMap w)) :=
  (pointDiagram_map j w y).symm.trans
    ((congrArg (pointDiagram j) h).trans (pointDiagram_map j w y'))

end Points

section Diagrams

variable {B : Type v} [Bicategory.{v', v''} B] {a b c : SimplexCategory}

/-- Diagrams with equal restrictions to a place of the chains have the same diagram there. -/
theorem eval_eq_of_reindex {H H' : Diagram (cellShape.{u} (triple a b c)) (Chains B c)}
    (p : Fin (c.len + 1)) (h : Chains.reindex (SimplexCategory.const ⦋0⦌ c p)
        (H.comap (cellShapeMap (tripleMap (𝟙 a) (𝟙 b) (SimplexCategory.const ⦋0⦌ c p)))) =
      Chains.reindex (SimplexCategory.const ⦋0⦌ c p)
        (H'.comap (cellShapeMap (tripleMap (𝟙 a) (𝟙 b) (SimplexCategory.const ⦋0⦌ c p))))) :
    Chains.eval p H = Chains.eval p H' := by
  have e : cellShapeMap.{u} (tripleMap (𝟙 a) (𝟙 b) (SimplexCategory.const ⦋0⦌ c p)) =
      𝟙 (cellShape (triple a b ⦋0⦌)) :=
    (congrArg₂ (· ⊗ₘ ·) ((NDelta.overFunctor.{u} 1).map_id fun _ => a)
      (SSet.stdSimplex.{u}.map_id b)).trans (MonoidalCategory.id_tensorHom_id _ _)
  rw [e] at h
  exact congrArg (Chains.eval 0) h

/-- The inclusion at the image of a vertex. -/
theorem inclAt_comp_tensorHom {A D D' : SSet.{u}} {f : A ⟶ A} (hf : f = 𝟙 A) (d : D' ⟶ D)
    (v : D' _⦋0⦌) : inclAt A v ≫ (f ⊗ₘ d) = inclAt A (d.app _ v) := by
  subst hf
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp [inclAt]) (by simp [inclAt])

/-- Diagrams with equal restrictions to an end of the maps have the same diagram there. -/
theorem comap_inclAt_eq {H H' : Diagram (cellShape.{u} (triple a ⦋1⦌ c)) (Chains B c)} (i : Fin 2)
    (h : Chains.reindex (𝟙 c)
        (H.comap (cellShapeMap (tripleMap (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 c)))) =
      Chains.reindex (𝟙 c)
        (H'.comap (cellShapeMap (tripleMap (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 c))))) :
    H.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm i)) =
      H'.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  have h' : H.comap (cellShapeMap (tripleMap (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 c))) =
      H'.comap (cellShapeMap (tripleMap (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 c))) := h
  have e : inclAt (NDelta.over.{u} fun _ : Fin 1 => a) (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
      cellShapeMap.{u} (tripleMap (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 c)) =
        inclAt _ (SSet.stdSimplex.obj₀Equiv.symm i) :=
    inclAt_comp_tensorHom ((NDelta.overFunctor.{u} 1).map_id fun _ => a) _ _
  exact (congrArg (fun φ => Diagram.comap φ H) e).symm.trans
    ((congrArg (Diagram.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0))) h').trans
      (congrArg (fun φ => Diagram.comap φ H') e))

/-- Diagrams with equal restrictions to an end of the algebras have the same diagram there. -/
theorem comap_endMap_eq {H H' : Diagram (cellShape.{u} (triple ⦋1⦌ ⦋1⦌ c)) (Chains B c)} (i : Fin 2)
    (h : Chains.reindex (𝟙 c)
        (H.comap (cellShapeMap (tripleMap (SimplexCategory.δ i) (𝟙 ⦋1⦌) (𝟙 c)))) =
      Chains.reindex (𝟙 c)
        (H'.comap (cellShapeMap (tripleMap (SimplexCategory.δ i) (𝟙 ⦋1⦌) (𝟙 c))))) :
    H.comap (endMap i ▷ Δ[1]) = H'.comap (endMap i ▷ Δ[1]) := by
  have e : cellShapeMap.{u} (tripleMap (SimplexCategory.δ i) (𝟙 ⦋1⦌) (𝟙 c)) = endMap i ▷ Δ[1] :=
    (congrArg (_ ⊗ₘ ·) (SSet.stdSimplex.{u}.map_id ⦋1⦌)).trans (MonoidalCategory.tensorHom_id _ _)
  rw [e] at h
  exact h

end Diagrams

end Supplements
