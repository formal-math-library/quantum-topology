import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Maps to Kan complexes

A map to a Kan complex extends along a weak equivalence up to homotopy, and a homotopy moves its
values at the vertices to any vertices in the same components.

## Main results

* `Supplements.exists_extension_along`: extension along a weak equivalence.
* `Supplements.exists_eq_on_vertices`: given values at the vertices.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Supplements

variable {X Y K : SSet.{u}}

/-- A map to a Kan complex extends along a weak equivalence up to homotopy, and the extension of a
weak equivalence is one. -/
theorem exists_extension_along [SSet.KanComplex K] {q : X ⟶ Y} (hq : IsWeakEquivalence q)
    (f : X ⟶ K) : ∃ g : Y ⟶ K, HomotopyClass.mk (q ≫ g) = HomotopyClass.mk f ∧
      (IsWeakEquivalence f → IsWeakEquivalence g) := by
  obtain ⟨⟨g⟩, hg⟩ := (hq K).2 (HomotopyClass.mk f)
  exact ⟨g, hg, fun hf => hq.of_comp_left (hf.of_homotopyClass_eq hg.symm)⟩

/-- Edges between two families of vertices are a homotopy. -/
noncomputable def vertexHomotopy {S : Type u} {y y' : S → K _⦋0⦌}
    (e : ∀ v, SSet.Edge (y v) (y' v)) :
    SSet.Homotopy (discreteVertexMap y) (discreteVertexMap y') where
  h :=
    { app n := ↾fun z => (SSet.yonedaEquiv.symm (e z.1).edge).app n z.2
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        intro z
        exact (SSet.yonedaEquiv.symm (e z.1).edge).naturality_apply f z.2 }
  h₀ := by
    ext n v
    exact congrArg (fun f => f.app n v) (SSet.constHomotopy (Z := discrete.obj S) (e v)).h₀
  h₁ := by
    ext n v
    exact congrArg (fun f => f.app n v) (SSet.constHomotopy (Z := discrete.obj S) (e v)).h₁
  rel := by
    ext n ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- A map to a Kan complex is homotopic to one with given values at the vertices, if these lie in
the components of its own values. -/
theorem exists_eq_on_vertices [SSet.KanComplex K] (f : X ⟶ K) (y : X _⦋0⦌ → K _⦋0⦌)
    (h : ∀ v, SSet.π₀.mk (f.app _ v) = SSet.π₀.mk (y v)) :
    ∃ g : X ⟶ K, HomotopyClass.mk f = HomotopyClass.mk g ∧ ∀ v, g.app _ v = y v := by
  have := mono_discreteVertexMap (X := X) Function.injective_id
  have e : discreteVertexMap (id : X _⦋0⦌ → X _⦋0⦌) ≫ f = discreteVertexMap fun v => f.app _ v := by
    ext n v
    exact f.naturality_apply _ _
  obtain ⟨g, hg, ⟨H⟩⟩ := SSet.exists_homotopy_extension_of_mono (discreteVertexMap id) f
    (e ▸ vertexHomotopy fun v => (SSet.nonempty_edge_of_π₀_eq (h v)).some)
  exact ⟨g, HomotopyClass.mk_eq_of_homotopy H, fun v =>
    (congrArg (g.app _) (discreteVertexMap_app_zero id v)).symm.trans
      ((congrArg (fun k => k.app (op ⦋0⦌) v) hg).trans (discreteVertexMap_app_zero y v))⟩

end Supplements
