/-
A closed Seifert fibred 3-manifold projects to its space of fibres.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Charts

/-!
# The projection to the space of fibres

A decomposition of a closed 3-manifold into the fibres of fibred solid tori is given by a
projection to a surface, the space of fibres: the open part of a fibred solid torus about a fibre
is a chart of the projection.

## Main result

* `Manifold3.SeifertFibration.exists_proj_eq_fibreMk`
-/

open Set

namespace Manifold3

/-- **A Seifert fibration of a closed 3-manifold is the projection to its space of fibres.**  The
space of fibres is Hausdorff, the projection to it is a Seifert fibration over a surface, and the
fibres of multiplicity one are those with a neighbourhood that is fibred as a product. -/
theorem SeifertFibration.exists_proj_eq_fibreMk {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (S : SeifertFibration M) :
    ∃ (_ : T2Space (Quotient S.fibres)) (F : _root_.SeifertFibration M (Quotient S.fibres)),
      ⇑F.proj = S.fibreMk ∧ ∀ b, F.multiplicity b = 1 ↔ b ∈ S.regularPart := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have hchart : ∀ b, ∃ n : ℕ,
      IsProjChart S.fibreMk b n ∧ (n = 1 ↔ b ∈ S.regularPart) := fun b => by
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    by_cases hx : S.fibreMk x ∈ S.regularPart
    · obtain ⟨φ, hφ, e⟩ := S.exists_isTube_one_of_mem_regularPart hx
      exact ⟨1, e ▸ hφ.exists_isProjChart (.refl _), iff_of_true rfl hx⟩
    · obtain ⟨p, q, φ, hφ, -, e⟩ := S.exists_isTube hM x Filter.univ_mem
      refine ⟨q, e ▸ hφ.exists_isProjChart (.refl _), iff_of_false ?_ hx⟩
      rintro rfl
      exact hx (e ▸ hφ.mem_regularPart (0, 1))
  choose n hn h1 using hchart
  have := S.t2Space_fibreSpace
  exact ⟨this,
    { proj := ⟨S.fibreMk, S.continuous_fibreMk⟩
      surjective := S.fibreMk_surjective
      multiplicity := n
      finite_singular := (S.finite_compl_regularPart_inter hM isCompact_univ).subset fun b hb =>
        ⟨mem_univ b, fun h => hb ((h1 b).2 h)⟩
      exists_localModel := hn }, rfl, h1⟩

end Manifold3
