/-
Finitely many copies of a manifold.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.TopManifold.Basic.Basic

/-!
# Finitely many copies of a manifold

Finitely many copies of a manifold form a manifold; the homology of a compact manifold is of
finite type, so finitely many annuli or tori have Euler characteristic zero.

## Main results

* `TopManifold.isTopologicalManifold_fin_prod`.
* `TopManifold.IsTopologicalManifold.exists_isHomologyFinite`.
* `TopManifold.eulerCharacteristic_fin_prod_circle_prod`: finitely many products with a circle.
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace TopManifold

variable {n : ℕ} [NeZero n] {Z : Type} [TopologicalSpace Z]

/-- Finitely many copies of a manifold form a manifold. -/
theorem isTopologicalManifold_fin_prod (hZ : IsTopologicalManifold n Z) (k : ℕ) :
    IsTopologicalManifold n (Fin k × Z) := by
  have := hZ.secondCountableTopology
  have := hZ.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun p => ?_
  obtain ⟨Φ, hΦ⟩ := hZ.exists_halfSpace_chart p.2
  have hf : IsOpenEmbedding fun z : Z => (p.1, z) := by
    refine ⟨isEmbedding_prodMkRight p.1, ?_⟩
    rw [show (range fun z : Z => (p.1, z)) = Prod.fst ⁻¹' {p.1} by ext ⟨i, z⟩; simp [eq_comm]]
    exact (isOpen_discrete _).preimage continuous_fst
  obtain ⟨Φ', h, -⟩ := exists_chart_of_isOpenEmbedding hf (S := univ) (T := univ) Φ hΦ
    (by simp [Φ.image_source_eq_target])
  exact ⟨Φ', h⟩

/-- A compact manifold has homology of finite type. -/
theorem IsTopologicalManifold.exists_isHomologyFinite [CompactSpace Z]
    (hZ : IsTopologicalManifold n Z) : ∃ N, IsHomologyFinite Z N := by
  have := hZ.t2Space
  choose e he using hZ.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace n) Z :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  exact exists_isHomologyFinite_of_compactSpace (𝓡∂ n) Z

/-- Finitely many products of a compact manifold with the circle have Euler characteristic
zero. -/
theorem eulerCharacteristic_fin_prod_circle_prod [CompactSpace Z]
    (hZ : IsTopologicalManifold n Z) (k : ℕ) :
    eulerCharacteristic (Fin k × (Circle × Z)) = 0 := by
  obtain ⟨N, hN⟩ := (isTopologicalManifold_fin_prod hZ k).exists_isHomologyFinite
  let e : Fin k × (Circle × Z) ≃ₜ Circle × (Fin k × Z) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun p => (p.2.1, (p.1, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [eulerCharacteristic_eq_of_homeomorph e]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero hN).2

end TopManifold
