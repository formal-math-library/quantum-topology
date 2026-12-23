import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorChain
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Manifolds on the model of collared manifolds are topological manifolds with boundary
-/

noncomputable section

open Set Module
open scoped Manifold

namespace Canon

/-- The model of collared manifolds is a half-space, its half-line the first coordinate. -/
def collarModelHomeomorph (d : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1) ≃ₜ
      EuclideanHalfSpace (d + 1) where
  toFun p := ⟨WithLp.toLp 2 (Fin.cons (p.2.1 0) p.1.ofLp), by simpa using p.2.2⟩
  invFun q := (WithLp.toLp 2 (Fin.tail q.1.ofLp), ⟨WithLp.toLp 2 ![q.1 0], by simpa using q.2⟩)
  left_inv p := by
    refine Prod.ext (PiLp.ext fun i ↦ by simp) (Subtype.ext (PiLp.ext fun i ↦ ?_))
    simp [Subsingleton.elim i 0]
  right_inv q := Subtype.ext (PiLp.ext fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail])
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (Continuous.finCons (by fun_prop) (by fun_prop))) _
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by unfold Fin.tail; fun_prop)
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i; simp; fun_prop)

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] [T2Space M]

/-- A manifold on the model of collared manifolds is a topological manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_of_collarModel [SecondCountableTopology M] :
    IsTopologicalManifoldWithBoundary (d + 1) M :=
  ⟨inferInstance, inferInstance, fun x ↦
    ⟨(chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x).transHomeomorph
      (collarModelHomeomorph d), mem_chart_source _ x⟩⟩

omit [T2Space M] in
/-- An interior point of a manifold on the model of collared manifolds is not a boundary point of
the topological manifold. -/
theorem notMem_manifoldBoundary_of_isInteriorPoint {x : M}
    (hx : (collarModel d).IsInteriorPoint x) :
    x ∉ manifoldBoundary (d + 1) M :=
  not_not.2 ⟨interiorEuclideanChart (collarModel d) (by simp) x,
    mem_interiorEuclideanChart_source _ hx⟩

end Canon

end
