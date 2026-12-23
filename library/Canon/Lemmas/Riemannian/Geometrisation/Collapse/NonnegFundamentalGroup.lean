/-
Fundamental groups of complete manifolds of non-negative sectional curvature.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CoveringMetric
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.DeckGroup

/-!
# Fundamental groups of non-negatively curved manifolds

* `Riemannian.le_sectionalCurvature_comap`: a pullback keeps lower bounds of the curvature.
* `Riemannian.exists_abelian_finiteIndex_of_sectionalCurvature_nonneg`: a complete connected
  manifold with non-negative sectional curvature has a virtually abelian fundamental group, by
  Toponogov's theorem on the simply connected covering and the splitting theorem.
-/

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ}

/-- The pullback of a metric with sectional curvature at least `k` has sectional curvature at
least `k`. -/
theorem le_sectionalCurvature_comap {N M : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x)}
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {f : N → M} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hh : ∀ x v w, h.inner x v w =
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) {k : ℝ}
    (hk : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      ∀ u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] →
        k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) N) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target)
    {u v : EuclideanSpace ℝ (Fin n)} (huv : LinearIndependent ℝ ![u, v]) :
    k ≤ sectionalCurvature (chartMetric h.inner e) y u v := by
  have he' := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (f (e.symm y))
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap h.inner g.inner he he' hy
    (mem_chart_source _ _) isOpen_univ (Set.mem_univ _) hf.contMDiffOn fun x _ => hh x
  have hy' : (chartAt (EuclideanSpace ℝ (Fin n)) (f (e.symm y)) ∘ f ∘ e.symm) y ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) (f (e.symm y))).target :=
    (chartAt _ _).map_source (mem_chart_source _ _)
  rw [← sectionalCurvature_pullback (isMetricOn_chartMetric h he) (isMetricOn_chartMetric g he')
    hy hy' (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp]
  refine hk _ he' _ hy' _ _ ?_
  have hi := injective_fderiv_of_pullsBack (isMetricOn_chartMetric h he) hy hp
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 huv a b (hi ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

/-- **Fundamental groups in non-negative curvature.** A complete connected manifold of non-negative
sectional curvature has a finitely generated fundamental group with an abelian subgroup of finite
index. -/
theorem exists_abelian_finiteIndex_of_sectionalCurvature_nonneg {H : Type} [TopologicalSpace H]
    [T2Space H] [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
    [IsManifold (𝓡 n) ∞ H]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x)) (hg : IsComplete g)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) H, ∀ y ∈ e.target,
      ∀ u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] →
        0 ≤ sectionalCurvature (chartMetric g.inner e) y u v) (p : H) :
    Group.FG (FundamentalGroup H p) ∧ ∃ A : Subgroup (FundamentalGroup H p), A.FiniteIndex ∧
      ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  obtain ⟨Y, _, _, _, h, q, _, _, hqs, hq, _, hh, hd⟩ := exists_simplyConnected_cover_metric g hg
  obtain ⟨y, hy⟩ := hq.surjective p
  exact LocalModels.exists_abelian_finiteIndex_fundamentalGroup
    (isNonnegCurved_of_sectionalCurvature_nonneg h hd fun e he z hz u v huv =>
      le_sectionalCurvature_comap hqs hh hK he hz huv) hq ⟨y, hy⟩

end Riemannian
