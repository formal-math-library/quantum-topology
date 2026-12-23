/-
The derivatives of the curvature of a metric multiplied by a positive constant.
-/
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# The derivatives of the curvature under scaling

* `Riemannian.Global.derivSq_scaleMetric`: `|∇ᵏ Rm|²` of `c g` is that of `g` divided by
  `c^(2+k)`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {c : ℝ}

/-- The matrix of a multiple of a metric. -/
theorem gram_smul (c : ℝ) (i j : Fin n) (y : Space n) :
    gram (fun w => c • g w) y i j = c * gram g y i j := by
  simp [gram]

/-- A multiple of a metric has the same Christoffel symbols. -/
theorem gamma_smul (hc : 0 < c) (hg : IsMetricOn g U) (hy : y ∈ U) (k i j : Fin n) :
    gamma (fun w => c • g w) k i j y = gamma g k i j y := by
  have hg' : IsMetricOn (fun w => c • g w) U :=
    { isOpen := hg.isOpen
      contDiffOn := hg.contDiffOn.const_smul c
      symm := fun z a b => by simp [hg.symm z a b]
      pos := fun z hz v hv => by simpa using mul_pos hc (hg.pos z hz v hv) }
  rw [gamma_eq hg' hy, gamma_eq hg hy]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd : ∀ a b b', pd a (fun z => gram (fun w => c • g w) z b b') y =
      c * pd a (fun z => gram g z b b') y := fun a b b' => by
    simp only [gram_smul]
    exact pd_const_smul (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg b b') hy) c a
  simp only [ginv_smul hc hg hy, hd]
  field_simp

/-- Covariant derivatives of proportional tensors for proportional metrics are proportional. -/
theorem cov_smul {m : ℕ} (hc : 0 < c) (hg : IsMetricOn g U) {S S' : Comp n m} {r : ℝ}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) (h : ∀ a, ∀ z ∈ U, S' a z = r * S a z)
    (a : Fin (m + 1) → Fin n) (hy : y ∈ U) :
    cov (fun w => c • g w) S' a y = r * cov g S a y := by
  have hev : S' (Fin.tail a) =ᶠ[𝓝 y] fun z => r * S (Fin.tail a) z :=
    eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => h _ z hz
  have hd : pd (a 0) (S' (Fin.tail a)) y = r * pd (a 0) (S (Fin.tail a)) y :=
    (pd_congr hev _).trans
      (pd_const_smul (differentiableAt_of_contDiffOn hg.isOpen (hS _) hy) r _)
  simp only [cov, hd, gamma_smul hc hg hy, h _ y hy, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring

/-- The iterated covariant derivatives of the curvature of a multiple of a metric. -/
theorem covIter_rmComp_smul (hc : 0 < c) (hg : IsMetricOn g U) :
    ∀ (k : ℕ) (a : Fin (4 + k) → Fin n), ∀ z ∈ U,
      covIter (fun w => c • g w) k (rmComp fun w => c • g w) a z =
        c * covIter g k (rmComp g) a z
  | 0, a, z, hz => by
    simp only [covIter, rmComp, gram_smul, riem, hg.curvature_const_smul hz hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  | k + 1, a, z, hz =>
    cov_smul hc hg (contDiffOn_covIter hg (contDiffOn_rmComp hg) k)
      (covIter_rmComp_smul hc hg k) a hz

/-- The derivatives of the curvature of a multiple of a metric. -/
theorem derivSq_smul (hc : 0 < c) (hg : IsMetricOn g U) (hy : y ∈ U) (k : ℕ) :
    derivSq (fun w => c • g w) k y = (c ^ (2 + k))⁻¹ * derivSq g k y := by
  simp only [derivSq, compSq, compInner, covIter_rmComp_smul hc hg k _ y hy, ginv_smul hc hg hy,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : c⁻¹ ^ (4 + k) = (c ^ (2 + k))⁻¹ * (c ^ 2)⁻¹ := by
    rw [← mul_inv, ← pow_add, inv_pow]
    congr 2
    ring
  rw [e]
  field_simp

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {c : ℝ}

/-- The squared norm of the `k`-th derivative of the curvature of `c g`. -/
theorem derivSq_scaleMetric (hc : 0 < c) (k : ℕ) (x : M) :
    derivSq (scaleMetric g c) k x = (c ^ (2 + k))⁻¹ * derivSq g k x := by
  rw [derivSq, chartG_scaleMetric hc x]
  exact Coord.derivSq_smul hc (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) k

end Global

end Riemannian
