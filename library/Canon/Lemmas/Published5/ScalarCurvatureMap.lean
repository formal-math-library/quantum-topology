/-
Local diffeomorphisms that preserve the metrics preserve the scalar curvature.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Global.LocalIsometry

/-!
# Scalar curvature and local isometries

* `Published5.scal_eq_of_isLocalDiffeomorph`: if an open part of one manifold is also a part of
  another one, with the same metric, then it has the same scalar curvature in both.
* `Published5.exists_metric_restrict`: the restriction of a metric to an open set.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

namespace Published5

open Riemannian

variable {n : ℕ} {K M N : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin n)) K]
  [IsManifold (𝓡 n) ∞ K] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}

/-- A local diffeomorphism that preserves the metrics preserves the scalar curvature. -/
theorem scal_comp_of_isLocalDiffeomorph {f : M → N} (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f)
    (hiso : ∀ x v w, h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
      g.inner x v w) (x : M) : Global.scal h (f x) = Global.scal g x := by
  obtain ⟨Φ, hx, hΦ⟩ := hf x
  have he (z : M) (hz : z ∈ Φ.source) : f =ᶠ[𝓝 z] Φ :=
    Filter.eventually_of_mem (Φ.open_source.mem_nhds hz) hΦ
  rw [hΦ hx]
  refine (Global.scal_comp_eq (Φ := Φ.toOpenPartialHomeomorph) Φ.contMDiffOn_toFun
    (fun z hz v w => ?_) hx).symm
  have := hiso z v w
  rw [(he z hz).mfderiv_eq] at this
  exact (form_congr h.inner (hΦ hz).symm _ _).trans this

/-- If an open part of one manifold is also a part of another one, with the same metric, then it has
the same scalar curvature in both. -/
theorem scal_eq_of_isLocalDiffeomorph {i : K → M} {φ : K → N}
    (hi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i) (hφ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ)
    (hiso : ∀ x v w, h.inner (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x v) (mfderiv (𝓡 n) (𝓡 n) φ x w) =
      g.inner (i x) (mfderiv (𝓡 n) (𝓡 n) i x v) (mfderiv (𝓡 n) (𝓡 n) i x w)) (x : K) :
    Global.scal h (φ x) = Global.scal g (i x) := by
  obtain ⟨k, hk⟩ := exists_metric_comap g hi.contMDiff fun x =>
    (hi.mfderivToContinuousLinearEquiv (by simp) x).injective
  rw [scal_comp_of_isLocalDiffeomorph hφ fun x v w => (hiso x v w).trans (hk x v w).symm,
    scal_comp_of_isLocalDiffeomorph hi fun x v w => (hk x v w).symm]

variable (g) in
/-- A Riemannian metric may be restricted to an open set. -/
theorem exists_metric_restrict (U : TopologicalSpace.Opens M) :
    ∃ k : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : U => TangentSpace (𝓡 n) x),
      (∀ x v w, k.inner x v w = g.inner x (mfderiv (𝓡 n) (𝓡 n) Subtype.val x v)
        (mfderiv (𝓡 n) (𝓡 n) Subtype.val x w)) ∧ ∀ x, Global.scal k x = Global.scal g x := by
  have hi := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 n) (n := ∞) U
  obtain ⟨k, hk⟩ := exists_metric_comap g hi.contMDiff fun x =>
    (hi.mfderivToContinuousLinearEquiv (by simp) x).injective
  exact ⟨k, hk, fun x => (scal_comp_of_isLocalDiffeomorph hi (fun x v w => (hk x v w).symm) x).symm⟩

end Published5
