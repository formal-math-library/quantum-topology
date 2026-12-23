/-
Perelman's pointwise identity on a manifold.
-/
import Canon.Lemmas.Riemannian.Entropy.FlowIdentity
import Canon.Lemmas.Riemannian.Entropy.GlobalDensity
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# Perelman's pointwise identity on a manifold

Along a Ricci flow and a positive solution of the conjugate heat equation `∂v + Δv − R v` is
non-negative at each point of the manifold.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {w : ℝ → M → ℝ} {a : ℝ}

/-- The pointwise identity on the manifold: `∂v + Δv − R v` is non-negative. -/
theorem exists_hasDerivWithinAt_entropyV (hG : IsRicciFlowOn G I)
    (hw : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => w p.1 (e.symm p.2)) (I ×ˢ e.target))
    (hpos : ∀ t ∈ I, ∀ x, 0 < w t x) (ha : ∀ t ∈ I, t < a)
    (heq : ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => w s x)
      (-lap (G t) (w t) x + scal (G t) x * w t x) I t)
    {t : ℝ} (ht : t ∈ I) (x : M) :
    ∃ N : ℝ, 0 ≤ N ∧ HasDerivWithinAt (fun s => entropyV (G s) (a - s) (w s) x)
      (N - lap (G t) (entropyV (G t) (a - t) (w t)) x +
        scal (G t) x * entropyV (G t) (a - t) (w t) x) I t := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hy : chartPt x ∈ e.target := e.map_source hx
  have hsm := fun s (hs : s ∈ I) => contMDiff_of_jointly hw hs
  set U : ℝ → Coord.Space n → ℝ := fun s z => w s (e.symm z)
  have hU : ContDiffOn ℝ ∞ (fun p : ℝ × Coord.Space n => U p.1 p.2) (I ×ˢ e.target) := hw e he
  obtain ⟨N, hN, h⟩ := Entropy.exists_hasDerivWithinAt_densityV
    (G := fun s => chartMetric (G s).inner e) (u := U) (a := a)
    (hG.isFlowOn_chart he) hG.ordConnected hG.nontrivial hU (fun s hs z _ => hpos s hs _) ha ht hy
    (fun z hz => by
      have h := heq t ht (e.symm z)
      rw [scal_eq (G t) he (e.map_target hz), lap_eq (G t) he (e.map_target hz)
        ((hsm t ht _).of_le (WithTop.coe_le_coe.2 le_top)), e.right_inv hz] at h
      exact h)
  refine ⟨N, hN, ?_⟩
  have hv : ∀ s ∈ I, entropyV (G s) (a - s) (w s) x =
      Entropy.densityV (chartMetric (G s).inner e) (a - s) (U s) (chartPt x) :=
    fun s hs => entropyV_eq (G s) he hx (hsm s hs)
  rw [lap_entropyV (G t) (hsm t ht), hv t ht, scal_eq (G t) he hx]
  exact h.congr hv (hv t ht)

end Riemannian.Global
