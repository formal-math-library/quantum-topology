/-
Pointed limits seen in ambient manifolds.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings

/-!
# Pointed limits through open embeddings

* `Riemannian.IsPointedLimit.comp_isOpenEmbedding`: a pointed limit of open pieces of manifolds is
  a pointed limit of the manifolds, by the inclusions.

Route: the images of compact sets eventually cover the balls of the pieces; a short curve of the
ambient manifold from the base point cannot leave the image of such a compact set.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n : ℕ} {ι : Type*} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M N : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, TopologicalSpace (N i)] [∀ i, T2Space (N i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (N i)] [∀ i, IsManifold (𝓡 n) ∞ (N i)]
  {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **Limits in ambient manifolds.** A pointed limit of open pieces is, by their isometric open
embeddings, a pointed limit of the manifolds they lie in. -/
theorem IsPointedLimit.comp_isOpenEmbedding (hF : IsPointedLimit l g x h p F)
    (k : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N i => TangentSpace (𝓡 n) y))
    (e : ∀ i, M i → N i)
    (he : ∀ᶠ i in l, Topology.IsOpenEmbedding (e i) ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ (e i) ∧
      ∀ (z : M i) v w, (k i).inner (e i z) (mfderiv (𝓡 n) (𝓡 n) (e i) z v)
        (mfderiv (𝓡 n) (𝓡 n) (e i) z w) = (g i).inner z v w) :
    IsPointedLimit l k (fun i => e i (x i)) h p (fun i => e i ∘ F i) where
  base := hF.base.mono fun i hi => congrArg (e i) hi
  smooth K hK := by
    filter_upwards [hF.smooth K hK, he] with i hi hei y hy
    exact (hei.2.1 _).comp y (hi y hy)
  injOn K hK := by
    filter_upwards [hF.injOn K hK, he] with i hi hei
    exact hei.1.injective.comp_injOn hi
  tendstoNear y := by
    set c := chartAt (EuclideanSpace ℝ (Fin n)) y
    have : LocallyCompactSpace H :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
    obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
    have hl : c.symm (c y) = y := c.left_inv (mem_chart_source _ y)
    have hyt : c y ∈ c.target := c.map_source (mem_chart_source _ y)
    have hW : c.symm ⁻¹' K ∈ 𝓝 (c y) :=
      (c.continuousAt_symm hyt).preimage_mem_nhds (by rwa [hl])
    refine (hF.tendstoNear y).congr hW ?_ fun z _ => rfl
    filter_upwards [hF.smooth K hK, he] with i hi hei z hz
    have hd : mfderiv (𝓡 n) (𝓡 n) (e i ∘ F i) (c.symm z) =
        (mfderiv (𝓡 n) (𝓡 n) (e i) (F i (c.symm z))).comp
          (mfderiv (𝓡 n) (𝓡 n) (F i) (c.symm z)) :=
      mfderiv_comp _ ((hei.2.1 _).mdifferentiableAt (by simp))
        ((hi _ hz).mdifferentiableAt (by simp))
    ext u v
    show (k i).inner (e i (F i (c.symm z))) (mfderiv (𝓡 n) (𝓡 n) (e i ∘ F i) (c.symm z) _)
      (mfderiv (𝓡 n) (𝓡 n) (e i ∘ F i) (c.symm z) _) =
      (g i).inner (F i (c.symm z)) (mfderiv (𝓡 n) (𝓡 n) (F i) (c.symm z) _)
        (mfderiv (𝓡 n) (𝓡 n) (F i) (c.symm z) _)
    rw [hd]
    exact hei.2.2 _ _ _
  exhausts R := by
    obtain ⟨K, hK, hev⟩ := hF.exhausts R
    refine ⟨K, hK, ?_⟩
    filter_upwards [hev, hF.smooth K hK, he] with i hi hsm hei z hz
    have : Nonempty (M i) := ⟨x i⟩
    set Φ := hei.1.toOpenPartialHomeomorph (e i)
    have hΦ : ⇑Φ = e i := rfl
    have hK' : IsCompact (F i '' K) :=
      hK.image_of_continuousOn fun y hy => (hsm y hy).continuousAt.continuousWithinAt
    obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt (g := g i) (h := k i) (Φ := Φ)
      (p := x i) (R := ENNReal.ofReal R) (z := z)
      (hei.2.1.contMDiffOn) one_pos (fun q _ v => by
        rw [one_pow, one_mul, ← hei.2.2 q v v]
        exact le_rfl)
      hK' (fun q _ => mem_univ q) (fun q hq => hi hq)
      (by rw [ENNReal.ofReal_one, one_mul]; exact hz)
    obtain ⟨w, hw, rfl⟩ := hi hq
    exact ⟨w, hw, rfl⟩

end Riemannian
