/-
Pointed limits through embeddings and the official smooth convergence of pointed manifolds.
-/
import Canon.Lemmas.Links3.Riemannian.PointedLimit

/-!
# Pointed limits through embeddings

`Riemannian.IsPointedLimit l g x h p F` is the official smooth convergence of the pointed manifolds
`(M i, g i, x i)` to `(N, h, p)` through the maps `F i`, together with the covering of every ball
about the base points by the image of one compact set.  If the limit is complete, the covering
follows from the convergence, and the two notions agree.

* `Published3.Links.EmbeddedPointedLimit.isPointedLimit_iff`
* `Published3.Links.EmbeddedPointedLimit.isPointedLimit_iff_of_isComplete`
-/

open Bundle Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Published3.Links.EmbeddedPointedLimit

variable {ι : Type*} {l : Filter ι} {n : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : M i => TangentSpace (𝓡 n) y)} {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : N => TangentSpace (𝓡 n) y)} {p : N} {F : ∀ i, N → M i}

/-- A pointed limit through maps is the smooth convergence of the pointed manifolds through these
maps together with the covering of every ball about the base points by the image of a compact
set. -/
theorem isPointedLimit_iff : _root_.Riemannian.IsPointedLimit l g x h p F ↔
    Published3.Riemannian.IsPointedConvergence l g x h p F ∧
      ∀ R : ℝ, ∃ K, IsCompact K ∧
        ∀ᶠ i in l, _root_.Riemannian.ball (g i) (x i) R ⊆ F i '' K where
  mp hF := ⟨Published3.Riemannian.isPointedConvergence_of_isPointedLimit hF, hF.exhausts⟩
  mpr hF :=
    { base := hF.1.apply_base
      smooth := hF.1.eventually_contMDiffAt
      injOn := fun K hK => (hF.1.exists_isOpen K hK).mono fun _ ⟨_, _, hKU, hinj, _⟩ =>
        hinj.mono hKU
      tendstoNear := hF.1.tendstoNear
      exhausts := hF.2 }

/-- For a complete limit, a pointed limit through maps is the same as the smooth convergence of the
pointed manifolds through these maps. -/
theorem isPointedLimit_iff_of_isComplete [∀ i, T2Space (M i)]
    (hc : _root_.Riemannian.IsComplete h) : _root_.Riemannian.IsPointedLimit l g x h p F ↔
      Published3.Riemannian.IsPointedConvergence l g x h p F :=
  ⟨Published3.Riemannian.isPointedConvergence_of_isPointedLimit, fun hF => hF.isPointedLimit hc⟩

end Published3.Links.EmbeddedPointedLimit
