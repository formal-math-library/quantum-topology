/-
The metric which an immersed manifold inherits from a vector space.
-/
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Induced metrics

## Main results

* `Manifold.exists_inducedMetric`: metrics on immersed manifolds.
-/

open Bundle
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A positive definite symmetric form induces a metric on every immersed manifold. -/
theorem exists_inducedMetric {β : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ v w, β v w = β w v)
    (hp : ∀ v, v ≠ 0 → 0 < β v v) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x)) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x), ∀ x v w,
      g.inner x v w = β (mfderiv I 𝓘(ℝ, V) f x v) (mfderiv I 𝓘(ℝ, V) f x w) := by
  let L (x : M) : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) f x
  have hL (x : M) (v : E) (hv : v ≠ 0) : 0 < β.bilinearComp (L x) (L x) v v :=
    hp _ fun h => hv (hi x (h.trans (map_zero (L x)).symm))
  exact ⟨{
    inner x := (β.bilinearComp (L x) (L x) :)
    symm x v w := hs _ _
    pos x v hv := hL x v hv
    isVonNBounded x := isVonNBounded_setOf_posDef_lt_one (β.bilinearComp (L x) (L x)) (hL x)
    contMDiff x := contMDiffAt_bilinearComp_mfderiv contMDiffAt_const (hf x) },
    fun _ _ _ => rfl⟩

end Manifold
