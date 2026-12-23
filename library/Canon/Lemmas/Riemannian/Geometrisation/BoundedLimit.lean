/-
Limits of manifolds of bounded diameter are compact.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Lemmas.Riemannian.Geometrisation.DistanceLift
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Limits of bounded diameter

* `Riemannian.compactSpace_of_diameter_bound`: let the complete manifold `(H, g)`, all of whose
  closed balls about `p` are compact, be exhausted by open sets with injective immersions into
  manifolds whose metrics are, on each compact set and from some index on, at least a quarter of
  `g`. If the images lie in balls of a common radius about the images of `p`, then `H` is compact.
-/

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology ENNReal

namespace Riemannian

variable {n : ℕ} {H M : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [IsManifold (𝓡 n) ∞ H] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **A limit of manifolds of bounded diameter is compact.** -/
theorem compactSpace_of_diameter_bound
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x))
    (h : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (p : H) (hproper : ∀ R : ℝ,
      letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      IsCompact {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal R})
    {U : ℕ → Set H} (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U) (hcover : ⋃ k, U k = univ)
    {φ : ℕ → H → M} (hsm : ∀ k, ContMDiffOn (𝓡 n) (𝓡 n) 1 (φ k) (U k))
    (hinj : ∀ k, InjOn (φ k) (U k))
    (hd : ∀ k, ∀ x ∈ U k, Injective (mfderiv (𝓡 n) (𝓡 n) (φ k) x))
    (hlow : ∀ K : Set H, IsCompact K → ∀ᶠ k in atTop, ∀ x ∈ K,
      ∀ v : TangentSpace (𝓡 n) x, g.inner x v v / 4 ≤
        (h k).inner (φ k x) (mfderiv (𝓡 n) (𝓡 n) (φ k) x v) (mfderiv (𝓡 n) (𝓡 n) (φ k) x v))
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ᶠ k in atTop, ∀ q ∈ U k,
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(h k).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) (φ k p) (φ k q) ≤ ENNReal.ofReal D) :
    CompactSpace H := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  set K := {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal (2 * D + 1)}
  obtain ⟨k₀, hk₀⟩ := (hproper _).elim_directed_cover U hU
    (s := K) (by rw [hcover]; exact subset_univ _) hmono.directed_le
  refine ⟨(hproper (2 * D)).of_isClosed_subset isClosed_univ fun q _ => ?_⟩
  obtain ⟨kq, hkq⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ q : q ∈ ⋃ k, U k)
  obtain ⟨k, hk, hk', hlk, hdk⟩ := ((eventually_ge_atTop k₀).and ((eventually_ge_atTop kq).and
    ((hlow K (hproper _)).and hdiam))).exists
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(h k).toRiemannianMetric⟩
  have hbij : ∀ x ∈ U k, Bijective (mfderiv (𝓡 n) (𝓡 n) (φ k) x) := fun x hx => by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) (φ k) x
    exact ⟨hd k x hx, LinearMap.surjective_of_injective (f := L.toLinearMap) (hd k x hx)⟩
  have hle := Manifold.ofReal_mul_riemannianEDist_le_of_lift (hU k) (hsm k) (hinj k) hbij
    (hproper _) (hk₀.trans (hmono hk)) (c := 2⁻¹) (by norm_num)
    (R := ENNReal.ofReal (2 * D + 1)) (fun y hy => hy.le) (fun x hx v => ?_)
    (hmono hk' hkq) ?_
  · have h2 := hle.trans (hdk q (hmono hk' hkq))
    rw [show D = 2⁻¹ * (2 * D) by ring, ENNReal.ofReal_mul (by norm_num)] at h2
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      ENNReal.ofReal_ne_top).1 h2
  · rw [enorm_tangentSpace_eq g, enorm_tangentSpace_eq (h k), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (2⁻¹ : ℝ) = √((2⁻¹) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (hlk x hx v))
    ring
  · refine (hdk q (hmono hk' hkq)).trans_lt ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

end Riemannian
