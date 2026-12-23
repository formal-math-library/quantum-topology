/-
Spectral flows along the segments of a continuous family of operators with compact resolvent.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Invariance
import Canon.Lemmas.SpectralFlow.AffineFamily
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.SpectralFlow.Parity
import Mathlib.Analysis.Convex.Basic

/-!
# Spectral flow along segments

A continuous family of self-adjoint operators with compact resolvent, parametrised by a convex
set, has a spectral flow along every segment of the set.  These flows form a cocycle, they do not
change when an end moves where the kernel keeps its dimension, they are carried along linear
symmetries, and a symmetry of order four makes a flow even when the family is constant on the
vectors fixed by its square.

## Main definitions and results

* `SpectralFlow.segmentFlow`: the flow along a segment.
* `SpectralFlow.CompactResolvent.segmentFlow_add`: the cocycle identity.
* `SpectralFlow.CompactResolvent.eventually_segmentFlow_eq`: local constancy off the kernels.
* `SpectralFlow.CompactResolvent.segmentFlow_map`: invariance under linear symmetries.
* `SpectralFlow.CompactResolvent.even_segmentFlow`: flows with a symmetry of order four are even.
-/

open Module Filter Topology Set AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {X 𝓗 Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The spectral flow of the family `S` along the segment from `x` to `y`. -/
def segmentFlow (j : X →L[ℝ] 𝓗) (S : Y → X →L[ℝ] 𝓗) (x y : Y) : ℤ :=
  Classical.epsilon (IsSpectralFlow
    (fun t => CompactResolvent.toPMap j (S (lineMap x y t))) 0 1)

variable {j : X →L[ℝ] 𝓗} {S : Y → X →L[ℝ] 𝓗}

/-- A spectral flow along the segment is the flow along the segment. -/
theorem segmentFlow_eq {x y : Y} {n : ℤ}
    (h : IsSpectralFlow (fun t => CompactResolvent.toPMap j (S (lineMap x y t))) 0 1 n) :
    segmentFlow j S x y = n :=
  (Classical.epsilon_spec (p := IsSpectralFlow
    (fun t => CompactResolvent.toPMap j (S (lineMap x y t))) 0 1) ⟨n, h⟩).unique h

namespace CompactResolvent

/-- An injective operator has no eigenvalue zero. -/
theorem eigenCount_singleton_zero {T : X →L[ℝ] 𝓗} (hj : Function.Injective j)
    (hT : Function.Injective T) : eigenCount (toPMap j T) {0} = 0 := by
  unfold eigenCount
  rw [← Icc_self (0 : ℝ), spectralSubspace_Icc_self,
    (eigenspace_toPMap_eq_bot_iff hj).mpr (by simpa using hT), finrank_bot]

/-- Operators intertwined by linear maps have intertwined eigenspaces. -/
theorem eigenspace_toPMap_map {X' 𝓗' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] {j' T' : X' →L[ℝ] 𝓗'} {T : X →L[ℝ] 𝓗}
    (hj : Function.Injective j) (hj' : Function.Injective j') (L : X ≃ₗ[ℝ] X')
    (U : 𝓗 →ₗ[ℝ] 𝓗') (hjL : ∀ a, j' (L a) = U (j a)) (hTL : ∀ a, T' (L a) = U (T a))
    (hU : Function.Injective U) (μ : ℝ) :
    eigenspace (toPMap j' T') μ = (eigenspace (toPMap j T) μ).map U := by
  rw [eigenspace_toPMap hj, eigenspace_toPMap hj', ← Submodule.map_comp]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨a', ha, rfl⟩
    obtain ⟨a, rfl⟩ := L.surjective a'
    refine ⟨a, hU ?_, (hjL a).symm⟩
    rw [map_sub, map_smul, ← hTL, ← hjL, ha, map_zero]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨L a, by rw [hTL, hjL, ← map_smul, ← map_sub, ha, map_zero], hjL a⟩

variable [CompleteSpace X] [CompleteSpace 𝓗] {C : Set Y} (hC : Convex ℝ C)
  (hS : ContinuousOn S C) (hcr : ∀ p ∈ C, CompactResolvent j (S p))

include hC hS hcr in
/-- Every segment has its spectral flow. -/
theorem isSpectralFlow_segmentFlow {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    IsSpectralFlow (fun t => toPMap j (S (lineMap x y t))) 0 1 (segmentFlow j S x y) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, lineMap x y t ∈ C := fun t ht => hC.lineMap_mem hx hy ht
  obtain ⟨n, hn⟩ := exists_isSpectralFlow (F := fun t => S (lineMap x y t)) zero_le_one
    (hS.comp lineMap_continuous.continuousOn hmem) (fun t ht => hcr _ (hmem t ht))
    LinearMap.id Function.injective_id (D := fun t => toPMap j (S (lineMap x y t)))
    fun _ _ _ => (Submodule.map_id _).symm
  rwa [segmentFlow_eq hn]

include hC hS hcr in
/-- A segment along which the kernels keep their dimension has no flow. -/
theorem segmentFlow_eq_zero {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hker : ∀ t ∈ Icc (0 : ℝ) 1, eigenCount (toPMap j (S (lineMap x y t))) {0} =
      eigenCount (toPMap j (S x)) {0}) : segmentFlow j S x y = 0 := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, u * t ∈ Icc (0 : ℝ) 1 :=
    fun u hu t ht => ⟨mul_nonneg hu.1 ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => S (lineMap x y (p.1 * p.2)))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hS.comp (lineMap_continuous.comp (continuous_fst.mul continuous_snd)).continuousOn
      fun p hp => hC.lineMap_mem hx hy (hmem _ hp.1 _ hp.2)
  refine segmentFlow_eq ?_
  obtain ⟨n, hn⟩ := exists_isSpectralFlow (F := fun _ : ℝ => S x) zero_le_one continuousOn_const
    (fun _ _ => hcr x hx) LinearMap.id Function.injective_id (D := fun _ => toPMap j (S x))
    fun _ _ _ => (Submodule.map_id _).symm
  obtain rfl := hn.eq_zero_of_constant
  have h := isSpectralFlow_of_homotopy (G := fun u t => S (lineMap x y (u * t)))
    (D := fun u t => toPMap j (S (lineMap x y (u * t)))) (γ := 0) (ν := 1) zero_le_one LinearMap.id
    Function.injective_id (fun _ _ _ _ _ => (Submodule.map_id _).symm)
    (fun u hu t ht => hcr _ (hC.lineMap_mem hx hy (hmem u hu t ht))) hcont
    (fun u hu t ht => ?_) (u := 0) (u' := 1) (n := 0) (by simp) (by simp) (by simpa using hn)
  · simpa using h
  · rcases ht with rfl | rfl
    · simp
    · simpa using hker u hu

include hC hS hcr in
/-- **The flows along segments form a cocycle.** -/
theorem segmentFlow_add {x y z : Y} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    segmentFlow j S x y + segmentFlow j S y z = segmentFlow j S x z := by
  set P₀ : ℝ → Y := fun t => min t (2 - t) • (y - x) + max 0 (t - 1) • (z - x) + x with hP₀
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, P₀ t = lineMap x y t := fun t ht => by
    simp only [hP₀, lineMap_apply_module', min_eq_left (show t ≤ 2 - t by linarith [ht.2]),
      max_eq_left (show t - 1 ≤ 0 by linarith [ht.2])]
    module
  have h1 : ∀ t ∈ Icc (1 : ℝ) 2, P₀ t = lineMap y z (t - 1) := fun t ht => by
    simp only [hP₀, lineMap_apply_module', min_eq_right (show 2 - t ≤ t by linarith [ht.1]),
      max_eq_right (show 0 ≤ t - 1 by linarith [ht.1])]
    module
  set P : ℝ → ℝ → Y := fun u t => lineMap (P₀ t) (lineMap x z (t / 2)) u with hP
  have hPC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 2, P u t ∈ C := fun u hu t ht => by
    refine hC.lineMap_mem ?_ (hC.lineMap_mem hx hz ⟨by linarith [ht.1], by linarith [ht.2]⟩) hu
    rcases le_total t 1 with h | h
    · rw [h0 t ⟨ht.1, h⟩]
      exact hC.lineMap_mem hx hy ⟨ht.1, h⟩
    · rw [h1 t ⟨h, ht.2⟩]
      exact hC.lineMap_mem hy hz ⟨by linarith, by linarith [ht.2]⟩
  have hend : ∀ u, P u 0 = x ∧ P u 2 = z := fun u => by
    simp only [hP, h0 0 (by simp), h1 2 (by norm_num)]
    norm_num
  have hleft : IsSpectralFlow (fun t => toPMap j (S (P 0 t))) 0 2
      (segmentFlow j S x y + segmentFlow j S y z) := by
    refine ((isSpectralFlow_segmentFlow hC hS hcr hx hy).congr_family fun t ht => ?_).append
      (IsSpectralFlow.congr_family (D := fun t => toPMap j (S (lineMap y z (t - 1))))
        (fun t ht => ?_) ?_)
    · simp [hP, h0 t ht]
    · simp [hP, h1 t ht]
    · have h := IsSpectralFlow.shift (D := fun t => toPMap j (S (lineMap y z (t - 1)))) (α := 0)
        (β := 1) 1 (by simpa using isSpectralFlow_segmentFlow hC hS hcr hy hz)
      norm_num at h
      exact h
  have hright : IsSpectralFlow (fun t => toPMap j (S (P 1 t))) 0 2 (segmentFlow j S x z) := by
    have h := IsSpectralFlow.comp_mul (D := fun t => toPMap j (S (lineMap x z t))) (α := 0)
      (β := 2) (c := 1 / 2) (by norm_num)
      (by norm_num; exact isSpectralFlow_segmentFlow hC hS hcr hx hz)
    refine h.congr_family fun t _ => ?_
    simp only [hP, lineMap_apply_one]
    congr 3
    ring
  have hPc : Continuous fun p : ℝ × ℝ => P p.1 p.2 := by
    simp only [hP, hP₀, lineMap_apply_module']
    fun_prop
  refine (isSpectralFlow_of_homotopy (G := fun u t => S (P u t))
    (D := fun u t => toPMap j (S (P u t))) (γ := 0) (ν := 1) (by norm_num : (0 : ℝ) ≤ 2)
    LinearMap.id Function.injective_id (fun _ _ _ _ _ => (Submodule.map_id _).symm)
    (fun u hu t ht => hcr _ (hPC u hu t ht))
    (hS.comp hPc.continuousOn fun p hp => hPC _ hp.1 _ hp.2)
    (fun u _ t ht => ?_) (u := 0) (u' := 1) (by simp) (by simp) hleft).unique hright
  rcases ht with rfl | rfl
  · rw [(hend u).1, (hend 0).1]
  · rw [(hend u).2, (hend 0).2]

include hC hS hcr in
/-- The flow from a fixed point is constant near a point without kernel. -/
theorem eventually_segmentFlow_eq {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hinj : Function.Injective (S y)) :
    ∀ᶠ p in 𝓝[C] y, segmentFlow j S x p = segmentFlow j S x y := by
  have hev : ∀ᶠ p in 𝓝[C] y, Function.Injective (S p) := by
    simpa using (hcr y hy).eventually_injective (c := 0) (hS y hy) (by simpa using hinj)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  filter_upwards [inter_mem_nhdsWithin C (Metric.ball_mem_nhds y hr)] with p hp
  rw [← segmentFlow_add hC hS hcr hx hy hp.1, segmentFlow_eq_zero hC hS hcr hy hp.1 fun t ht => ?_,
    add_zero]
  rw [eigenCount_singleton_zero (hcr y hy).injective hinj,
    eigenCount_singleton_zero (hcr y hy).injective (hball ⟨(convex_ball y r).lineMap_mem
      (Metric.mem_ball_self hr) hp.2 ht, hC.lineMap_mem hy hp.1 ht⟩)]

include hC hS hcr in
/-- **A linear symmetry carries the flow along.** -/
theorem segmentFlow_map {x y x' y' : Y} (hx : x ∈ C) (hy : y ∈ C) (U : 𝓗 ≃ₗ[ℝ] 𝓗)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ, eigenspace (toPMap j (S (lineMap x' y' t))) μ =
      (eigenspace (toPMap j (S (lineMap x y t))) μ).map (U : 𝓗 →ₗ[ℝ] 𝓗)) :
    segmentFlow j S x' y' = segmentFlow j S x y := by
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  refine segmentFlow_eq (IsSpectralFlow.congr_family
    (D := fun t => toPMap j (S (lineMap x' y' (c t)))) (fun t ht => by rw [hc t ht]) ?_)
  refine IsSpectralFlow.of_eigenspace_eq_map U (fun t μ => h (c t) (projIcc 0 1 _ t).2 μ) ?_
  exact (isSpectralFlow_segmentFlow hC hS hcr hx hy).congr_family fun t ht => by rw [hc t ht]

include hC hS hcr in
/-- **A flow with a symmetry of order four is even** when the family is constant on the vectors
fixed by the square of the symmetry. -/
theorem even_segmentFlow {x y : Y} (hx : x ∈ C) (hy : y ∈ C) (R : 𝓗 →ₗ[ℝ] 𝓗) (RX : X → X)
    (hR : ∀ v, R (R (R (R v))) = v) (hjR : ∀ a, j (RX a) = R (j a))
    (hcomm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, S (lineMap x y t) (RX a) = R (S (lineMap x y t) a))
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, R (R (j a)) = j a → S (lineMap x y t) a = S x a) :
    Even (segmentFlow j S x y) := by
  have hj := (hcr x hx).injective
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 _ t).2
  refine IsSpectralFlow.even_of_map_le (D := fun t => toPMap j (S (lineMap x y (c t)))) R hR
    (fun t μ => ?_) (fun t t' μ => ?_) (α := 0) (β := 1) ((isSpectralFlow_segmentFlow hC hS hcr hx
      hy).congr_family fun t ht => by simp [c, projIcc_of_mem _ ht])
  · rw [eigenspace_toPMap hj]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨RX a, ?_, hjR a⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe] at ha ⊢
    rw [hcomm _ (hc t), hjR, ← map_smul, ← map_sub, ha, map_zero]
  · rw [eigenspace_toPMap hj, eigenspace_toPMap hj]
    rintro v ⟨hv, hv'⟩
    obtain ⟨a, ha, rfl⟩ := hv
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe, sub_eq_zero] at ha hv'
    refine ⟨a, ?_, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero]
    rw [← ha, hfix _ (hc t) a hv', hfix _ (hc t') a hv']

end CompactResolvent

end SpectralFlow
