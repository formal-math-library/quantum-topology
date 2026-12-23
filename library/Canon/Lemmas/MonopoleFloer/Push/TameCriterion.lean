/-
A criterion for tame perturbations of the monopole equations.
-/
import Canon.Lemmas.MonopoleFloer.Push.BoundedTame
import Canon.Lemmas.MonopoleFloer.Push.CovariantBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate

/-!
# Tame perturbations through bounds

The gradient of a gauge invariant function is a tame perturbation as soon as it grows at most
linearly and it and its derivatives are bounded on bounded sets of paths.

## Main results

* `MonopoleFloer.isTame_of_bounded`: the criterion.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open MeasureTheory Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {f : Field Y → ℝ}

/-- **A criterion for tame perturbations.**  The gradient of a gauge invariant function is tame if
it grows at most linearly and it and its derivatives are bounded on bounded sets of paths in the
norms of positive order. -/
theorem isTame_of_bounded
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ x, u x ≠ 0) (hq : IsSmoothMap q) (hf : IsGradientOf e f q)
    (hg : ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x)
    (h0 : ∀ k, 1 ≤ k → ∀ B : ℝ≥0, ∃ C : ℝ≥0, ∀ z : smoothPaths Y,
      pathSize e (cylinderMeasure e) Finset.univ k (fun t => fieldFunction (z.1 t)) ≤ B →
        pathSize e (cylinderMeasure e) Finset.univ k (fun t => fieldFunction (q (z.1 t))) ≤ C)
    (h1 : ∀ j k, j ≤ k → 1 ≤ k → ∀ (B : ℝ≥0) (m : ℕ) (i₀ : Fin (m + 1)), ∃ C : ℝ≥0,
      ∀ (z : smoothPaths Y) (h : Fin (m + 1) → smoothPaths Y),
        pathSize e (cylinderMeasure e) Finset.univ k (fun t => fieldFunction (z.1 t)) ≤ B →
        pathSize e (cylinderMeasure e) Finset.univ j
          (fun t => fieldFunction (slicewiseDerivative q (fun i => (h i).1) z.1 t)) ≤
          C * ∏ i, pathSize e (cylinderMeasure e) Finset.univ (if i = i₀ then j else k)
            fun t => fieldFunction ((h i).1 t))
    (hl : ∃ C : ℝ, ∀ x, IsSmoothField x →
      fieldNorm e 0 (q x) ≤ C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) :
    IsTame he u q := by
  have hc := exists_covariantNormSq_le_of_bounded he hu hu0 hq fun R => by
    obtain ⟨C, hC⟩ := exists_pathNormNat_le_of_pathSize_le he hq (j := 1) (k := 1)
      (fun _ : Fin 0 => 1) (fun B => by
        obtain ⟨C, hC⟩ := h0 1 le_rfl B
        exact ⟨C, fun z h hz => (hC z hz).trans_eq (by simp)⟩) R
    exact ⟨C, fun z hz h => (hC ⟨z, hz⟩ finZeroElim h).trans_eq (by simp)⟩
  have hk (k : ℕ) (hk : 1 ≤ k) :
      ExtendsContinuously e q k (fun _ : Fin 0 => pathNormNat e k) (pathNormNat e k) := by
    refine extendsContinuously_of_bounded he hq (fun _ => k)
      (exists_pathNormNat_le_of_pathSize_le he hq _ fun B => ?_) fun B => ?_
    · obtain ⟨C, hC⟩ := h0 k hk B
      exact ⟨C, fun z h hz => (hC z hz).trans_eq (by simp)⟩
    · obtain ⟨C, hC⟩ := exists_pathNormNat_le_of_pathSize_le he hq (j := k) (k := k)
        (fun i : Fin 1 => if i = 0 then k else k) (fun B => h1 k k le_rfl hk B 0 0) B
      exact ⟨C, fun z w h hz => by simpa using hC z (Fin.cons w h) hz⟩
  have hj (j k : ℕ) (hjk : j ≤ k) (hk : 1 ≤ k) (m : ℕ) : ExtendsContinuously e q k
      (Fin.cons (pathNormNat e j) fun _ : Fin m => pathNormNat e k) (pathNormNat e j) := by
    have h2 : (Fin.cons (pathNormNat e j) fun _ : Fin m => pathNormNat e k) =
        fun i : Fin (m + 1) => pathNormNat e (if i = 0 then j else k) :=
      funext fun i => by cases i using Fin.cases <;> simp
    rw [h2]
    refine extendsContinuously_of_bounded he hq _
      (exists_pathNormNat_le_of_pathSize_le he hq _ fun B => h1 j k hjk hk B m 0) fun B => ?_
    obtain ⟨C, hC⟩ := exists_pathNormNat_le_of_pathSize_le he hq (j := j) (k := k)
      (fun i : Fin (m + 2) => if i = 1 then j else k) (fun B => h1 j k hjk hk B (m + 1) 1) B
    refine ⟨C, fun z w h hz => ?_⟩
    have h3 := hC z (Fin.cons w h) hz
    have h4 (i : Fin (m + 1)) : i.succ = 1 ↔ i = 0 := by
      rw [← Fin.succ_zero_eq_one, Fin.succ_inj]
    rw [Fin.prod_univ_succ] at h3
    simpa [h4] using h3
  have hle (x : Field Y) : fieldNorm e 0 x ≤ fieldNorm e 1 x :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by simp))
      fun l _ _ => integral_nonneg fun y => add_nonneg (derivNormSq_nonneg _ _ _)
        (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))
  have hcst (x : Field Y) := pathNormNat_const (e := e) 1 x
  have hs {m : ℕ} (h : Fin m → Field Y) (x : Field Y) :
      slicewiseDerivative q (fun i _ => h i) (fun _ => x) = fun _ => fieldDerivative q h x := rfl
  have hsub (x y : Field Y) : ((fun _ : ℝ => x) - fun _ => y) = fun _ => x - y := rfl
  refine ⟨⟨f, hg, hf⟩, hq, fun k hk2 m => ?_, hk, fun k hk2 j hjk => hj j k hjk (by lia),
    fun k hk2 j hjk m => hf.extendsContinuously_dual he hq (hj j k hjk (by lia) m), hl, hc,
    fun x hx hx1 => ?_, fun x hx => ?_, fun x hx hx1 ε hε => ?_⟩
  · cases m with
    | zero => exact hk k (by lia)
    | succ m =>
      have h2 := hj k k le_rfl (by lia) m
      rwa [show (Fin.cons (pathNormNat e k) fun _ : Fin m => pathNormNat e k) =
        fun _ : Fin (m + 1) => pathNormNat e k from
          funext fun i => by cases i using Fin.cases <;> rfl] at h2
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(hk 1 le_rfl).2 (fun i _ => x i) (fun i => isSmoothFamily_const (hx i))
      (hx1.congr fun p => (hcst _).symm) (ε / 2) (half_pos hε)] with p hp
    have h2 := hp (fun i _ => Fin.elim0 i) fun i => i.elim0
    rw [hs, hs, hsub, hcst] at h2
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, fieldDerivative] at h2
    rw [Real.dist_0_eq_abs, abs_of_nonneg (show 0 ≤ fieldNorm e 0 _ from Real.sqrt_nonneg _)]
    exact ((hle _).trans h2).trans_lt (half_lt_self hε)
  · obtain ⟨C, hC⟩ := (hj 1 1 le_rfl le_rfl 0).1 (fun _ => x) (isSmoothFamily_const hx)
    refine ⟨C, fun h hh => (hle _).trans ?_⟩
    have h2 := hC (fun i _ => ![h] i) fun i => by simpa using isSmoothFamily_const hh
    rw [hs, hcst] at h2
    simpa [hcst] using h2
  · filter_upwards [(hj 1 1 le_rfl le_rfl 0).2 (fun i _ => x i)
      (fun i => isSmoothFamily_const (hx i)) (hx1.congr fun p => (hcst _).symm) ε hε] with p hp h hh
    have h2 := hp (fun i _ => ![h] i) fun i => by simpa using isSmoothFamily_const hh
    rw [hs, hs, hsub, hcst] at h2
    refine (hle _).trans ?_
    simpa [hcst] using h2

end MonopoleFloer
