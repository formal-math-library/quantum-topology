/-
Subsequences that converge with all derivatives, from bounds on all derivatives.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Smooth compactness in coordinates

The analytic core of Cheeger-Gromov compactness: maps on an open set of a finite-dimensional space
whose derivatives of every order are eventually bounded on each compact subset have a subsequence
converging with all derivatives, locally uniformly, to a smooth map.

## Main results

* `SmoothLimit.exists_subseq_uniformCauchySeqOn`: the subsequence for one order and one compact
  set.
* `SmoothLimit.exists_subseq_tendsto`: the subsequence for all orders on the open set.
-/

open Set Filter Metric Topology
open scoped ContDiff BoundedContinuousFunction

namespace SmoothLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set E} {f : ℕ → E → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- On a segment in an open set a derivative of a smooth map is Lipschitz with a bound for the
next derivative. -/
theorem dist_iteratedFDeriv_le (hU : IsOpen U) {h : E → F} (hh : ContDiffOn ℝ ∞ h U) (k : ℕ)
    {s : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) {C : ℝ}
    (hC : ∀ w ∈ s, ‖iteratedFDeriv ℝ (k + 1) h w‖ ≤ C) {y z : E} (hy : y ∈ s) (hz : z ∈ s) :
    dist (iteratedFDeriv ℝ k h y) (iteratedFDeriv ℝ k h z) ≤ C * dist y z := by
  have hd : ∀ w ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ k h) w := fun w hw =>
    (hh.contDiffAt (hU.mem_nhds (hsU hw))).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))
  rw [dist_eq_norm, dist_eq_norm]
  exact hs.norm_image_sub_le_of_norm_fderiv_le hd
    (fun w hw => by rw [norm_fderiv_iteratedFDeriv]; exact hC w hw) hz hy

/-- For one order and one compact set, bounds on this derivative and the next give a subsequence
of the derivatives that is uniformly Cauchy there. -/
theorem exists_subseq_uniformCauchySeqOn (hU : IsOpen U)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U)
    (hb : ∀ (k : ℕ) (K : Set E), K ⊆ U → IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      UniformCauchySeqOn (fun n => iteratedFDeriv ℝ k (f (φ (ψ n)))) atTop K := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : FiniteDimensional ℝ (E [×k]→L[ℝ] F) := Module.Finite.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear
      (R' := ℝ) (A := ℝ) (M₁ := fun _ : Fin k => E) (M₂ := F))
    ContinuousMultilinearMap.toMultilinearMap_injective
  have : ProperSpace (E [×k]→L[ℝ] F) := FiniteDimensional.proper_real _
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, hC⟩ := hb (k + 1) _ hsub hK.cthickening
  obtain ⟨B, hB⟩ := hb k K hKU hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually (hf.and (hC.and hB)))
  have hval : ∀ n, ContinuousOn (iteratedFDeriv ℝ k (f (φ (N + n)))) K := fun n x hx =>
    (((hN _ (Nat.le_add_right N n)).1.contDiffAt
      (hU.mem_nhds (hKU hx))).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))).continuousAt.continuousWithinAt
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let Fn : ℕ → K →ᵇ (E [×k]→L[ℝ] F) := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun y : K => iteratedFDeriv ℝ k (f (φ (N + n))) y,
      continuousOn_iff_continuous_domRestrict.1 (hval n)⟩
  have hcomp : IsCompact (closure (range Fn)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 B) (isCompact_closedBall _ _)
      (range Fn) ?_ ?_
    · rintro h y ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (hN _ (Nat.le_add_right N n)).2.2 y y.2
    · refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.2 fun ε hε => ?_)
      refine ⟨min δ (ε / (|C| + 1)), by positivity, ?_⟩
      rintro y z hyz ⟨_, n, rfl⟩
      have hyz' : dist (y : E) z < min δ (ε / (|C| + 1)) := hyz
      have hball : closedBall (y : E) δ ⊆ cthickening δ K := closedBall_subset_cthickening y.2 δ
      refine (dist_iteratedFDeriv_le hU (hN _ (Nat.le_add_right N n)).1 k (convex_closedBall _ _)
        (hball.trans hsub) (fun w hw => (hN _ (Nat.le_add_right N n)).2.1 w (hball hw))
        (mem_closedBall_self hδ.le) (mem_closedBall'.2 (hyz'.le.trans (min_le_left _ _)))).trans_lt ?_
      calc C * dist (y : E) z ≤ (|C| + 1) * dist (y : E) z :=
            mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) dist_nonneg
        _ < (|C| + 1) * (ε / (|C| + 1)) :=
            mul_lt_mul_of_pos_left (hyz'.trans_le (min_le_right _ _)) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨G, -, ψ, hψ, hG⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨fun n => N + ψ n, hψ.const_add N, fun u hu => ?_⟩
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  have h := Metric.tendsto_nhds.1 hG (ε / 2) (half_pos hε)
  filter_upwards [h.prod_mk h] with p hp x hx
  refine hεu ?_
  have key : ∀ n, dist (Fn (ψ n)) G < ε / 2 →
      dist (iteratedFDeriv ℝ k (f (φ (N + ψ n))) x) (G ⟨x, hx⟩) < ε / 2 := fun n hn =>
    (BoundedContinuousFunction.dist_coe_le_dist (f := Fn (ψ n)) (g := G) ⟨x, hx⟩).trans_lt hn
  linarith [dist_triangle_right (iteratedFDeriv ℝ k (f (φ (N + ψ p.1))) x)
    (iteratedFDeriv ℝ k (f (φ (N + ψ p.2))) x) (G ⟨x, hx⟩), key _ hp.1, key _ hp.2]

/-- **Smooth Arzelà-Ascoli.** Maps on an open set that are eventually smooth and whose derivatives
of each order are eventually bounded on each compact subset have a subsequence converging with all
derivatives, locally uniformly, to a smooth map. -/
theorem exists_subseq_tendsto (hU : IsOpen U) (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U)
    (hb : ∀ (k : ℕ) (K : Set E), K ⊆ U → IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ (∀ n, ContDiffOn ℝ ∞ (f (φ n)) U) ∧
      ContDiffOn ℝ ∞ g U ∧ ∀ k, TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ k (f (φ n))) (iteratedFDeriv ℝ k g) atTop U := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace F := FiniteDimensional.proper_real F
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let Kx : CompactExhaustion U := CompactExhaustion.choice U
  obtain ⟨φ, hφ, hP⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => UniformCauchySeqOn (fun n => iteratedFDeriv ℝ m.unpair.1 (f (φ n))) atTop
      (Subtype.val '' Kx m.unpair.2)) (fun m φ hφ => by
        obtain ⟨ψ, hψ, h⟩ := exists_subseq_uniformCauchySeqOn hU hf hb
          ((Kx.isCompact m.unpair.2).image continuous_subtype_val)
          (Subtype.coe_image_subset U _) m.unpair.1 hφ
        exact ⟨ψ, hψ, h⟩) (fun m φ φ' σ h hσ he u hu => by
        filter_upwards [(hσ.prodMap hσ).eventually (h u hu), he.prod_mk he] with p hp hp' x hx
        simp only [Function.comp_apply] at hp'
        rw [hp'.1, hp'.2]
        exact hp x hx)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hf)
  obtain ⟨g, hg, hlim⟩ := exists_limit (f := fun n => f (φ (N + n))) (l := atTop) hU
    (fun n => hN _ (Nat.le_add_right N n)) (fun k K hKU hK => by
      have hpre : IsCompact (Subtype.val ⁻¹' K : Set U) := by
        rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
        exact hK
      obtain ⟨j, hj⟩ := Kx.exists_superset_of_isCompact hpre
      have hP' := hP (Nat.pair k j)
      rw [Nat.unpair_pair] at hP'
      intro u hu
      have h := hP' u hu
      have hσ : Tendsto (fun n => N + n) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id
      filter_upwards [(hσ.prodMap hσ).eventually h] with p hp x hx
      exact hp x ⟨⟨x, hKU hx⟩, hj hx, rfl⟩)
  exact ⟨fun n => φ (N + n), g, fun a b hab => hφ (Nat.add_lt_add_left hab N),
    fun n => hN _ (Nat.le_add_right N n), hg, hlim⟩

end SmoothLimit
