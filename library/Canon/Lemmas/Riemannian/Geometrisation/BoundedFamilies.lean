/-
Families of maps with eventually bounded derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Families of maps with eventually bounded derivatives

`SmoothLimit.IsBoundedUpTo n f O` says that on each compact subset of `O` each derivative of
order at most `n` of the maps `f i` is eventually bounded.  Such bounds are kept by pairing and by
composition, and a bound for the differentials is one order more for the maps.

## Main results

* `SmoothLimit.isBoundedUpTo_succ_iff`: one order more is a bound for the differentials.
* `SmoothLimit.IsBoundedUpTo.prodMk`: pairs.
* `SmoothLimit.IsBoundedUpTo.comp`: compositions.
* `SmoothLimit.IsBoundedUpTo.comp_fixed`: composition with one smooth map.
-/

open Filter Set
open scoped Topology ContDiff Nat

namespace SmoothLimit

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {O : Set E} {f : ℕ → E → F}

/-- The derivatives up to order `n` of the maps `f i` are eventually bounded on each compact
subset of `O`. -/
def IsBoundedUpTo (n : ℕ) (f : ℕ → E → F) (O : Set E) : Prop :=
  ∀ k ≤ n, ∀ K : Set E, K ⊆ O → IsCompact K →
    ∃ C, ∀ᶠ i in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

/-- A bound up to some order is one up to lower orders. -/
theorem IsBoundedUpTo.of_le {m n : ℕ} (h : IsBoundedUpTo n f O) (hmn : m ≤ n) :
    IsBoundedUpTo m f O :=
  fun k hk => h k (hk.trans hmn)

/-- The bound passes to smaller sets. -/
theorem IsBoundedUpTo.mono {n : ℕ} (h : IsBoundedUpTo n f O) {O' : Set E} (hO : O' ⊆ O) :
    IsBoundedUpTo n f O' :=
  fun k hk K hK => h k hk K (hK.trans hO)

/-- The maps with a bound up to order zero are those with bounded values. -/
theorem isBoundedUpTo_zero_iff : IsBoundedUpTo 0 f O ↔
    ∀ K : Set E, K ⊆ O → IsCompact K → ∃ C, ∀ᶠ i in atTop, ∀ x ∈ K, ‖f i x‖ ≤ C := by
  simp only [IsBoundedUpTo, Nat.le_zero, forall_eq, norm_iteratedFDeriv_zero]

/-- One order more is a bound for the values and for the differentials. -/
theorem isBoundedUpTo_succ_iff {n : ℕ} : IsBoundedUpTo (n + 1) f O ↔
    IsBoundedUpTo 0 f O ∧ IsBoundedUpTo n (fun i => fderiv ℝ (f i)) O := by
  refine ⟨fun h => ⟨h.of_le (Nat.zero_le _), fun k hk K hK hK' => ?_⟩, fun h k hk K hK hK' => ?_⟩
  · obtain ⟨C, hC⟩ := h (k + 1) (by omega) K hK hK'
    exact ⟨C, hC.mono fun i hi x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hi x hx⟩
  · cases k with
    | zero => exact h.1 0 le_rfl K hK hK'
    | succ k =>
      obtain ⟨C, hC⟩ := h.2 k (by omega) K hK hK'
      exact ⟨C, hC.mono fun i hi x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact hi x hx⟩

/-- Maps that eventually agree on the open set have the same bounds. -/
theorem IsBoundedUpTo.congr {n : ℕ} (h : IsBoundedUpTo n f O) (hO : IsOpen O) {f' : ℕ → E → F}
    (he : ∀ᶠ i in atTop, EqOn (f' i) (f i) O) : IsBoundedUpTo n f' O := by
  intro k hk K hK hK'
  obtain ⟨C, hC⟩ := h k hk K hK hK'
  refine ⟨C, (hC.and he).mono fun i hi x hx => ?_⟩
  rw [((hi.2.eventuallyEq_of_mem (hO.mem_nhds (hK hx))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact hi.1 x hx

/-- A constant family of a smooth map is bounded. -/
theorem isBoundedUpTo_const {g : E → F} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (n : ℕ) :
    IsBoundedUpTo n (fun _ => g) O := by
  intro k _ K hK hK'
  have hc : ContinuousOn (iteratedFDeriv ℝ k g) O := fun x hx =>
    ((hg.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (hc.mono hK)
  exact ⟨C, Eventually.of_forall fun _ => hC⟩

/-- Pairs are bounded when both entries are. -/
theorem IsBoundedUpTo.prodMk {n : ℕ} (h : IsBoundedUpTo n f O) {g : ℕ → E → G}
    (h' : IsBoundedUpTo n g O) (hO : IsOpen O) (hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) O)
    (hg : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (g i) O) :
    IsBoundedUpTo n (fun i x => (f i x, g i x)) O := by
  intro k hk K hK hK'
  obtain ⟨C, hC⟩ := h k hk K hK hK'
  obtain ⟨C', hC'⟩ := h' k hk K hK hK'
  refine ⟨max C C', ?_⟩
  filter_upwards [hC, hC', hf, hg] with i h1 h2 h3 h4 x hx
  rw [iteratedFDeriv_prodMk (n := ∞) (h3.contDiffAt (hO.mem_nhds (hK hx)))
    (h4.contDiffAt (hO.mem_nhds (hK hx))) (WithTop.coe_le_coe.2 le_top),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (h1 x hx) (h2 x hx)

/-- Compositions are bounded, if the inner values stay in compact sets. -/
theorem IsBoundedUpTo.comp {n : ℕ} {W : Set F} {g : ℕ → F → G} (hgb : IsBoundedUpTo n g W)
    (h : IsBoundedUpTo n f O) (hO : IsOpen O) (hW : IsOpen W)
    (hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) O ∧ MapsTo (f i) O W)
    (hg : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (g i) W)
    (hval : ∀ K : Set E, K ⊆ O → IsCompact K →
      ∃ L, IsCompact L ∧ L ⊆ W ∧ ∀ᶠ i in atTop, MapsTo (f i) K L) :
    IsBoundedUpTo n (fun i => g i ∘ f i) O := by
  intro k hk K hK hK'
  obtain ⟨L, hL, hLW, hKL⟩ := hval K hK hK'
  choose! C hC using fun j (hj : j ≤ n) => hgb j hj L hLW hL
  choose! D hD using fun j (hj : j ≤ n) => h j hj K hK hK'
  set C₀ := ∑ j ∈ Finset.range (n + 1), |C j| with hC₀
  set D₀ := 1 + ∑ j ∈ Finset.range (n + 1), |D j| with hD₀
  refine ⟨k ! * C₀ * D₀ ^ k, ?_⟩
  have hC' := (eventually_all_finset (Finset.range (n + 1))).2 fun j hj =>
    hC j (Finset.mem_range_succ_iff.1 hj)
  have hD' := (eventually_all_finset (Finset.range (n + 1))).2 fun j hj =>
    hD j (Finset.mem_range_succ_iff.1 hj)
  filter_upwards [hC', hD', hKL, hf, hg] with i h1 h2 h3 h4 h5 x hx
  have hxO := hK hx
  have key := norm_iteratedFDerivWithin_comp_le (n := k) h5 h4.1 (WithTop.coe_le_coe.2 le_top)
    hW.uniqueDiffOn hO.uniqueDiffOn h4.2 hxO (C := C₀) (D := D₀) (fun j hj => ?_) fun j hj hj' => ?_
  · rwa [iteratedFDerivWithin_of_isOpen k hO hxO] at key
  · rw [iteratedFDerivWithin_of_isOpen j hW (h4.2 hxO)]
    exact ((h1 j (Finset.mem_range_succ_iff.2 (hj.trans hk)) _ (h3 hx)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range_succ_iff.2 (hj.trans hk)))
  · rw [iteratedFDerivWithin_of_isOpen j hO hxO]
    have hS : |D j| ≤ ∑ j ∈ Finset.range (n + 1), |D j| :=
      Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range_succ_iff.2 (hj'.trans hk))
    have hS0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), |D j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ‖iteratedFDeriv ℝ j (f i) x‖ ≤ |D j| :=
          (h2 j (Finset.mem_range_succ_iff.2 (hj'.trans hk)) x hx).trans (le_abs_self _)
      _ ≤ D₀ := by rw [hD₀]; linarith
      _ ≤ D₀ ^ j := le_self_pow₀ (by rw [hD₀]; linarith) (by omega)

/-- Composition with one smooth map keeps bounds, if the values stay in compact sets. -/
theorem IsBoundedUpTo.comp_fixed {n : ℕ} (h : IsBoundedUpTo n f O) (hO : IsOpen O) {W : Set F}
    (hW : IsOpen W) {Φ : F → G} (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) O ∧ MapsTo (f i) O W)
    (hval : ∀ K : Set E, K ⊆ O → IsCompact K →
      ∃ L, IsCompact L ∧ L ⊆ W ∧ ∀ᶠ i in atTop, MapsTo (f i) K L) :
    IsBoundedUpTo n (fun i => Φ ∘ f i) O :=
  (isBoundedUpTo_const hW hΦ n).comp h hO hW hf (Eventually.of_forall fun _ => hΦ) hval

/-- Composition with a map smooth on the whole space keeps bounds. -/
theorem IsBoundedUpTo.comp_contDiff [ProperSpace F] {n : ℕ} (h : IsBoundedUpTo n f O)
    (hO : IsOpen O) {Φ : F → G} (hΦ : ContDiff ℝ ∞ Φ)
    (hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) O) :
    IsBoundedUpTo n (fun i => Φ ∘ f i) O :=
  h.comp_fixed hO isOpen_univ hΦ.contDiffOn (hf.mono fun i hi => ⟨hi, mapsTo_univ _ _⟩)
    fun K hK hK' => by
      obtain ⟨C, hC⟩ := isBoundedUpTo_zero_iff.1 (h.of_le (Nat.zero_le _)) K hK hK'
      exact ⟨Metric.closedBall 0 C, isCompact_closedBall _ _, subset_univ _,
        hC.mono fun i hi x hx => mem_closedBall_zero_iff.2 (hi x hx)⟩

end SmoothLimit
