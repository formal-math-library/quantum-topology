import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fragmentation of small maps

Near a compact set covered by finitely many open sets, a map small with some of its derivatives is
turned into another one by finitely many changes, each inside a compact part of one of the open
sets, through maps that are small up to a constant factor and vanish where both maps vanish.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth bumps with compact supports in the sets of a finite open cover of a compact set whose
sum is one on it. -/
theorem exists_bumps_sum_eq_one {n : ℕ} {K : Set E} (hK : IsCompact K) {W : Fin n → Set E}
    (hW : ∀ i, IsOpen (W i)) (hKW : K ⊆ ⋃ i, W i) :
    ∃ ρ : Fin n → E → ℝ, (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, IsCompact (tsupport (ρ i)) ∧ tsupport (ρ i) ⊆ W i) ∧
      ∀ x ∈ K, ∑ i, ρ i x = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨σ, hσ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun i => W i ∩ Metric.ball 0 R) (fun i => (hW i).inter Metric.isOpen_ball)
    fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hKW hx)
      exact mem_iUnion.2 ⟨i, hi, hR hx⟩
  refine ⟨fun i => σ i, fun i => contMDiff_iff_contDiff.1 (σ i).contMDiff,
    fun i x => ⟨σ.nonneg i x, σ.le_one i x⟩, fun i => ⟨?_, (hσ i).trans inter_subset_left⟩,
    fun x hx => ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (Metric.isBounded_ball.subset ((hσ i).trans inter_subset_right))
  · simpa [finsum_eq_sum_of_fintype] using σ.sum_eq_one hx

/-- Maps small with their first `N` derivatives are joined on a compact set by a chain of maps as
small up to a constant factor, each step changing nothing outside a compact part of one set of a
given open cover. -/
theorem exists_fragmentation {n : ℕ} (N : ℕ) {K : Set E} (hK : IsCompact K) {W : Fin n → Set E}
    (hW : ∀ i, IsOpen (W i)) (hKW : K ⊆ ⋃ i, W i) :
    ∃ (C : ℝ) (A : Fin n → Set E), 0 < C ∧ (∀ i, IsCompact (A i) ∧ A i ⊆ W i) ∧
      ∀ (ε : ℝ) (u v : E → F), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
        (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ ε) →
        (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j v x‖ ≤ ε) →
        ∃ w : ℕ → E → F, w 0 = u ∧ EqOn (w n) v K ∧
          (∀ k, ContDiff ℝ ∞ (w k) ∧ ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (w k) x‖ ≤ C * ε) ∧
          (∀ k x, u x = 0 → v x = 0 → w k x = 0) ∧
          ∀ i : Fin n, EqOn (w (i + 1)) (w i) (A i)ᶜ := by
  obtain ⟨ρ, hρ, hρ01, hsupp, hsum⟩ := exists_bumps_sum_eq_one hK hW hKW
  have hd : ∀ i (l : ℕ), ∃ M, ∀ x, ‖iteratedFDeriv ℝ l (ρ i) x‖ ≤ M := fun i l =>
    ((hρ i).continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (HasCompactSupport.iteratedFDeriv (hsupp i).1 l)
  choose M hM using hd
  have hM0 : ∀ i l, 0 ≤ M i l := fun i l => (norm_nonneg _).trans (hM i l 0)
  set B := ∑ i, ∑ l ∈ Finset.range (N + 1), M i l
  have hB : ∀ i, ∀ l ≤ N, M i l ≤ B := fun i l hl => by
    have h1 := Finset.single_le_sum (f := fun l => M i l) (fun _ _ => hM0 i _)
      (Finset.mem_range_succ_iff.2 hl)
    have h2 := Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (N + 1), M i l)
      (fun i _ => Finset.sum_nonneg fun _ _ => hM0 i _) (Finset.mem_univ i)
    exact h1.trans h2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => hM0 i _
  refine ⟨1 + 2 * (n * 2 ^ N * B), fun i => tsupport (ρ i), by positivity, hsupp,
    fun ε u v hu hv hub hvb => ?_⟩
  set s : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun i => (i : ℕ) < k
  set w : ℕ → E → F := fun k x => u x + ∑ i ∈ s k, ρ i x • (v x - u x)
  have hterm : ∀ i, ContDiff ℝ ∞ fun x => ρ i x • (v x - u x) := fun i =>
    (hρ i).smul (hv.sub hu)
  have hw : ∀ k, ContDiff ℝ ∞ (w k) := fun k => hu.add (ContDiff.sum fun i _ => hterm i)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hub 0 (Nat.zero_le N) 0)
  refine ⟨w, ?_, fun x hx => ?_, fun k => ⟨hw k, fun j hj x => ?_⟩, fun k x h h' => ?_,
    fun i x hx => ?_⟩
  · funext x; simp [w, s]
  · have hs : s n = Finset.univ := by simp [s]
    simp only [w, hs, ← Finset.sum_smul, hsum x hx, one_smul, add_sub_cancel]
  · have hdiff : ∀ l ≤ N, ‖iteratedFDeriv ℝ l (fun y => v y - u y) x‖ ≤ 2 * ε := fun l hl => by
      rw [fun_iteratedFDeriv_sub_apply (hv.contDiffAt.of_le (mod_cast le_top))
        (hu.contDiffAt.of_le (mod_cast le_top))]
      exact (norm_sub_le _ _).trans (by linarith [hub l hl x, hvb l hl x])
    have hb : ∀ i, ‖iteratedFDeriv ℝ j (fun y => ρ i y • (v y - u y)) x‖ ≤
        2 ^ N * B * (2 * ε) := fun i => by
      refine (norm_iteratedFDeriv_smul_le (hρ i) (hv.sub hu) x (mod_cast le_top)).trans ?_
      calc ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l (ρ i) x‖ *
            ‖iteratedFDeriv ℝ (j - l) (fun y => v y - u y) x‖
          ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B * (2 * ε) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlj := Finset.mem_range_succ_iff.1 hl
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              ((hM i l x).trans (hB i l (hlj.trans hj))) (Nat.cast_nonneg _))
              (hdiff _ ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
        _ = 2 ^ j * B * (2 * ε) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            push_cast
            rfl
        _ ≤ 2 ^ N * B * (2 * ε) := by gcongr; norm_num
    rw [show w k = fun y => u y + ∑ i ∈ s k, ρ i y • (v y - u y) from rfl,
      fun_iteratedFDeriv_add_apply (hu.contDiffAt.of_le (mod_cast le_top))
        ((ContDiff.sum fun i _ => hterm i).contDiffAt.of_le (mod_cast le_top)),
      iteratedFDeriv_fun_sum_apply fun i _ => (hterm i).contDiffAt.of_le (mod_cast le_top)]
    calc _ ≤ ε + ∑ _i : Fin n, 2 ^ N * B * (2 * ε) := (norm_add_le _ _).trans <|
          add_le_add (hub j hj x) ((norm_sum_le _ _).trans <|
            (Finset.sum_le_sum fun i _ => hb i).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
                positivity))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · simp [w, h, h']
  · have hx' : ρ i x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hs : s ((i : ℕ) + 1) = insert i (s i) := by
      ext j; simp [s, le_iff_eq_or_lt, Fin.val_inj]
    simp only [w, hs, Finset.sum_insert (show i ∉ s i by simp [s]), hx', zero_smul, zero_add]

end Canon
