import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Concatenating smooth paths

Paths on the unit interval, indexed by the integers, each of which runs on smoothly into the next
because both follow a common smooth curve at their joint, make up a smooth curve on the line.

## Main results

* `Canon.exists_smooth_concat`
* `Canon.exists_smooth_concat_segment`: the same for finitely many paths.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Paths `c i` which at both ends agree with smooth curves `g`, the end of one with the same curve
as the start of the next, are the unit pieces of one smooth curve; if the paths repeat, it is
periodic. -/
theorem exists_smooth_concat (c g : ℤ → ℝ → M)
    (hc : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) I ∞ (c i) u)
    (hg : ∀ i, ContMDiffAt 𝓘(ℝ) I ∞ (g i) 0)
    (hstart : ∀ i, ∀ᶠ u in 𝓝[≥] (0 : ℝ), c i u = g i u)
    (hend : ∀ i, ∀ᶠ u in 𝓝[≤] (1 : ℝ), c i u = g (i + 1) (u - 1)) :
    ∃ C : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ C ∧ (∀ i : ℤ, ∀ u ∈ Icc (0 : ℝ) 1, C (i + u) = c i u) ∧
      ∀ N : ℤ, (∀ i, c (i + N) = c i) → Function.Periodic C N := by
  set C : ℝ → M := fun t => c ⌊t⌋ (t - ⌊t⌋) with hC
  have h0 : ∀ i, c i 0 = g i 0 := fun i => (hstart i).self_of_nhdsWithin (mem_Ici.2 le_rfl)
  have h1 : ∀ i, c i 1 = g (i + 1) 0 := fun i => by
    simpa using (hend i).self_of_nhdsWithin (mem_Iic.2 le_rfl)
  have hval : ∀ (i : ℤ), ∀ u ∈ Ico (0 : ℝ) 1, C (i + u) = c i u := fun i u hu => by
    have hf : ⌊(i : ℝ) + u⌋ = i := Int.floor_eq_iff.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [hC, hf, add_sub_cancel_left]
  have hval' : ∀ (i : ℤ), ∀ u ∈ Icc (0 : ℝ) 1, C (i + u) = c i u := fun i u hu => by
    rcases hu.2.eq_or_lt with rfl | h
    · have := hval (i + 1) 0 ⟨le_rfl, one_pos⟩
      rw [add_zero, h0, Int.cast_add, Int.cast_one] at this
      rw [this, h1]
    · exact hval i u ⟨hu.1, h⟩
  refine ⟨C, fun t => ?_, hval', fun N hN t => ?_⟩
  · set i := ⌊t⌋
    set u := t - i with hu
    have hu0 : 0 ≤ u := sub_nonneg.2 (Int.floor_le t)
    have hu1 : u < 1 := by linarith [Int.lt_floor_add_one t, hu]
    have hsh : ∀ (j : ℤ) (x : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ => s - j) x := fun j x =>
      (contDiffAt_id.sub contDiffAt_const).contMDiffAt
    rcases hu0.eq_or_lt with hz | hz
    · have ht : t = i := by linarith [hu, hz]
      have hgi : ContMDiffAt 𝓘(ℝ) I ∞ (fun s => g i (s - i)) t := by
        refine ContMDiffAt.comp t ?_ (hsh i t)
        rw [ht, sub_self]
        exact hg i
      refine hgi.congr_of_eventuallyEq ?_
      have hr : Tendsto (fun s : ℝ => s - i) (𝓝[≥] t) (𝓝[≥] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
        · exact (((continuous_id.sub continuous_const).tendsto' t 0 (by simp [ht]))).mono_left
            nhdsWithin_le_nhds
        · simpa [ht] using hs
      have hl : Tendsto (fun s : ℝ => s - i + 1) (𝓝[≤] t) (𝓝[≤] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
        · exact ((((continuous_id.sub continuous_const).add continuous_const).tendsto' t 1
            (by simp [ht]))).mono_left nhdsWithin_le_nhds
        · simpa [ht] using hs
      rw [EventuallyEq, ← nhdsLE_sup_nhdsGE, eventually_sup]
      constructor
      · filter_upwards [hl.eventually (hend (i - 1)),
          Icc_mem_nhdsLE (show t - 1 < t by linarith)] with s hs hs'
        have := hval' (i - 1) (s - i + 1) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        simp only [Int.cast_sub, Int.cast_one, sub_add_add_cancel, add_sub_cancel] at this
        rw [this, hs, sub_add_cancel, add_sub_cancel_right]
      · filter_upwards [hr.eventually (hstart i), Icc_mem_nhdsGE (show t < t + 1 by linarith)]
          with s hs hs'
        have := hval' i (s - i) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        rw [add_sub_cancel] at this
        rw [this, hs]
    · refine (ContMDiffAt.comp t (hc i u ⟨hz, hu1⟩) (hsh i t)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (i : ℝ) < t by linarith)
        (show t < (i : ℝ) + 1 by linarith)] with s hs
      have := hval i (s - i) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rwa [add_sub_cancel] at this
  · simp [hC, hN, Int.floor_add_intCast]

/-- Finitely many paths, each of which runs into the next along a smooth curve at their joint, are
the unit pieces of one smooth path. -/
theorem exists_smooth_concat_segment {L : ℕ} (hL : 0 < L) (c g : ℕ → ℝ → M)
    (hc : ∀ i < L, ContMDiffOn 𝓘(ℝ) I ∞ (c i) (Icc 0 1))
    (hg : ∀ i, i + 1 < L → ContMDiffAt 𝓘(ℝ) I ∞ (g i) 0)
    (hstart : ∀ i, i + 1 < L → ∀ᶠ u in 𝓝[≥] (0 : ℝ), c (i + 1) u = g i u)
    (hend : ∀ i, i + 1 < L → ∀ᶠ u in 𝓝[≤] (1 : ℝ), c i u = g i (u - 1)) :
    ∃ C : ℝ → M, ContMDiffOn 𝓘(ℝ) I ∞ C (Icc 0 L) ∧
      ∀ i < L, ∀ u ∈ Icc (0 : ℝ) 1, C (i + u) = c i u := by
  set n : ℝ → ℕ := fun t => min ⌊t⌋₊ (L - 1)
  set C : ℝ → M := fun t => c (n t) (t - n t) with hC
  have hval : ∀ i < L, ∀ u ∈ Icc (0 : ℝ) 1, C (i + u) = c i u := fun i hi u hu => by
    rcases hu.2.eq_or_lt with rfl | h
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with e | hi'
      · have hn : n (i + 1) = i := by
          simp only [n, show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by simp, Nat.floor_natCast]
          omega
        simp only [hC, hn, add_sub_cancel_left]
      · have hn : n (i + 1) = i + 1 := by
          simp only [n, show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by simp, Nat.floor_natCast]
          omega
        simp only [hC, hn, Nat.cast_add, Nat.cast_one, sub_self]
        rw [(hstart i hi').self_of_nhdsWithin (mem_Ici.2 le_rfl),
          (hend i hi').self_of_nhdsWithin (mem_Iic.2 le_rfl), sub_self]
    · have hn : n (i + u) = i := by
        have : ⌊(i : ℝ) + u⌋₊ = i :=
          (Nat.floor_eq_iff (by linarith [hu.1])).2 ⟨by linarith [hu.1], by linarith⟩
        simp only [n, this]
        omega
      simp only [hC, hn, add_sub_cancel_left]
  refine ⟨C, fun t ht => ?_, hval⟩
  set i := n t
  have hi : i < L := by
    simp only [i, n]
    omega
  have hit : (i : ℝ) ≤ t :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht.1)
  have hti : t ≤ i + 1 := by
    rcases le_total ⌊t⌋₊ (L - 1) with h | h
    · simp only [i, n, min_eq_left h]
      exact (Nat.lt_floor_add_one t).le
    · simp only [i, n, min_eq_right h]
      rw [Nat.cast_sub hL, Nat.cast_one, sub_add_cancel]
      exact ht.2
  have hsh : ∀ (j : ℝ) (s : Set ℝ) (x : ℝ),
      ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ => s - j) s x := fun j s x =>
    (contDiffAt_id.sub contDiffAt_const).contMDiffAt.contMDiffWithinAt
  by_cases hjoint : t = i ∧ 0 < i
  · -- at a joint both paths follow the common curve
    obtain ⟨heq, hpos⟩ := hjoint
    rw [heq]
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hgi : ContMDiffAt 𝓘(ℝ) I ∞ (fun s => g j (s - i)) (i : ℝ) :=
      ContMDiffAt.comp (i : ℝ) (by rw [sub_self]; exact hg j (by omega))
        ((hsh i univ i).contMDiffAt univ_mem)
    refine hgi.congr_of_eventuallyEq ?_
    have hr : Tendsto (fun s : ℝ => s - i) (𝓝[≥] (i : ℝ)) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
      · exact ((continuous_id.sub continuous_const).tendsto' _ _ (by simp)).mono_left
          nhdsWithin_le_nhds
      · simpa using hs
    have hl : Tendsto (fun s : ℝ => s - j) (𝓝[≤] (i : ℝ)) (𝓝[≤] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
      · exact ((continuous_id.sub continuous_const).tendsto' _ _ (by simp [hj])).mono_left
          nhdsWithin_le_nhds
      · simp only [mem_Iic, hj, Nat.cast_add, Nat.cast_one] at hs ⊢
        linarith
    rw [EventuallyEq, ← nhdsLE_sup_nhdsGE, eventually_sup]
    constructor
    · filter_upwards [hl.eventually (hend j (by omega)),
        Icc_mem_nhdsLE (show (i : ℝ) - 1 < i by linarith)] with s hs hs'
      have := hval j (by omega) (s - j) (by
        simp only [hj, Nat.cast_add, Nat.cast_one, mem_Icc] at hs' ⊢
        constructor <;> linarith)
      rw [add_sub_cancel] at this
      rw [this, hs]
      simp only [hj, Nat.cast_add, Nat.cast_one, sub_sub]
    · filter_upwards [hr.eventually (hstart j (by omega)),
        Icc_mem_nhdsGE (show (i : ℝ) < i + 1 by linarith)] with s hs hs'
      have := hval i hi (s - i) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      rw [add_sub_cancel] at this
      rw [this, ← hs, hj]
  · -- otherwise near the time only one path is seen
    have hI : Icc (i : ℝ) (i + 1) ∈ 𝓝[Icc 0 (L : ℝ)] t := by
      have h1 : ∀ᶠ s in 𝓝[Icc 0 (L : ℝ)] t, (i : ℝ) ≤ s := by
        by_cases h0 : i = 0
        · filter_upwards [self_mem_nhdsWithin] with s hs
          simpa [h0] using hs.1
        · exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds
            (hit.lt_of_ne fun e => hjoint ⟨e.symm, Nat.pos_of_ne_zero h0⟩))
      have h2 : ∀ᶠ s in 𝓝[Icc 0 (L : ℝ)] t, s ≤ (i : ℝ) + 1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with e | hi'
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rw [show ((i : ℝ) + 1) = (L : ℝ) by rw [← e]; simp]
          exact hs.2
        · refine mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ?_)
          have : ⌊t⌋₊ = i := by simp only [i, n] at hi' ⊢; omega
          exact this ▸ Nat.lt_floor_add_one t
      exact h1.and h2
    have hm : MapsTo (fun s : ℝ => s - i) (Icc (i : ℝ) (i + 1)) (Icc 0 1) := fun s hs =>
      ⟨sub_nonneg.2 hs.1, by linarith [hs.2]⟩
    refine (((hc i hi _ (hm ⟨hit, hti⟩)).comp t (hsh i _ t) hm).congr (fun s hs => ?_)
      ?_).mono_of_mem_nhdsWithin hI
    · simpa using hval i hi _ (hm hs)
    · simpa using hval i hi _ (hm ⟨hit, hti⟩)

end Canon
