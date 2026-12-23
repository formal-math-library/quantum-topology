import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.StageForm
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ChainMap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The collapsed solutions at a newborn cup

Where the innermost of `k + 1` nested cups closes, the collapsed solution of the `k + 1` cups
passes into that of the `k` outer ones, on every right factor on which the chord of the new cup and
the sums of its two chords to each outer strand vanish. The difference across a gap of width `δ`
is smaller than `δ ^ (1 / 5)`.

## Main results

* `Canon.Kontsevich.ClosedBraid.collapse_mul_eq`: the limit at the closing cup.
* `Canon.Kontsevich.ClosedBraid.isLittleO_birth`: the size of the difference.
* `Canon.Kontsevich.ClosedBraid.isLittleO_birth_inverse`: the same for the inverse solutions, on a
  left factor.
-/

noncomputable section

open Set Filter Topology Asymptotics MulOpposite

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree
open IsInfinitesimalBraidFamily (merge merge_of_ne merge_isInfinitesimalBraidFamily merge_mem)

variable {n k M : ℕ} {ε : ℝ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The reflected level is crossed in the same points. -/
theorem stageConfig_neg (hk : k ≤ n) (ε t : ℝ) : stageConfig hk ε (-t) = stageConfig hk ε t := by
  funext a
  simp only [stageConfig, levelConfig, neg_sq]

/-- The innermost of `k + 1` cups is the pair in the middle. -/
def middle (k : ℕ) : Fin (2 * k + 1) := ⟨k, by omega⟩

/-- The places of the outer cups among those of one cup more. -/
def skipMiddle (k : ℕ) (a : Fin (2 * k)) : Fin (2 * k + 1 + 1) :=
  if (a : ℕ) < k then ⟨a, by omega⟩ else ⟨a + 2, by omega⟩

/-- The first collapse of nested cups. -/
theorem cupTreeChain_succ (k : ℕ) :
    cupTreeChain (k + 1) = k :: if k = 0 then [] else k :: cupTreeChain k := by
  cases k with
  | zero => rfl
  | succ k => simp [cupTreeChain_succ_succ]

/-- The value of an outer place after the collapse of the middle pair. -/
theorem predAbove_skipMiddle (a : Fin (2 * k)) :
    (middle k).predAbove (skipMiddle k a) = (middle k).succAbove a := by
  by_cases h : (a : ℕ) < k
  · simp [skipMiddle, middle, h, Fin.predAbove, Fin.succAbove, Fin.lt_def, Fin.ext_iff,
      show ¬k < (a : ℕ) by omega]
  · simp [skipMiddle, middle, h, Fin.predAbove, Fin.succAbove, Fin.lt_def, Fin.ext_iff,
      show k < (a : ℕ) + 2 by omega]

/-- Every place is in the middle pair or an outer one. -/
theorem exists_skipMiddle (x : Fin (2 * k + 1 + 1)) :
    x = (middle k).castSucc ∨ x = (middle k).succ ∨ ∃ a, skipMiddle k a = x := by
  rcases lt_trichotomy (x : ℕ) k with h | h | h
  · exact .inr (.inr ⟨⟨x, by omega⟩, by simp [skipMiddle, h]⟩)
  · exact .inl (Fin.ext (by simp [middle, h]))
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · exact .inr (.inl (Fin.ext (by simp [middle]; omega)))
    · refine .inr (.inr ⟨⟨x - 2, by omega⟩, ?_⟩)
      rw [skipMiddle, if_neg (show ¬((x : ℕ) - 2 < k) by omega)]
      exact Fin.ext (show (x : ℕ) - 2 + 2 = x by omega)

/-- The middle pair and the outer places among those of the stage. -/
theorem stagePlace_middle (hk : k < n) :
    stagePlace (k := k + 1) hk (middle k).castSucc = leftStrand ⟨k, hk⟩ ∧
      stagePlace (k := k + 1) hk (middle k).succ = rightStrand ⟨k, hk⟩ ∧
      ∀ a, stagePlace (k := k + 1) hk (skipMiddle k a) = stagePlace hk.le a := by
  refine ⟨?_, ?_, fun a => ?_⟩
  · simp [stagePlace, middle]
  · rw [stagePlace, dif_neg (show ¬(((middle k).succ : ℕ) < k + 1) by simp [middle])]
    exact congrArg _ (Fin.ext (show 2 * (k + 1) - 1 - (k + 1) = k by omega))
  · by_cases h : (a : ℕ) < k
    · simp [stagePlace, skipMiddle, h, show (a : ℕ) < k + 1 by omega]
    · simp only [stagePlace, skipMiddle, if_neg h]
      rw [dif_neg (show ¬((a : ℕ) + 2 < k + 1) by omega), dif_neg h]
      exact congrArg _ (Fin.ext (show 2 * (k + 1) - 1 - ((a : ℕ) + 2) = 2 * k - 1 - a by omega))

/-- The chord of a middle cluster with an outer place. -/
theorem merge_middle {B : Type*} [Ring B] {T : Fin (2 * k + 1 + 1) → Fin (2 * k + 1 + 1) → B}
    {a b : Fin (2 * k)} (hT : ∀ c, T c c = 0) :
    merge (middle k).predAbove T ((middle k).succAbove a) ((middle k).succAbove b) =
        T (skipMiddle k a) (skipMiddle k b) ∧
      merge (middle k).predAbove T (middle k) ((middle k).succAbove a) =
        T (middle k).castSucc (skipMiddle k a) + T (middle k).succ (skipMiddle k a) := by
  have hfib : ∀ c, (Finset.univ.filter fun x => (middle k).predAbove x = (middle k).succAbove c) =
      {skipMiddle k c} := fun c => by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ predAbove_skipMiddle c⟩
    rcases exists_skipMiddle x with rfl | rfl | ⟨d, rfl⟩
    · rw [predAbove_castSucc_pair] at h; exact absurd h.symm (Fin.succAbove_ne _ _)
    · rw [predAbove_succ_pair] at h; exact absurd h.symm (Fin.succAbove_ne _ _)
    · rw [predAbove_skipMiddle] at h; rw [Fin.succAbove_right_injective h]
  have hmid : (Finset.univ.filter fun x => (middle k).predAbove x = middle k) =
      {(middle k).castSucc, (middle k).succ} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h.elim (fun h => h ▸ predAbove_castSucc_pair _)
      fun h => h ▸ predAbove_succ_pair _⟩
    rcases exists_skipMiddle x with rfl | rfl | ⟨d, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
    · rw [predAbove_skipMiddle] at h; exact absurd h (Fin.succAbove_ne _ _)
  constructor
  · rcases eq_or_ne a b with rfl | hab
    · simp [merge, hT]
    rw [merge_of_ne _ _ fun h => hab (Fin.succAbove_right_injective h), hfib, hfib,
      Finset.sum_singleton, Finset.sum_singleton]
  · rw [merge_of_ne _ _ (Fin.succAbove_ne _ _).symm, hfib, hmid,
      Finset.sum_pair (Fin.castSucc_lt_succ (i := middle k)).ne, Finset.sum_singleton,
      Finset.sum_singleton]

variable [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] {I : Submodule ℂ 𝔸}
  {T : Fin (n + n) → Fin (n + n) → 𝔸} {E : 𝔸}

/-- On the right factor the limit of the collapse of the newborn cup is the solution of the outer
cups, and the chord of the cup kills it. -/
theorem collapse_mul_eq (hk : k < n) (hM : IsNilpotentSpace I M)
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I)
    {G : (Fin (2 * (k + 1)) → ℝ) → 𝔸} {G₀ : (Fin (2 * k) → ℝ) → 𝔸}
    (hG : IsCollapseChain (fun a b => T (stagePlace hk a) (stagePlace hk b)) G
      (cupTreeChain (k + 1)))
    (hG₀ : IsCollapseChain (fun a b => T (stagePlace hk.le a) (stagePlace hk.le b)) G₀
      (cupTreeChain k))
    (hkill : ∀ u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
        T (stagePlace hk.le p.1) (stagePlace hk.le p.2)),
      T (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) * u * E = 0 ∧
        ∀ a, (T (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
          T (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) * u * E = 0) :
    ∃ G' : (Fin (2 * k + 1) → ℝ) → 𝔸,
      IsCollapse (middle k) (fun a b => T (stagePlace hk a) (stagePlace hk b)) G G' ∧
      ∀ p ∈ orderedConfigs (2 * k + 1),
        G' p * E = G₀ (fun a => p ((middle k).succAbove a)) * E ∧
        T (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) * (G' p * E) = 0 := by
  set T₁ : Fin (2 * k + 1 + 1) → Fin (2 * k + 1 + 1) → 𝔸 :=
    fun a b => T (stagePlace hk a) (stagePlace hk b) with hT₁_def
  obtain ⟨hL, hR, hP⟩ := stagePlace_middle hk
  have hT₁ : IsInfinitesimalBraidFamily T₁ :=
    isInfinitesimalBraidFamily_comp hT (stagePlace_injective hk)
  rw [cupTreeChain_succ] at hG
  obtain ⟨G', -, hc, hG'⟩ := IsCollapseChain.uncons (i := middle k) (T := T₁) hG
  refine ⟨G', hc, fun p hp => ?_⟩
  have hfull : IsFullChain (2 * k) (cupTreeChain k) := two_mul k ▸ isFullChain_cupTreeChain k
  have hps : (fun a => p ((middle k).succAbove a)) ∈ orderedConfigs (2 * k) := fun a b hab =>
    hp ((Fin.strictMono_succAbove _) hab)
  have hEq : G' p * E = G₀ (fun a => p ((middle k).succAbove a)) * E := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [if_pos rfl] at hG'
      cases hG' with
      | base _ _ _ h =>
        cases hG₀ with
        | base _ _ _ h₀ => rw [h p hp, h₀ _ hps]
    · rw [if_neg hk0.ne'] at hG'
      obtain ⟨d, hd⟩ : ∃ d : Fin (2 * k), d.castSucc = middle k :=
        ⟨⟨k, by omega⟩, rfl⟩
      have hdv : (d : ℕ) = k := congrArg Fin.val hd
      refine (IsCollapseChain.mul_eq_of_invisible hM (j := d)
        (merge_isInfinitesimalBraidFamily hT₁ _) (merge_mem (fun a b => hmem _ _) _) hfull
        (by rw [hdv]; exact hG') (G₀ := G₀) ?_ E (fun u hu b => ?_) hp).trans (by rw [hd])
      · convert hG₀ using 1
        funext a b
        rw [hd, (merge_middle hT₁.diag).1]
        simp only [hT₁_def, hP]
      · have hu' : u ∈ Algebra.adjoin ℂ (range fun q : Fin (2 * k) × Fin (2 * k) =>
            T (stagePlace hk.le q.1) (stagePlace hk.le q.2)) := by
          convert hu using 4 with q
          rw [hd, (merge_middle hT₁.diag).1]
          simp only [hT₁_def, hP]
        rw [hd]
        by_cases hb : b = middle k
        · simp [hb, merge]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [(merge_middle (b := a) hT₁.diag).2]
        simp only [hT₁_def, hL, hR, hP]
        exact (hkill u hu').2 a
  refine ⟨hEq, ?_⟩
  rw [hEq, ← mul_assoc]
  exact (hkill _ (hG₀.mem_subalgebra hM
    (isInfinitesimalBraidFamily_comp hT (stagePlace_injective hk.le)) (fun a b => hmem _ _)
    (B := Algebra.adjoin ℂ (range fun q : Fin (2 * k) × Fin (2 * k) =>
      T (stagePlace hk.le q.1) (stagePlace hk.le q.2)))
    (fun a b => Algebra.subset_adjoin ⟨(a, b), rfl⟩) hfull hps)).1

omit [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] in
/-- A power of the logarithm is smaller than the inverse twentieth root. -/
theorem exists_log_pow_le (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      (1 + |Real.log t|) ^ M ≤ C * t ^ (-(1 / 20) : ℝ) := by
  refine ⟨10 ^ M * (1 + 2 * M : ℝ) ^ M, by positivity, fun t ht ht1 => ?_⟩
  have hs : 0 < t ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos ht _
  have h := one_add_abs_log_pow_le M hs (Real.rpow_le_one ht.le ht1 (by norm_num))
  rw [Real.log_rpow ht, ← Real.rpow_mul ht.le, abs_mul, abs_of_nonneg
      (by norm_num : (0:ℝ) ≤ 1 / 10),
    show (1 / 10 : ℝ) * (-(1 / 2)) = -(1 / 20) by norm_num] at h
  calc (1 + |Real.log t|) ^ M ≤ (10 * (1 + 1 / 10 * |Real.log t|)) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg (Real.log t)]) M
    _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left h (by positivity)

omit [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] in
/-- The outer cups with a place at the centre are ordered. -/
theorem insertNth_zero_mem_orderedConfigs (hε : 0 < ε) (hk : k ≤ n) {t : ℝ}
    (ht : ∀ q : Fin n, (q : ℕ) < k → |t| < radius ε q) :
    (middle k).insertNth 0 (stageConfig hk ε t) ∈ orderedConfigs (2 * k + 1) := by
  intro a b hab
  have hy0 : stageConfig hk ε t ∈ orderedConfigs (2 * k) := stageConfig_mem hε hk ht
  have hsign : ∀ c : Fin (2 * k),
      ((c : ℕ) < k → stageConfig hk ε t c < 0) ∧ (k ≤ (c : ℕ) → 0 < stageConfig hk ε t c) := by
    intro c
    simp only [stageConfig, stagePlace]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [dif_pos h]
      simp only [levelConfig, leftStrand, Fin.addCases_left, neg_lt_zero]
      exact Real.sqrt_pos.2 (sq_lt_stage ht _ h)
    · rw [dif_neg h.not_gt]
      simp only [levelConfig, rightStrand, Fin.addCases_right]
      exact Real.sqrt_pos.2 (sq_lt_stage ht _ (show 2 * k - 1 - (c : ℕ) < k by omega))
  have hcmp : ∀ c : Fin (2 * k), ((middle k).succAbove c < middle k ↔ (c : ℕ) < k) := fun c => by
    by_cases h : (c : ℕ) < k
    · simp [middle, Fin.succAbove, Fin.lt_def, h]
    · simp [middle, Fin.succAbove, Fin.lt_def, h]; omega
  rcases Fin.eq_self_or_eq_succAbove (middle k) a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove (middle k) b with rfl | ⟨b, rfl⟩
  · exact absurd hab (lt_irrefl _)
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact (hsign b).2 (not_lt.1 fun h => absurd ((hcmp b).2 h) hab.not_gt)
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact (hsign a).1 ((hcmp a).1 hab)
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact hy0 ((Fin.strictMono_succAbove _).lt_iff_lt.1 hab)

omit [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] in
/-- The crossing points of `k + 1` cups split the centre among those of the `k` outer ones. -/
theorem stageConfig_eq_splitPair (hk : k < n) (t : ℝ) :
    stageConfig (k := k + 1) hk ε t = splitPair (middle k)
      ((middle k).insertNth 0 (stageConfig hk.le ε t))
      (2 * √(radius ε ⟨k, hk⟩ ^ 2 - t ^ 2)) := by
  obtain ⟨hL, hR, hP⟩ := stagePlace_middle hk
  have hzero : ∀ a, splitDir (middle k) (skipMiddle k a) = 0 := fun a => by
    have h₁ : skipMiddle k a ≠ (middle k).castSucc := fun h => by
      have h' := congrArg Fin.val h
      simp only [skipMiddle, middle, Fin.val_castSucc] at h'
      by_cases ha : (a : ℕ) < k
      · simp only [ha, if_true] at h'; omega
      · simp only [ha, if_false] at h'; omega
    have h₂ : skipMiddle k a ≠ (middle k).succ := fun h => by
      have h' := congrArg Fin.val h
      simp only [skipMiddle, middle, Fin.val_succ] at h'
      by_cases ha : (a : ℕ) < k
      · simp only [ha, if_true] at h'; omega
      · simp only [ha, if_false] at h'; omega
    simp [splitDir, h₁, h₂]
  funext x
  simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rcases exists_skipMiddle x with rfl | rfl | ⟨a, rfl⟩
  · rw [predAbove_castSucc_pair, Fin.insertNth_apply_same, splitDir_castSucc, stageConfig, hL,
      levelConfig, leftStrand, Fin.addCases_left]
    ring
  · rw [predAbove_succ_pair, Fin.insertNth_apply_same, splitDir_succ, stageConfig, hR,
      levelConfig, rightStrand, Fin.addCases_right]
    ring
  · rw [predAbove_skipMiddle, Fin.insertNth_apply_succAbove, hzero, stageConfig, hP]
    simp [stageConfig]

/-- Across a gap of width `δ` at the closing innermost cup the collapsed solutions differ on the
right factor by less than `δ ^ (1 / 5)`. -/
theorem isLittleO_birth (hε : 0 < ε) (hk : k < n) (hM : IsNilpotentSpace I M)
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I)
    {G : (Fin (2 * (k + 1)) → ℝ) → 𝔸} {G₀ : (Fin (2 * k) → ℝ) → 𝔸}
    (hG : IsCollapseChain (fun a b => T (stagePlace hk a) (stagePlace hk b)) G
      (cupTreeChain (k + 1)))
    (hG₀ : IsCollapseChain (fun a b => T (stagePlace hk.le a) (stagePlace hk.le b)) G₀
      (cupTreeChain k))
    (hkill : ∀ u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
        T (stagePlace hk.le p.1) (stagePlace hk.le p.2)),
      T (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) * u * E = 0 ∧
        ∀ a, (T (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
          T (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) * u * E = 0) :
    (fun δ => G (stageConfig hk ε (radius ε ⟨k, hk⟩ - δ)) * E -
        G₀ (stageConfig hk.le ε (radius ε ⟨k, hk⟩ + δ)) * E)
      =o[𝓝[>] 0] fun δ : ℝ => δ ^ (1 / 5 : ℝ) := by
  set q₀ : Fin n := ⟨k, hk⟩
  set r := radius ε q₀
  have hr : 0 < r := radius_pos ε q₀
  set T₁ : Fin (2 * k + 1 + 1) → Fin (2 * k + 1 + 1) → 𝔸 :=
    fun a b => T (stagePlace hk a) (stagePlace hk b)
  have hT₁ : IsInfinitesimalBraidFamily T₁ :=
    isInfinitesimalBraidFamily_comp hT (stagePlace_injective hk)
  have hI₁ : ∀ a b, T₁ a b ∈ I := fun a b => hmem _ _
  have hGsol : IsJointSolutionOn (configForm T₁) G (orderedConfigs (2 * k + 1 + 1)) :=
    hG.isJointSolutionOn
  obtain ⟨hL, hR, hP⟩ := stagePlace_middle hk
  obtain ⟨G', hc, hlim⟩ := collapse_mul_eq hk hM hT hmem hG hG₀ hkill
  set y : ℝ → Fin (2 * k) → ℝ := stageConfig hk.le ε
  have hout : ∀ q : Fin n, (q : ℕ) < k → |r| < radius ε q := fun q hq => by
    rw [abs_of_pos hr]; exact radius_strictAnti hε (Fin.lt_def.2 hq)
  have hy : DifferentiableAt ℝ y r := differentiableAt_stageConfig hk.le hout
  -- the centres and distances of the newborn pair
  set P : ℝ → Fin (2 * k + 1) → ℝ := fun t => (middle k).insertNth 0 (y t)
  set p : ℝ → Fin (2 * k + 1) → ℝ := fun δ => P (r - δ)
  set w : ℝ → ℝ := fun δ => 2 * √(r ^ 2 - (r - δ) ^ 2)
  have hpc : ContinuousAt p 0 := by
    have h₁ : ContinuousAt (fun δ : ℝ => y (r - δ)) 0 :=
      ContinuousAt.comp (g := y) (f := fun δ : ℝ => r - δ) (by simpa using hy.continuousAt)
        (continuousAt_const.sub continuousAt_id)
    exact ((continuous_const.finInsertNth (middle k) continuous_id).continuousAt).comp h₁
  have hp0 : p 0 ∈ orderedConfigs (2 * k + 1) := by
    simpa [p, P, y] using insertNth_zero_mem_orderedConfigs hε hk.le hout
  have hsplit : ∀ δ, stageConfig hk ε (r - δ) = splitPair (middle k) (p δ) (w δ) := fun δ =>
    stageConfig_eq_splitPair hk (r - δ)
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt w 0 := by fun_prop
    simpa [w] using this.tendsto.mono_left nhdsWithin_le_nhds
  have hwpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < r ∧ 0 < w δ := by
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    exact ⟨hδ.1, hδ.2, mul_pos two_pos (Real.sqrt_pos.2 (by nlinarith [hδ.1, hδ.2]))⟩
  have hwle : ∀ᶠ δ in 𝓝[>] (0 : ℝ), w δ ≤ 2 * √(2 * r) * δ ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : (0 : ℝ) < δ := hδ
    rw [← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul (by positivity) δ]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) two_pos.le
  -- the bound of the regular part near the collision
  have hev : ∀ᶠ x : (Fin (2 * k + 1) → ℝ) × ℝ in 𝓝 (p 0, 0),
      splitPair (middle k) x.1 x.2 ∈ clusterDomain (middle k).predAbove ∧
      ‖pairRegular (middle k) T₁ x.1 x.2‖ ≤ ‖pairRegular (middle k) T₁ (p 0) 0‖ + 1 :=
    (eventually_splitPair_mem (middle k) hp0).and
      (((continuousOn_crossForm (T := T₁) _).comp (continuous_splitPair (middle k)).continuousOn
        fun x (hx : x ∈ {x : (Fin (2 * k + 1) → ℝ) × ℝ |
          splitPair (middle k) x.1 x.2 ∈ clusterDomain (middle k).predAbove}) =>
              hx).norm.continuousAt
        (eventually_splitPair_mem (middle k) hp0) |>.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨K, hK0, hK⟩ := IsCollapse.exists_norm_sub_le (middle k) hM hT₁ hI₁
    (‖pairRegular (middle k) T₁ (p 0) 0‖ + 1)
  have hp' : Tendsto p (𝓝[>] 0) (𝓝 (p 0)) := hpc.tendsto.mono_left nhdsWithin_le_nhds
  have hG₀at : DifferentiableAt ℝ (fun t => G₀ (y t) * E) r :=
    (((hG₀.isJointSolutionOn _ (stageConfig_mem hε hk.le hout)).differentiableAt).comp r
        hy).mul_const E
  have hGbd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖G₀ (y (r - δ)) * E‖ ≤ ‖G₀ (y r) * E‖ + 1 := by
    have hc' : ContinuousAt (fun δ : ℝ => ‖G₀ (y (r - δ)) * E‖) 0 :=
      (ContinuousAt.comp (g := fun t => G₀ (y t) * E) (f := fun δ : ℝ => r - δ)
        (by simpa using hG₀at.continuousAt) (continuousAt_const.sub continuousAt_id)).norm
    exact (hc'.eventually (eventually_le_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  -- the two parts of the difference
  obtain ⟨Cl, hCl, hlog⟩ := exists_log_pow_le M
  set S := ∑ j ∈ Finset.range (M + 1), ‖pairChord (middle k) T₁ ^ j‖
  set B := S * Cl * K * (‖G₀ (y r) * E‖ + 1)
  have h1 : (fun δ => G (stageConfig hk ε (r - δ)) * E - G₀ (y (r - δ)) * E) =O[𝓝[>] 0]
      fun δ : ℝ => δ ^ (9 / 40 : ℝ) := by
    refine IsBigO.of_bound (B * (2 * √(2 * r)) ^ (9 / 20 : ℝ)) ?_
    filter_upwards [hwpos, hwle, hw0 (Iio_mem_nhds (lt_min hη one_pos)),
      hp' (Metric.ball_mem_nhds _ hη), hp' (isOpen_orderedConfigs.mem_nhds hp0), hGbd]
      with δ hδw hwδ hwη hball' hord hG₀δ
    obtain ⟨hδ, -, hw⟩ := hδw
    have hwη : w δ < min η 1 := hwη
    have hin : ∀ u ∈ Ioc 0 (w δ), dist (p δ, u) (p 0, (0 : ℝ)) < η := fun u hu => by
      rw [Prod.dist_eq]
      refine max_lt hball' ?_
      simp [abs_of_pos hu.1, (hu.2.trans_lt hwη).trans_le (min_le_left _ _)]
    obtain ⟨ρ, hρ, e⟩ := hK G G' hGsol hc (p δ) hord (w δ) hw (hwη.le.trans (min_le_right _ _))
      (hball (hin _ (right_mem_Ioc.2 hw))).1 fun u hu => (hball (hin u hu)).2
    obtain ⟨hpE, hpC⟩ := hlim (p δ) hord
    have hpy : (fun a => p δ ((middle k).succAbove a)) = y (r - δ) := by
      funext a; simp [p, P]
    have hC : pairChord (middle k) T₁ * (G' (p δ) * E) = 0 := by
      simp only [pairChord, T₁, hL, hR]; exact hpC
    have hfix : logExp (pairChord (middle k) T₁) (w δ) * (G' (p δ) * E) = G' (p δ) * E := by
      have hpow : ∀ j : ℕ, pairChord (middle k) T₁ ^ (j + 1) * (G' (p δ) * E) = 0 := fun j => by
        rw [pow_succ, mul_assoc, hC, mul_zero]
      rw [logExp, hM.exp_smul_eq_sum (hI₁ _ _), Finset.sum_range_succ', add_mul, Finset.sum_mul,
        Finset.sum_eq_zero fun j _ => by rw [smul_mul_assoc, hpow, smul_zero], zero_add]
      simp
    have hG1 : G (splitPair (middle k) (p δ) (w δ)) =
        logExp (pairChord (middle k) T₁) (w δ) * ((1 + ρ) * G' (p δ)) := by
      rw [← e, ← mul_assoc, logExp_mul_neg, one_mul]
    rw [hsplit, hG1, ← hpy, ← hpE, mul_assoc, mul_assoc, add_mul, one_mul, mul_add, hfix,
      add_sub_cancel_left, hpE, hpy]
    have hlw : ‖logExp (pairChord (middle k) T₁) (w δ)‖ ≤ S * (Cl * w δ ^ (-(1 / 20) : ℝ)) := by
      refine (hM.norm_exp_smul_le (hI₁ _ _) _).trans (mul_le_mul_of_nonneg_left ?_
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      simpa using hlog (w δ) hw (hwη.le.trans (min_le_right _ _))
    calc ‖logExp (pairChord (middle k) T₁) (w δ) * (ρ * (G₀ (y (r - δ)) * E))‖
        ≤ S * (Cl * w δ ^ (-(1 / 20) : ℝ)) * (K * √(w δ) * (‖G₀ (y r) * E‖ + 1)) :=
          norm_mul_le_of_le hlw (norm_mul_le_of_le hρ hG₀δ)
      _ = B * w δ ^ (9 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (9 / 20 : ℝ) = -(1 / 20) + 1 / 2 by norm_num,
            Real.rpow_add hw]
          ring
      _ ≤ B * ((2 * √(2 * r)) ^ (9 / 20 : ℝ) * δ ^ (9 / 40 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Real.rpow_le_rpow hw.le hwδ (by norm_num)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
          norm_num
      _ = _ := by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
          ring
  have h2 : ∀ s : ℝ, (fun δ => G₀ (y (r + s * δ)) * E - G₀ (y r) * E) =O[𝓝[>] 0]
      fun δ : ℝ => δ := by
    intro s
    have hd : DifferentiableAt ℝ (fun δ : ℝ => G₀ (y (r + s * δ)) * E) 0 :=
      DifferentiableAt.comp (g := fun t => G₀ (y t) * E) (f := fun δ : ℝ => r + s * δ) 0
        (by simpa using hG₀at) (by fun_prop)
    simpa using hd.hasFDerivAt.isBigO_sub.mono nhdsWithin_le_nhds
  have hsmall : ∀ a : ℝ, 1 / 5 < a → (fun δ : ℝ => δ ^ a) =o[𝓝[>] 0] fun δ => δ ^ (1 / 5 : ℝ) :=
    fun a ha => by
      refine (isLittleO_iff_tendsto' (eventually_of_mem self_mem_nhdsWithin fun δ hδ h =>
        absurd h (Real.rpow_pos_of_pos hδ _).ne')).2 ?_
      refine Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun δ hδ =>
        (Real.rpow_sub hδ a _)) ?_
      have := ((Real.continuousAt_rpow_const 0 (a - 1 / 5)
          (Or.inr (by linarith))).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by linarith)] at this
  have hlin : (fun δ : ℝ => δ) =o[𝓝[>] 0] fun δ => δ ^ (1 / 5 : ℝ) := by
    simpa using hsmall 1 (by norm_num)
  refine ((h1.trans_isLittleO (hsmall _ (by norm_num))).add
    (((h2 (-1)).sub (h2 1)).trans_isLittleO hlin)).congr_left fun δ => ?_
  simp [y, sub_eq_add_neg]

/-- A collapsed solution has as inverse the collapsed solution of the negated family in the
opposite algebra. -/
theorem inverse_eq_unop {N : ℕ} {U : Fin N → Fin N → 𝔸} {G : (Fin N → ℝ) → 𝔸}
    {H : (Fin N → ℝ) → 𝔸ᵐᵒᵖ} {l : List ℕ} (hG : IsCollapseChain U G l)
    (hH : IsCollapseChain (fun a b => op (-U a b)) H l) {x : Fin N → ℝ}
    (hx : x ∈ orderedConfigs N) :
    Ring.inverse (G x) = unop (H x) ∧ Ring.inverse (G x) * G x = 1 := by
  have h := hG.unop_mul_eq_one hH hx
  obtain ⟨c, hc⟩ : ∃ c, c * unop (H x) = 1 := by
    have hs : Function.Surjective (LinearMap.mulRight ℂ (unop (H x))) := by
      refine LinearMap.injective_iff_surjective.1 fun y z e => ?_
      have := congrArg (· * G x) e
      simpa [mul_assoc, h] using this
    exact hs 1
  have h' : G x * unop (H x) = 1 := by rwa [← left_inv_eq_right_inv hc h]
  have e : Ring.inverse (G x) = unop (H x) := Ring.inverse_unit ⟨G x, unop (H x), h', h⟩
  exact ⟨e, e.symm ▸ h⟩

/-- The negated family in the opposite algebra is an infinitesimal braid family. -/
theorem isInfinitesimalBraidFamily_op_neg {A : Type*} [Ring A] {N : ℕ} {U : Fin N → Fin N → A}
    (hU : IsInfinitesimalBraidFamily U) :
    IsInfinitesimalBraidFamily fun a b => op (-U a b) :=
  ⟨fun a b => by rw [hU.symm a b], fun a => by rw [hU.diag, neg_zero, op_zero],
    fun h₁ h₂ h₃ h₄ h₅ h₆ => ((hU.disjoint h₁ h₂ h₃ h₄ h₅ h₆).neg_left.neg_right).op,
    fun h₁ h₂ h₃ => by
      rw [← op_add, ← neg_add]
      exact ((hU.fourTerm h₁ h₂ h₃).neg_left.neg_right).op⟩

/-- Across a gap of width `δ` at the closing innermost cap the inverses of the collapsed solutions
differ on the left factor by less than `δ ^ (1 / 5)`. -/
theorem isLittleO_birth_inverse (hε : 0 < ε) (hk : k < n) (hM : IsNilpotentSpace I M)
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I)
    {G : (Fin (2 * (k + 1)) → ℝ) → 𝔸} {G₀ : (Fin (2 * k) → ℝ) → 𝔸}
    (hG : IsCollapseChain (fun a b => T (stagePlace hk a) (stagePlace hk b)) G
      (cupTreeChain (k + 1)))
    (hG₀ : IsCollapseChain (fun a b => T (stagePlace hk.le a) (stagePlace hk.le b)) G₀
      (cupTreeChain k))
    (hkill : ∀ u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
        T (stagePlace hk.le p.1) (stagePlace hk.le p.2)),
      E * u * T (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) = 0 ∧
        ∀ a, E * u * (T (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
          T (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) = 0) :
    (fun δ => E * Ring.inverse (G (stageConfig hk ε (radius ε ⟨k, hk⟩ - δ))) -
        E * Ring.inverse (G₀ (stageConfig hk.le ε (radius ε ⟨k, hk⟩ + δ))))
      =o[𝓝[>] 0] fun δ : ℝ => δ ^ (1 / 5 : ℝ) := by
  have : FiniteDimensional ℂ 𝔸ᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv ℂ)
  set J : Submodule ℂ 𝔸ᵐᵒᵖ := I.map (opLinearEquiv ℂ : 𝔸 ≃ₗ[ℂ] 𝔸ᵐᵒᵖ).toLinearMap
  have hJ : IsNilpotentSpace J M := by
    refine ⟨Submodule.mul_le.2 ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨y * x, hM.mul_mem hy hx, rfl⟩
    · rw [← Submodule.map_op_pow, hM.pow_eq_bot, Submodule.map_bot]
  set U : Fin (n + n) → Fin (n + n) → 𝔸ᵐᵒᵖ := fun a b => op (-T a b)
  have hU := isInfinitesimalBraidFamily_op_neg hT
  have hUJ : ∀ a b, U a b ∈ J := fun a b => ⟨-T a b, I.neg_mem (hmem a b), rfl⟩
  obtain ⟨H, hH⟩ := exists_isCollapseChain hJ (two_mul (k + 1) ▸ isFullChain_cupTreeChain (k + 1))
    (isInfinitesimalBraidFamily_comp hU (stagePlace_injective (k := k + 1) hk))
    (fun a b => hUJ _ _)
  obtain ⟨H₀, hH₀⟩ := exists_isCollapseChain hJ (two_mul k ▸ isFullChain_cupTreeChain k)
    (isInfinitesimalBraidFamily_comp hU (stagePlace_injective hk.le)) (fun a b => hUJ _ _)
  have hkill' : ∀ u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
      U (stagePlace hk.le p.1) (stagePlace hk.le p.2)),
      U (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) * u * op E = 0 ∧
        ∀ a, (U (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
          U (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) * u * op E = 0 := by
    intro u hu
    have hu' : unop u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
        T (stagePlace hk.le p.1) (stagePlace hk.le p.2)) := by
      induction hu using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨p, rfl⟩ := hx
        exact Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨p, rfl⟩)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hy hx
    obtain ⟨h₁, h₂⟩ := hkill _ hu'
    refine ⟨unop_injective ?_, fun a => unop_injective ?_⟩
    · simp [U, ← mul_assoc, h₁]
    · have := h₂ a
      simp only [U, ← op_add, MulOpposite.unop_mul, unop_op, unop_zero, ← neg_add, mul_neg,
        ← mul_assoc, this, neg_zero]
  have hb := isLittleO_birth (E := op E) hε hk hJ hU hUJ hH hH₀ hkill'
  refine hb.norm_left.congr' ?_ EventuallyEq.rfl |>.of_norm_left
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q : Fin n, (q : ℕ) < k →
      |radius ε ⟨k, hk⟩ + δ| < radius ε q := eventually_all.2 fun q => eventually_imp_distrib_left.2
    fun hq => ((continuous_const.add continuous_id).abs.continuousAt.eventually_lt
        continuousAt_const
      (by simpa [abs_of_pos (radius_pos ε ⟨k, hk⟩)] using
        radius_strictAnti hε (show q < ⟨k, hk⟩ from hq))).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (radius_pos ε ⟨k, hk⟩), hev] with δ hδ hout
  have hlt : ∀ q : Fin n, (q : ℕ) < k + 1 → |radius ε ⟨k, hk⟩ - δ| < radius ε q := fun q hq => by
    rw [abs_of_pos (sub_pos.2 hδ.2)]
    have : radius ε ⟨k, hk⟩ ≤ radius ε q := (radius_strictAnti hε).antitone (Fin.le_def.2 (by
      simp only; omega))
    linarith [hδ.1]
  rw [(inverse_eq_unop hG hH (stageConfig_mem hε hk hlt)).1,
      (inverse_eq_unop hG₀ hH₀ (stageConfig_mem hε hk.le hout)).1,
      ← norm_op (E * unop _ - E * unop _)]
  simp

end Canon.Kontsevich.ClosedBraid
