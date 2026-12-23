/-
The inverse of the top block of the transport matrix, in the auxiliary torus.
-/
import Canon.Lemmas.QuantumTrace.SLn.TriangleLattice
import Mathlib.Data.Matrix.Mul

/-!
# The inverse of the top block of the transport matrix

In the auxiliary torus the top block of the transport matrix is a product of lower triangular
staircase matrices, one for each strip.  The inverse of such a staircase has one signed monomial
in each entry below the diagonal, a segment of consecutive chips with alternating signs, so the
inverse of the product is a sum over chains of segments
(`SLnTriangle.topInverse_eq_sum`).  A row of the bottom block is the monomial of its entering
step times a row of this inverse times the top block (`SLnTriangle.bottom_row_eq`).
-/

open Finset

namespace SLnTriangle

/-- A segment from the position `s` on the line `m + 1` back to the position `r` on the line
`m`. -/
def IsSegment (n m s r : ℕ) : Prop := r ≤ s ∧ s < n ∧ (r = s ∨ n ≤ r + m + 1)

instance (n m s r : ℕ) : Decidable (IsSegment n m s r) := by
  unfold IsSegment
  infer_instance

/-- The chips of a segment, with alternating signs. -/
def segmentChips (n m s r m' t : ℕ) : ℤ :=
  if m' = m ∧ n ≤ r + m + 1 ∧ 2 * (r + m + 1 - n) ≤ t ∧ t ≤ 2 * (s + m + 1 - n) then
    if t % 2 = 0 then -1 else 1
  else 0

/-- The weight of a segment. -/
def segmentVec (n m s r : ℕ) : Exponent := (segmentChips n m s r, -rowVec n (m + 1) s, 0)

/-- A segment of one position has the opposite weight of the step staying there. -/
theorem segmentVec_self {n m s : ℕ} (hs : s < n) : segmentVec n m s s = -stepVec n m s s := by
  ext a b
  · simp only [segmentVec, segmentChips, stepVec, chipVec, lineState, Prod.fst_neg, Pi.neg_apply]
    split_ifs <;> omega
  · simp [segmentVec, stepVec]
  · simp [segmentVec, stepVec]

/-- Shifting the right end of a segment trades one step weight for another. -/
theorem segmentVec_recurrence_right {n m s r : ℕ} (hr : r < s) (hs : s < n)
    (hb : n ≤ r + m + 1) :
    segmentVec n m s r + stepVec n m r r = segmentVec n m s (r + 1) + stepVec n m (r + 1) r := by
  ext a b
  · simp only [segmentVec, segmentChips, stepVec, chipVec, lineState, Prod.fst_add, Pi.add_apply]
    split_ifs <;> omega
  · simp [segmentVec, stepVec]
  · simp [segmentVec, stepVec]

/-- Shifting the left end of a segment trades one step weight for another. -/
theorem segmentVec_recurrence_left {n m s r : ℕ} (hr : r < s) (hs : s < n)
    (hb : n ≤ r + m + 1) :
    stepVec n m s s + segmentVec n m s r =
      stepVec n m s (s - 1) + segmentVec n m (s - 1) r := by
  ext a b
  · simp only [segmentVec, segmentChips, stepVec, chipVec, lineState, Prod.fst_add, Pi.add_apply]
    split_ifs <;> omega
  · simp only [segmentVec, stepVec, rowVec, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.neg_apply]
    ring
  · simp [segmentVec, stepVec]

/-- The pairing with a single chip. -/
theorem chipPairing_single_right (m k : ℕ) (a : ℕ → ℤ) (hk : k ≤ 2 * m + 1) :
    chipPairing m a (fun t => if t = k then 1 else 0) =
      (if 1 ≤ k then a (k - 1) else 0) - (if k ≤ 2 * m then a (k + 1) else 0) := by
  rw [chipPairing, sum_sub_distrib]
  congr 1
  · rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · rw [sum_eq_single (k - 1)]
      · simp [show k - 1 + 1 = k by omega, show 1 ≤ k from h]
      · intro t _ ht
        simp [show t + 1 ≠ k by omega]
      · intro ht
        rw [mem_range] at ht
        omega
  · by_cases h : k ≤ 2 * m
    · rw [sum_eq_single k]
      · simp [h]
      · intro t _ ht
        simp [ht]
      · intro ht
        rw [mem_range] at ht
        omega
    · rw [if_neg h]
      refine sum_eq_zero fun t ht => ?_
      rw [mem_range] at ht
      simp [show t ≠ k by omega]

/-- The chips of a step `c → c` or `c + 1 → c` in the interior of the strip. -/
theorem chipVec_eq_single {n m c d : ℕ} (hc : c < n) (hb : n ≤ c + m + 1)
    (hd : d = c ∨ d = c + 1) :
    chipVec n m d c m = fun t => if t = 2 * (c + m + 1 - n) + (d - c) then 1 else 0 := by
  funext t
  rcases hd with rfl | rfl <;> simp only [chipVec, lineState, true_and] <;> split_ifs <;> omega

/-- The form of a segment and a step is the pairing of their chips. -/
theorem chipForm_segment_step {n m : ℕ} (hm : m < n) (s r c d : ℕ) :
    chipForm n (segmentVec n m s r) (stepVec n m d c) =
      chipPairing m (segmentChips n m s r m) (chipVec n m d c m) := by
  rw [chipForm_apply, sum_eq_single m]
  · rfl
  · intro k _ hk
    simp [chipPairing, segmentVec, stepVec, segmentChips, chipVec, hk]
  · intro hk
    exact absurd (mem_range.2 hm) hk

section Aux

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ)

/-- Staying at a position is a step. -/
theorem isStep_self {m c : ℕ} (h : c < n) : IsStep n m c c := Or.inl ⟨rfl, h⟩

/-- Moving down by one at an admissible position is a step. -/
theorem isStep_pred {m d c : ℕ} (h : c + 1 = d) (h1 : n ≤ d + m) (h2 : d + m < 2 * n) :
    IsStep n m d c := Or.inr ⟨h, h1, h2⟩

/-- The top block of a staircase matrix. -/
noncomputable def topStep (m : ℕ) : Matrix (Fin n) (Fin n) (Skein.QuantumTorus R u (chipForm n)) :=
  Matrix.of fun c c' => if IsStep n m c c' then e u (chipForm n) (stepVec n m c c') else 0

/-- The inverse of the top block of a staircase matrix. -/
noncomputable def segmentMatrix (m : ℕ) :
    Matrix (Fin n) (Fin n) (Skein.QuantumTorus R u (chipForm n)) :=
  Matrix.of fun s r => if IsSegment n m s r then
    ((-(u : R) ^ 2) ^ ((s : ℕ) - r)) • e u (chipForm n) (segmentVec n m s r) else 0

/-- A segment followed by the steps back is the identity. -/
theorem segmentMatrix_mul_topStep {m : ℕ} (hm : m < n) :
    segmentMatrix (R := R) u n m * topStep u n m = 1 := by
  ext s c
  rw [Matrix.mul_apply]
  simp only [segmentMatrix, topStep, Matrix.of_apply]
  have hzero : ∀ r : Fin n, r ≠ c → (r : ℕ) ≠ c + 1 →
      (if IsSegment n m s r then ((-(u : R) ^ 2) ^ ((s : ℕ) - r)) •
          e u (chipForm n) (segmentVec n m s r) else 0) *
        (if IsStep n m r c then e u (chipForm n) (stepVec n m r c) else 0) = 0 := by
    intro r h1 h2
    rw [if_neg (c := IsStep n m r c), mul_zero]
    rintro (⟨h, -⟩ | ⟨h, -, -⟩)
    · exact h1 (Fin.ext h.symm)
    · exact h2 h.symm
  rcases eq_or_ne s c with rfl | hsc
  · rw [Fintype.sum_eq_single s]
    · rw [if_pos ⟨le_rfl, s.2, Or.inl rfl⟩, if_pos (isStep_self n s.2), Nat.sub_self, pow_zero,
        one_smul, segmentVec_self s.2, e_neg_mul_e, Matrix.one_apply_eq]
      have h0 : chipForm n (stepVec n m s s) (stepVec n m s s) = 0 := by
        rw [chipForm_apply]
        exact sum_eq_zero fun k _ => sum_eq_zero fun t _ => by ring
      simp [h0]
    · intro r hr
      by_cases hr' : (r : ℕ) = s + 1
      · rw [if_neg (c := IsSegment n m s r), zero_mul]
        rintro ⟨h, -, -⟩
        omega
      · exact hzero r hr hr'
  · rw [Matrix.one_apply_ne hsc]
    by_cases hok : (c : ℕ) < s ∧ n ≤ (c : ℕ) + m + 1
    · obtain ⟨hcs, hb⟩ := hok
      have hc1 : (c : ℕ) + 1 < n := by omega
      rw [Fintype.sum_eq_add c ⟨c + 1, hc1⟩ (fun h => by simp [Fin.ext_iff] at h)]
      · rw [if_pos ⟨hcs.le, s.2, Or.inr hb⟩, if_pos (isStep_self n c.2),
          if_pos ⟨hcs, s.2, Or.inr (by simp; omega)⟩,
          if_pos (isStep_pred n rfl (by omega) (by omega))]
        simp only [smul_mul_assoc, e_mul_e]
        rw [segmentVec_recurrence_right hcs s.2 hb,
          show (s : ℕ) - c = ((s : ℕ) - (c + 1)) + 1 by omega]
        have hA : chipForm n (segmentVec n m s c) (stepVec n m c c) = -1 := by
          rw [chipForm_segment_step hm, chipVec_eq_single c.2 hb (Or.inl rfl),
            chipPairing_single_right _ _ _ (by omega)]
          simp only [segmentChips, true_and]
          split_ifs <;> omega
        have hB : chipForm n (segmentVec n m s ((c : ℕ) + 1))
            (stepVec n m ((c : ℕ) + 1) c) = 1 := by
          rw [chipForm_segment_step hm, chipVec_eq_single c.2 hb (Or.inr rfl),
            chipPairing_single_right _ _ _ (by omega)]
          simp only [segmentChips, true_and]
          split_ifs <;> omega
        rw [hA, hB, smul_smul, smul_smul, ← add_smul, zpow_neg, zpow_one]
        convert zero_smul R _
        rw [pow_succ]
        linear_combination (-(-(u : R) ^ 2) ^ ((s : ℕ) - (c + 1)) * (u : R)) * Units.mul_inv u
      · rintro r ⟨h1, h2⟩
        exact hzero r h1 fun h => h2 (Fin.ext h)
    · refine sum_eq_zero fun r _ => ?_
      split_ifs with h1 h2
      · exfalso
        have hne : (s : ℕ) ≠ c := fun h => hsc (Fin.ext h)
        unfold IsSegment at h1
        unfold IsStep at h2
        omega
      · simp
      · simp
      · simp

/-- The steps followed by a segment back is the identity. -/
theorem topStep_mul_segmentMatrix {m : ℕ} (hm : m < n) :
    topStep (R := R) u n m * segmentMatrix u n m = 1 := by
  ext c s
  rw [Matrix.mul_apply]
  simp only [segmentMatrix, topStep, Matrix.of_apply]
  have hzero : ∀ r : Fin n, r ≠ c → (r : ℕ) + 1 ≠ c →
      (if IsStep n m c r then e u (chipForm n) (stepVec n m c r) else 0) *
        (if IsSegment n m r s then ((-(u : R) ^ 2) ^ ((r : ℕ) - s)) •
          e u (chipForm n) (segmentVec n m r s) else 0) = 0 := by
    intro r h1 h2
    rw [if_neg (c := IsStep n m c r), zero_mul]
    rintro (⟨h, -⟩ | ⟨h, -, -⟩)
    · exact h1 (Fin.ext h)
    · exact h2 h
  rcases eq_or_ne c s with rfl | hsc
  · rw [Fintype.sum_eq_single c]
    · rw [if_pos (isStep_self n c.2),
        if_pos (show IsSegment n m c c from ⟨le_rfl, c.2, Or.inl rfl⟩), Nat.sub_self, pow_zero,
        one_smul, segmentVec_self c.2, e_mul_e_neg, Matrix.one_apply_eq]
      have h0 : chipForm n (stepVec n m c c) (stepVec n m c c) = 0 := by
        rw [chipForm_apply]
        exact sum_eq_zero fun k _ => sum_eq_zero fun t _ => by ring
      simp [h0]
    · intro r hr
      by_cases hr' : (r : ℕ) + 1 = c
      · rw [if_neg (c := IsSegment n m r c), mul_zero]
        rintro ⟨h, -, -⟩
        omega
      · exact hzero r hr hr'
  · rw [Matrix.one_apply_ne hsc]
    by_cases hok : (s : ℕ) < c ∧ n ≤ (s : ℕ) + m + 1
    · obtain ⟨hsc', hb⟩ := hok
      have hc1 : (c : ℕ) - 1 < n := by omega
      rw [Fintype.sum_eq_add c ⟨(c : ℕ) - 1, hc1⟩ (fun h => by simp [Fin.ext_iff] at h; omega)]
      · rw [if_pos (isStep_self n c.2),
          if_pos (show IsSegment n m c s from ⟨hsc'.le, c.2, Or.inr hb⟩),
          if_pos (isStep_pred n (show (c : ℕ) - 1 + 1 = c by omega) (by omega) (by omega)),
          if_pos (show IsSegment n m ((c : ℕ) - 1) s from ⟨by omega, hc1, Or.inr hb⟩)]
        simp only [mul_smul_comm, e_mul_e]
        rw [segmentVec_recurrence_left hsc' c.2 hb,
          show (c : ℕ) - s = ((c : ℕ) - 1 - s) + 1 by omega]
        have hA : chipForm n (stepVec n m c c) (segmentVec n m c s) = -1 := by
          rw [chipForm_swap, chipForm_segment_step hm,
            chipVec_eq_single c.2 (by omega) (Or.inl rfl),
            chipPairing_single_right _ _ _ (by omega)]
          simp only [segmentChips, true_and]
          split_ifs <;> omega
        have hB : chipForm n (stepVec n m c ((c : ℕ) - 1))
            (segmentVec n m ((c : ℕ) - 1) s) = 1 := by
          rw [chipForm_swap, chipForm_segment_step hm,
            chipVec_eq_single hc1 (by omega) (Or.inr (by omega)),
            chipPairing_single_right _ _ _ (by omega)]
          simp only [segmentChips, true_and]
          split_ifs <;> omega
        rw [hA, hB, smul_smul, smul_smul, ← add_smul, zpow_neg, zpow_one]
        convert zero_smul R _
        rw [pow_succ]
        linear_combination (-(-(u : R) ^ 2) ^ ((c : ℕ) - 1 - s) * (u : R)) * Units.mul_inv u
      · rintro r ⟨h1, h2⟩
        exact hzero r h1 fun h => h2 (Fin.ext (by simp; omega))
    · refine sum_eq_zero fun r _ => ?_
      split_ifs with h1 h2
      · exfalso
        have hne : (c : ℕ) ≠ s := fun h => hsc (Fin.ext h)
        unfold IsSegment at h2
        unfold IsStep at h1
        omega
      · simp
      · simp
      · simp

/-- The top block of a partial product. -/
noncomputable def topBlock (M : ℕ) :
    Matrix (Fin n) (Fin n) (Skein.QuantumTorus R u (chipForm n)) :=
  Matrix.of fun I c => partialTransport u n M (Fin.castLE (by omega) I) (Fin.castLE (by omega) c)

/-- Chains of segments from the position `s` on the line `M` back to the source `I`. -/
def chains : ℕ → ℕ → ℕ → List (ℕ → ℕ)
  | 0, s, I => if s = I then [fun _ => I] else []
  | M + 1, s, I => ((List.range n).filter fun r => IsSegment n M s r).flatMap fun r =>
      (chains M r I).map fun q => Function.update q (M + 1) s

/-- The weight of a chain. -/
def chainWeight : ℕ → (ℕ → ℕ) → Exponent
  | 0, q => -startVec n (q 0)
  | M + 1, q => chainWeight M q + segmentVec n M (q (M + 1)) (q M)

/-- The inverse of the top block. -/
noncomputable def topInverse : ℕ → Matrix (Fin n) (Fin n) (Skein.QuantumTorus R u (chipForm n))
  | 0 => Matrix.diagonal fun I => e u (chipForm n) (-startVec n I)
  | M + 1 => segmentMatrix u n M * topInverse M

/-- A path stays below its start and leaves the straight descent only inside the range. -/
theorem position_le_of_mem_paths {M I c : ℕ} {p : ℕ → ℕ} (hp : p ∈ paths n M I c) :
    ∀ N, N ≤ M → p N ≤ I ∧ (I + 1 ≤ N + n → p N < n) ∧ (n + N ≤ I → p N + N = I) := by
  obtain ⟨h0, -, hs⟩ := eq_and_isStep_of_mem_paths n M I c p hp
  intro N
  induction N with
  | zero => intro _; omega
  | succ N ih =>
    intro hN
    have := ih (by omega)
    have := hs N (by omega)
    unfold IsStep at this
    omega

/-- The top block of a longer product adds one staircase on the right. -/
theorem topBlock_succ {M : ℕ} (hM : M < n) :
    topBlock (R := R) u n (M + 1) = topBlock u n M * topStep u n M := by
  ext I c
  rw [Matrix.mul_apply]
  simp only [topBlock, Matrix.of_apply, partialTransport]
  rw [← Equiv.sum_comp (finCongr (two_mul n).symm), Fin.sum_univ_add]
  have hz : ∀ i : Fin n, partialTransport (R := R) u n M (Fin.castLE (by omega) I)
      (finCongr (two_mul n).symm (Fin.natAdd n i)) = 0 := by
    intro i
    rw [partialTransport_eq_sum u n M hM.le]
    have hnil : paths n M (I : ℕ) (n + i) = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
      have h1 := (position_le_of_mem_paths n hp M le_rfl).1
      have h2 := (eq_and_isStep_of_mem_paths n M I (n + i) p hp).2.1
      omega
    simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castLE, hnil, List.map_nil,
      List.sum_nil]
  simp only [hz, zero_mul, sum_const_zero, add_zero]
  exact sum_congr rfl fun r _ => rfl

/-- A starting weight pairs trivially with every exponent. -/
theorem chipForm_startVec (I : ℕ) (v : Exponent) : chipForm n (startVec n I) v = 0 := by
  simp [chipForm_apply, chipPairing, startVec]

/-- The chain sum is a left inverse of the top block. -/
theorem topInverse_mul_topBlock : ∀ M, M ≤ n → topInverse (R := R) u n M * topBlock u n M = 1
  | 0, _ => by
    ext I c
    rw [topInverse, Matrix.diagonal_mul]
    simp only [topBlock, Matrix.of_apply, partialTransport]
    rcases eq_or_ne I c with rfl | h
    · rw [if_pos rfl, Fin.val_castLE, e_neg_mul_e, Matrix.one_apply_eq, chipForm_startVec]
      simp
    · rw [if_neg (fun h' => h (Fin.castLE_injective _ h')), mul_zero, Matrix.one_apply_ne h]
  | M + 1, hM => by
    rw [topInverse, topBlock_succ u n (by omega), Matrix.mul_assoc,
      ← Matrix.mul_assoc (topInverse u n M), topInverse_mul_topBlock M (by omega), Matrix.one_mul,
      segmentMatrix_mul_topStep u n (by omega)]

/-- The chain sum is a right inverse of the top block. -/
theorem topBlock_mul_topInverse : ∀ M, M ≤ n → topBlock (R := R) u n M * topInverse u n M = 1
  | 0, _ => by
    ext I c
    rw [topInverse, Matrix.mul_diagonal]
    simp only [topBlock, Matrix.of_apply, partialTransport]
    rcases eq_or_ne I c with rfl | h
    · rw [if_pos rfl, Fin.val_castLE, e_mul_e_neg, Matrix.one_apply_eq, chipForm_startVec]
      simp
    · rw [if_neg (fun h' => h (Fin.castLE_injective _ h')), zero_mul, Matrix.one_apply_ne h]
  | M + 1, hM => by
    rw [topInverse, topBlock_succ u n (by omega), Matrix.mul_assoc,
      ← Matrix.mul_assoc (topStep u n M), topStep_mul_segmentMatrix u n (by omega),
      Matrix.one_mul, topBlock_mul_topInverse M (by omega)]

/-- A chain joins its endpoints by segments. -/
theorem eq_and_isSegment_of_mem_chains : ∀ (M s I : ℕ) (q : ℕ → ℕ), q ∈ chains n M s I →
    q 0 = I ∧ q M = s ∧ ∀ m, m < M → IsSegment n m (q (m + 1)) (q m)
  | 0, s, I, q, hq => by
    by_cases h : s = I
    · simp only [chains, h, if_true, List.mem_singleton] at hq
      subst hq
      exact ⟨rfl, h.symm, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · simp [chains, h] at hq
  | M + 1, s, I, q, hq => by
    simp only [chains, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq] at hq
    obtain ⟨r, ⟨-, hr⟩, q₀, hq₀, rfl⟩ := hq
    obtain ⟨h0, hM, hs⟩ := eq_and_isSegment_of_mem_chains M r I q₀ hq₀
    refine ⟨by rw [Function.update_of_ne (by omega), h0], Function.update_self .., fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hs m h
    · rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self m)), hM]
      exact hr

/-- The weight of a chain depends only on its first positions. -/
theorem chainWeight_update : ∀ (M : ℕ) (q : ℕ → ℕ) (N s : ℕ), M < N →
    chainWeight n M (Function.update q N s) = chainWeight n M q
  | 0, q, N, s, h => by simp [chainWeight, Function.update_of_ne (by omega : 0 ≠ N)]
  | M + 1, q, N, s, h => by
    simp [chainWeight, chainWeight_update M q N s (by omega),
      Function.update_of_ne (by omega : M ≠ N), Function.update_of_ne (by omega : M + 1 ≠ N)]

/-- The chip exponents of a chain of length `M` vanish from the line `M` on. -/
theorem fst_chainWeight_eq_zero : ∀ (M : ℕ) (q : ℕ → ℕ) (m : ℕ), M ≤ m →
    (chainWeight n M q).1 m = 0
  | 0, q, m, _ => by simp [chainWeight, startVec]
  | M + 1, q, m, h => by
    funext t
    simp [chainWeight, segmentVec, segmentChips, fst_chainWeight_eq_zero M q m (by omega),
      show m ≠ M by omega]

/-- **The inverse of the top block is a signed sum over chains.** -/
theorem topInverse_eq_sum : ∀ (M : ℕ), M ≤ n → ∀ s I : Fin n, topInverse (R := R) u n M s I =
    ((-(u : R) ^ 2) ^ ((s : ℕ) - I)) •
      ((chains n M s I).map fun q => e u (chipForm n) (chainWeight n M q)).sum
  | 0, _, s, I => by
    rcases eq_or_ne s I with rfl | h
    · simp [topInverse, chains, chainWeight]
    · simp [topInverse, chains, Matrix.diagonal_apply_ne _ h, Fin.val_ne_of_ne h]
  | M + 1, hM, s, I => by
    rw [topInverse, Matrix.mul_apply]
    have key : ∀ r : Fin n, segmentMatrix (R := R) u n M s r * topInverse u n M r I =
        if IsSegment n M s r then ((-(u : R) ^ 2) ^ ((s : ℕ) - I)) •
          (((chains n M r I).map fun q => Function.update q (M + 1) (s : ℕ)).map
            fun q => e u (chipForm n) (chainWeight n (M + 1) q)).sum else 0 := by
      intro r
      rw [topInverse_eq_sum M (by omega) r I]
      simp only [segmentMatrix, Matrix.of_apply]
      split_ifs with h
      · rw [smul_mul_smul_comm, ← List.sum_map_mul_left, List.map_map]
        by_cases hle : (I : ℕ) ≤ r
        · have hrs := h.1
          rw [← pow_add, show (s : ℕ) - r + ((r : ℕ) - I) = (s : ℕ) - I by omega]
          refine congrArg _ (congrArg List.sum (List.map_congr_left fun q hq => ?_))
          obtain ⟨-, hqM, -⟩ := eq_and_isSegment_of_mem_chains n M r I q hq
          simp only [Function.comp_apply, chainWeight,
            chainWeight_update n M q (M + 1) _ (by omega),
            Function.update_self, Function.update_of_ne (by omega : M ≠ M + 1), hqM]
          rw [e_mul_e]
          have h0 : chipForm n (segmentVec n M s r) (chainWeight n M q) = 0 := by
            rw [chipForm_apply]
            refine sum_eq_zero fun k _ => ?_
            by_cases hk : k = M
            · simp [chipPairing, hk, fst_chainWeight_eq_zero n M q M le_rfl]
            · simp [chipPairing, segmentVec, segmentChips, hk]
          simp [h0, add_comm]
        · have hnil : chains n M (r : ℕ) I = [] :=
            List.eq_nil_iff_forall_not_mem.2 fun q hq => by
              obtain ⟨h0, hqM, hs⟩ := eq_and_isSegment_of_mem_chains n M r I q hq
              have hmono : ∀ N, N ≤ M → (I : ℕ) ≤ q N := by
                intro N
                induction N with
                | zero => intro _; omega
                | succ N ih =>
                  intro hN
                  have := ih (by omega)
                  have := (hs N (by omega)).1
                  omega
              have := hmono M le_rfl
              omega
          simp [hnil]
      · simp
    simp only [key]
    rw [chains, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
    have hsum : ∀ (f : ℕ → Skein.QuantumTorus R u (chipForm n)) (P : ℕ → Bool) (L : List ℕ),
        ((L.filter P).map f).sum = (L.map fun r => if P r then f r else 0).sum := by
      intro f P L
      induction L with
      | nil => rfl
      | cons a L ih => cases h : P a <;> simp [h, ih]
    rw [hsum, List.smul_sum, List.map_map, ← List.sum_ofFn (f := fun r : Fin n => _)]
    congr 1
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    split_ifs <;> simp [List.map_map]

/-- The positions of the path from a bottom source until it enters. -/
def entryPath (K M : ℕ) : ℕ := K - M

/-- Before it enters, a bottom row has one entry; it enters at the last top position. -/
theorem partialTransport_bottom (K : Fin (2 * n)) (hK : n ≤ (K : ℕ)) :
    ∀ M, M ≤ (K : ℕ) - n + 1 → ∀ c : Fin (2 * n), partialTransport (R := R) u n M K c =
      if (c : ℕ) + M = K then e u (chipForm n) (pathWeight n M (entryPath K)) else 0
  | 0, _, c => by
    simp only [partialTransport, pathWeight, entryPath, Nat.sub_zero, Nat.add_zero]
    rcases eq_or_ne K c with rfl | h
    · simp
    · rw [if_neg h, if_neg fun h' => h (Fin.ext h').symm]
  | M + 1, hM, c => by
    have hK2 := K.2
    rw [partialTransport, Fintype.sum_eq_single ⟨(K : ℕ) - M, by omega⟩]
    · rw [partialTransport_bottom K hK M (by omega), if_pos (by simp; omega)]
      simp only [stepMatrix, pathWeight, entryPath]
      by_cases hc : (c : ℕ) + (M + 1) = K
      · rw [if_pos hc, if_pos (isStep_pred n (by omega) (by omega) (by omega)), e_mul_e,
          show (c : ℕ) = K - (M + 1) by omega]
        have h0 : chipForm n (pathWeight n M (entryPath K))
            (stepVec n M (K - M) (K - (M + 1))) = 0 := by
          rw [chipForm_apply]
          refine sum_eq_zero fun k _ => ?_
          by_cases hk : k < M
          · simp [chipPairing, stepVec, chipVec, hk.ne]
          · simp [chipPairing, fst_pathWeight, hk]
        simp [h0]
      · rw [if_neg hc, if_neg, mul_zero]
        rintro (⟨h1, h2⟩ | ⟨h1, -, -⟩) <;> simp at * <;> omega
    · intro d hd
      rw [partialTransport_bottom K hK M (by omega), if_neg, zero_mul]
      intro h
      exact hd (Fin.ext (by simp; omega))

/-- **A bottom row of the transport matrix through the inverse of the top block.** -/
theorem bottom_row_eq {K : Fin (2 * n)} (hK : n ≤ (K : ℕ)) (c : Fin n) :
    partialTransport (R := R) u n n K (Fin.castLE (by omega) c) =
      ∑ I : Fin n, e u (chipForm n) (pathWeight n ((K : ℕ) - n + 1) (entryPath K)) *
        topInverse u n ((K : ℕ) - n + 1) ⟨n - 1, by have := c.2; omega⟩ I * topBlock u n n I c := by
  have hK2 := K.2
  have key : ∀ d, (K : ℕ) - n + 1 + d ≤ n → ∀ c : Fin n,
      partialTransport (R := R) u n ((K : ℕ) - n + 1 + d) K (Fin.castLE (by omega) c) =
        e u (chipForm n) (pathWeight n ((K : ℕ) - n + 1) (entryPath K)) *
          (topInverse u n ((K : ℕ) - n + 1) * topBlock u n ((K : ℕ) - n + 1 + d))
            ⟨n - 1, by omega⟩ c := by
    intro d
    induction d with
    | zero =>
      intro hd c
      rw [Nat.add_zero, partialTransport_bottom u n K hK _ le_rfl,
        topInverse_mul_topBlock u n _ (by omega), Matrix.one_apply, mul_ite, mul_one, mul_zero]
      refine if_congr ?_ rfl rfl
      simp only [Fin.ext_iff, Fin.val_castLE]
      omega
    | succ d ih =>
      intro hd c
      have hM : (K : ℕ) - n + 1 + d < n := by omega
      rw [show (K : ℕ) - n + 1 + (d + 1) = ((K : ℕ) - n + 1 + d) + 1 by omega,
        topBlock_succ u n hM, ← Matrix.mul_assoc, Matrix.mul_apply, mul_sum, partialTransport,
        ← Equiv.sum_comp (finCongr (two_mul n).symm), Fin.sum_univ_add]
      have hz : ∀ i : Fin n, partialTransport (R := R) u n ((K : ℕ) - n + 1 + d) K
          (finCongr (two_mul n).symm (Fin.natAdd n i)) = 0 := by
        intro i
        rw [partialTransport_eq_sum u n _ hM.le]
        have hnil : paths n ((K : ℕ) - n + 1 + d) (K : ℕ) (n + i) = [] :=
          List.eq_nil_iff_forall_not_mem.2 fun p hp => by
            have h1 := (position_le_of_mem_paths n hp _ le_rfl).2.1
            have h2 := (eq_and_isStep_of_mem_paths n _ K (n + i) p hp).2.1
            omega
        simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, hnil, List.map_nil, List.sum_nil]
      simp only [hz, zero_mul, sum_const_zero, add_zero]
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← ih (by omega) r]
      rfl
  obtain ⟨d, hd⟩ : ∃ d, (K : ℕ) - n + 1 + d = n := ⟨n - ((K : ℕ) - n + 1), by omega⟩
  have := key d hd.le c
  rw [hd] at this
  rw [this, Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun I _ => (mul_assoc _ _ _).symm

end Aux

end SLnTriangle
