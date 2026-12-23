/-
The choice among the two straight waves.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPattern

/-!
# The floors kept by one of two straight waves

Of two straight waves of the two classes one keeps floors: one level inside is kept with the ends
moved down or not, one level of the part of greater multiplicity is a unit, and with two levels
in both parts the wave from the part on the side of the rise follows the pattern.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_keptFloors`
-/

open Set Function List
open FreeGroup (of syllableProd IsTight)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- One level in the strips of the kind of the first is kept. -/
theorem exists_band_first {α β : Fin 3 → ℤ} {q r : Fin 3} {e : ℤ} {c : ℝ → ℂ} {a b : ℝ}
    {k P α₀ : ℤ} {s : ℤ → ℝ} (hrise : (c b).im = (c a).im + α₀) {N : ℕ} (hN : (N : ℤ) = P)
    (hpos : 0 < N) {i i' : Fin 3} (hi : i = q ∨ i = r) (hi0 : i ≠ 0) (hi0' : i' ≠ 0)
    (hne : i ≠ i') (hk : stripPart k = i) {S T : Set (ℝ × ℝ)} (hS : IsStripRel S)
    (hy : IsStripPath S T N (waveHeights c a b P s)) {d : ℤ} (hlevel : HasLevel S d)
    (hd : α i + β i * d = 1 ∨ α i + β i * d = -1)
    (hin : ∀ l, l + 1 < N → ⌊waveHeights c a b P s (2 * l + 3)⌋ =
      ⌊waveHeights c a b P s (2 * l + 2)⌋ + d) :
    ∃ below n, IsWaveFloors c b k P α₀ s below n ∧ IsKeptFloors α β q r e n := by
  set y := waveHeights c a b P s with hy'
  have h0 := hS.level_from_spot hlevel (hy.even_mem 0 hpos) hy.not_isGap_zero
  simp only [mul_zero, zero_add] at h0
  refine exists_isKeptFloors_of_band hrise hN hpos hi hd (decide (⌊y 1⌋ ≠ ⌊y 0⌋ + d))
    fun l hl hli => ?_
  rw [← hy']
  obtain ⟨j, rfl⟩ : Even l := by
    rw [stripPart_add hi0 hi0' hne hk] at hli
    by_contra hev
    simp [hev] at hli
    exact hne hli.symm
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [waveStep, show ¬(0 + 0 + 1 = 2 * N) by omega]
    by_cases h1 : ⌊y 1⌋ = ⌊y 0⌋ + d <;> simp [h1]
    omega
  · rw [waveStep_eq (by omega) (by omega)]
    have := hin (j - 1) (by omega)
    rw [show 2 * (j - 1) + 3 = j + j + 1 by omega, show 2 * (j - 1) + 2 = j + j by omega] at this
    omega

/-- One level in the strips of the kind of the last is kept. -/
theorem exists_band_last {α β : Fin 3 → ℤ} {q r : Fin 3} {e : ℤ} {c : ℝ → ℂ} {a b : ℝ}
    {k P α₀ : ℤ} {s : ℤ → ℝ} (hrise : (c b).im = (c a).im + α₀) {N : ℕ} (hN : (N : ℤ) = P)
    (hpos : 0 < N) {i i' : Fin 3} (hi : i = q ∨ i = r) (hi0 : i ≠ 0) (hi0' : i' ≠ 0)
    (hne : i ≠ i') (hk : stripPart k = i') {S T : Set (ℝ × ℝ)} (hT : IsStripRel T)
    (hy : IsStripPath S T N (waveHeights c a b P s)) {d : ℤ} (hlevel : HasLevel T d)
    (hd : α i + β i * d = 1 ∨ α i + β i * d = -1)
    (hin : ∀ l, l + 1 < N → ⌊waveHeights c a b P s (2 * l + 2)⌋ =
      ⌊waveHeights c a b P s (2 * l + 1)⌋ + d) :
    ∃ below n, IsWaveFloors c b k P α₀ s below n ∧ IsKeptFloors α β q r e n := by
  set y := waveHeights c a b P s with hy'
  have h0 := hT.level_to_spot hlevel (hy.odd_mem (N - 1) (by omega))
    (by rw [show 2 * (N - 1) + 2 = 2 * N by omega]; exact hy.not_isGap_last)
  simp only [show 2 * (N - 1) + 2 = 2 * N by omega] at h0
  refine exists_isKeptFloors_of_band hrise hN hpos hi hd
    (decide (⌊y (2 * N)⌋ ≠ ⌊y (2 * (N - 1) + 1)⌋ + d)) fun l hl hli => ?_
  rw [← hy']
  obtain ⟨j, rfl⟩ : ∃ j, l = 2 * j + 1 := by
    refine Nat.not_even_iff_odd.1 fun hev => hne ?_
    rw [stripPart_add hi0' hi0 hne.symm hk] at hli
    simpa [hev] using hli.symm
  rcases (show j + 1 ≤ N by omega).eq_or_lt with hj | hj
  · obtain rfl : j = N - 1 := by omega
    simp only [waveStep, show 2 * (N - 1) + 1 + 1 = 2 * N by omega, if_true,
      show ¬2 * (N - 1) + 1 = 0 by omega, if_false]
    by_cases h1 : ⌊y (2 * N)⌋ = ⌊y (2 * (N - 1) + 1)⌋ + d <;> simp [h1]
    omega
  · rw [waveStep_eq (by omega) (by omega)]
    have := hin j hj
    rw [show 2 * j + 1 + 1 = 2 * j + 2 from rfl]
    omega

/-- **A wave with one level of `q` inside keeps it**: else each wave has both. -/
theorem exists_band_or_two_levels {α β : Fin 3 → ℤ} {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {e : ℤ} (hβq : β q = 2) (he1 : α q + 2 * e = -1) {c c' : ℝ → ℂ} {a b a' b' : ℝ}
    {k k' P α₀ : ℤ} {s s' : ℤ → ℝ} (hrise : (c b).im = (c a).im + α₀)
    (hrise' : (c' b').im = (c' a').im + α₀) {m : ℕ} (hm : ((m + 2 : ℕ) : ℤ) = P)
    (hk : stripPart k = q) (hk' : stripPart k' = r) {S T : Set (ℝ × ℝ)} (hS : IsStripRel S)
    (hlev : ∀ d, HasLevel S d → d = e ∨ d = e + 1)
    (hy : IsStripPath S T (m + 2) (waveHeights c a b P s))
    (hz : IsStripPath T S (m + 2) (waveHeights c' a' b' P s')) :
    (∃ below n, (IsWaveFloors c b k P α₀ s below n ∨ IsWaveFloors c' b' k' P α₀ s' below n) ∧
        IsKeptFloors α β q r e n) ∨
      HasLevel S e ∧ HasLevel S (e + 1) ∧
        ∀ d, d = e ∨ d = e + 1 →
          (∃ i ≤ m, ⌊waveHeights c a b P s (2 * i + 3)⌋ =
            ⌊waveHeights c a b P s (2 * i + 2)⌋ + d) ∧
          ∃ i ≤ m, ⌊waveHeights c' a' b' P s' (2 * i + 2)⌋ =
            ⌊waveHeights c' a' b' P s' (2 * i + 1)⌋ + d := by
  set y := waveHeights c a b P s
  set z := waveHeights c' a' b' P s'
  have hylev : ∀ i ≤ m, HasLevel S (⌊y (2 * i + 3)⌋ - ⌊y (2 * i + 2)⌋) := fun i hi =>
    ⟨(y (2 * i + 2), y (2 * i + 3)), by simpa [mul_add] using hy.even_mem (i + 1) (by omega),
      hy.isGap (2 * i + 2) (by omega) (by omega), hy.isGap (2 * i + 3) (by omega) (by omega),
      (add_sub_cancel _ _).symm⟩
  have hzlev : ∀ i ≤ m, HasLevel S (⌊z (2 * i + 2)⌋ - ⌊z (2 * i + 1)⌋) := fun i hi =>
    ⟨(z (2 * i + 1), z (2 * i + 2)), hz.odd_mem i (by omega),
      hz.isGap (2 * i + 1) (by omega) (by omega), hz.isGap (2 * i + 2) (by omega) (by omega),
      (add_sub_cancel _ _).symm⟩
  have hunit : ∀ d, d = e ∨ d = e + 1 → α q + β q * d = 1 ∨ α q + β q * d = -1 := by
    rw [hβq]; omega
  by_cases hy1 : ∃ d, ∀ i ≤ m, ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + d
  · obtain ⟨d, hd⟩ := hy1
    have hl : HasLevel S d := by simpa [hd 0 (Nat.zero_le _)] using hylev 0 (Nat.zero_le _)
    obtain ⟨f, n, h1, h2⟩ := exists_band_first (q := q) (r := r) (e := e) hrise hm (by omega)
      (.inl rfl) hq hr hqr hk hS hy hl (hunit d (hlev d hl)) fun l hl => hd l (by omega)
    exact .inl ⟨f, n, .inl h1, h2⟩
  by_cases hz1 : ∃ d, ∀ i ≤ m, ⌊z (2 * i + 2)⌋ = ⌊z (2 * i + 1)⌋ + d
  · obtain ⟨d, hd⟩ := hz1
    have hl : HasLevel S d := by simpa [hd 0 (Nat.zero_le _)] using hzlev 0 (Nat.zero_le _)
    obtain ⟨f, n, h1, h2⟩ := exists_band_last (q := q) (r := r) (e := e) hrise' hm (by omega)
      (.inl rfl) hq hr hqr hk' hS hz hl (hunit d (hlev d hl)) fun l hl => hd l (by omega)
    exact .inl ⟨f, n, .inr h1, h2⟩
  push Not at hy1 hz1
  refine .inr ?_
  have hboth : ∀ d, d = e ∨ d = e + 1 → (∃ i ≤ m, ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + d) ∧
      ∃ i ≤ m, ⌊z (2 * i + 2)⌋ = ⌊z (2 * i + 1)⌋ + d := by
    intro d hd
    obtain ⟨i, hi, hi'⟩ := hy1 (2 * e + 1 - d)
    obtain ⟨i', hi₂, hi₂'⟩ := hz1 (2 * e + 1 - d)
    have g := hlev _ (hylev i hi)
    have g' := hlev _ (hzlev i' hi₂)
    exact ⟨⟨i, hi, by omega⟩, i', hi₂, by omega⟩
  refine ⟨?_, ?_, hboth⟩
  · obtain ⟨i, hi, h⟩ := (hboth e (.inl rfl)).1
    simpa [h] using hylev i hi
  · obtain ⟨i, hi, h⟩ := (hboth (e + 1) (.inr rfl)).1
    simpa [h] using hylev i hi

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- **One level in `r` is a unit**: a change of level in `q` makes it one. -/
theorem unit_of_single_level {γ' : C(ℝ, L)} (hT' : F.IsTautCircle γ')
    (hfin' : (range γ' ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 3 ≤ β r) (hcr : IsCoprime (α r) (β r))
    {e j k k' α₀ P : ℤ} (he1 : α q + 2 * e = -1) (hk : stripPart k = q) (hk' : stripPart k' = r)
    {a' a₁' b₁' b' : ℝ} {c' : ℝ → ℂ} {s' : ℤ → ℝ}
    (hw' : F.IsStraightWave γ' a' a₁' b₁' b' c' k' P α₀ s') (horbit : HasCommutatorWords F γ' q r W)
    (he : HasLevel (F.crossingEnds γ' k) e) (he' : HasLevel (F.crossingEnds γ' k) (e + 1))
    (hj : HasLevel (F.crossingEnds γ' k') j) {m : ℕ} (hm : ((m + 2 : ℕ) : ℤ) = P)
    (hlow : ∃ i ≤ m, ⌊waveHeights c' a' b' P s' (2 * i + 2)⌋ =
      ⌊waveHeights c' a' b' P s' (2 * i + 1)⌋ + e)
    (hhigh : ∃ i ≤ m, ⌊waveHeights c' a' b' P s' (2 * i + 2)⌋ =
      ⌊waveHeights c' a' b' P s' (2 * i + 1)⌋ + (e + 1))
    (hin : ∀ i ≤ m, ⌊waveHeights c' a' b' P s' (2 * i + 3)⌋ =
      ⌊waveHeights c' a' b' P s' (2 * i + 2)⌋ + j)
    (hmid : F.IsMiddleLevel γ' k e j) : α r + β r * j = 1 ∨ α r + β r * j = -1 := by
  by_contra hno
  set z := waveHeights c' a' b' P s' with hzdef
  obtain ⟨φ, n, g, rest, N₀, hn, hN₀, hg, -, htight, hconj⟩ :=
    hT'.exists_run hfin' hq hr hqr hM hβq hcq (by omega) hcr hk he1 he he' hmid hk' hj
      (.inr fun h => hno (Int.natAbs_eq_iff.1 h)) horbit hw'.isReturn hw'.straight hw'.le_left
      hw'.right_le hw'.length_le (m := m) (by push_cast at hm; omega) (o := 1) (.inl ⟨rfl, hk'⟩)
  set σ : ℕ → Bool := fun i => decide (⌊z (2 * i + 2)⌋ = ⌊z (2 * i + 1)⌋ + (e + 1)) with hσ
  have hflo : ∀ (l : ℕ) (j : ℤ), (l : ℤ) = j → 0 < l → l < 2 * (m + 2) →
      ⌊(c' (s' j)).im⌋ = ⌊z l⌋ := fun l j hlj h0 h1 => by
    rw [hzdef, waveHeights_of_mem h0 (by push_cast at hm; omega), hlj]
  have hsyl : ∀ i ≤ m, decide (⌊(c' (s' (1 + 2 * (i : ℤ) + 1))).im⌋ =
      ⌊(c' (s' (1 + 2 * (i : ℤ)))).im⌋ + (e + 1)) = σ i := fun i hi => by
    rw [hflo (2 * i + 2) (1 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * i + 1) (1 + 2 * (i : ℤ)) (by push_cast; ring) (by omega) (by omega)]
  have hgap : ∀ i < m, α r + β r * (⌊(c' (s' (1 + 2 * (i : ℤ) + 2))).im⌋ -
      ⌊(c' (s' (1 + 2 * (i : ℤ) + 1))).im⌋) = α r + β r * j := fun i hi => by
    rw [hflo (2 * i + 3) (1 + 2 * (i : ℤ) + 2) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * i + 2) (1 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega),
      hin i hi.le, add_sub_cancel_left]
  rw [List.map_congr_left (g := fun i => (σ i, α r + β r * j)) fun i hi => Prod.ext
    (hsyl i (List.mem_range.1 hi).le) (hgap i (List.mem_range.1 hi)), hsyl m le_rfl] at htight hconj
  obtain ⟨i, hi, hne⟩ : ∃ i < m, σ i ≠ σ (i + 1) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ i ≤ m, σ i = σ 0 := fun i => by
      induction i with
      | zero => simp
      | succ i ih => exact fun hi => (hall i hi).symm.trans (ih (Nat.le_of_succ_le hi))
    obtain ⟨i, hi, h⟩ := hlow
    obtain ⟨i', hi', h'⟩ := hhigh
    have := (hconst i hi).trans (hconst i' hi').symm
    simp [hσ, h, h'] at this
  have hp0 : α r + β r * j ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcr
    have := Int.le_of_dvd one_pos
      (show β r ∣ 1 from ⟨v - u * j, by linear_combination u * h0 - huv⟩)
    omega
  refine hno (unit_of_run φ hn htight hconj hp0 hi hne rfl fun _ _ => ⟨N₀, hN₀, ?_⟩)
  rw [hg rfl, hflo (2 * m + 3) (2 * P - 1) (by push_cast at hm ⊢; omega) (by omega) (by omega),
    hflo (2 * m + 2) (2 * P - 2) (by push_cast at hm ⊢; omega) (by omega) (by omega),
    hin m le_rfl, add_sub_cancel_left]

/-- **The floors kept by one of two straight waves.** Two straight waves of the two classes over
two periods or more cross the part `q` of multiplicity two only at its unit levels. Unless the
other part has multiplicity three, the floors of one of them keep a unit level, in a part or after
the twist. -/
theorem exists_keptFloors {γ γ' : C(ℝ, L)} (hT₀ : F.IsTautCircle γ) (hT' : F.IsTautCircle γ')
    (hE : ∀ i, F.crossingEnds γ' i = F.crossingEnds γ i)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite)
    (hfin' : (range γ' ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 3 ≤ β r) (hcr : IsCoprime (α r) (β r))
    {e k k' α₀ P : ℤ} (he1 : α q + 2 * e = -1) (hP : 2 ≤ P) (hcop : IsCoprime α₀ P)
    (hk : stripPart k = q) (hk' : stripPart k' = r)
    (hlev : ∀ d, HasLevel (F.crossingEnds γ k) d → d = e ∨ d = e + 1)
    {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {s : ℤ → ℝ}
    (hw : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (horbit : HasCommutatorWords F γ q r W)
    {a' a₁' b₁' b' : ℝ} {c' : ℝ → ℂ} {s' : ℤ → ℝ}
    (hw' : F.IsStraightWave γ' a' a₁' b₁' b' c' k' P α₀ s')
    (horbit' : HasCommutatorWords F γ' q r W) :
    β r = 3 ∨ ∃ below n, (IsWaveFloors c b k P α₀ s below n ∨
        IsWaveFloors c' b' k' P α₀ s' below n) ∧ IsKeptFloors α β q r e n := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m + 2 : ℕ) : ℤ) = P := ⟨(P - 2).toNat, by omega⟩
  have hkk : stripPart k' = stripPart (k + 1) := by
    rw [hk', stripPart_add hq hr hqr hk, if_neg (by decide)]
  obtain ⟨S, T, hS, hT, hSk, hTk, hy, hz⟩ := hw.exists_stripPaths hT₀ hw' hT' hE hkk hm
  set y := waveHeights c a b P s
  set z := waveHeights c' a' b' P s'
  have hlift : ∀ {U : Set (ℝ × ℝ)} {γ₁ : C(ℝ, L)} {i : ℤ} {d : ℤ},
      (∀ p ∈ U, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ₁ i) → HasLevel U d →
      HasLevel (F.crossingEnds γ₁ i) d := fun hU ⟨p, hp, g1, g2, hl⟩ =>
    ⟨p, hU p hp g1 g2, g1, g2, hl⟩
  have hSlev : ∀ d, HasLevel S d → d = e ∨ d = e + 1 := fun d h => hlev d (hlift hSk h)
  have hzrlev : ∀ i ≤ m, HasLevel T (⌊z (2 * i + 3)⌋ - ⌊z (2 * i + 2)⌋) := fun i hi =>
    ⟨(z (2 * i + 2), z (2 * i + 3)), by simpa [mul_add] using hz.even_mem (i + 1) (by omega),
      hz.isGap (2 * i + 2) (by omega) (by omega), hz.isGap (2 * i + 3) (by omega) (by omega),
      (add_sub_cancel _ _).symm⟩
  have left : (∃ below n, IsWaveFloors c b k P α₀ s below n ∧ IsKeptFloors α β q r e n) →
      β r = 3 ∨ ∃ below n, (IsWaveFloors c b k P α₀ s below n ∨
        IsWaveFloors c' b' k' P α₀ s' below n) ∧ IsKeptFloors α β q r e n :=
    fun ⟨f, n, h1, h2⟩ => .inr ⟨f, n, .inl h1, h2⟩
  have right : (∃ below n, IsWaveFloors c' b' k' P α₀ s' below n ∧ IsKeptFloors α β q r e n) →
      β r = 3 ∨ ∃ below n, (IsWaveFloors c b k P α₀ s below n ∨
        IsWaveFloors c' b' k' P α₀ s' below n) ∧ IsKeptFloors α β q r e n :=
    fun ⟨f, n, h1, h2⟩ => .inr ⟨f, n, .inr h1, h2⟩
  -- each wave has both levels of `q` inside
  rcases exists_band_or_two_levels (r := r) hq hr hqr hβq he1 hw.right_im hw'.right_im hm hk hk' hS
    hSlev hy hz with h | ⟨he, he', hboth⟩
  · exact .inr h
  obtain ⟨hylow, hzlow⟩ := hboth e (.inl rfl)
  obtain ⟨hyhigh, hzhigh⟩ := hboth (e + 1) (.inr rfl)
  have hends : ∀ {x y : ℝ} {d : ℝ → ℂ} {t : ℤ → ℝ}, (d y).im = (d x).im + α₀ →
      ⌊waveHeights d x y P t (2 * (m + 2))⌋ = ⌊waveHeights d x y P t 0⌋ + α₀ := fun hd => by
    rw [waveHeights, if_neg (by omega), if_pos (by push_cast at hm ⊢; omega), waveHeights,
      if_pos rfl, hd, Int.floor_add_intCast]
  have hmid := fun l hl => isMiddleLevel_of_paths (F := F) (γ := γ) (e := e) (l := l) hS hT hkk
    hSk hTk hy hz (hends hw.right_im) (hends hw'.right_im)
    (hylow.imp fun i h => ⟨by omega, h.2⟩) (hyhigh.imp fun i h => ⟨by omega, h.2⟩)
    (hzlow.imp fun i h => ⟨by omega, h.2⟩) (hzhigh.imp fun i h => ⟨by omega, h.2⟩) hl
  have hmid' : ∀ {l}, F.IsMiddleLevel γ k e l → F.IsMiddleLevel γ' k e l := fun h =>
    ⟨by simpa only [hE] using h.low_before, by simpa only [hE] using h.high_before,
      by simpa only [hE] using h.low_after, by simpa only [hE] using h.high_after⟩
  have hSk' : ∀ p ∈ S, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ' k := fun p hp g1 g2 => by
    rw [hE]; exact hSk p hp g1 g2
  have hTk' : ∀ p ∈ T, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ' k' := fun p hp g1 g2 => by
    rw [hE]; exact hTk p hp g1 g2
  set j := ⌊z 3⌋ - ⌊z 2⌋
  have hj : HasLevel T j := by simpa using hzrlev 0 (Nat.zero_le _)
  by_cases hone : ∀ d, HasLevel T d → d = j
  · -- one level in `r`
    have hall : ∀ p ∈ T, IsGap p.1 → IsGap p.2 → ⌊p.2⌋ = ⌊p.1⌋ + j := fun p hp g1 g2 => by
      have := hone (⌊p.2⌋ - ⌊p.1⌋) ⟨p, hp, g1, g2, by omega⟩
      omega
    have hin : ∀ i ≤ m, ⌊z (2 * i + 3)⌋ = ⌊z (2 * i + 2)⌋ + j := fun i hi => by
      have := hone _ (hzrlev i hi)
      omega
    refine right (exists_band_first hw'.right_im hm (by omega) (.inr rfl) hr hq hqr.symm hk' hT
      hz hj ?_ fun l hl => hin l (by omega))
    exact unit_of_single_level hT' hfin' hq hr hqr hM hβq hcq hβr hcr he1 hk hk' hw' horbit'
      (hlift hSk' he) (hlift hSk' he') (hlift hTk' hj) hm hzlow hzhigh hin
      (hmid' (hmid j (.inl hall)))
  -- two levels in `r`
  push Not at hone
  obtain ⟨d, hd, hdj⟩ := hone
  obtain ⟨X, hX, hX'⟩ : ∃ X, HasLevel T X ∧ HasLevel T (X + 1) := by
    have := hT.level_sub_le_one hd hj
    have := hT.level_sub_le_one hj hd
    rcases (show d = j + 1 ∨ j = d + 1 by omega) with rfl | g
    · exact ⟨j, hj, hd⟩
    · exact ⟨d, hd, g ▸ hj⟩
  rcases lt_trichotomy α₀ (P * (e + X + 1)) with hδ | hδ | hδ
  · rcases kept_below hT₀ hfin hq hr hqr hM hβq hcq hβr hcr he1 hk hk' hw horbit hS hT hSk hTk he
      he' hX hX' hm hz (hends hw'.right_im) hy hylow hyhigh hδ
      (hmid X (.inr ⟨X, hX, hX', .inr ⟨rfl, by rw [hm]; exact hδ⟩⟩)) with h | h
    exacts [.inl h, left h]
  · exfalso
    have := Int.isUnit_iff.1 (hcop.isUnit_of_dvd' ⟨e + X + 1, hδ⟩ dvd_rfl)
    omega
  · rcases kept_above hT' hfin' hq hr hqr hM hβq hcq hβr hcr he1 hk hk' hw' horbit' hS hT hSk'
      hTk' he he' hX hX' hm hy (hends hw.right_im) hz hzlow hzhigh hδ
      (hmid' (hmid (X + 1) (.inr ⟨X, hX, hX', .inl ⟨rfl, by rw [hm]; exact hδ⟩⟩))) with h | h
    exacts [.inl h, right h]

end LevelFrame

end Manifold3.SeifertIsotopy
