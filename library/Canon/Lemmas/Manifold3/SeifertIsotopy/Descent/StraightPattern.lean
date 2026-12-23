/-
The pattern of two straight waves that change their levels.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.MiddleLevel
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveFloors
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveRun

/-!
# The pattern of two straight waves

Let straight waves of the two classes cross a part of multiplicity two only at its two unit
levels. Unless the other part has multiplicity three, the floors of one of them, moved down at the
spots or not, keep a unit level in a part or keep one after the twist of the two unit levels: a
change of level inside makes the levels beside it units in the word of the circle, and that word
leaves one letter on one side of the change.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.HasCommutatorWords`
* `Manifold3.SeifertIsotopy.IsKeptFloors`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.kept_above`, `kept_below`: the wave from `r` above the
  mean and the one from `q` below it.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function List
open FreeGroup (of syllableProd IsTight)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The numbers `n` keep a unit level in one of the parts, or in the part `r` after the twist of
the levels `e`, `e + 1` of the part `q`. -/
def IsKeptFloors (α β : Fin 3 → ℤ) (q r : Fin 3) (e : ℤ) (n : ℤ → ℤ) : Prop :=
  (∃ i d, (i = q ∨ i = r) ∧ (α i + β i * d = 1 ∨ α i + β i * d = -1) ∧
      ∀ m, stripPart m = i → n (m + 1) = n m + d) ∨
    (∀ m, stripPart m = q → n (m + 1) = n m + e ∨ n (m + 1) = n m + (e + 1)) ∧
      ∃ l, (α r + β r * l = 1 ∨ α r + β r * l = -1) ∧
        ∀ m, stripPart m = q → n (m + 3) = n m + l + (2 * e + 1)

/-- The steps of a wave that are one level in a part give kept floors. -/
theorem exists_isKeptFloors_of_band {α β : Fin 3 → ℤ} {q r : Fin 3} {e : ℤ} {c : ℝ → ℂ}
    {a b : ℝ} {k P α₀ : ℤ} {s : ℤ → ℝ} (hrise : (c b).im = (c a).im + α₀) {N : ℕ}
    (hN : (N : ℤ) = P) (hpos : 0 < N) {i : Fin 3} (hi : i = q ∨ i = r) {d : ℤ}
    (hd : α i + β i * d = 1 ∨ α i + β i * d = -1) (below : Bool)
    (hlev : ∀ l : ℕ, l < 2 * N → stripPart (k + l) = i →
      waveStep (waveHeights c a b P s) N below l = d) :
    ∃ below n, IsWaveFloors c b k P α₀ s below n ∧ IsKeptFloors α β q r e n := by
  obtain ⟨n, hn, hstep⟩ := exists_isWaveFloors (k := k) (s := s) hrise hN hpos below
  refine ⟨below, n, hn, .inl ⟨i, d, hi, hd, fun m hm => ?_⟩⟩
  obtain ⟨l, hl, hpart, h1, -⟩ := hstep m
  rw [hlev l hl (hpart ▸ hm)] at h1
  linarith

/-- The steps of a wave in pairs of levels give kept floors. -/
theorem exists_isKeptFloors_of_twin {α β : Fin 3 → ℤ} {q r : Fin 3} {e : ℤ} {c : ℝ → ℂ}
    {a b : ℝ} {k P α₀ : ℤ} {s : ℤ → ℝ} (hrise : (c b).im = (c a).im + α₀) {N : ℕ}
    (hN : (N : ℤ) = P) (hpos : 0 < N) {l : ℤ} (hd : α r + β r * l = 1 ∨ α r + β r * l = -1)
    (hlev : ∀ i : ℕ, i < 2 * N → stripPart (k + i) = q →
      (waveStep (waveHeights c a b P s) N false i = e ∨
        waveStep (waveHeights c a b P s) N false i = e + 1) ∧
      waveStep (waveHeights c a b P s) N false i +
          waveStep (waveHeights c a b P s) N false ((i + 1) % (2 * N)) +
          waveStep (waveHeights c a b P s) N false ((i + 2) % (2 * N)) = l + (2 * e + 1)) :
    ∃ below n, IsWaveFloors c b k P α₀ s below n ∧ IsKeptFloors α β q r e n := by
  obtain ⟨n, hn, hstep⟩ := exists_isWaveFloors (k := k) (s := s) hrise hN hpos false
  refine ⟨false, n, hn, .inr ⟨fun m hm => ?_, l, hd, fun m hm => ?_⟩⟩ <;>
    obtain ⟨i, hi, hpart, h1, h3⟩ := hstep m <;>
    obtain ⟨g1, g3⟩ := hlev i hi (hpart ▸ hm)
  · omega
  · linarith

/-- Equal windings have equal levels. -/
theorem level_eq_of_winding {a b x y : ℤ} (hb : 3 ≤ b) (h : a + b * x = a + b * y) : x = y :=
  mul_left_cancel₀ (show b ≠ 0 by omega) (add_left_cancel h)

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}

omit [T2Space M] in
/-- Each word of the windings of `γ` in turn is a commutator up to an automorphism. -/
def HasCommutatorWords (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (q r : Fin 3)
    (W : Fin 3 → M → Circle) : Prop :=
  ∀ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ), StrictMono ν → ν (2 * N) = ν 0 + 1 →
    (∀ p, (if Even p then q else r) ≠ 0 ∧
      F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
      HasWinding (W (if Even p then q else r)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (w p)) →
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (n : ℤ),
      IsConj ((List.range (2 * N)).map fun p =>
          of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod
        (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))

variable {F : LevelFrame L A A' D D' α β}

/-- **The wave from the part `r`, above the mean.** -/
theorem kept_above {γ' : C(ℝ, L)} (hT' : F.IsTautCircle γ')
    (hfin' : (range γ' ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 3 ≤ β r) (hcr : IsCoprime (α r) (β r))
    {e X k k' α₀ P : ℤ} (he1 : α q + 2 * e = -1) (hk : stripPart k = q) (hk' : stripPart k' = r)
    {a' a₁' b₁' b' : ℝ} {c' : ℝ → ℂ} {s' : ℤ → ℝ}
    (hw' : F.IsStraightWave γ' a' a₁' b₁' b' c' k' P α₀ s') (horbit : HasCommutatorWords F γ' q r W)
    {S T : Set (ℝ × ℝ)} (hS : IsStripRel S) (hT : IsStripRel T)
    (hSk : ∀ p ∈ S, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ' k)
    (hTk : ∀ p ∈ T, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ' k')
    (he : HasLevel S e) (he' : HasLevel S (e + 1)) (hX : HasLevel T X) (hX' : HasLevel T (X + 1))
    {m : ℕ} (hm : ((m + 2 : ℕ) : ℤ) = P) {y : ℕ → ℝ} (hy : IsStripPath S T (m + 2) y)
    (hyα : ⌊y (2 * (m + 2))⌋ = ⌊y 0⌋ + α₀)
    (hz : IsStripPath T S (m + 2) (waveHeights c' a' b' P s'))
    (hlow : ∃ i ≤ m, ⌊waveHeights c' a' b' P s' (2 * i + 2)⌋ =
      ⌊waveHeights c' a' b' P s' (2 * i + 1)⌋ + e)
    (hhigh : ∃ i ≤ m, ⌊waveHeights c' a' b' P s' (2 * i + 2)⌋ =
      ⌊waveHeights c' a' b' P s' (2 * i + 1)⌋ + (e + 1))
    (hδ : P * (e + X + 1) < α₀) (hmid : F.IsMiddleLevel γ' k e (X + 1)) :
    β r = 3 ∨ ∃ below n, IsWaveFloors c' b' k' P α₀ s' below n ∧ IsKeptFloors α β q r e n := by
  set z := waveHeights c' a' b' P s' with hzdef
  set zr : ℕ → ℤ := fun i => ⌊z (2 * i + 1)⌋ - ⌊z (2 * i)⌋ with hzr
  set zq : ℕ → ℤ := fun i => ⌊z (2 * i + 2)⌋ - ⌊z (2 * i + 1)⌋ with hzq
  have hzα : ⌊z (2 * (m + 2))⌋ = ⌊z 0⌋ + α₀ := by
    rw [hzdef, waveHeights, if_neg (by omega), if_pos (by push_cast at hm ⊢; omega), waveHeights,
      if_pos rfl, hw'.right_im, Int.floor_add_intCast]
  have hδy : ⌊y 0⌋ + ((m + 2 : ℕ) : ℤ) * (e + X + 1) < ⌊y (2 * (m + 2))⌋ := by
    rw [hyα, hm]; linarith
  have hδz : ⌊z 0⌋ + ((m + 2 : ℕ) : ℤ) * (X + e + 1) < ⌊z (2 * (m + 2))⌋ := by
    rw [hzα, hm, show X + e + 1 = e + X + 1 by ring]; linarith
  have hqv : ∀ i < m + 2, (zq i = e ∨ zq i = e + 1) ∧ (i = m + 1 → zq i = e + 1) := fun i hi => by
    obtain ⟨h1, h2⟩ := hz.step_odd hS he he' hi
    exact ⟨by simp only [hzq]; omega, fun h => by have := h2 (by omega); simp only [hzq]; omega⟩
  have hrv : ∀ i < m + 2, (zr i = X ∨ zr i = X + 1) ∧ (i = 0 → zr i = X) := fun i hi => by
    obtain ⟨h1, h2⟩ := hz.step_even hT hX hX' hi
    exact ⟨by simp only [hzr]; omega, fun h => by have := h2 h; simp only [hzr]; omega⟩
  -- a low crossing of `q` has high ones of `r` beside it
  have hafter : ∀ i ≤ m, zq i = e → zr (i + 1) = X + 1 := fun i hi hi' => by
    refine ((hrv (i + 1) (by omega)).1).resolve_left fun hX0 => ?_
    simp only [hzq, hzr, show 2 * (i + 1) = 2 * i + 2 by ring] at hi' hX0
    exact hz.false_of_low_low (by omega) hT hX hX' hS he he' hδz (hz.odd_mem i (by omega))
      (hz.even_mem (i + 1) (by omega)) (by omega)
      (by rw [show 2 * (i + 1) = 2 * i + 2 by ring]; omega)
  have hbefore : ∀ i ≤ m + 1, zq i = e → zr i = X + 1 := fun i hi hi' => by
    refine ((hrv i (by omega)).1).resolve_left fun hX0 => ?_
    simp only [hzq, hzr] at hi' hX0
    exact hy.false_of_low_low (by omega) hS he he' hT hX hX' hδy (hz.even_mem i (by omega))
      (hz.odd_mem i (by omega)) (by omega) (by omega)
  have hzq0 : zq 0 = e + 1 := ((hqv 0 (by omega)).1).resolve_left fun h => by
    have := hbefore 0 (by omega) h
    have := (hrv 0 (by omega)).2 rfl
    omega
  -- the run in the word
  obtain ⟨φ, n, g, rest, N₀, hn, hN₀, hg, -, htight, hconj⟩ :=
    hT'.exists_run hfin' hq hr hqr hM hβq hcq (by omega) hcr hk he1
      (let ⟨p, hp, g1, g2, hl⟩ := he; ⟨p, hSk p hp g1 g2, g1, g2, hl⟩)
      (let ⟨p, hp, g1, g2, hl⟩ := he'; ⟨p, hSk p hp g1 g2, g1, g2, hl⟩) hmid hk'
      (let ⟨p, hp, g1, g2, hl⟩ := hX; ⟨p, hTk p hp g1 g2, g1, g2, hl⟩)
      (.inl ⟨let ⟨p, hp, g1, g2, hl⟩ := hX'; ⟨p, hTk p hp g1 g2, g1, g2, hl⟩, hβr⟩)
      horbit hw'.isReturn hw'.straight hw'.le_left hw'.right_le hw'.length_le (m := m)
      (by push_cast at hm; omega) (o := 1) (.inl ⟨rfl, hk'⟩)
  set σ : ℕ → Bool := fun i => decide (zq i = e + 1) with hσ
  set ρ : ℕ → ℤ := fun i => α r + β r * zr (i + 1) with hρ
  have hflo : ∀ (l : ℕ) (j : ℤ), (l : ℤ) = j → 0 < l → l < 2 * (m + 2) →
      ⌊(c' (s' j)).im⌋ = ⌊z l⌋ := fun l j hlj h0 h1 => by
    rw [hzdef, waveHeights_of_mem h0 (by push_cast at hm; omega), hlj]
  have hsyl : ∀ i ≤ m, decide (⌊(c' (s' (1 + 2 * (i : ℤ) + 1))).im⌋ =
      ⌊(c' (s' (1 + 2 * (i : ℤ)))).im⌋ + (e + 1)) = σ i := fun i hi => by
    rw [hflo (2 * i + 2) (1 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * i + 1) (1 + 2 * (i : ℤ)) (by push_cast; ring) (by omega) (by omega), hσ,
      decide_eq_decide]
    simp only [hzq]
    omega
  have hgap : ∀ i < m, α r + β r * (⌊(c' (s' (1 + 2 * (i : ℤ) + 2))).im⌋ -
      ⌊(c' (s' (1 + 2 * (i : ℤ) + 1))).im⌋) = ρ i := fun i hi => by
    rw [hflo (2 * (i + 1) + 1) (1 + 2 * (i : ℤ) + 2) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * (i + 1)) (1 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega)]
  rw [List.map_congr_left (g := fun i => (σ i, ρ i)) fun i hi => Prod.ext
    (hsyl i (List.mem_range.1 hi).le) (hgap i (List.mem_range.1 hi)), hsyl m le_rfl] at htight hconj
  set p := α r + β r * (X + 1) with hp
  have hp0 : p ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcr
    have := Int.le_of_dvd one_pos
      (show β r ∣ 1 from ⟨v - u * (X + 1), by linear_combination u * h0 - huv⟩)
    omega
  have hσval : ∀ i ≤ m, (σ i = true ↔ zq i = e + 1) ∧ (σ i = false ↔ zq i = e) := fun i hi => by
    have := (hqv i (by omega)).1
    refine ⟨decide_eq_true_iff, ?_⟩
    rw [hσ, decide_eq_false_iff_not]
    constructor <;> intro <;> omega
  obtain ⟨A, hA, hsign, hunit, hcase⟩ := exists_run_pattern φ hn (σ := σ) (ρ := ρ) (g := g)
    (rest := rest) (p := p) (p' := α r + β r * X) htight hconj hp0
    (by rw [hp, show α r + β r * (X + 1) - (α r + β r * X) = β r by ring, abs_of_nonneg (by omega)]
        exact hβr)
    (fun i hi => by
      rcases (hrv (i + 1) (by omega)).1 with g | g <;> simp [hρ, hp, g]) false
    (fun i hi h => by
      simp only [hρ, hp]
      rcases h with h | h
      · rw [hafter i hi.le ((hσval i hi.le).2.1 h)]
      · rw [hbefore (i + 1) (by omega) ((hσval (i + 1) hi).2.1 h)])
    (.inl ((hσval 0 (Nat.zero_le _)).1.2 hzq0))
    (let ⟨i, hi, h⟩ := hhigh; ⟨i, hi, (hσval i hi).1.2 (by simp only [hzq]; omega)⟩)
    (let ⟨i, hi, h⟩ := hlow; ⟨i, hi, (hσval i hi).2.2 (by simp only [hzq]; omega)⟩)
    (fun _ hm1 => by
      subst hm1
      refine ⟨N₀, hN₀, ?_⟩
      have h1 : zq 1 = e := by
        obtain ⟨i, hi, h⟩ := hlow
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · simp only [hzq] at hzq0; omega
        · simp only [hzq]; omega
      rw [hg rfl, hflo 5 (2 * P - 1) (by push_cast at hm; omega) (by omega) (by omega),
        hflo 4 (2 * P - 2) (by push_cast at hm; omega) (by omega) (by omega), hp,
        ← hafter 1 le_rfl h1])
  have hzqi : ∀ i ≤ m, zq i = if i ≤ A then e + 1 else e := fun i hi => by
    split_ifs with h
    · exact (hσval i hi).1.1 (by simp [hsign i hi, h])
    · exact (hσval i hi).2.1 (by simp [hsign i hi, h])
  have hlast : zr (m + 1) = X + 1 := hafter m le_rfl (by simp [hzqi m le_rfl, hA.not_ge])
  have hstep : ∀ below i, 0 < i → i + 1 < 2 * (m + 2) →
      waveStep z (m + 2) below i = ⌊z (i + 1)⌋ - ⌊z i⌋ := fun _ i h0 h1 => waveStep_eq h0 h1
  have hpar : ∀ l : ℕ, (stripPart (k' + l) = r ↔ Even l) ∧ (stripPart (k' + l) = q ↔ ¬Even l) :=
    fun l => by
      rw [stripPart_add hr hq hqr.symm hk']
      by_cases hl : Even l <;> simp [hl, hqr, hqr.symm]
  rcases hcase with hall | ⟨hval, hA1 | h3⟩
  · -- one level in `r`, moved down at the spots
    refine .inr (exists_isKeptFloors_of_band hw'.right_im hm (by omega) (.inr rfl)
      (by rw [hp] at hunit; exact hunit) true fun l hl hlr => ?_)
    obtain ⟨i, rfl⟩ := (hpar l).1.1 hlr
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := (hrv 0 (by omega)).2 rfl
      simp only [hzr] at this
      simp [waveStep, ← hzdef] at this ⊢
      omega
    · rw [hstep true _ (by omega) (by omega), show i + i = 2 * i by ring]
      rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
      · exact hlast
      · have := hall (i - 1) (by omega)
        simp only [hρ, hp, show i - 1 + 1 = i by omega] at this
        exact level_eq_of_winding hβr this
  · -- the twin
    simp only [cond_false] at hval hA1
    refine .inr (exists_isKeptFloors_of_twin (l := X + 1) hw'.right_im hm (by omega)
      (by rw [hp] at hunit; exact hunit) fun l hl hlq => ?_)
    have hstep0 : ∀ i, waveStep z (m + 2) false i = ⌊z (i + 1)⌋ - ⌊z i⌋ := fun i => by
      simp [waveStep]
    have hr0 := (hrv 0 (by omega)).2 rfl
    have hqm := (hqv (m + 1) (by omega)).2 rfl
    obtain ⟨i, rfl⟩ : ∃ i, l = 2 * i + 1 := Nat.not_even_iff_odd.1 ((hpar l).2.1 hlq)
    have hqi := hqv i (by omega)
    rw [hstep0, hstep0, hstep0]
    refine ⟨hqi.1, ?_⟩
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [show (2 * (m + 1) + 1 + 1) = 2 * (m + 2) by ring, Nat.mod_self,
        show (2 * (m + 1) + 1 + 2) = 2 * (m + 2) + 1 by ring, Nat.add_mod_left,
        Nat.mod_eq_of_lt (show 1 < 2 * (m + 2) by omega)]
      simp only [hzr, hzq] at hr0 hqm hzq0
      simp only [show 2 * (m + 1) + 2 = 2 * (m + 2) by ring] at hqm
      norm_num at hr0 hzq0 ⊢
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have h1 : zr (i + 1) = if i + 1 < m then X else X + 1 := by
        rcases (show i ≤ m by omega).eq_or_lt with rfl | hi
        · simpa using hlast
        · refine level_eq_of_winding (a := α r) hβr ?_
          have := hval i hi
          simp only [hρ, hp] at this
          rw [this]
          split_ifs <;> first | rfl | omega
      have h2 : zq (i + 1) = if i + 1 = m then e else e + 1 := by
        rcases (show i + 1 ≤ m + 1 by omega).eq_or_lt with hi | hi
        · rw [hi, hqm, if_neg (by omega)]
        · rw [hzqi (i + 1) (by omega)]
          split_ifs <;> omega
      have h3 := hzqi i (by omega)
      simp only [hzr, hzq, show 2 * (i + 1) = 2 * i + 2 by ring] at h1 h2 h3
      simp only [show 2 * i + 1 + 1 = 2 * i + 2 by ring, show 2 * i + 1 + 2 = 2 * i + 3 by ring,
        show 2 * i + 2 + 2 = 2 * i + 3 + 1 by ring] at h1 h2 h3 ⊢
      split_ifs at h1 h2 h3 <;> omega
  · exact .inl (by
      rw [hp, show α r + β r * (X + 1) - (α r + β r * X) = β r by ring,
        abs_of_nonneg (by omega)] at h3
      exact h3)

/-- **The wave from the part `q`, below the mean.** -/
theorem kept_below {γ : C(ℝ, L)} (hT₀ : F.IsTautCircle γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 3 ≤ β r) (hcr : IsCoprime (α r) (β r))
    {e X k k' α₀ P : ℤ} (he1 : α q + 2 * e = -1) (hk : stripPart k = q) (hk' : stripPart k' = r)
    {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {s : ℤ → ℝ}
    (hw : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (horbit : HasCommutatorWords F γ q r W)
    {S T : Set (ℝ × ℝ)} (hS : IsStripRel S) (hT : IsStripRel T)
    (hSk : ∀ p ∈ S, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ k)
    (hTk : ∀ p ∈ T, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ k')
    (he : HasLevel S e) (he' : HasLevel S (e + 1)) (hX : HasLevel T X) (hX' : HasLevel T (X + 1))
    {m : ℕ} (hm : ((m + 2 : ℕ) : ℤ) = P) {z : ℕ → ℝ} (hz : IsStripPath T S (m + 2) z)
    (hzα : ⌊z (2 * (m + 2))⌋ = ⌊z 0⌋ + α₀)
    (hy : IsStripPath S T (m + 2) (waveHeights c a b P s))
    (hlow : ∃ i ≤ m, ⌊waveHeights c a b P s (2 * i + 3)⌋ =
      ⌊waveHeights c a b P s (2 * i + 2)⌋ + e)
    (hhigh : ∃ i ≤ m, ⌊waveHeights c a b P s (2 * i + 3)⌋ =
      ⌊waveHeights c a b P s (2 * i + 2)⌋ + (e + 1))
    (hδ : α₀ < P * (e + X + 1)) (hmid : F.IsMiddleLevel γ k e X) :
    β r = 3 ∨ ∃ below n, IsWaveFloors c b k P α₀ s below n ∧ IsKeptFloors α β q r e n := by
  set y := waveHeights c a b P s with hydef
  set yq : ℕ → ℤ := fun i => ⌊y (2 * i + 1)⌋ - ⌊y (2 * i)⌋ with hyq
  set yr : ℕ → ℤ := fun i => ⌊y (2 * i + 2)⌋ - ⌊y (2 * i + 1)⌋ with hyr
  have hyα : ⌊y (2 * (m + 2))⌋ = ⌊y 0⌋ + α₀ := by
    rw [hydef, waveHeights, if_neg (by omega), if_pos (by push_cast at hm ⊢; omega), waveHeights,
      if_pos rfl, hw.right_im, Int.floor_add_intCast]
  have hδy : ⌊y (2 * (m + 2))⌋ < ⌊y 0⌋ + ((m + 2 : ℕ) : ℤ) * (e + X + 1) := by
    rw [hyα, hm]; linarith
  have hδz : ⌊z (2 * (m + 2))⌋ < ⌊z 0⌋ + ((m + 2 : ℕ) : ℤ) * (X + e + 1) := by
    rw [hzα, hm, show X + e + 1 = e + X + 1 by ring]; linarith
  have hqv : ∀ i < m + 2, (yq i = e ∨ yq i = e + 1) ∧ (i = 0 → yq i = e) := fun i hi => by
    obtain ⟨h1, h2⟩ := hy.step_even hS he he' hi
    exact ⟨by simp only [hyq]; omega, fun h => by have := h2 h; simp only [hyq]; omega⟩
  have hrv : ∀ i < m + 2, (yr i = X ∨ yr i = X + 1) ∧ (i = m + 1 → yr i = X + 1) := fun i hi => by
    obtain ⟨h1, h2⟩ := hy.step_odd hT hX hX' hi
    exact ⟨by simp only [hyr]; omega, fun h => by have := h2 (by omega); simp only [hyr]; omega⟩
  -- a high crossing of `q` has low ones of `r` beside it
  have hbefore : ∀ i ≤ m, yq (i + 1) = e + 1 → yr i = X := fun i hi hi' => by
    refine ((hrv i (by omega)).1).resolve_right fun hX1 => ?_
    simp only [hyq, hyr, show 2 * (i + 1) = 2 * i + 2 by ring] at hi' hX1
    exact hy.false_of_high_high (by omega) hS he he' hT hX hX' hδy (hy.odd_mem i (by omega))
      (hy.even_mem (i + 1) (by omega)) (hy.isGap _ (by omega) (by omega)) (by omega)
      (by rw [show 2 * (i + 1) = 2 * i + 2 by ring]; omega)
  have hafter : ∀ i ≤ m + 1, 0 < i → yq i = e + 1 → yr i = X := fun i hi _ hi' => by
    refine ((hrv i (by omega)).1).resolve_right fun hX1 => ?_
    simp only [hyq, hyr] at hi' hX1
    exact hz.false_of_high_high (by omega) hT hX hX' hS he he' hδz (hy.even_mem i (by omega))
      (hy.odd_mem i (by omega)) (hy.isGap _ (by omega) (by omega)) (by omega) (by omega)
  have hyqm : yq (m + 1) = e := ((hqv (m + 1) (by omega)).1).resolve_right fun h => by
    have := hafter (m + 1) le_rfl (by omega) h
    have := (hrv (m + 1) (by omega)).2 rfl
    omega
  -- the run in the word
  obtain ⟨φ, n, g, rest, N₀, hn, hN₀, -, hg, htight, hconj⟩ :=
    hT₀.exists_run hfin hq hr hqr hM hβq hcq (by omega) hcr hk he1
      (let ⟨p, hp, g1, g2, hl⟩ := he; ⟨p, hSk p hp g1 g2, g1, g2, hl⟩)
      (let ⟨p, hp, g1, g2, hl⟩ := he'; ⟨p, hSk p hp g1 g2, g1, g2, hl⟩) hmid hk'
      (let ⟨p, hp, g1, g2, hl⟩ := hX; ⟨p, hTk p hp g1 g2, g1, g2, hl⟩)
      (.inl ⟨let ⟨p, hp, g1, g2, hl⟩ := hX'; ⟨p, hTk p hp g1 g2, g1, g2, hl⟩, hβr⟩)
      horbit hw.isReturn hw.straight hw.le_left hw.right_le hw.length_le (m := m)
      (by push_cast at hm; omega) (o := 2) (.inr ⟨rfl, hk⟩)
  set σ : ℕ → Bool := fun i => decide (yq (i + 1) = e + 1) with hσ
  set ρ : ℕ → ℤ := fun i => α r + β r * yr (i + 1) with hρ
  have hflo : ∀ (l : ℕ) (j : ℤ), (l : ℤ) = j → 0 < l → l < 2 * (m + 2) →
      ⌊(c (s j)).im⌋ = ⌊y l⌋ := fun l j hlj h0 h1 => by
    rw [hydef, waveHeights_of_mem h0 (by push_cast at hm; omega), hlj]
  have hsyl : ∀ i ≤ m, decide (⌊(c (s (2 + 2 * (i : ℤ) + 1))).im⌋ =
      ⌊(c (s (2 + 2 * (i : ℤ)))).im⌋ + (e + 1)) = σ i := fun i hi => by
    rw [hflo (2 * (i + 1) + 1) (2 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * (i + 1)) (2 + 2 * (i : ℤ)) (by push_cast; ring) (by omega) (by omega), hσ,
      decide_eq_decide]
    simp only [hyq]
    omega
  have hgap : ∀ i < m, α r + β r * (⌊(c (s (2 + 2 * (i : ℤ) + 2))).im⌋ -
      ⌊(c (s (2 + 2 * (i : ℤ) + 1))).im⌋) = ρ i := fun i hi => by
    rw [hflo (2 * (i + 1) + 2) (2 + 2 * (i : ℤ) + 2) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * (i + 1) + 1) (2 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega)]
  rw [List.map_congr_left (g := fun i => (σ i, ρ i)) fun i hi => Prod.ext
    (hsyl i (List.mem_range.1 hi).le) (hgap i (List.mem_range.1 hi)), hsyl m le_rfl] at htight hconj
  set p := α r + β r * X with hp
  have hp0 : p ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcr
    have := Int.le_of_dvd one_pos
      (show β r ∣ 1 from ⟨v - u * X, by linear_combination u * h0 - huv⟩)
    omega
  have hσval : ∀ i ≤ m, (σ i = true ↔ yq (i + 1) = e + 1) ∧ (σ i = false ↔ yq (i + 1) = e) :=
    fun i hi => by
    have := (hqv (i + 1) (by omega)).1
    refine ⟨decide_eq_true_iff, ?_⟩
    rw [hσ, decide_eq_false_iff_not]
    constructor <;> intro <;> omega
  obtain ⟨A, hA, hsign, hunit, hcase⟩ := exists_run_pattern φ hn (σ := σ) (ρ := ρ) (g := g)
    (rest := rest) (p := p) (p' := α r + β r * (X + 1)) htight hconj hp0
    (by rw [hp, show α r + β r * X - (α r + β r * (X + 1)) = -β r by ring, abs_neg,
          abs_of_nonneg (by omega)]
        exact hβr)
    (fun i hi => by
      rcases (hrv (i + 1) (by omega)).1 with g | g <;> simp [hρ, hp, g]) true
    (fun i hi h => by
      simp only [hρ, hp]
      rcases h with h | h
      · rw [hafter (i + 1) (by omega) (by omega) ((hσval i hi.le).1.1 h)]
      · rw [hbefore (i + 1) hi ((hσval (i + 1) hi).1.1 h)])
    (.inr ((hσval m le_rfl).2.2 hyqm))
    (let ⟨i, hi, h⟩ := hhigh; ⟨i, hi, (hσval i hi).1.2 (by
      simp only [hyq, show 2 * (i + 1) = 2 * i + 2 by ring,
        show 2 * i + 2 + 1 = 2 * i + 3 from rfl]; omega)⟩)
    (let ⟨i, hi, h⟩ := hlow; ⟨i, hi, (hσval i hi).2.2 (by
      simp only [hyq, show 2 * (i + 1) = 2 * i + 2 by ring,
        show 2 * i + 2 + 1 = 2 * i + 3 from rfl]; omega)⟩)
    (fun hr0 hm1 => by
      subst hm1
      refine ⟨N₀, hN₀, ?_⟩
      have h1 : yq 1 = e + 1 := by
        obtain ⟨i, hi, h⟩ := hhigh
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · simp only [hyq]; norm_num at h ⊢; omega
        · simp only [hyq] at hyqm; norm_num at h hyqm; omega
      rw [hg rfl hr0, hflo 2 2 (by norm_num) (by omega) (by omega),
        hflo 1 1 (by norm_num) (by omega) (by omega), hp, ← hbefore 0 (by omega) h1])
  have hyqi : ∀ i ≤ m, yq (i + 1) = if i ≤ A then e + 1 else e := fun i hi => by
    split_ifs with h
    · exact (hσval i hi).1.1 (by simp [hsign i hi, h])
    · exact (hσval i hi).2.1 (by simp [hsign i hi, h])
  have hfirst : yr 0 = X := hbefore 0 (Nat.zero_le _) (by simp [hyqi 0 (Nat.zero_le _)])
  have hpar : ∀ l : ℕ, (stripPart (k + l) = r ↔ ¬Even l) ∧ (stripPart (k + l) = q ↔ Even l) :=
    fun l => by
      rw [stripPart_add hq hr hqr hk]
      by_cases hl : Even l <;> simp [hl, hqr, hqr.symm]
  have hlast := (hrv (m + 1) (by omega)).2 rfl
  rcases hcase with hall | ⟨hval, hA1 | h3⟩
  · -- one level in `r`, moved down at the spots
    refine .inr (exists_isKeptFloors_of_band hw.right_im hm (by omega) (.inr rfl)
      (by rw [hp] at hunit; exact hunit) true fun l hl hlr => ?_)
    obtain ⟨i, rfl⟩ : ∃ i, l = 2 * i + 1 := Nat.not_even_iff_odd.1 ((hpar l).1.1 hlr)
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · simp only [hyr] at hlast
      simp [waveStep, ← hydef, show 2 * (m + 1) + 1 + 1 = 2 * (m + 2) by ring]
      simp only [show 2 * (m + 1) + 2 = 2 * (m + 2) by ring] at hlast
      omega
    · rw [waveStep_eq (by omega) (by omega)]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hfirst
      · have := hall (i - 1) (by omega)
        simp only [hρ, hp, show i - 1 + 1 = i by omega] at this
        exact level_eq_of_winding hβr this
  · -- the twin
    simp only [cond_true] at hval hA1
    subst hA1
    refine .inr (exists_isKeptFloors_of_twin (l := X) hw.right_im hm (by omega)
      (by rw [hp] at hunit; exact hunit) fun l hl hlq => ?_)
    have hstep0 : ∀ i, waveStep y (m + 2) false i = ⌊y (i + 1)⌋ - ⌊y i⌋ := fun i => by
      simp [waveStep]
    have hq0 := (hqv 0 (by omega)).2 rfl
    obtain ⟨i, rfl⟩ : ∃ i, l = 2 * i := (hpar l).2.1 hlq |>.exists_two_nsmul |>.imp fun i h => by
      simpa using h
    have hqi := hqv i (by omega)
    rw [hstep0, hstep0, hstep0]
    refine ⟨hqi.1, ?_⟩
    have h1 : yq i = if i = 1 then e + 1 else e := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simpa using hq0
      · have := hyqi (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        rw [this]
        split_ifs <;> omega
    have h2 : yr i = if i ≤ 1 then X else X + 1 := by
      rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
      · rw [hlast, if_neg (by omega)]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simpa using hfirst
      · refine level_eq_of_winding (a := α r) hβr ?_
        have := hval (i - 1) (by omega)
        simp only [hρ, hp, show i - 1 + 1 = i by omega] at this
        rw [this]
        split_ifs <;> first | rfl | omega
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [show (2 * (m + 1) + 2) = 2 * (m + 2) by ring, Nat.mod_self,
        Nat.mod_eq_of_lt (show 2 * (m + 1) + 1 < 2 * (m + 2) by omega)]
      simp only [hyr, hyq, show 2 * (m + 1) + 2 = 2 * (m + 2) by ring] at hq0 h1 h2
      simp only [show 2 * (m + 1) + 1 + 1 = 2 * (m + 2) by ring]
      norm_num at hq0 ⊢
      split_ifs at h1 h2 <;> omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have h3 := hyqi i (by omega)
      simp only [hyr, hyq, show 2 * (i + 1) = 2 * i + 2 by ring] at h1 h2 h3
      simp only [show 2 * i + 1 + 1 = 2 * i + 2 by ring] at h1 h2 h3 ⊢
      split_ifs at h1 h2 h3 <;> omega
  · exact .inl (by
      rw [hp, show α r + β r * X - (α r + β r * (X + 1)) = -β r by ring, abs_neg,
        abs_of_nonneg (by omega)] at h3
      exact h3)

end LevelFrame

end Manifold3.SeifertIsotopy
