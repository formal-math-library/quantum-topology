/-
The floors of one of two straight waves beside a part of multiplicity three.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ThreePattern
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightChoice

/-!
# Kept floors or three floors

Where the part `r` has multiplicity three, the two gaps of the run of a straight wave may differ by
three: the run then has one inner gap on one side of its change of sign, and the floors of the wave
are three floors or a twin of three floors.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.kept_or_three_above`,
  `Manifold3.SeifertIsotopy.LevelFrame.kept_or_three_below`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_keptFloors_or_three`
-/

open Set Function List
open FreeGroup (of syllableProd IsTight)

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- **The wave from the part `r`, above the mean**, keeps a level or has three floors. -/
theorem kept_or_three_above {γ' : C(ℝ, L)} (hT' : F.IsTautCircle γ')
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
    ∃ below n, IsWaveFloors c' b' k' P α₀ s' below n ∧
      (IsKeptFloors α β q r e n ∨ β r = 3 ∧ IsThreePattern α P q r e n) := by
  suffices h : (∃ f n, IsWaveFloors c' b' k' P α₀ s' f n ∧ IsKeptFloors α β q r e n) ∨
      β r = 3 ∧ ∃ f n, IsWaveFloors c' b' k' P α₀ s' f n ∧ IsThreePattern α P q r e n by
    obtain ⟨f, n, h1, h2⟩ | ⟨h3, f, n, h1, h2⟩ := h
    exacts [⟨f, n, h1, .inl h2⟩, ⟨f, n, h1, .inr ⟨h3, h2⟩⟩]
  set z := waveHeights c' a' b' P s' with hzdef
  set d : Bool → ℕ → ℤ := waveStep z (m + 2) with hd
  have hd0 : ∀ i, d false i = ⌊z (i + 1)⌋ - ⌊z i⌋ := fun i => by simp [hd, waveStep]
  have hdb : ∀ i, d true i = d false i + (if i = 0 then 1 else 0) -
      (if i + 1 = 2 * (m + 2) then 1 else 0) := fun i => waveStep_true z (m + 2) i
  have hzα : ⌊z (2 * (m + 2))⌋ = ⌊z 0⌋ + α₀ := by
    rw [hzdef, waveHeights, if_neg (by omega), if_pos (by push_cast at hm ⊢; omega), waveHeights,
      if_pos rfl, hw'.right_im, Int.floor_add_intCast]
  have hδy : ⌊y 0⌋ + ((m + 2 : ℕ) : ℤ) * (e + X + 1) < ⌊y (2 * (m + 2))⌋ := by
    rw [hyα, hm]; linarith
  have hδz : ⌊z 0⌋ + ((m + 2 : ℕ) : ℤ) * (X + e + 1) < ⌊z (2 * (m + 2))⌋ := by
    rw [hzα, hm, show X + e + 1 = e + X + 1 by ring]; linarith
  have hqv : ∀ i < m + 2, (d false (2 * i + 1) = e ∨ d false (2 * i + 1) = e + 1) ∧
      (i = m + 1 → d false (2 * i + 1) = e + 1) := fun i hi => by
    obtain ⟨h1, h2⟩ := hz.step_odd hS he he' hi
    rw [hd0, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]
    exact ⟨by omega, fun h => by have := h2 (by omega); omega⟩
  have hrv : ∀ i < m + 2, (d false (2 * i) = X ∨ d false (2 * i) = X + 1) ∧
      (i = 0 → d false (2 * i) = X) := fun i hi => by
    obtain ⟨h1, h2⟩ := hz.step_even hT hX hX' hi
    rw [hd0]
    exact ⟨by omega, fun h => by have := h2 h; omega⟩
  -- a low crossing of `q` has high ones of `r` beside it
  have hafter : ∀ i ≤ m, d false (2 * i + 1) = e → d false (2 * (i + 1)) = X + 1 := fun i hi hi' =>
    by
    refine ((hrv (i + 1) (by omega)).1).resolve_left fun hX0 => ?_
    simp only [hd0, show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]
      at hi' hX0
    exact hz.false_of_low_low (by omega) hT hX hX' hS he he' hδz (hz.odd_mem i (by omega))
      (hz.even_mem (i + 1) (by omega)) (by omega)
      (by rw [show 2 * (i + 1) = 2 * i + 2 by ring]; omega)
  have hbefore : ∀ i ≤ m + 1, d false (2 * i + 1) = e → d false (2 * i) = X + 1 :=
      fun i hi hi' => by
    refine ((hrv i (by omega)).1).resolve_left fun hX0 => ?_
    simp only [hd0, show 2 * i + 1 + 1 = 2 * i + 2 from rfl] at hi' hX0
    exact hy.false_of_low_low (by omega) hS he he' hT hX hX' hδy (hz.even_mem i (by omega))
      (hz.odd_mem i (by omega)) (by omega) (by omega)
  have hq0 : d false (2 * 0 + 1) = e + 1 := ((hqv 0 (by omega)).1).resolve_left fun h => by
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
  set σ : ℕ → Bool := fun i => decide (d false (2 * i + 1) = e + 1) with hσ
  set ρ : ℕ → ℤ := fun i => α r + β r * d false (2 * (i + 1)) with hρ
  have hflo : ∀ (l : ℕ) (j : ℤ), (l : ℤ) = j → 0 < l → l < 2 * (m + 2) →
      ⌊(c' (s' j)).im⌋ = ⌊z l⌋ := fun l j hlj h0 h1 => by
    rw [hzdef, waveHeights_of_mem h0 (by push_cast at hm; omega), hlj]
  have hsyl : ∀ i ≤ m, decide (⌊(c' (s' (1 + 2 * (i : ℤ) + 1))).im⌋ =
      ⌊(c' (s' (1 + 2 * (i : ℤ)))).im⌋ + (e + 1)) = σ i := fun i hi => by
    rw [hflo (2 * i + 2) (1 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * i + 1) (1 + 2 * (i : ℤ)) (by push_cast; ring) (by omega) (by omega), hσ,
      decide_eq_decide, hd0, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]
    omega
  have hgap : ∀ i < m, α r + β r * (⌊(c' (s' (1 + 2 * (i : ℤ) + 2))).im⌋ -
      ⌊(c' (s' (1 + 2 * (i : ℤ) + 1))).im⌋) = ρ i := fun i hi => by
    rw [hflo (2 * (i + 1) + 1) (1 + 2 * (i : ℤ) + 2) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * (i + 1)) (1 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega),
      ]
    simp only [hρ, hd0]
  rw [List.map_congr_left (g := fun i => (σ i, ρ i)) fun i hi => Prod.ext
    (hsyl i (List.mem_range.1 hi).le) (hgap i (List.mem_range.1 hi)), hsyl m le_rfl] at htight hconj
  set p := α r + β r * (X + 1) with hp
  have hdiff : p - (α r + β r * X) = β r := by rw [hp]; ring
  have hp0 : p ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcr
    have := Int.le_of_dvd one_pos
      (show β r ∣ 1 from ⟨v - u * (X + 1), by linear_combination u * h0 - huv⟩)
    omega
  have hσval : ∀ i ≤ m, (σ i = true ↔ d false (2 * i + 1) = e + 1) ∧
      (σ i = false ↔ d false (2 * i + 1) = e) := fun i hi => by
    have := (hqv i (by omega)).1
    refine ⟨decide_eq_true_iff, ?_⟩
    rw [hσ, decide_eq_false_iff_not]
    constructor <;> intro <;> omega
  obtain ⟨A, hA, hsign, hunit, hcase⟩ := exists_run_pattern φ hn (σ := σ) (ρ := ρ) (g := g)
    (rest := rest) (p := p) (p' := α r + β r * X) htight hconj hp0
    (by rw [hdiff, abs_of_nonneg (by omega)]; exact hβr)
    (fun i hi => by
      rcases (hrv (i + 1) (by omega)).1 with g | g <;> simp [hρ, hp, g]) false
    (fun i hi h => by
      simp only [hρ, hp]
      rcases h with h | h
      · rw [hafter i hi.le ((hσval i hi.le).2.1 h)]
      · rw [hbefore (i + 1) (by omega) ((hσval (i + 1) hi).2.1 h)])
    (.inl ((hσval 0 (Nat.zero_le _)).1.2 hq0))
    (let ⟨i, hi, h⟩ := hhigh; ⟨i, hi, (hσval i hi).1.2 (by
      rw [hd0, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]; omega)⟩)
    (let ⟨i, hi, h⟩ := hlow; ⟨i, hi, (hσval i hi).2.2 (by
      rw [hd0, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]; omega)⟩)
    (fun _ hm1 => by
      subst hm1
      refine ⟨N₀, hN₀, ?_⟩
      have h1 : d false (2 * 1 + 1) = e := by
        obtain ⟨i, hi, h⟩ := hlow
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · rw [hd0] at hq0; norm_num at h hq0; omega
        · rw [hd0]; norm_num at h ⊢; omega
      rw [hg rfl, hflo 5 (2 * P - 1) (by push_cast at hm; omega) (by omega) (by omega),
        hflo 4 (2 * P - 2) (by push_cast at hm; omega) (by omega) (by omega), hp,
        ← hafter 1 le_rfl h1, hd0])
  -- all the steps
  have hQ : ∀ j < m + 2, d false (2 * j + 1) = if A < j ∧ j ≤ m then e else e + 1 := fun j hj => by
    rcases (show j ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [(hqv _ hj).2 rfl, if_neg (by omega)]
    have h := hsign j (by omega)
    split_ifs with hc
    · exact (hσval j (by omega)).2.1 (by simp [h, hc.1.not_ge])
    · exact (hσval j (by omega)).1.1 (by simp [h]; omega)
  have hR0 := (hrv 0 (by omega)).2 rfl
  have hlast : d false (2 * (m + 1)) = X + 1 :=
    hafter m le_rfl (by rw [hQ m (by omega), if_pos ⟨hA, le_rfl⟩])
  have hpar : ∀ i : ℕ, stripPart (k' + i) = if Even i then r else q := fun i => by
    rw [stripPart_add hr hq hqr.symm hk']
    simp [Int.even_coe_nat]
  have hband : (∀ i < m, ρ i = p) →
      ∃ f n, IsWaveFloors c' b' k' P α₀ s' f n ∧ IsKeptFloors α β q r e n := fun hall => by
    refine exists_isKeptFloors_of_band hw'.right_im hm (by omega) (.inr rfl)
      (by rw [hp] at hunit; exact hunit) true fun l hl hlr => ?_
    obtain ⟨i, rfl⟩ : Even l := by
      by_contra h
      exact hqr (by rw [hpar, if_neg h] at hlr; exact hlr)
    show d true (i + i) = X + 1
    rw [hdb, ← two_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hR0]; simp; omega
    rw [if_neg (by omega), if_neg (by omega), add_zero, sub_zero]
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · exact hlast
    · have := hall (i - 1) (by omega)
      simp only [hρ, hp, show i - 1 + 1 = i by omega] at this
      exact level_eq_of_winding hβr this
  rcases hcase with hall | ⟨hval, -⟩
  · exact .inl (hband hall)
  rcases Nat.eq_zero_or_pos A with rfl | hA0
  · exact .inl (hband fun i hi => by simpa using hval i hi)
  have hR : ∀ j < m + 2, d false (2 * j) = if j ≤ A then X else X + 1 := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hR0, if_pos (Nat.zero_le _)]
    rcases (show j ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [hlast, if_neg (by omega)]
    refine level_eq_of_winding (a := α r) hβr ?_
    have := hval (j - 1) (by omega)
    simp only [hρ, hp, cond_false, show j - 1 + 1 = j by omega] at this
    rw [this]
    split_ifs <;> first | rfl | omega
  rcases (show A + 1 ≤ m by omega).eq_or_lt with hAm | hAm
  · -- the twin of a band
    refine .inl (exists_isKeptFloors_of_twin (l := X + 1) hw'.right_im hm (by omega)
      (by rw [hp] at hunit; exact hunit) fun l hl hlq => ?_)
    obtain ⟨i, rfl⟩ : ∃ i, l = 2 * i + 1 := Nat.not_even_iff_odd.1 fun h =>
      hqr (by rw [hpar, if_pos h] at hlq; exact hlq.symm)
    refine ⟨(hqv i (by omega)).1, ?_⟩
    show d false (2 * i + 1) + d false ((2 * i + 1 + 1) % (2 * (m + 2))) +
      d false ((2 * i + 1 + 2) % (2 * (m + 2))) = X + 1 + (2 * e + 1)
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [show 2 * (m + 1) + 1 + 1 = 2 * (m + 2) by ring, Nat.mod_self,
        show 2 * (m + 1) + 1 + 2 = 2 * 0 + 1 + 2 * (m + 2) by ring, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), hQ _ (by omega), hQ 0 (by omega),
        show (0 : ℕ) = 2 * 0 from rfl, hR 0 (by omega)]
      split_ifs <;> omega
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hQ i (by omega),
        hQ (i + 1) (by omega), hR (i + 1) (by omega)]
      split_ifs <;> omega
  -- one side is short
  obtain ⟨h3p, hshort⟩ := short_side_of_run φ hn htight hconj
    (p := p) (p' := α r + β r * X) (by rw [hdiff, abs_of_nonneg (by omega)]; exact hβr) hA hsign
    false hval (by omega) (by omega)
  obtain ⟨h3, hp1⟩ : β r = 3 ∧ p = 1 := by rw [hdiff] at h3p; omega
  have hl : α r + 3 * (X + 1) = 1 := by rw [hp, h3] at hp1; exact hp1
  refine .inr ⟨h3, ?_⟩
  rcases hshort with rfl | rfl
  · refine exists_threePattern_of_steps hq hw'.right_im hm (by omega) true false rfl (.inl rfl) hl
      (i₀ := 2) (by omega) (by rw [hpar, if_pos even_two]) ?_ (fun i hi hne hir => ?_)
      fun i hi hiq => ?_
    · show d true 2 = X + 1 - 1
      rw [hdb, if_neg (by omega), if_neg (by omega), show 2 = 2 * 1 from rfl, hR 1 (by omega),
        if_pos le_rfl]
      omega
    · show d true i = X + 1
      obtain ⟨j, rfl⟩ : Even i := by
        by_contra h
        exact hqr (by rw [hpar, if_neg h] at hir; exact hir)
      rw [hdb, ← two_mul, hR j (by omega)]
      split_ifs <;> omega
    · show α q + 2 * d true i = _
      obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j + 1 := Nat.not_even_iff_odd.1 fun h =>
        hqr (by rw [hpar, if_pos h] at hiq; exact hiq.symm)
      rw [hdb, hQ j (by omega), Nat.mod_eq_of_lt (show 2 + 1 < 2 * (m + 2) by omega)]
      rcases (show j ≤ m + 1 by omega).eq_or_lt with rfl | hlt
      · rw [show 2 * (m + 1) + 1 + 1 = 2 * (m + 2) by ring, Nat.mod_self]
        rw [if_neg (show ¬(0 = 2 ∨ 2 + 1 = 2 * (m + 1) + 1) by omega)]
        split_ifs <;> first | omega | simp at *
      · rw [Nat.mod_eq_of_lt (show 2 * j + 1 + 1 < 2 * (m + 2) by omega)]
        split_ifs <;> first | omega | simp at *
  · refine exists_threePattern_of_steps hq hw'.right_im hm (by omega) false true rfl (.inl rfl) hl
      (i₀ := 2 * (A + 2)) (by omega) (by rw [hpar, if_pos (even_two_mul _)]) ?_
      (fun i hi hne hir => ?_) fun i hi hiq => ?_
    · show twinStep q e k' (A + 2 + 2) (d false) (2 * (A + 2)) = X + 1 - 1
      rw [twinStep, hpar, if_pos (even_two_mul _), if_neg hqr.symm,
        show 2 * (A + 2) + (2 * (A + 2 + 2) - 1) = 2 * (A + 1) + 1 + 2 * (A + 2 + 2) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        hQ (A + 1) (by omega), hQ (A + 2) (by omega), hR (A + 2) (by omega)]
      split_ifs <;> omega
    · show twinStep q e k' (A + 2 + 2) (d false) i = X + 1
      obtain ⟨j, rfl⟩ : Even i := by
        by_contra h
        exact hqr (by rw [hpar, if_neg h] at hir; exact hir)
      rw [← two_mul] at hne hi ⊢
      rw [twinStep, hpar, if_pos (even_two_mul _), if_neg hqr.symm,
        Nat.mod_eq_of_lt (show 2 * j + 1 < 2 * (A + 2 + 2) by omega)]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [show 2 * 0 + (2 * (A + 2 + 2) - 1) = 2 * (A + 3) + 1 by omega,
          Nat.mod_eq_of_lt (by omega), hQ (A + 3) (by omega), hQ 0 (by omega), hR 0 (by omega)]
        split_ifs <;> omega
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        rw [show 2 * (l + 1) + (2 * (A + 2 + 2) - 1) = 2 * l + 1 + 2 * (A + 2 + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hQ l (by omega), hQ (l + 1) (by omega),
          hR (l + 1) (by omega)]
        split_ifs <;> omega
    · show α q + 2 * twinStep q e k' (A + 2 + 2) (d false) i = _
      rw [twinStep, if_pos hiq]
      obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j + 1 := Nat.not_even_iff_odd.1 fun h =>
        hqr (by rw [hpar, if_pos h] at hiq; exact hiq.symm)
      rw [hQ j (by omega), Nat.mod_eq_of_lt (show 2 * (A + 2) + 1 < 2 * (A + 2 + 2) by omega)]
      rcases (show j ≤ A + 3 by omega).eq_or_lt with rfl | hlt
      · rw [show 2 * (A + 3) + 1 + 1 = 2 * (A + 2 + 2) by ring, Nat.mod_self]
        split_ifs <;> first | omega | simp at *
      · rw [Nat.mod_eq_of_lt (show 2 * j + 1 + 1 < 2 * (A + 2 + 2) by omega)]
        split_ifs <;> omega

/-- **The wave from the part `q`, below the mean**, keeps a level or has three floors. -/
theorem kept_or_three_below {γ : C(ℝ, L)} (hT₀ : F.IsTautCircle γ)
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
    ∃ below n, IsWaveFloors c b k P α₀ s below n ∧
      (IsKeptFloors α β q r e n ∨ β r = 3 ∧ IsThreePattern α P q r e n) := by
  suffices h : (∃ f n, IsWaveFloors c b k P α₀ s f n ∧ IsKeptFloors α β q r e n) ∨
      β r = 3 ∧ ∃ f n, IsWaveFloors c b k P α₀ s f n ∧ IsThreePattern α P q r e n by
    obtain ⟨f, n, h1, h2⟩ | ⟨h3, f, n, h1, h2⟩ := h
    exacts [⟨f, n, h1, .inl h2⟩, ⟨f, n, h1, .inr ⟨h3, h2⟩⟩]
  set y := waveHeights c a b P s with hydef
  set d : Bool → ℕ → ℤ := waveStep y (m + 2) with hd
  have hd0 : ∀ i, d false i = ⌊y (i + 1)⌋ - ⌊y i⌋ := fun i => by simp [hd, waveStep]
  have hdb : ∀ i, d true i = d false i + (if i = 0 then 1 else 0) -
      (if i + 1 = 2 * (m + 2) then 1 else 0) := fun i => waveStep_true y (m + 2) i
  have hyα : ⌊y (2 * (m + 2))⌋ = ⌊y 0⌋ + α₀ := by
    rw [hydef, waveHeights, if_neg (by omega), if_pos (by push_cast at hm ⊢; omega), waveHeights,
      if_pos rfl, hw.right_im, Int.floor_add_intCast]
  have hδy : ⌊y (2 * (m + 2))⌋ < ⌊y 0⌋ + ((m + 2 : ℕ) : ℤ) * (e + X + 1) := by
    rw [hyα, hm]; linarith
  have hδz : ⌊z (2 * (m + 2))⌋ < ⌊z 0⌋ + ((m + 2 : ℕ) : ℤ) * (X + e + 1) := by
    rw [hzα, hm, show X + e + 1 = e + X + 1 by ring]; linarith
  have hqv : ∀ i < m + 2, (d false (2 * i) = e ∨ d false (2 * i) = e + 1) ∧
      (i = 0 → d false (2 * i) = e) := fun i hi => by
    obtain ⟨h1, h2⟩ := hy.step_even hS he he' hi
    rw [hd0]
    exact ⟨by omega, fun h => by have := h2 h; omega⟩
  have hrv : ∀ i < m + 2, (d false (2 * i + 1) = X ∨ d false (2 * i + 1) = X + 1) ∧
      (i = m + 1 → d false (2 * i + 1) = X + 1) := fun i hi => by
    obtain ⟨h1, h2⟩ := hy.step_odd hT hX hX' hi
    rw [hd0, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]
    exact ⟨by omega, fun h => by have := h2 (by omega); omega⟩
  -- a high crossing of `q` has low ones of `r` beside it
  have hbefore : ∀ i ≤ m, d false (2 * (i + 1)) = e + 1 → d false (2 * i + 1) = X := fun i hi hi' =>
    by
    refine ((hrv i (by omega)).1).resolve_right fun hX1 => ?_
    simp only [hd0, show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 1 + 1 = 2 * i + 2 from rfl]
      at hi' hX1
    exact hy.false_of_high_high (by omega) hS he he' hT hX hX' hδy (hy.odd_mem i (by omega))
      (hy.even_mem (i + 1) (by omega)) (hy.isGap _ (by omega) (by omega)) (by omega)
      (by rw [show 2 * (i + 1) = 2 * i + 2 by ring]; omega)
  have hafter : ∀ i ≤ m + 1, 0 < i → d false (2 * i) = e + 1 → d false (2 * i + 1) = X :=
      fun i hi _ hi' => by
    refine ((hrv i (by omega)).1).resolve_right fun hX1 => ?_
    simp only [hd0, show 2 * i + 1 + 1 = 2 * i + 2 from rfl] at hi' hX1
    exact hz.false_of_high_high (by omega) hT hX hX' hS he he' hδz (hy.even_mem i (by omega))
      (hy.odd_mem i (by omega)) (hy.isGap _ (by omega) (by omega)) (by omega) (by omega)
  have hqm : d false (2 * (m + 1)) = e := ((hqv (m + 1) (by omega)).1).resolve_right fun h => by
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
  set σ : ℕ → Bool := fun i => decide (d false (2 * (i + 1)) = e + 1) with hσ
  set ρ : ℕ → ℤ := fun i => α r + β r * d false (2 * (i + 1) + 1) with hρ
  have hflo : ∀ (l : ℕ) (j : ℤ), (l : ℤ) = j → 0 < l → l < 2 * (m + 2) →
      ⌊(c (s j)).im⌋ = ⌊y l⌋ := fun l j hlj h0 h1 => by
    rw [hydef, waveHeights_of_mem h0 (by push_cast at hm; omega), hlj]
  have hsyl : ∀ i ≤ m, decide (⌊(c (s (2 + 2 * (i : ℤ) + 1))).im⌋ =
      ⌊(c (s (2 + 2 * (i : ℤ)))).im⌋ + (e + 1)) = σ i := fun i hi => by
    rw [hflo (2 * (i + 1) + 1) (2 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * (i + 1)) (2 + 2 * (i : ℤ)) (by push_cast; ring) (by omega) (by omega), hσ,
      decide_eq_decide, hd0]
    omega
  have hgap : ∀ i < m, α r + β r * (⌊(c (s (2 + 2 * (i : ℤ) + 2))).im⌋ -
      ⌊(c (s (2 + 2 * (i : ℤ) + 1))).im⌋) = ρ i := fun i hi => by
    rw [hflo (2 * (i + 1) + 1 + 1) (2 + 2 * (i : ℤ) + 2) (by push_cast; ring) (by omega) (by omega),
      hflo (2 * (i + 1) + 1) (2 + 2 * (i : ℤ) + 1) (by push_cast; ring) (by omega) (by omega)]
    simp only [hρ, hd0]
  rw [List.map_congr_left (g := fun i => (σ i, ρ i)) fun i hi => Prod.ext
    (hsyl i (List.mem_range.1 hi).le) (hgap i (List.mem_range.1 hi)), hsyl m le_rfl] at htight hconj
  set p := α r + β r * X with hp
  have hdiff : p - (α r + β r * (X + 1)) = -β r := by rw [hp]; ring
  have hp0 : p ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcr
    have := Int.le_of_dvd one_pos
      (show β r ∣ 1 from ⟨v - u * X, by linear_combination u * h0 - huv⟩)
    omega
  have hσval : ∀ i ≤ m, (σ i = true ↔ d false (2 * (i + 1)) = e + 1) ∧
      (σ i = false ↔ d false (2 * (i + 1)) = e) := fun i hi => by
    have := (hqv (i + 1) (by omega)).1
    refine ⟨decide_eq_true_iff, ?_⟩
    rw [hσ, decide_eq_false_iff_not]
    constructor <;> intro <;> omega
  obtain ⟨A, hA, hsign, hunit, hcase⟩ := exists_run_pattern φ hn (σ := σ) (ρ := ρ) (g := g)
    (rest := rest) (p := p) (p' := α r + β r * (X + 1)) htight hconj hp0
    (by rw [hdiff, abs_neg, abs_of_nonneg (by omega)]; exact hβr)
    (fun i hi => by
      rcases (hrv (i + 1) (by omega)).1 with g | g <;> simp [hρ, hp, g]) true
    (fun i hi h => by
      simp only [hρ, hp]
      rcases h with h | h
      · rw [hafter (i + 1) (by omega) (by omega) ((hσval i hi.le).1.1 h)]
      · rw [hbefore (i + 1) hi ((hσval (i + 1) hi).1.1 h)])
    (.inr ((hσval m le_rfl).2.2 hqm))
    (let ⟨i, hi, h⟩ := hhigh; ⟨i, hi, (hσval i hi).1.2 (by
      rw [hd0, show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 3 from rfl]
      omega)⟩)
    (let ⟨i, hi, h⟩ := hlow; ⟨i, hi, (hσval i hi).2.2 (by
      rw [hd0, show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 3 from rfl]
      omega)⟩)
    (fun hr0 hm1 => by
      subst hm1
      refine ⟨N₀, hN₀, ?_⟩
      have h1 : d false (2 * (0 + 1)) = e + 1 := by
        obtain ⟨i, hi, h⟩ := hhigh
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · rw [hd0]; norm_num at h ⊢; omega
        · rw [hd0] at hqm; norm_num at h hqm; omega
      rw [hg rfl hr0, hflo 2 2 (by norm_num) (by omega) (by omega),
        hflo 1 1 (by norm_num) (by omega) (by omega), hp, ← hbefore 0 (by omega) h1, hd0])
  -- all the steps
  have hq0 := (hqv 0 (by omega)).2 rfl
  have hQ : ∀ j < m + 2, d false (2 * j) = if 1 ≤ j ∧ j ≤ A + 1 then e + 1 else e := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hq0, if_neg (by omega)]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h := hsign i (by omega)
    split_ifs with hc
    · exact (hσval i (by omega)).1.1 (by simp [h]; omega)
    · exact (hσval i (by omega)).2.1 (by simp [h]; omega)
  have hfirst : d false (2 * 0 + 1) = X :=
    hbefore 0 (Nat.zero_le _) (by rw [hQ 1 (by omega), if_pos (by omega)])
  have hlast := (hrv (m + 1) (by omega)).2 rfl
  have hpar : ∀ i : ℕ, stripPart (k + i) = if Even i then q else r := fun i => by
    rw [stripPart_add hq hr hqr hk]
    simp [Int.even_coe_nat]
  have hodd : ∀ {i : ℕ}, stripPart (k + i) = r → ∃ j, i = 2 * j + 1 := fun {i} hi =>
    Nat.not_even_iff_odd.1 fun h => hqr (by rw [hpar, if_pos h] at hi; exact hi)
  have heven : ∀ {i : ℕ}, stripPart (k + i) = q → ∃ j, i = 2 * j := fun {i} hi => by
    obtain ⟨j, rfl⟩ : Even i := by
      by_contra h
      exact hqr (by rw [hpar, if_neg h] at hi; exact hi.symm)
    exact ⟨j, by ring⟩
  have hband : (∀ i < m, ρ i = p) →
      ∃ f n, IsWaveFloors c b k P α₀ s f n ∧ IsKeptFloors α β q r e n := fun hall => by
    refine exists_isKeptFloors_of_band hw.right_im hm (by omega) (.inr rfl)
      (by rw [hp] at hunit; exact hunit) true fun l hl hlr => ?_
    obtain ⟨i, rfl⟩ := hodd hlr
    show d true (2 * i + 1) = X
    rw [hdb]
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [hlast, if_neg (by omega), if_pos (by omega)]; ring
    rw [if_neg (by omega), if_neg (by omega), add_zero, sub_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hfirst
    · have := hall (i - 1) (by omega)
      simp only [hρ, hp, show i - 1 + 1 = i by omega] at this
      exact level_eq_of_winding hβr this
  rcases hcase with hall | ⟨hval, -⟩
  · exact .inl (hband hall)
  rcases (show A + 1 ≤ m by omega).eq_or_lt with hAm | hAm
  · exact .inl (hband fun i hi => by
      have := hval i hi
      simpa [show i ≤ A by omega] using this)
  have hR : ∀ j < m + 2, d false (2 * j + 1) = if j ≤ A + 1 then X else X + 1 := fun j hj => by
    rcases (show j ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [hlast, if_neg (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hfirst, if_pos (Nat.zero_le _)]
    refine level_eq_of_winding (a := α r) hβr ?_
    have := hval (j - 1) (by omega)
    simp only [hρ, hp, cond_true, show j - 1 + 1 = j by omega] at this
    rw [this]
    split_ifs <;> first | rfl | omega
  rcases Nat.eq_zero_or_pos A with rfl | hA0
  · -- the twin of a band
    refine .inl (exists_isKeptFloors_of_twin (l := X) hw.right_im hm (by omega)
      (by rw [hp] at hunit; exact hunit) fun l hl hlq => ?_)
    obtain ⟨i, rfl⟩ := heven hlq
    refine ⟨(hqv i (by omega)).1, ?_⟩
    show d false (2 * i) + d false ((2 * i + 1) % (2 * (m + 2))) +
      d false ((2 * i + 2) % (2 * (m + 2))) = X + (2 * e + 1)
    rw [Nat.mod_eq_of_lt (show 2 * i + 1 < 2 * (m + 2) by omega), hQ i (by omega), hR i (by omega)]
    rcases (show i ≤ m + 1 by omega).eq_or_lt with rfl | hlt
    · rw [show 2 * (m + 1) + 2 = 2 * (m + 2) by ring, Nat.mod_self,
        show (0 : ℕ) = 2 * 0 from rfl, hQ 0 (by omega)]
      split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega), show 2 * i + 2 = 2 * (i + 1) by ring, hQ (i + 1) (by omega)]
      split_ifs <;> omega
  -- one side is short
  obtain ⟨h3p, hshort⟩ := short_side_of_run φ hn htight hconj
    (p := p) (p' := α r + β r * (X + 1))
    (by rw [hdiff, abs_neg, abs_of_nonneg (by omega)]; exact hβr) hA hsign true hval (by omega)
    (by omega)
  obtain ⟨h3, hp1⟩ : β r = 3 ∧ p = -1 := by rw [hdiff] at h3p; omega
  have hl : α r + 3 * X = -1 := by rw [hp, h3] at hp1; exact hp1
  refine .inr ⟨h3, ?_⟩
  rcases hshort with rfl | rfl
  · refine exists_threePattern_of_steps hq hw.right_im hm (by omega) false true rfl (.inr rfl) hl
      (i₀ := 3) (by omega) (by rw [hpar, if_neg (by decide)]) ?_ (fun i hi hne hir => ?_)
      fun i hi hiq => ?_
    · show twinStep q e k (m + 2) (d false) 3 = X - -1
      rw [twinStep, hpar, if_neg (show ¬Even 3 by decide), if_neg hqr.symm,
        show 3 + (2 * (m + 2) - 1) = 2 * 1 + 2 * (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hQ 1 (by omega),
        show (3 : ℕ) = 2 * 1 + 1 from rfl, hR 1 (by omega), show 2 * 1 + 1 + 1 = 2 * 2 from rfl,
        hQ 2 (by omega)]
      split_ifs <;> omega
    · show twinStep q e k (m + 2) (d false) i = X
      obtain ⟨j, rfl⟩ := hodd hir
      rw [twinStep, hir, if_neg hqr.symm,
        show 2 * j + 1 + (2 * (m + 2) - 1) = 2 * j + 2 * (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show 2 * j < 2 * (m + 2) by omega), hQ j (by omega), hR j (by omega)]
      rcases (show j ≤ m + 1 by omega).eq_or_lt with rfl | hlt
      · rw [show 2 * (m + 1) + 1 + 1 = 2 * (m + 2) by ring, Nat.mod_self,
          show (0 : ℕ) = 2 * 0 from rfl, hQ 0 (by omega)]
        split_ifs <;> omega
      · rw [Nat.mod_eq_of_lt (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
          hQ (j + 1) (by omega)]
        split_ifs <;> omega
    · show α q + 2 * twinStep q e k (m + 2) (d false) i = _
      rw [twinStep, if_pos hiq]
      obtain ⟨j, rfl⟩ := heven hiq
      rw [hQ j (by omega), Nat.mod_eq_of_lt (show 2 * j + 1 < 2 * (m + 2) by omega),
        Nat.mod_eq_of_lt (show 3 + 1 < 2 * (m + 2) by omega)]
      split_ifs <;> omega
  · refine exists_threePattern_of_steps hq hw.right_im hm (by omega) true false rfl (.inr rfl) hl
      (i₀ := 2 * (A + 2) + 1) (by omega) (by rw [hpar, if_neg (by simp)]) ?_
      (fun i hi hne hir => ?_) fun i hi hiq => ?_
    · show d true (2 * (A + 2) + 1) = X - -1
      rw [hdb, hR (A + 2) (by omega), if_neg (show ¬A + 2 ≤ A + 1 by omega),
        if_neg (show ¬2 * (A + 2) + 1 = 0 by omega),
        if_neg (show ¬2 * (A + 2) + 1 + 1 = 2 * (A + 2 + 2) by omega)]
      omega
    · show d true i = X
      obtain ⟨j, rfl⟩ := hodd hir
      rw [hdb, hR j (by omega)]
      split_ifs <;> first | omega | simp at *
    · show α q + 2 * d true i = _
      obtain ⟨j, rfl⟩ := heven hiq
      rw [hdb, hQ j (by omega), Nat.mod_eq_of_lt (show 2 * j + 1 < 2 * (A + 2 + 2) by omega),
        Nat.mod_eq_of_lt (show 2 * (A + 2) + 1 + 1 < 2 * (A + 2 + 2) by omega)]
      split_ifs <;> omega

/-- **The floors kept by one of two straight waves, beside multiplicity three too.** Of two straight
waves of the two classes the floors of one keep a unit level, in a part or after the twist, or `r`
has multiplicity three and they are three floors or a twin of three floors. -/
theorem exists_keptFloors_or_three {γ γ' : C(ℝ, L)} (hT₀ : F.IsTautCircle γ)
    (hT' : F.IsTautCircle γ') (hE : ∀ i, F.crossingEnds γ' i = F.crossingEnds γ i)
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
    ∃ below n, (IsWaveFloors c b k P α₀ s below n ∨ IsWaveFloors c' b' k' P α₀ s' below n) ∧
      (IsKeptFloors α β q r e n ∨ β r = 3 ∧ IsThreePattern α P q r e n) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m + 2 : ℕ) : ℤ) = P := ⟨(P - 2).toNat, by omega⟩
  have hkk : stripPart k' = stripPart (k + 1) := by
    rw [hk', stripPart_add hq hr hqr hk, if_neg (by decide)]
  obtain ⟨S, T, hS, hT, hSk, hTk, hy, hz⟩ := hw.exists_stripPaths hT₀ hw' hT' hE hkk hm
  have hlift : ∀ {U : Set (ℝ × ℝ)} {γ₁ : C(ℝ, L)} {i : ℤ} {d : ℤ},
      (∀ p ∈ U, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ₁ i) → HasLevel U d →
      HasLevel (F.crossingEnds γ₁ i) d := fun hU ⟨p, hp, g1, g2, hl⟩ =>
    ⟨p, hU p hp g1 g2, g1, g2, hl⟩
  -- each wave has both levels of `q` inside
  rcases exists_band_or_two_levels (r := r) hq hr hqr hβq he1 hw.right_im hw'.right_im hm hk hk' hS
    (fun d h => hlev d (hlift hSk h)) hy hz with ⟨f, n, h1, h2⟩ | ⟨he, he', hboth⟩
  · exact ⟨f, n, h1, .inl h2⟩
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
  have hSk' : ∀ p ∈ S, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ' k := by
    simpa only [hE] using hSk
  have hTk' : ∀ p ∈ T, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ' k' := by
    simpa only [hE] using hTk
  set z := waveHeights c' a' b' P s'
  have hzrlev : ∀ i ≤ m, HasLevel T (⌊z (2 * i + 3)⌋ - ⌊z (2 * i + 2)⌋) := fun i hi =>
    ⟨(z (2 * i + 2), z (2 * i + 3)), by simpa [mul_add] using hz.even_mem (i + 1) (by omega),
      hz.isGap (2 * i + 2) (by omega) (by omega), hz.isGap (2 * i + 3) (by omega) (by omega),
      (add_sub_cancel _ _).symm⟩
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
    obtain ⟨f, n, h1, h2⟩ := exists_band_first (β := β) (q := q) (r := r) (e := e) hw'.right_im hm
      (by omega) (.inr rfl) hr hq hqr.symm hk' hT hz hj
      (unit_of_single_level hT' hfin' hq hr hqr hM hβq hcq hβr hcr he1 hk hk' hw' horbit'
        (hlift hSk' he) (hlift hSk' he') (hlift hTk' hj) hm hzlow hzhigh hin
        (hmid' (hmid j (.inl hall))))
      fun l hl => hin l (by omega)
    exact ⟨f, n, .inr h1, .inl h2⟩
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
  · obtain ⟨f, n, h1, h2⟩ := kept_or_three_below hT₀ hfin hq hr hqr hM hβq hcq hβr hcr he1 hk hk' hw
      horbit hS hT hSk hTk he he' hX hX' hm hz (hends hw'.right_im) hy hylow hyhigh hδ
      (hmid X (.inr ⟨X, hX, hX', .inr ⟨rfl, by rw [hm]; exact hδ⟩⟩))
    exact ⟨f, n, .inl h1, h2⟩
  · exfalso
    have := Int.isUnit_iff.1 (hcop.isUnit_of_dvd' ⟨e + X + 1, hδ⟩ dvd_rfl)
    omega
  · obtain ⟨f, n, h1, h2⟩ := kept_or_three_above hT' hfin' hq hr hqr hM hβq hcq hβr hcr he1 hk hk'
      hw' horbit' hS hT hSk' hTk' he he' hX hX' hm hy (hends hw.right_im) hz hzlow hzhigh hδ
      (hmid' (hmid (X + 1) (.inr ⟨X, hX, hX', .inl ⟨rfl, by rw [hm]; exact hδ⟩⟩)))
    exact ⟨f, n, .inr h1, h2⟩

end Manifold3.SeifertIsotopy.LevelFrame
