/-
The run of a straight return in the word of its circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.RunPattern
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTight
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightWave

/-!
# The run of a straight return

Between its ends a straight return crosses the part `q` of multiplicity two at its two unit
levels, so these crossings are letters of the tight word of its circle, each followed by the
winding of the next crossing of the part `r`. The gap after the last is a multiple of the
winding of the piece after it, and of the one before the first if these are all the letters.

## Main results

* `Manifold3.SeifertIsotopy.stripPart_add`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_run`
-/

open Set Function Filter Topology
open FreeGroup (of syllableProd IsTight)
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The strips are of the two parts in turn. -/
theorem stripPart_add {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r) {k : ℤ}
    (hk : stripPart k = q) (j : ℤ) : stripPart (k + j) = if Even j then q else r := by
  subst hk
  have : ∀ r : Fin 3, r ≠ 0 → stripPart k ≠ r →
      r = if stripPart k = 1 then 2 else 1 := by
    unfold stripPart
    intro r hr hne
    split_ifs at hne ⊢ <;> fin_cases r <;> simp_all
  rw [this r hr hqr]
  unfold stripPart
  by_cases hj : Even j <;> by_cases hk : Even k <;> simp [hj, hk, Int.even_add]

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- Two pieces to one time start at one time. -/
theorem IsPiece.left_eq {e : ℝ → M} {i i' : Fin 3} {a a' b : ℝ} (h : F.IsPiece e i a b)
    (h' : F.IsPiece e i' a' b) : a = a' := by
  rcases lt_trichotomy a a' with g | g | g
  exacts [absurd h'.start_mem (h.notMem a' ⟨g, h'.lt⟩), g,
    absurd h.start_mem (h'.notMem a ⟨g, h.lt⟩)]

/-- A piece of a periodic curve moved by a period, with its winding. -/
theorem IsPiece.add_one {e : ℝ → M} (hper : Periodic e 1) {i : Fin 3} {a b : ℝ}
    (h : F.IsPiece e i a b) {W : M → Circle} {n : ℤ} (hn : HasWinding W e a b n) :
    F.IsPiece e i (a + 1) (b + 1) ∧ HasWinding W e (a + 1) (b + 1) n := by
  have hsub : ∀ t ∈ Icc (a + 1) (b + 1), t - 1 ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : ∀ t, e (t - 1) = e t := fun t => hper.sub_eq t
  obtain ⟨θ, hθ, hθW, hθn⟩ := hn
  refine ⟨⟨by linarith [h.lt], ?_, fun t ht => ?_, by rw [hper]; exact h.start_mem,
    by rw [hper]; exact h.end_mem, fun t ht => ?_⟩, fun t => θ (t - 1),
    hθ.comp (by fun_prop) hsub, fun t ht => ?_, ?_⟩
  · exact ((h.continuousOn.comp (f := fun t : ℝ => t - 1) (by fun_prop) hsub)).congr
      fun t _ => (he t).symm
  · rw [← he]
    exact h.mapsTo (hsub t ht)
  · rw [← he]
    exact h.notMem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [← he]
    exact hθW _ (hsub t ht)
  · simpa using hθn

namespace IsTautCircle

variable [T2Space M] (hT : F.IsTautCircle γ)
include hT

/-- **The run.** A straight return that crosses `q` at both unit levels between its ends gives
tight syllables in the orbit that start with its letters. The index `o` of its first crossing of
`q` is `1` or `2`. -/
theorem exists_run (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0)
    (hr : r ≠ 0) (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle}
    {R : Fin 3 → M → ℝ} (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 2 ≤ β r) (hcr : IsCoprime (α r) (β r))
    {k₀ e l j : ℤ} (hk₀ : stripPart k₀ = q) (he1 : α q + 2 * e = -1)
    (he : HasLevel (F.crossingEnds γ k₀) e) (he' : HasLevel (F.crossingEnds γ k₀) (e + 1))
    (hmid : F.IsMiddleLevel γ k₀ e l) {k₁ : ℤ} (hk₁ : stripPart k₁ = r)
    (hj : HasLevel (F.crossingEnds γ k₁) j)
    (hcase : HasLevel (F.crossingEnds γ k₁) (j + 1) ∧ 3 ≤ β r ∨ (α r + β r * j).natAbs ≠ 1)
    (horbit : ∀ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ), StrictMono ν → ν (2 * N) = ν 0 + 1 →
      (∀ p, (if Even p then q else r) ≠ 0 ∧
        F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (w p)) →
      ∃ (φ : MulAut (FreeGroup (Fin 2))) (n : ℤ),
        IsConj ((List.range (2 * N)).map fun p =>
            of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod
          (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {k P : ℤ} {s : ℤ → ℝ} (h : F.IsReturn (fun t => (γ t : M)) a b c)
    (hs : IsStraightReturn c a₁ b₁ k P s) (ha : a ≤ a₁) (hb : b₁ ≤ b) (hlen : b ≤ a + 1) {m : ℕ} (hm : (m : ℤ) = P - 2) {o : ℤ}
    (ho : o = 1 ∧ stripPart k = r ∨ o = 2 ∧ stripPart k = q) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (n : ℤ) (g : ℤ) (rest : List (Bool × ℤ)) (N : ℕ),
      n ≠ 0 ∧ 1 ≤ N ∧
      (o = 1 → g = N * (α r + β r * (⌊(c (s (2 * P - 1))).im⌋ - ⌊(c (s (2 * P - 2))).im⌋))) ∧
      (o = 2 → rest = [] → g = N * (α r + β r * (⌊(c (s 2)).im⌋ - ⌊(c (s 1)).im⌋))) ∧
      IsTight ((List.range m).map (fun i : ℕ =>
          (decide (⌊(c (s (o + 2 * i + 1))).im⌋ = ⌊(c (s (o + 2 * i))).im⌋ + (e + 1)),
            α r + β r * (⌊(c (s (o + 2 * i + 2))).im⌋ - ⌊(c (s (o + 2 * i + 1))).im⌋))) ++
          (decide (⌊(c (s (o + 2 * m + 1))).im⌋ = ⌊(c (s (o + 2 * m))).im⌋ + (e + 1)), g) :: rest) ∧
      IsConj (syllableProd ((List.range m).map (fun i : ℕ =>
          (decide (⌊(c (s (o + 2 * i + 1))).im⌋ = ⌊(c (s (o + 2 * i))).im⌋ + (e + 1)),
            α r + β r * (⌊(c (s (o + 2 * i + 2))).im⌋ - ⌊(c (s (o + 2 * i + 1))).im⌋))) ++
          (decide (⌊(c (s (o + 2 * m + 1))).im⌋ = ⌊(c (s (o + 2 * m))).im⌋ + (e + 1)), g) :: rest))
        (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)) := by
  have hγ := hT.isCrossingCircle
  have hpar : ∀ j : ℤ, stripPart (k + (o + j)) = if Even j then q else r := fun j => by
    rcases ho with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · rw [stripPart_add hr hq hqr.symm hk]
      by_cases hj : Even j <;> simp [hj, parity_simps]
    · rw [stripPart_add hq hr hqr hk]
      by_cases hj : Even j <;> simp [hj, parity_simps]
  set u : ℤ → ℤ := fun j => ⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋ with hu
  have hqval : ∀ i : ℤ, 0 ≤ i → i ≤ m → u (o + 2 * i) = e ∨ u (o + 2 * i) = e + 1 := by
    intro i h0 h1
    have hpt : stripPart (k + (o + 2 * i)) = stripPart k₀ := by
      rw [hpar, if_pos (even_two_mul i), hk₀]
    have hmem := hs.mem_crossingEnds h ha hb (j := o + 2 * i) (by omega) (by omega)
    rw [F.crossingEnds_eq_of_stripPart hpt] at hmem
    rcases (hT.isStripRel k₀).cases_of_levels he he' hmem with ⟨-, -, g⟩ | ⟨-, -, g⟩ | ⟨-, -, g⟩ <;>
      simp only [hu] at g ⊢ <;> omega
  have hrun : ∀ p ≤ 2 * m,
      F.IsPiece (fun x => (γ x : M)) (if Even p then q else r) (s (o + p)) (s (o + p + 1)) ∧
      HasWinding (W (if Even p then q else r)) (fun x => (γ x : M)) (s (o + p)) (s (o + p + 1))
        (α (if Even p then q else r) + β (if Even p then q else r) * u (o + p)) := by
    intro p hp
    have hpt : stripPart (k + (o + (p : ℤ))) = if Even p then q else r := by
      rw [hpar]
      simp [Int.even_coe_nat]
    exact hs.isPiece h ha hb (hM _ (by split_ifs <;> assumption)).isPartTurn (by omega) (by omega) hpt
  have hwin : ∀ i : ℕ, i ≤ m →
      (α q + β q * u (o + 2 * i) = 1 ∨ α q + β q * u (o + 2 * i) = -1) ∧
        decide (0 < α q + β q * u (o + 2 * i)) =
          decide (⌊(c (s (o + 2 * i + 1))).im⌋ = ⌊(c (s (o + 2 * i))).im⌋ + (e + 1)) := by
    intro i hi
    rw [hβq, decide_eq_decide]
    rcases hqval i (Int.natCast_nonneg _) (by omega) with g | g <;>
      simp only [hu] at g ⊢ <;> omega
  obtain ⟨N, ν, w, n, g, rest, hν, hν1, hmN, hpre, hall, hn, hg, hlast, htight, hprod⟩ :=
    hT.exists_tight_word hfin hq hr hqr hM hβq hcq hβr hcr hk₀ he he' hmid hk₁ hj hcase
      (m := m) (t := fun p => s (o + p))
      (w₀ := fun p => α (if Even p then q else r) + β (if Even p then q else r) * u (o + p))
      (fun p hp => by simpa [add_assoc] using hrun p hp)
      (fun p hp hev => by
        obtain ⟨i, rfl⟩ := hev
        rw [if_pos ⟨i, rfl⟩, show ((i + i : ℕ) : ℤ) = 2 * (i : ℤ) by push_cast; ring]
        exact (hwin i (by omega)).1)
      (by
        have h1 := (hs.mem_Ioo ha hb (j := o + ((2 * m + 1 : ℕ) : ℤ)) (by omega) (by omega)).2
        have h2 := (hs.mem_Ioo ha hb (j := o + ((0 : ℕ) : ℤ)) (by omega) (by omega)).1
        linarith)
  obtain ⟨φ, n', hconj⟩ := horbit N ν w hν hν1 hall
  rw [← hprod] at hconj
  have hn0 : n' ≠ 0 := by
    rintro rfl
    simp only [zpow_zero, one_mul, inv_one, mul_one, mul_inv_cancel, _root_.map_one] at hconj
    have := FreeGroup.eq_nil_of_isConj_zpow htight (n := 0) (by simpa using hconj)
    simp at this
  have hsyl : ∀ i < m, (fun i : ℕ => (decide (0 < (fun p => α (if Even p then q else r) +
        β (if Even p then q else r) * u (o + (p : ℕ))) (2 * i)), (fun p => α (if Even p then q else r) +
        β (if Even p then q else r) * u (o + (p : ℕ))) (2 * i + 1))) i =
      (fun i : ℕ => (decide (⌊(c (s (o + 2 * i + 1))).im⌋ = ⌊(c (s (o + 2 * i))).im⌋ + (e + 1)),
        α r + β r * (⌊(c (s (o + 2 * i + 2))).im⌋ - ⌊(c (s (o + 2 * i + 1))).im⌋))) i := by
    intro i hi
    simp only [even_two_mul, if_true, Nat.not_even_two_mul_add_one, if_false]
    push_cast
    rw [(hwin i hi.le).2]
    simp [hu, add_assoc]
  rw [List.map_congr_left fun i hi => hsyl i (List.mem_range.1 hi)] at htight hconj
  simp only [even_two_mul, if_true] at htight hconj
  rw [show o + ((2 * m : ℕ) : ℤ) = o + 2 * (m : ℤ) by push_cast; ring, (hwin m le_rfl).2]
    at htight hconj
  refine ⟨φ, n', g, rest, n, hn0, hn, fun ho1 => ?_, fun ho2 hr0 => ?_, htight, hconj⟩
  · -- the piece after the last letter
    obtain ⟨-, hp, hwp⟩ := hall (2 * m + 1)
    rw [if_neg (Nat.not_even_two_mul_add_one m), (hpre (2 * m) le_rfl).2.1] at hp hwp
    have hks : stripPart (k + (2 * P - 2)) = r := by
      rw [show k + (2 * P - 2) = k + (o + (2 * P - 3)) by omega, hpar,
        if_neg (by rw [Int.even_iff]; omega)]
    obtain ⟨hp', hw'⟩ := hs.isPiece h ha hb (hM r hr).isPartTurn (j := 2 * P - 2) (by omega) (by omega) hks
    rw [show o + ((2 * m + 1 : ℕ) : ℤ) = 2 * P - 2 by omega] at hp hwp
    rw [hp.right_eq hp'] at hwp
    rw [hg, hwp.unique hp'.lt.le hw', show 2 * P - 2 + 1 = 2 * P - 1 by ring]
  · -- the piece before the first
    obtain ⟨-, hp, hwp⟩ := hall (2 * N - 1)
    have hodd : ¬Even (2 * N - 1) := by
      rw [show 2 * N - 1 = 2 * (N - 1) + 1 by omega]
      exact Nat.not_even_two_mul_add_one _
    have h0 := (hpre 0 (Nat.zero_le _)).1
    simp only [Nat.cast_zero, add_zero, ho2] at h0
    rw [if_neg hodd, show 2 * N - 1 + 1 = 2 * N by omega, hν1, h0] at hp hwp
    have hks : stripPart (k + 1) = r := by
      rw [show k + 1 = k + (o + -1) by omega, hpar, if_neg (by simp [parity_simps])]
    obtain ⟨hp', hw'⟩ := hs.isPiece h ha hb (hM r hr).isPartTurn (j := 1) one_pos (by omega) hks
    obtain ⟨hp'', hw''⟩ := hp'.add_one (e := fun t => (γ t : M))
      (fun t => congrArg Subtype.val (hγ.periodic t)) hw'
    rw [show (1 : ℤ) + 1 = 2 by norm_num] at hp'' hw''
    rw [hp.left_eq hp''] at hwp
    rw [hg, ← hlast hr0, hwp.unique hp''.lt.le hw'']

end IsTautCircle

end LevelFrame

end Manifold3.SeifertIsotopy
