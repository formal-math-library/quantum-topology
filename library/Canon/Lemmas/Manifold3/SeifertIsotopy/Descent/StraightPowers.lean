/-
The choice among two straight waves beside a part with no unit.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NonunitStraight
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightChoice

/-!
# The floors kept beside a part with no unit

Let two straight waves of the two classes cross a part of multiplicity two only at its unit levels,
let no winding across the other part be a unit and let the words of one circle be in the orbit of
products of two powers. If each wave had both levels inside, a middle level would go on with both
and this wave would have a gap that is no unit between opposite turns. So one wave has one level
inside and keeps it.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_keptFloors_of_nonunit`
-/

open Set Function List
open FreeGroup (of)

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- **The floors kept beside a part with no unit.** Of two straight waves of the two classes one
keeps one level of the part of multiplicity two. -/
theorem exists_keptFloors_of_nonunit {γ γ' : C(ℝ, L)} (hT₀ : F.IsTautCircle γ)
    (hT' : F.IsTautCircle γ') (hE : ∀ i, F.crossingEnds γ' i = F.crossingEnds γ i)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 2 ≤ β r) (hcr : IsCoprime (α r) (β r))
    (hunit : ∀ d, (α r + β r * d).natAbs ≠ 1)
    {e k k' α₀ P : ℤ} (he1 : α q + 2 * e = -1) (hP : 2 ≤ P) (hcop : IsCoprime α₀ P)
    (hk : stripPart k = q) (hk' : stripPart k' = r)
    (hlev : ∀ d, HasLevel (F.crossingEnds γ k) d → d = e ∨ d = e + 1)
    {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {s : ℤ → ℝ}
    (hw : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s)
    {a' a₁' b₁' b' : ℝ} {c' : ℝ → ℂ} {s' : ℤ → ℝ}
    (hw' : F.IsStraightWave γ' a' a₁' b₁' b' c' k' P α₀ s')
    (horb : ∀ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ), StrictMono ν → ν (2 * N) = ν 0 + 1 →
      (∀ p, (if Even p then q else r) ≠ 0 ∧
        F.IsPiece (fun x => (γ x : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun x => (γ x : M)) (ν p) (ν (p + 1)) (w p)) →
      ∃ (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ), IsConj
        (((List.range (2 * N)).map fun p =>
          of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod)
        (φ (of 0 ^ A * of 1 ^ B))) :
    ∃ below n, (IsWaveFloors c b k P α₀ s below n ∨ IsWaveFloors c' b' k' P α₀ s' below n) ∧
      IsKeptFloors α β q r e n := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m + 2 : ℕ) : ℤ) = P := ⟨(P - 2).toNat, by omega⟩
  have hkk : stripPart k' = stripPart (k + 1) := by
    rw [hk', stripPart_add hq hr hqr hk, if_neg (by decide)]
  obtain ⟨S, T, hS, hT, hSk, hTk, hy, hz⟩ := hw.exists_stripPaths hT₀ hw' hT' hE hkk hm
  have hlift : ∀ {U : Set (ℝ × ℝ)} {i : ℤ} {d : ℤ},
      (∀ p ∈ U, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ i) → HasLevel U d →
      HasLevel (F.crossingEnds γ i) d := fun hU ⟨p, hp, g1, g2, hl⟩ =>
    ⟨p, hU p hp g1 g2, g1, g2, hl⟩
  rcases exists_band_or_two_levels (r := r) hq hr hqr hβq he1 hw.right_im hw'.right_im hm hk hk' hS
    (fun d h => hlev d (hlift hSk h)) hy hz with h | ⟨he, he', hboth⟩
  · exact h
  exfalso
  set y := waveHeights c a b P s with hydef
  set z := waveHeights c' a' b' P s'
  obtain ⟨⟨i₁, hi₁, hlow⟩, hzlow⟩ := hboth e (.inl rfl)
  obtain ⟨⟨i₂, hi₂, hhigh⟩, hzhigh⟩ := hboth (e + 1) (.inr rfl)
  obtain ⟨j, hj⟩ : ∃ j, HasLevel T j := ⟨_, (y (2 * 0 + 1), y (2 * 0 + 2)), hy.odd_mem 0 (by omega),
    hy.isGap (2 * 0 + 1) (by omega) (by omega), hy.isGap (2 * 0 + 2) (by omega) (by omega),
    (add_sub_cancel _ _).symm⟩
  have hends : ∀ {x w : ℝ} {d : ℝ → ℂ} {t : ℤ → ℝ}, (d w).im = (d x).im + α₀ →
      ⌊waveHeights d x w P t (2 * (m + 2))⌋ = ⌊waveHeights d x w P t 0⌋ + α₀ := fun hd => by
    rw [waveHeights, if_neg (by omega), if_pos (by push_cast at hm ⊢; omega), waveHeights,
      if_pos rfl, hd, Int.floor_add_intCast]
  -- a level that goes on with both
  obtain ⟨l, hmid⟩ : ∃ l, F.IsMiddleLevel γ k e l := by
    have hmid := fun l hl => isMiddleLevel_of_paths (F := F) (γ := γ) (e := e) (l := l) hS hT hkk
      hSk hTk hy hz (hends hw.right_im) (hends hw'.right_im) ⟨i₁, by omega, hlow⟩
      ⟨i₂, by omega, hhigh⟩ (hzlow.imp fun i h => ⟨by omega, h.2⟩)
      (hzhigh.imp fun i h => ⟨by omega, h.2⟩) hl
    by_cases hone : ∀ d, HasLevel T d → d = j
    · exact ⟨j, hmid j (.inl fun p hp g1 g2 => by
        have := hone (⌊p.2⌋ - ⌊p.1⌋) ⟨p, hp, g1, g2, by omega⟩
        omega)⟩
    push Not at hone
    obtain ⟨d, hd, hdj⟩ := hone
    obtain ⟨X, hX, hX'⟩ : ∃ X, HasLevel T X ∧ HasLevel T (X + 1) := by
      have := hT.level_sub_le_one hd hj
      have := hT.level_sub_le_one hj hd
      rcases (show d = j + 1 ∨ j = d + 1 by omega) with rfl | g
      · exact ⟨j, hj, hd⟩
      · exact ⟨d, hd, g ▸ hj⟩
    rcases lt_trichotomy α₀ (P * (e + X + 1)) with hδ | hδ | hδ
    · exact ⟨X, hmid X (.inr ⟨X, hX, hX', .inr ⟨rfl, by rw [hm]; exact hδ⟩⟩)⟩
    · have := Int.isUnit_iff.1 (hcop.isUnit_of_dvd' ⟨e + X + 1, hδ⟩ dvd_rfl)
      omega
    · exact ⟨X + 1, hmid (X + 1) (.inr ⟨X, hX, hX', .inl ⟨rfl, by rw [hm]; exact hδ⟩⟩)⟩
  have hflo : ∀ i ≤ m, ⌊(c (s (2 * (i : ℤ) + 2 + 1))).im⌋ - ⌊(c (s (2 * (i : ℤ) + 2))).im⌋ =
      ⌊y (2 * i + 3)⌋ - ⌊y (2 * i + 2)⌋ := fun i hi => by
    rw [hydef, waveHeights_of_mem (i := 2 * i + 3) (by omega) (by push_cast at hm ⊢; omega),
      waveHeights_of_mem (i := 2 * i + 2) (by omega) (by push_cast at hm ⊢; omega)]
    push_cast
    ring_nf
  have hpar : ∀ x : ℤ, stripPart (k + x) = q → Even x := fun x hx => by
    rw [stripPart_add hq hr hqr hk] at hx
    by_contra hev
    rw [if_neg hev] at hx
    exact hqr hx.symm
  refine hT₀.false_of_straight_nonunit hfin hq hr hqr hM hβq hcq hβr hcr hunit hk hmid hk'
    (hlift hTk hj) hw (fun x hx0 hx1 hxq => ?_) ⟨2 * (i₁ : ℤ) + 2, 2 * (i₂ : ℤ) + 2, by omega,
      by push_cast at hm; omega, ?_, by omega, by push_cast at hm; omega, ?_, ?_⟩ horb
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, x = 2 * (i : ℤ) + 2 := by
      obtain ⟨t, rfl⟩ := hpar x hxq
      exact ⟨(t - 1).toNat, by omega⟩
    have hl := hlev (⌊y (2 * i + 3)⌋ - ⌊y (2 * i + 2)⌋) (hlift hSk
      ⟨(y (2 * i + 2), y (2 * i + 3)),
        by simpa [mul_add] using hy.even_mem (i + 1) (by push_cast at hm; omega),
        hy.isGap (2 * i + 2) (by omega) (by push_cast at hm; omega),
        hy.isGap (2 * i + 3) (by omega) (by push_cast at hm; omega), (add_sub_cancel _ _).symm⟩)
    rw [hflo i (by push_cast at hm; omega), hβq, abs_le]
    omega
  · rw [stripPart_add hq hr hqr hk, if_pos (by simp [parity_simps])]
  · rw [stripPart_add hq hr hqr hk, if_pos (by simp [parity_simps])]
  · rw [hflo i₁ hi₁, hflo i₂ hi₂]
    omega

end Manifold3.SeifertIsotopy.LevelFrame
