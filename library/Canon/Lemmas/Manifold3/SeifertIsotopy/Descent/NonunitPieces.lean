/-
Waves across a part whose residue is no unit have too many pieces that turn twice.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LineCrossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinLevel
import Mathlib.Data.Set.Card

/-!
# The pieces across a part with no unit

Let no winding across the strips of a part of multiplicity at least three be a unit. A return
that rises by three periods or more crosses two strips of the part between its ends, and each
crossing is a piece that turns at least twice. So two disjoint waves have four such pieces, and
they cannot all meet a set that has two points at most on the waves.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_two_crossings`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_two_turning_pieces`
* `Manifold3.SeifertIsotopy.LevelFrame.false_of_nonunit`
-/

open Set Function Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A curve from one side to another with two strips of a part strictly between, the second
beyond the first, crosses one and then the other. -/
private theorem exists_two_passages {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) {m n k k' : ℤ} (ha : (c a).re = (m : ℝ) / 2)
    (hb : (c b).re = (n : ℝ) / 2)
    (h : m < k ∧ k + 1 ≤ k' ∧ k' + 1 < n ∨ n < k' ∧ k' + 1 ≤ k ∧ k + 1 < m) :
    ∃ u w u' w', a < u ∧ u < w ∧ w ≤ u' ∧ u' < w' ∧ w' < b ∧
      ((c u).re = k / 2 ∧ (c w).re = ((k : ℝ) + 1) / 2 ∨
        (c u).re = ((k : ℝ) + 1) / 2 ∧ (c w).re = k / 2) ∧
      ((c u').re = k' / 2 ∧ (c w').re = ((k' : ℝ) + 1) / 2 ∨
        (c u').re = ((k' : ℝ) + 1) / 2 ∧ (c w').re = k' / 2) ∧
      (∀ x ∈ Ioo u w, (c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) ∧
      ∀ x ∈ Ioo u' w', (c x).re ∈ Ioo ((k' : ℝ) / 2) ((k' + 1) / 2) := by
  have hlt : ∀ {x y : ℤ}, x < y → (x : ℝ) + 1 ≤ y := fun h => by exact_mod_cast h
  have hle : ∀ {x y : ℤ}, x + 1 ≤ y → (x : ℝ) + 1 ≤ y := fun h => by exact_mod_cast h
  obtain ⟨u, w, hu, huw, hw, hend, hin⟩ := exists_crossing_passage hab hc (k := k) (by
    rw [ha, hb]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> have e1 := hlt h1 <;> have e2 := hle h2 <;>
      have e3 := hlt h3 <;> push_cast at e3
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩)
  obtain ⟨u', w', hu', huw', hw', hend', hin'⟩ := exists_crossing_passage hw
    (hc.mono (Icc_subset_Icc (hu.trans huw.le) le_rfl)) (k := k') (by
      rw [hb]
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> have e1 := hlt h1 <;> have e2 := hle h2 <;>
        have e3 := hlt h3 <;> push_cast at e3
      · exact .inl ⟨by rcases hend with ⟨-, g⟩ | ⟨-, g⟩ <;> rw [g] <;> linarith, by linarith⟩
      · exact .inr ⟨by rcases hend with ⟨-, g⟩ | ⟨-, g⟩ <;> rw [g] <;> linarith, by linarith⟩)
  refine ⟨u, w, u', w', lt_of_le_of_ne hu fun e => ?_, huw, hu', huw',
    lt_of_le_of_ne hw' fun e => ?_, hend, hend', hin, hin'⟩
  · rcases hend with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [← e, ha] at g
    · have : m = k := by exact_mod_cast (show (m : ℝ) = k by linarith)
      omega
    · have : m = k + 1 := by exact_mod_cast (show (m : ℝ) = k + 1 by linarith)
      omega
  · rcases hend' with ⟨-, g⟩ | ⟨-, g⟩ <;> rw [e, hb] at g
    · have : n = k' + 1 := by exact_mod_cast (show (n : ℝ) = k' + 1 by linarith)
      omega
    · have : n = k' := by exact_mod_cast (show (n : ℝ) = k' by linarith)
      omega

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- **Two crossings.** A return over three periods or more crosses two strips of the part `i`
between its ends, one after the other. -/
theorem IsReturn.exists_two_crossings {γ : ℝ → M} {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn γ a b c) {i : Fin 3} (hi : i ≠ 0) {p : ℤ} (hp : 3 ≤ |p|)
    (hre : (c b).re = (c a).re + p) :
    ∃ (k k' : ℤ) (t₁ t₂ t₃ t₄ : ℝ), stripPart k = i ∧ stripPart k' = i ∧
      a < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < b ∧
      ((c t₁).re = k / 2 ∧ (c t₂).re = ((k : ℝ) + 1) / 2 ∨
        (c t₁).re = ((k : ℝ) + 1) / 2 ∧ (c t₂).re = k / 2) ∧
      ((c t₃).re = k' / 2 ∧ (c t₄).re = ((k' : ℝ) + 1) / 2 ∨
        (c t₃).re = ((k' : ℝ) + 1) / 2 ∧ (c t₄).re = k' / 2) ∧
      (∀ x ∈ Ioo t₁ t₂, (c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) ∧
      ∀ x ∈ Ioo t₃ t₄, (c x).re ∈ Ioo ((k' : ℝ) / 2) ((k' + 1) / 2) := by
  obtain ⟨m, -, hm, -⟩ := h.mem_start
  have hpar : ∀ x : ℤ, stripPart x = i ∨ stripPart (x + 1) = i := fun x => by
    unfold stripPart
    rcases Int.even_or_odd x with e | e
    · rw [if_pos e, if_neg (by simpa [parity_simps] using e)]
      fin_cases i <;> simp_all
    · rw [if_neg (Int.not_even_iff_odd.2 e), if_pos (by simpa [parity_simps] using e)]
      fin_cases i <;> simp_all
  obtain ⟨k, k', hk, hk', hbtw⟩ : ∃ k k' : ℤ, stripPart k = i ∧ stripPart k' = i ∧
      (m < k ∧ k + 1 ≤ k' ∧ k' + 1 < m + 2 * p ∨ m + 2 * p < k' ∧ k' + 1 ≤ k ∧ k + 1 < m) := by
    rcases le_abs.1 hp with h2 | h2
    · obtain ⟨k, hk, h0, h1⟩ : ∃ k, stripPart k = i ∧ m < k ∧ k ≤ m + 2 :=
        (hpar (m + 1)).elim (fun g => ⟨_, g, by omega, by omega⟩)
          fun g => ⟨_, g, by omega, by omega⟩
      exact ⟨k, k + 2, hk, by rwa [show k + 2 = k + 2 * 1 by ring, stripPart_add_two_mul],
        .inl ⟨h0, by omega, by omega⟩⟩
    · obtain ⟨k, hk, h0, h1⟩ : ∃ k, stripPart k = i ∧ m - 3 ≤ k ∧ k + 1 < m :=
        (hpar (m - 3)).elim (fun g => ⟨_, g, by omega, by omega⟩)
          fun g => ⟨_, g, by omega, by omega⟩
      exact ⟨k, k - 2, hk, by rwa [show k - 2 = k + 2 * -1 by ring, stripPart_add_two_mul],
        .inr ⟨by omega, by omega, h1⟩⟩
  obtain ⟨t₁, t₂, t₃, t₄, h⟩ := exists_two_passages h.lt.le h.continuousOn hm (n := m + 2 * p)
    (by rw [hre, hm]; push_cast; ring) hbtw
  exact ⟨k, k', t₁, t₂, t₃, t₄, hk, hk', h⟩

/-- **Two pieces that turn twice.** If no winding across the part `i` is a unit, a return over
three periods or more has two pieces there, one after the other, each turning at least twice. -/
theorem IsReturn.exists_two_turning_pieces {γ : ℝ → M} {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn γ a b c) {i : Fin 3} (hi : i ≠ 0) {W : M → Circle} (hW : F.IsPartTurn i W)
    {p : ℤ} (hp : 3 ≤ |p|) (hre : (c b).re = (c a).re + p) (hcop : IsCoprime (α i) (β i))
    (hβ : 3 ≤ β i) (hunit : ∀ d, ¬(α i + β i * d = 1 ∨ α i + β i * d = -1)) :
    ∃ t₁ t₂ t₃ t₄, a < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < b ∧
      (F.IsPiece γ i t₁ t₂ ∧ ∃ k, 2 ≤ |k| ∧ HasWinding W γ t₁ t₂ k) ∧
      F.IsPiece γ i t₃ t₄ ∧ ∃ k, 2 ≤ |k| ∧ HasWinding W γ t₃ t₄ k := by
  obtain ⟨k, k', t₁, t₂, t₃, t₄, hk, hk', h1, h12, h23, h34, h4, hend, hend', hin, hin'⟩ :=
    h.exists_two_crossings hi hp hre
  have key : ∀ {k : ℤ} {s t : ℝ}, stripPart k = i → a < s → s < t → t < b →
      ((c s).re = k / 2 ∧ (c t).re = ((k : ℝ) + 1) / 2 ∨
        (c s).re = ((k : ℝ) + 1) / 2 ∧ (c t).re = k / 2) →
      (∀ x ∈ Ioo s t, (c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
      F.IsPiece γ i s t ∧ ∃ w, 2 ≤ |w| ∧ HasWinding W γ s t w := by
    intro k s t hk hs hst ht hend hin
    have hbig : ∀ e, 2 ≤ |α i + β i * e| := fun e => by
      have h0 : α i + β i * e ≠ 0 := fun h0 => by
        have := Int.isUnit_iff.1 (hcop.isUnit_of_dvd' (x := β i)
          ⟨-e, by linear_combination h0⟩ dvd_rfl)
        omega
      have := hunit e
      rcases le_or_gt 0 (α i + β i * e) with g | g
      · rw [abs_of_nonneg g]; omega
      · rw [abs_of_neg g]; omega
    rcases hend with ⟨g, g'⟩ | ⟨g, g'⟩
    · obtain ⟨hP, hw⟩ := h.isPiece_passage hW hk hs hst ht hin (x₁ := 0) (x₂ := 1) (.inl rfl)
        (.inr rfl) (by simpa using g) (by simpa using g')
      exact ⟨hP, _, by rw [sub_zero, mul_one]; exact hbig _, hw⟩
    · obtain ⟨hP, hw⟩ := h.isPiece_passage hW hk hs hst ht hin (x₁ := 1) (x₂ := 0) (.inr rfl)
        (.inl rfl) (by simpa using g) (by simpa using g')
      refine ⟨hP, _, ?_, hw⟩
      rw [← abs_neg]
      convert hbig (⌊(c s).im⌋ - ⌊(c t).im⌋) using 2
      ring
  exact ⟨t₁, t₂, t₃, t₄, h1, h12, h23, h34, h4,
    key hk h1 h12 (h23.trans_lt (h34.trans h4)) hend hin,
    key hk' (h1.trans (h12.trans_le h23)) h34 h4 hend' hin'⟩

/-- **No unit, no waves.** Two disjoint waves over three periods or more cannot meet a set twice
at most, if each piece in a part with no unit winding that turns at least twice meets it. -/
theorem false_of_nonunit {γ : ℝ → M} {a b a' b' : ℝ} {c c' : ℝ → ℂ} {i : Fin 3}
    {W : M → Circle} {S : Set M} (h : F.IsReturn γ a b c) (h' : F.IsReturn γ a' b' c')
    (hinj : InjOn γ (Ioo a b)) (hwaves : Disjoint (γ '' Ioo a b) (γ '' Ioo a' b'))
    (hi : i ≠ 0) (hW : F.IsPartTurn i W) {p p' : ℤ} (hp : 3 ≤ |p|) (hp' : 3 ≤ |p'|)
    (hre : (c b).re = (c a).re + p) (hre' : (c' b').re = (c' a').re + p')
    (hcop : IsCoprime (α i) (β i)) (hβ : 3 ≤ β i)
    (hunit : ∀ d, ¬(α i + β i * d = 1 ∨ α i + β i * d = -1))
    (hmeet : ∀ t₁ t₂ k, 2 ≤ |k| → F.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ k →
      (γ '' Ioo t₁ t₂ ∩ S).Nonempty)
    (hcount : (range γ ∩ S).encard ≤ 2) : False := by
  obtain ⟨t₁, t₂, t₃, t₄, h1, h12, h23, h34, h4, ⟨hP, k, hk, hw⟩, hP', k', hk', hw'⟩ :=
    h.exists_two_turning_pieces hi hW hp hre hcop hβ hunit
  obtain ⟨s₁, s₂, s₃, s₄, g1, g12, g23, g34, g4, ⟨hQ, l, hl, hv⟩, -⟩ :=
    h'.exists_two_turning_pieces hi hW hp' hre' hcop hβ hunit
  obtain ⟨_, ⟨x, hx, rfl⟩, hxS⟩ := hmeet _ _ _ hk hP hw
  obtain ⟨_, ⟨y, hy, rfl⟩, hyS⟩ := hmeet _ _ _ hk' hP' hw'
  obtain ⟨_, ⟨z, hz, rfl⟩, hzS⟩ := hmeet _ _ _ hl hQ hv
  have hxab : x ∈ Ioo a b := ⟨h1.trans hx.1, by linarith [hx.2]⟩
  have hyab : y ∈ Ioo a b := ⟨by linarith [hy.1], hy.2.trans h4⟩
  have hzab : γ z ∈ γ '' Ioo a' b' :=
    mem_image_of_mem γ ⟨g1.trans hz.1, by linarith [hz.2]⟩
  have hsub : ({γ x, γ y, γ z} : Set M) ⊆ range γ ∩ S := by
    rintro _ (rfl | rfl | rfl)
    exacts [⟨mem_range_self _, hxS⟩, ⟨mem_range_self _, hyS⟩, ⟨mem_range_self _, hzS⟩]
  have hcard : ({γ x, γ y, γ z} : Set M).encard = 3 := by
    rw [encard_insert_of_notMem, encard_pair fun e : γ y = γ z =>
      hwaves.le_bot ⟨mem_image_of_mem γ hyab, e ▸ hzab⟩]
    · norm_num
    · rintro (e | e)
      · linarith [hinj hxab hyab e, hx.2, hy.1]
      · exact hwaves.le_bot ⟨mem_image_of_mem γ hxab, e ▸ hzab⟩
  have := (hcard ▸ encard_le_encard hsub).trans hcount
  norm_num at this

end LevelFrame

end Manifold3.SeifertIsotopy
