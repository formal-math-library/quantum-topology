/-
A wave goes back to a side in the part of index two only next to one of its ends.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ReturnClasses
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPattern
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveTurns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WideGaps

/-!
# Returns between two crossings

Let the words of a taut circle be commutators up to automorphisms, with no winding zero. A stretch
of a wave back to its side in a part `q` of multiplicity two winds evenly, so it is a wide gap and
the pieces beside it are one unit. If the wave has lines on both sides of the stretch, these pieces
cross one strip of the part `r` there and back, and as the multiplicity of `r` is three or more
their windings differ.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.no_lines_beside_return`
-/

open Set Function List
open FreeGroup (of)

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- A stretch of a return between two lines lies in one strip. -/
private theorem abs_re_sub_le_half {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn (fun t => (γ t : M)) a b c) {u w : ℝ} (hau : a ≤ u) (huw : u ≤ w) (hwb : w ≤ b)
    {m n : ℤ} (hu : (c u).re = m / 2) (hw : (c w).re = n / 2)
    (hoff : ∀ t ∈ Ioo u w, ∀ i : ℤ, (c t).re ≠ i / 2) : |(c w).re - (c u).re| ≤ 1 / 2 := by
  rcases huw.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨j, -, hm, hn⟩ := h.exists_isPassage hau hlt hwb hu hw hoff
  have h1 : |n - m| ≤ 1 := abs_le.2 ⟨by omega, by omega⟩
  have h2 : (|n - m| : ℝ) ≤ 1 := by exact_mod_cast h1
  rw [hu, hw, ← sub_div, abs_div, abs_two]
  linarith

/-- Beside a line two neighbouring strips of one part are one strip. -/
private theorem eq_of_stripPart_of_near {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    {m i j : ℤ} (hi : stripPart i = r) (hj : stripPart j = r) (hmi : m = i ∨ m = i + 1)
    (hmj : m = j ∨ m = j + 1) : i = j := by
  by_contra hne
  have := stripPart_add hr hq hqr.symm hi (j - i)
  rw [add_sub_cancel, hj, if_neg (by rw [Int.even_iff]; omega)] at this
  exact hqr this.symm

/-- **Returns are at the ends of waves.** Between the stretch back to its side and one end of the
wave there is no line. -/
theorem IsTautCircle.no_lines_beside_return [T2Space M] (hT : F.IsTautCircle γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {r q : Fin 3} (hr : r ≠ 0) (hq : q ≠ 0)
    (hrq : r ≠ q) {W : Fin 3 → M → Circle} (hW : ∀ i, i ≠ 0 → F.IsPartTurn i (W i))
    (hβq : β q = 2) (hβr : 3 ≤ β r) (hcr : IsCoprime (α r) (β r))
    (hne : ∀ i a b n, i ≠ 0 → F.IsPiece (fun t => (γ t : M)) i a b → b ≤ a + 1 →
      HasWinding (W i) (fun t => (γ t : M)) a b n → n ≠ 0)
    (horbit : HasCommutatorWords F γ r q W) {a b : ℝ} {c : ℝ → ℂ} {P : ℤ}
    (h : F.IsReturn (fun t => (γ t : M)) a b c) (hlen : b ≤ a + 1) (hP : 2 ≤ |P|)
    (hre : (c b).re = (c a).re + P) {j : ℤ} (hj : stripPart j = q) {u v : ℝ} (hu : a < u)
    (huv : u < v) (hv : v < b) (hin : ∀ t ∈ Ioo u v, (c t).re ∈ Ioo ((j : ℝ) / 2) ((j + 1) / 2))
    (hue : c u ∈ stripSides j) (heq : (c v).re = (c u).re) :
    (∀ t ∈ Ioo a u, ∀ m : ℤ, (c t).re ≠ m / 2) ∨ ∀ t ∈ Ioo v b, ∀ m : ℤ, (c t).re ≠ m / 2 := by
  by_contra hno
  simp only [not_or, not_forall, not_not] at hno
  obtain ⟨⟨t₀, ht₀, m₀, hm₀⟩, t₃, ht₃, m₃, hm₃⟩ := hno
  have hper : Periodic (fun t => (γ t : M)) 1 := fun t => by
    simp only [hT.isCrossingCircle.periodic t]
  have hline : ∀ t ∈ Ioo a b, (γ t : M) ∈ D' ↔ ∃ m : ℤ, (c t).re = m / 2 := fun t ht => by
    rw [← (h.lift t ht).2, F.chart_mem_dividing _ (h.lift t ht).1]
  -- the stretch back is a piece with an even winding
  obtain ⟨x₀, hx₀, ex₀⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (c u).re = (j + x) / 2 := by
    rcases hue with g | g
    exacts [⟨0, .inl rfl, by simpa using g⟩, ⟨1, .inr rfl, by simpa using g⟩]
  obtain ⟨hQ, hQn⟩ :=
    h.isPiece_passage (hW q hq) hj hu huv hv hin hx₀ hx₀ ex₀ (heq.trans ex₀)
  have hQ0 := hne q _ _ _ hq hQ (by linarith) hQn
  -- the pieces in turn from the one after it
  obtain ⟨N₁, ν₁, -, -, hν₁0, -, hcut₁, -⟩ := hT.exists_cut hfin hq hr hrq.symm hQ
  have hR : F.IsPiece (fun t => (γ t : M)) r v (ν₁ 2) := by
    have h0 := hcut₁ 0
    rw [hν₁0, if_pos Even.zero] at h0
    have h1 := hcut₁ 1
    rw [if_neg (by decide), show ν₁ 1 = v from h0.right_eq hQ] at h1
    exact h1
  obtain ⟨N, ν, hN, hν, hν0, hν2, hcut, hshort⟩ := hT.exists_cut hfin hr hq hrq hR
  have hpart : ∀ p : ℕ, (if Even p then r else q) ≠ 0 := fun p => by split_ifs <;> assumption
  choose w hwin using fun p : ℕ => exists_hasWinding (W := W (if Even p then r else q))
    (hcut p).lt.le ((hW _ (hpart p)).1.comp (hcut p).continuousOn fun x hx =>
      ((hcut p).mapsTo hx).1)
    ((hW _ (hpart p)).2.1 _
      ⟨((hcut p).mapsTo (left_mem_Icc.2 (hcut p).lt.le)).1, (hcut p).start_mem⟩)
    ((hW _ (hpart p)).2.1 _
      ⟨((hcut p).mapsTo (right_mem_Icc.2 (hcut p).lt.le)).1, (hcut p).end_mem⟩)
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  -- the last pieces are the one before and the stretch back
  obtain ⟨hQ', hQn'⟩ := hQ.add_one hper hQn
  have hlast := hcut (2 * L + 1)
  rw [if_neg (Nat.not_even_two_mul_add_one L), show 2 * L + 1 + 1 = 2 * (L + 1) by ring, hν2]
    at hlast
  have hu' : ν (2 * L + 1) = u + 1 := hlast.left_eq hQ'
  have hwq := hwin (2 * L + 1)
  rw [if_neg (Nat.not_even_two_mul_add_one L), show 2 * L + 1 + 1 = 2 * (L + 1) by ring, hν2, hu']
    at hwq
  have hqval := hwq.unique hQ'.lt.le hQn'
  set x := ν (2 * L) - 1 with hx
  have hbefore := hcut (2 * L)
  have hwb := hwin (2 * L)
  rw [if_pos (even_two_mul L), hu'] at hbefore hwb
  obtain ⟨hX, hXn⟩ := hbefore.add_int hper hwb (-1)
  push_cast at hX hXn
  rw [← sub_eq_add_neg, show u + 1 + -1 = u by ring, ← hx] at hX hXn
  set y := ν 1 with hy
  have hafter := hcut 0
  have hwa := hwin 0
  rw [if_pos Even.zero, hν0, zero_add, ← hy] at hafter hwa
  have hax : a < x := ht₀.1.trans_le <| not_lt.1 fun g => hX.notMem t₀ ⟨g, ht₀.2⟩
    ((hline t₀ ⟨ht₀.1, ht₀.2.trans (huv.trans hv)⟩).2 ⟨m₀, hm₀⟩)
  have hyb : y < b := lt_of_le_of_lt
    (not_lt.1 fun g => hafter.notMem t₃ ⟨ht₃.1, g⟩
      ((hline t₃ ⟨hu.trans (huv.trans ht₃.1), ht₃.2⟩).2 ⟨m₃, hm₃⟩)) ht₃.2
  -- the two pieces lie in one strip
  obtain ⟨mu, hmu⟩ : ∃ m : ℤ, (c u).re = m / 2 := ⟨j + x₀, by rw [ex₀]; push_cast; rfl⟩
  have hxI : x ∈ Ioo a b := ⟨hax, hX.lt.trans (huv.trans hv)⟩
  have hyI : y ∈ Ioo a b := ⟨hu.trans (huv.trans hafter.lt), hyb⟩
  obtain ⟨mx, hmx⟩ := (hline x hxI).1 hX.start_mem
  obtain ⟨my, hmy⟩ := (hline y hyI).1 hafter.end_mem
  have hoff : ∀ {i : Fin 3} {s t : ℝ}, F.IsPiece (fun t => (γ t : M)) i s t → a ≤ s → t ≤ b →
      ∀ z ∈ Ioo s t, ∀ m : ℤ, (c z).re ≠ m / 2 := fun hp hs ht z hz m hm =>
    hp.notMem z hz ((hline z ⟨hs.trans_lt hz.1, hz.2.trans_le ht⟩).2 ⟨m, hm⟩)
  have huI : u ≤ b := (huv.trans hv).le
  have hvI : a ≤ v := (hu.trans huv).le
  obtain ⟨i₁, hP₁, hx₁, hu₁⟩ := h.exists_isPassage hax.le hX.lt huI hmx hmu
    (hoff hX hax.le huI)
  obtain ⟨i₂, hP₂, hv₂, hy₂⟩ := h.exists_isPassage hvI hafter.lt hyb.le (heq.trans hmu) hmy
    (hoff hafter hvI hyb.le)
  have hside : ∀ {i : ℤ} {s t : ℝ}, F.IsPassage γ i s t c → a < s → t < b →
      F.IsPiece (fun t => (γ t : M)) r s t → stripPart i = r := fun {i s t} hp hs ht hpc => by
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 hp.lt
    have hzab : z ∈ Ioo a b := ⟨hs.trans hz.1, hz.2.trans ht⟩
    refine (F.eq_of_mem_part hr (by unfold stripPart; split_ifs <;> decide)
      (hpc.mapsTo (Ioo_subset_Icc_self hz)).1 ?_ (hpc.notMem z hz)).symm
    show (γ z : M) ∈ _
    rw [← (h.lift z hzab).2]
    exact F.image_strip i (mem_image_of_mem _
      ⟨Ioo_subset_Icc_self (hp.re_mem z hz), (h.lift z hzab).1⟩)
  have hi₁ := hside hP₁ hax (huv.trans hv) hX
  have hi₂ := hside hP₂ (hu.trans huv) hyb hafter
  obtain rfl : i₁ = i₂ := eq_of_stripPart_of_near hq hr hrq.symm hi₁ hi₂ hu₁ hv₂
  -- one period has three pieces of each part or more
  rcases L with - | L
  · -- one of each
    simp only [Nat.mul_zero, zero_add] at hu'
    rw [hν0] at hx
    linarith
  rcases L with - | L
  · -- two of each: the wave rises less than two periods
    exfalso
    simp only [zero_add, Nat.mul_one] at hx hu'
    have hgap : ∀ z ∈ Ioo y (x + 1), (γ z : M) ∉ D' := fun z hz hd => by
      rw [hx, sub_add_cancel] at hz
      exact (hcut 1).notMem z hz hd
    obtain ⟨ma, -, hma, -⟩ := h.mem_start
    obtain ⟨mb, hmb⟩ : ∃ m : ℤ, (c b).re = m / 2 :=
      ⟨ma + 2 * P, by rw [hre, hma]; push_cast; ring⟩
    have h1 := abs_re_sub_le_half h le_rfl hax.le hxI.2.le hma hmx fun z hz m hm => by
      refine hgap (z + 1) ⟨by linarith [hz.1], by linarith [hz.2]⟩ ?_
      show (γ (z + 1) : M) ∈ D'
      rw [show (γ (z + 1) : M) = γ z from hper z]
      exact (hline z ⟨hz.1, hz.2.trans hxI.2⟩).2 ⟨m, hm⟩
    have h2 := abs_re_sub_le_half h hyI.1.le hyb.le le_rfl hmy hmb fun z hz m hm =>
      hgap z ⟨hz.1, by linarith [hz.2]⟩ ((hline z ⟨hyI.1.trans hz.1, hz.2⟩).2 ⟨m, hm⟩)
    have h3 : |my - mx| ≤ 1 := abs_le.2 ⟨by omega, by omega⟩
    have h3' : |(my : ℝ) - mx| ≤ 1 := by exact_mod_cast h3
    rw [abs_le] at h1 h2 h3'
    have h4 : (|P| : ℝ) < 2 := by rw [abs_lt]; constructor <;> linarith
    have : |P| < 2 := by exact_mod_cast h4
    omega
  -- three of each: the two pieces beside the stretch back are one unit
  obtain ⟨φ, n, hφ⟩ := horbit _ ν w hν (by rw [hν0, hν2]) fun p =>
    ⟨hpart p, hcut p, hwin p⟩
  have hprod : ∀ K : ℕ, ((List.range (2 * K)).map fun p =>
      of (if (if Even p then r else q) = r then 0 else 1 : Fin 2) ^ w p).prod =
      ((List.range K).map fun i => of 0 ^ w (2 * i) * of 1 ^ w (2 * i + 1)).prod := by
    intro K
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, List.range_succ, List.range_succ,
        List.range_succ (n := K)]
      simp [← ih, hrq.symm]
  rw [hprod, List.range_succ_eq_map, List.range_succ, List.map_append, List.map_singleton] at hφ
  obtain ⟨heq', hunit⟩ := unit_neighbours_of_wide_gap φ (fun i => w (2 * i))
    (fun i => w (2 * i + 1)) (by simp)
    (fun i _ => hne _ _ _ _ (hpart _) (hcut _) (hshort _) (hwin _))
    (fun i _ => hne _ _ _ _ (hpart _) (hcut _) (hshort _) (hwin _)) hφ
    (by
      simp only [Nat.succ_eq_add_one]
      rw [hqval]
      simp only [sub_self, mul_zero, zero_add, hβq] at hQ0 ⊢
      omega)
  simp only [Nat.succ_eq_add_one, Nat.mul_zero] at heq' hunit
  -- their windings from the crossings
  obtain ⟨d, hd, ed⟩ : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧ mu = i₁ + d :=
    ⟨mu - i₁, by omega, by omega⟩
  obtain ⟨d₁, hd₁, ed₁⟩ : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧ mx = i₁ + d :=
    ⟨mx - i₁, by omega, by omega⟩
  obtain ⟨d₂, hd₂, ed₂⟩ : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧ my = i₁ + d :=
    ⟨my - i₁, by omega, by omega⟩
  have e₁ := hXn.unique hX.lt.le (h.isPiece_passage (hW r hr) hi₁ hax hX.lt (huv.trans hv)
    hP₁.re_mem hd₁ hd (by rw [hmx, ed₁]; push_cast; rfl) (by rw [hmu, ed]; push_cast; rfl)).2
  have e₂ := hwa.unique hafter.lt.le (h.isPiece_passage (hW r hr) hi₁ (hu.trans huv) hafter.lt hyb
    hP₂.re_mem hd hd₂ (by rw [heq, hmu, ed]; push_cast; rfl)
    (by rw [hmy, ed₂]; push_cast; rfl)).2
  rw [e₁, e₂] at heq'
  rw [e₁] at hunit
  set f₁ := ⌊(c u).im⌋ - ⌊(c x).im⌋
  set f₂ := ⌊(c y).im⌋ - ⌊(c v).im⌋
  have hsmall : ∀ z : ℤ, z = 1 ∨ z = -1 → ¬β r ∣ z := fun z hz hdvd => by
    have := Int.le_of_dvd one_pos
      (show β r ∣ 1 by rcases hz with rfl | rfl <;> simpa using hdvd)
    omega
  rcases (show d₁ = d ∨ d₁ = 1 - d by omega) with rfl | rfl
  · exact hsmall _ hunit ⟨f₁, by ring⟩
  rcases (show d₂ = d ∨ d₂ = 1 - d by omega) with rfl | rfl
  · exact hsmall _ hunit ⟨f₂, by rw [heq']; ring⟩
  have hdvd : β r ∣ 2 * α r := by
    rcases hd with rfl | rfl
    · exact ⟨f₁ - f₂, by linear_combination -heq'⟩
    · exact ⟨f₂ - f₁, by linear_combination heq'⟩
  have := Int.le_of_dvd two_pos (hcr.symm.dvd_of_dvd_mul_right hdvd)
  omega

end Manifold3.SeifertIsotopy.LevelFrame
