import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.GridClosure
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.BlockPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.RowPattern

/-!
# The satellite word as a pattern about the companion

When the companion word and the pattern word each close to one cycle, the link of the satellite
word runs as the pattern of the pattern word in the coordinates along the closed companion.

## Main results

* `Canon.CableFormula.isPatternModel_satelliteWord`: the satellite word is a pattern link.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Real Topology
open Real (smoothTransition)

namespace Canon

/-- A permutation with one cycle takes as many steps as there are points. -/
lemma minimalPeriod_eq_of_sameCycle {n : ℕ} (τ : Equiv.Perm (Fin n)) {a : Fin n}
    (h : ∀ j, τ.SameCycle a j) : minimalPeriod τ a = n := by
  refine le_antisymm (minimalPeriod_le_card.trans_eq (Fintype.card_fin n)) ?_
  have hs : Surjective fun k : Fin (minimalPeriod τ a) => (τ ^ (k : ℕ)) a := fun j => by
    obtain ⟨k, -, -, hk⟩ := (h j).exists_pow_eq''
    refine ⟨⟨k % minimalPeriod τ a, Nat.mod_lt _
      (minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts a))⟩, ?_⟩
    show (τ ^ (k % minimalPeriod τ a)) a = j
    rw [← Equiv.Perm.iterate_eq_pow, iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hk]
  simpa using Fintype.card_le_of_surjective _ hs

namespace BraidWord

open BraidGroup StrandSystem

variable {n : ℕ}

/-- The strands of a word stay between the first and the last position. -/
lemma strandX_mem_Icc : ∀ (w : BraidWord n) (p : Fin n) (u : ℝ),
    strandX w p u ∈ Icc (1 : ℝ) n
  | [], p, u => by
    simp only [strandX, mem_Icc]
    exact ⟨by simp, by exact_mod_cast p.isLt⟩
  | l :: w, p, u => by
    simp only [strandX]
    set r := Equiv.swap (left l.1) (right l.1) p
    rcases le_or_gt 1 u with h | h
    · rw [smoothTransition.one_of_one_le h]
      simpa using strandX_mem_Icc w r (u - 1)
    · have h0 := smoothTransition.nonneg u
      have h1 := smoothTransition.le_one u
      have hp : ((p : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
      have hr : ((r : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast r.isLt
      have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
      have hr0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
      rw [strandX_above _ _ (by linarith : u - 1 ≤ 0)]
      constructor <;> nlinarith

/-- A word closing to a knot has one cycle. -/
lemma minimalPeriod_track_perm {w : BraidWord n} (hw : w.closureDiagram.IsKnotDiagram)
    (a : Fin n) : minimalPeriod (track w).perm a = n := by
  have h : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm (ofWord w)))) = 1 := by
    rw [← numComponents_closureDiagram]; exact hw
  refine minimalPeriod_eq_of_sameCycle _ fun j => Equiv.Perm.sameCycle_inv.2 ?_
  exact Quotient.exact (((Nat.card_eq_one_iff_unique.1 h).1).elim
    (Quotient.mk (Equiv.Perm.SameCycle.setoid _) a) (Quotient.mk _ j))

end BraidWord

namespace CableFormula

open BraidGroup BraidWord StrandSystem

variable {n q : ℕ}

/-- A word on the first block moves that block as the word does and fixes the others. -/
lemma track_toWord_natLetters : ∀ (u : BraidWord q) (j : Fin n) (i : Fin q) (s : ℝ),
    (track (toWord (n * q) (natLetters u))).point (finProdFinEquiv (j, i)) s =
      if (j : ℕ) = 0 then (track u).point i s else base (finProdFinEquiv (j, i))
  | [], j, i, s => by
    split_ifs with h <;>
      simp [natLetters, toWord, track, strandX, strandY, base, finProdFinEquiv_apply_val, h]
  | l :: u, j, i, s => by
    have hl := l.1.isLt
    have hn : q ≤ n * q := Nat.le_mul_of_pos_left q j.pos
    have hlN : (l.1 : ℕ) < n * q - 1 := by omega
    have e : toWord (n * q) (natLetters (l :: u)) =
        (⟨l.1, hlN⟩, l.2) :: toWord (n * q) (natLetters u) := by
      simp [natLetters, toWord, hlN]
    rw [e]
    have hn0 : 0 < n := j.pos
    set j₀ : Fin n := ⟨0, hn0⟩
    have hL : left (⟨l.1, hlN⟩ : Fin (n * q - 1)) = finProdFinEquiv (j₀, left l.1) :=
      Fin.ext (by simp [left, j₀])
    have hR : right (⟨l.1, hlN⟩ : Fin (n * q - 1)) = finProdFinEquiv (j₀, right l.1) :=
      Fin.ext (by simp [right, j₀])
    by_cases hj : (j : ℕ) = 0
    · obtain rfl : j = j₀ := Fin.ext hj
      have hsw : Equiv.swap (left (⟨l.1, hlN⟩ : Fin (n * q - 1))) (right ⟨l.1, hlN⟩)
          (finProdFinEquiv (j₀, i)) =
            finProdFinEquiv (j₀, Equiv.swap (left l.1) (right l.1) i) := by
        rw [hL, hR]
        rcases eq_or_ne i (left l.1) with rfl | h₁
        · simp [Equiv.swap_apply_left]
        rcases eq_or_ne i (right l.1) with rfl | h₂
        · simp [Equiv.swap_apply_right]
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h₁) (by simpa using h₂),
          Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      have ih := track_toWord_natLetters u j₀ (Equiv.swap (left l.1) (right l.1) i) (s - 1)
      rw [if_pos hj] at ih ⊢
      simp only [track, strandX, strandY, hsw, Prod.mk.injEq, neg_inj] at ih ⊢
      refine ⟨?_, ?_⟩
      · rw [ih.1]
        simp [finProdFinEquiv_apply_val, j₀]
      · rw [ih.2, hL, hR]
        simp [EmbeddingLike.apply_eq_iff_eq]
    · have hne : ∀ r, finProdFinEquiv (j, i) ≠ finProdFinEquiv (j₀, r) := fun r h =>
        hj (congrArg Fin.val (Prod.ext_iff.1 (finProdFinEquiv.injective h)).1)
      have ih := track_toWord_natLetters u j i (s - 1)
      rw [if_neg hj] at ih ⊢
      simp only [track, strandX, strandY, hL, hR, base,
        Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), if_neg (hne _), Prod.mk.injEq] at ih ⊢
      simp [ih.1, neg_eq_zero.1 ih.2]

lemma length_toWord_natLetters (hn : 0 < n) (u : BraidWord q) :
    (toWord (n * q) (natLetters u)).length = u.length := by
  have h : natLetters (toWord (n * q) (natLetters u)) = natLetters u :=
    natLetters_toWord fun a ha => (add_two_le_of_mem_natLetters ha).trans
      (Nat.le_mul_of_pos_left q hn)
  simpa [natLetters] using congrArg List.length h

section satellite

variable (u : BraidWord q) (w : BraidWord n)

/-- The companion waiting while the pattern runs. -/
private def delayed (d : ℝ) (hd : 0 ≤ d) : Track n :=
  (track ([] : BraidWord n)).appendAt (track w) d (by simpa [track] using hd)

private lemma delayed_point (d : ℝ) (hd : 0 ≤ d) (p : Fin n) (s : ℝ) :
    (delayed w d hd).point p s = (track w).point p (s - d) := by
  simp [delayed, Track.appendAt, track, strandX, strandY, base]

private lemma delayed_len (d : ℝ) (hd : 0 ≤ d) : (delayed w d hd).len = d + w.length := rfl

private lemma delayed_perm (d : ℝ) (hd : 0 ≤ d) : (delayed w d hd).perm = (track w).perm := by
  simp [delayed, Track.appendAt, track]

/-- The time for the pattern word and the companion. -/
private abbrev period : ℝ := (u.length : ℝ) + w.length + 1

private lemma period_pos : 0 < period u w := by positivity

/-- The companion with a pause. -/
private def companion : StrandSystem n :=
  (delayed w u.length (Nat.cast_nonneg _)).close (period u w)
    (by rw [delayed_len]; simp [period]) (period_pos u w)

/-- The pattern word on the first block, then the parallels of the companion. -/
private def satellite (hn : 0 < n) : StrandSystem (n * q) :=
  ((track (toWord (n * q) (natLetters u))).appendAt ((track w).cabled (isSpread_track w) q)
      (u.length : ℝ) (by simp [track, length_toWord_natLetters hn])).close (period u w)
    (show (u.length : ℝ) + w.length ≤ _ by simp [period]) (period_pos u w)

variable (hn : 0 < n)

include hn in
private lemma perm_toWord_natLetters (j : Fin n) (i : Fin q) :
    (track (toWord (n * q) (natLetters u))).perm (finProdFinEquiv (j, i)) =
      finProdFinEquiv (j, if (j : ℕ) = 0 then (track u).perm i else i) := by
  refine base_injective ?_
  have h := track_toWord_natLetters u j i (u.length : ℝ)
  rw [(track (toWord (n * q) (natLetters u))).after _ _
    (by simp [track, length_toWord_natLetters hn])] at h
  rw [h]
  split_ifs with hj
  · rw [(track u).after _ _ (show (u.length : ℝ) ≤ _ from le_rfl)]
    simp [base, finProdFinEquiv_apply_val, hj]
  · rfl

private lemma perm_satellite (j : Fin n) (i : Fin q) :
    (satellite u w hn).perm (finProdFinEquiv (j, i)) =
      finProdFinEquiv ((track w).perm j, if (j : ℕ) = 0 then (track u).perm i else i) := by
  show ((track w).cabled (isSpread_track w) q).perm
    ((track (toWord (n * q) (natLetters u))).perm _) = _
  rw [perm_toWord_natLetters u hn, Track.cabled_perm_apply]

private lemma perm_companion : (companion u w).perm = (track w).perm :=
  delayed_perm w u.length (Nat.cast_nonneg _)

private lemma block_perm_satellite (p : Fin (n * q)) :
    block ((satellite u w hn).perm p) = (companion u w).perm (block p) := by
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp [perm_satellite, perm_companion, block]

/-- The offsets inside a unit of time: the first block runs the pattern word. -/
private lemma offset_satellite (p : Fin (n * q)) (t : ℝ) :
    ∃ (j : Fin n) (i : Fin q),
      ((satellite u w hn).perm ^ ⌊t⌋) p = finProdFinEquiv (j, i) ∧
        ((companion u w).perm ^ ⌊t⌋) (block p) = j ∧
        (companion u w).point (block p) t =
          (track w).point j (Int.fract t * period u w - u.length) ∧
        offset (companion u w) (satellite u w hn) p t =
          (if (j : ℕ) = 0 then (track u).point i (Int.fract t * period u w) else base i) -
            ((q : ℝ), 0) := by
  obtain ⟨⟨j, i⟩, hji⟩ := finProdFinEquiv.surjective (((satellite u w hn).perm ^ ⌊t⌋) p)
  have hb : ∀ (k : ℤ) (p : Fin (n * q)), block (((satellite u w hn).perm ^ k) p) =
      ((companion u w).perm ^ k) (block p) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro p
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, ih, block_perm_satellite]; rfl
    | pred k ih =>
      intro p
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
      congr 1
      rw [Equiv.Perm.eq_inv_iff_eq, ← block_perm_satellite u w hn]
      simp
  have hj : ((companion u w).perm ^ ⌊t⌋) (block p) = j := by
    rw [← hb, ← hji]; simp [block]
  have hP : (companion u w).point (block p) t =
      (track w).point j (Int.fract t * period u w - u.length) := by
    simp only [companion, Track.close]
    rw [repeatPoint, show ((delayed w u.length (Nat.cast_nonneg _)).perm ^ ⌊t⌋) (block p) = j
      from hj, delayed_point]
  refine ⟨j, i, hji.symm, hj, hP, ?_⟩
  rw [offset, hP]
  show repeatPoint _ _ p t - _ = _
  rw [repeatPoint, show (((track (toWord (n * q) (natLetters u))).appendAt
    ((track w).cabled (isSpread_track w) q) (u.length : ℝ) _).perm ^ ⌊t⌋) p = _ from hji.symm]
  simp only [Track.appendAt, perm_toWord_natLetters u hn, track_toWord_natLetters]
  simp only [Track.cabled, Equiv.symm_apply_apply]
  split_ifs with h
  · refine Prod.ext ?_ ?_ <;> simp [base, finProdFinEquiv_apply_val, h]
    ring
  · refine Prod.ext ?_ ?_ <;> simp [base, finProdFinEquiv_apply_val]
    ring

/-- Points of different blocks stay apart when the offsets are shrunk. -/
private lemma sub_ne_smul_offset (t : ℝ) (p p' : Fin (n * q)) (hne : block p ≠ block p') (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) (1 / q)) :
    (companion u w).point (block p) t - (companion u w).point (block p') t ≠
      r • (offset (companion u w) (satellite u w hn) p' t -
        offset (companion u w) (satellite u w hn) p t) := by
  obtain ⟨j, i, -, hj, hP, hO⟩ := offset_satellite u w hn p t
  obtain ⟨j', i', -, hj', hP', hO'⟩ := offset_satellite u w hn p' t
  have hjne : j ≠ j' := fun h =>
    hne (((companion u w).perm ^ ⌊t⌋).injective (hj.trans (h.trans hj'.symm)))
  rw [hP, hP', hO, hO']
  set s := Int.fract t * period u w
  intro e
  have hX : ∀ (c : Fin n) (d : Fin q), (if (c : ℕ) = 0 then (track u).point d s else base d).1 ∈
      Icc (1 : ℝ) q := fun c d => by
    split_ifs
    · exact strandX_mem_Icc u d s
    · simp only [base, mem_Icc]
      exact ⟨by simp, by exact_mod_cast d.isLt⟩
  have hY : ∀ (c : Fin n) (d : Fin q), (u.length : ℝ) ≤ s ∨ (c : ℕ) ≠ 0 →
      (if (c : ℕ) = 0 then (track u).point d s else base d).2 = 0 := fun c d h => by
    split_ifs with hc
    · rw [(track u).after _ _ (h.resolve_right (by simpa using hc))]; rfl
    · rfl
  have hq : (0 : ℝ) < q := by exact_mod_cast i.pos
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  obtain ⟨a₁, a₂⟩ := hX j i
  obtain ⟨b₁, b₂⟩ := hX j' i'
  have hlt : |((track w).point j (s - u.length)).1 -
      ((track w).point j' (s - u.length)).1| < 1 := by
    have hrq : r * q ≤ 1 := (le_div_iff₀ hq).1 hr.2
    rw [h1, abs_lt]
    rcases hr.1.eq_or_lt with r0 | r0
    · rw [← r0]; simp
    constructor <;> nlinarith
  rcases le_or_gt s (u.length : ℝ) with hs | hs
  · rw [(track w).before _ _ (by linarith), (track w).before _ _ (by linarith)] at hlt
    have : (1 : ℤ) ≤ |(j : ℤ) - j'| := Int.one_le_abs (sub_ne_zero.2 (by
      exact_mod_cast fun e => hjne (Fin.ext e)))
    exact absurd hlt (not_lt.2 (le_of_le_of_eq (show (1 : ℝ) ≤ |(j : ℝ) - j'| by exact_mod_cast this)
      (by simp [base])))
  · refine isSpread_track w _ j j' hjne hlt ?_
    rw [hY j i (Or.inl hs.le), hY j' i' (Or.inl hs.le)] at h2
    linarith

variable {i₀ : Fin q} (hu : minimalPeriod (track u).perm i₀ = q)
  (hw : minimalPeriod (track w).perm ⟨0, hn⟩ = n)

include hw in
private lemma perm_satellite_pow (i : Fin q) : ∀ {k : ℕ}, 1 ≤ k → k ≤ n →
    ((satellite u w hn).perm ^ k) (finProdFinEquiv (⟨0, hn⟩, i)) =
      finProdFinEquiv (((track w).perm ^ k) ⟨0, hn⟩, (track u).perm i)
  | 1, _, _ => by simp [perm_satellite]
  | k + 2, _, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply, perm_satellite_pow i (k := k + 1) (by omega) (by omega),
      perm_satellite, pow_succ' _ (k + 1), Equiv.Perm.mul_apply, if_neg]
    intro h
    have hp : IsPeriodicPt (track w).perm (k + 1) ⟨0, hn⟩ := by
      rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
      exact Fin.ext h
    have := hp.minimalPeriod_le (by omega)
    omega

include hw in
private lemma perm_satellite_turn (i : Fin q) :
    ((satellite u w hn).perm ^ n) (finProdFinEquiv (⟨0, hn⟩, i)) =
      finProdFinEquiv (⟨0, hn⟩, (track u).perm i) := by
  rw [perm_satellite_pow u w hn hw i hn le_rfl, ← Equiv.Perm.iterate_eq_pow]
  congr 2
  exact (congrArg (fun k => (track w).perm^[k] ⟨0, hn⟩) hw).symm.trans iterate_minimalPeriod

include hw in
private lemma perm_satellite_turns (i : Fin q) (c : ℤ) :
    ((satellite u w hn).perm ^ ((n : ℤ) * c)) (finProdFinEquiv (⟨0, hn⟩, i)) =
      finProdFinEquiv (⟨0, hn⟩, ((track u).perm ^ c) i) := by
  induction c using Int.induction_on generalizing i with
  | zero => simp
  | succ c ih =>
    rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, zpow_natCast,
      perm_satellite_turn u w hn hw, ih, zpow_add_one]
    rfl
  | pred c ih =>
    have h := perm_satellite_turn u w hn hw ((track u).perm⁻¹ i)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply, zpow_natCast, ← h,
      Equiv.Perm.inv_eq_iff_eq.2 rfl, ih, zpow_sub_one]
    rfl

include hu hw in
private lemma minimalPeriod_satellite :
    minimalPeriod (satellite u w hn).perm (finProdFinEquiv (⟨0, hn⟩, i₀)) = n * q := by
  set p₀ := finProdFinEquiv ((⟨0, hn⟩ : Fin n), i₀)
  refine le_antisymm (minimalPeriod_le_card.trans_eq (Fintype.card_fin _)) ?_
  set m := minimalPeriod (satellite u w hn).perm p₀
  have hm : ((satellite u w hn).perm ^ m) p₀ = p₀ := by
    rw [← Equiv.Perm.iterate_eq_pow]; exact iterate_minimalPeriod
  have hm0 : 0 < m :=
    minimalPeriod_pos_of_mem_periodicPts ((satellite u w hn).perm.injective.mem_periodicPts _)
  have hblk : ((companion u w).perm ^ m) ⟨0, hn⟩ = ⟨0, hn⟩ := by
    have h : ∀ k : ℕ, block (((satellite u w hn).perm ^ k) p₀) =
        ((companion u w).perm ^ k) ⟨0, hn⟩ := by
      intro k
      induction k with
      | zero => simp [p₀, block]
      | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, block_perm_satellite, ih]; rfl
    rw [← h, hm]
    simp [p₀, block]
  have hnd : n ∣ m := by
    have hp : IsPeriodicPt (track w).perm m ⟨0, hn⟩ := by
      rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, ← perm_companion u w]
      exact hblk
    rw [← hw]
    exact hp.minimalPeriod_dvd
  obtain ⟨c, hc⟩ := hnd
  have h := perm_satellite_turns u w hn hw i₀ c
  rw [show (n : ℤ) * c = ((m : ℕ) : ℤ) by rw [hc]; push_cast; ring, zpow_natCast, hm,
    zpow_natCast, eq_comm, finProdFinEquiv.injective.eq_iff] at h
  have hp : IsPeriodicPt (track u).perm c i₀ := by
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
    exact (Prod.ext_iff.1 h).2
  have hqc : q ∣ c := by
    rw [← hu]
    exact hp.minimalPeriod_dvd
  rw [hc]
  exact Nat.mul_le_mul_left n (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (hc ▸ hm0)) hqc)

include hw in
/-- The pattern of the satellite is that of the pattern word. -/
private lemma blockPattern_satellite (hL : (track u).len ≤ n * period u w)
    (hL₀ : 0 < (n : ℝ) * period u w) (t : ℝ) :
    blockPattern (companion u w) (satellite u w hn) (finProdFinEquiv (⟨0, hn⟩, i₀)) t =
      ((track u).close (n * period u w) hL hL₀).pattern i₀ t - (q : ℂ) := by
  have hu' : (u.length : ℝ) ≤ period u w := by
    simp only [period]
    linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]
  set x : ℝ := n * q * t
  obtain ⟨j, i, hji, hj, -, hO⟩ :=
    offset_satellite u w hn (finProdFinEquiv (⟨0, hn⟩, i₀)) x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℤ := ⌊(q : ℝ) * t⌋ with hc
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ⌊x⌋ = n * c + r := by
    refine ⟨(⌊x⌋ - n * c).toNat, ?_⟩
    have : (((n : ℤ) * c : ℤ) : ℝ) ≤ x := by
      push_cast
      calc (n : ℝ) * c ≤ n * (q * t) := by gcongr; exact Int.floor_le _
        _ = x := by simp [x]; ring
    rw [Int.toNat_of_nonneg (sub_nonneg.2 (Int.le_floor.2 this))]
    ring
  have hfx : Int.fract x = n * Int.fract ((q : ℝ) * t) - r := by
    simp only [Int.fract, ← hc, hr, x]
    push_cast
    ring
  have hrn : r < n := by
    have h1 := Int.fract_lt_one ((q : ℝ) * t)
    have h2 := Int.fract_nonneg x
    have : (r : ℝ) < n := by nlinarith
    exact_mod_cast this
  rw [hr, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_natCast,
    perm_satellite_turns u w hn hw i₀ c] at hji
  have hpat : ((track u).close (n * period u w) hL hL₀).pattern i₀ t =
      Complex.equivRealProdCLM.symm
        ((track u).point (((track u).perm ^ c) i₀) (Int.fract ((q : ℝ) * t) * (n * period u w))) :=
    rfl
  have hq' : (q : ℂ) = Complex.equivRealProdCLM.symm ((q : ℝ), 0) := by
    apply Complex.ext <;> simp
  rw [blockPattern, hO, hpat, hq', ← map_sub, hfx]
  congr 2
  rcases Nat.eq_zero_or_pos r with r0 | r0
  · subst r0
    rw [pow_zero, Equiv.Perm.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hji
    obtain ⟨rfl, rfl⟩ := hji
    rw [if_pos rfl, Nat.cast_zero, sub_zero]
    congr 1
    ring
  · rw [perm_satellite_pow u w hn hw _ r0 hrn.le, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq] at hji
    obtain ⟨rfl, rfl⟩ := hji
    rw [if_neg, (track u).after]
    · have h2 := Int.fract_nonneg x
      rw [hfx] at h2
      have h3 : (1 : ℝ) ≤ r := by exact_mod_cast r0
      show (u.length : ℝ) ≤ _
      nlinarith [period_pos u w]
    · intro h
      have hp : IsPeriodicPt (track w).perm r ⟨0, hn⟩ := by
        rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
        exact Fin.ext h
      have := hp.minimalPeriod_le r0
      omega

include hu hw in
/-- The satellite word runs as the pattern word in the coordinates along the closed companion. -/
theorem isPatternModel_satelliteWord :
    IsPatternModel ((closedSystem w).frameAlong ⟨0, hn⟩) q ((closedSystem u).pattern i₀)
      (closedLink (toWord (n * q) (satelliteLetters q (natLetters u) (natLetters w)))) := by
  have hu₀ : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  have hw₀ : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnL : (u.length : ℝ) ≤ n * period u w := by
    simp only [period]; nlinarith
  have hnL₀ : 0 < (n : ℝ) * period u w := mul_pos (by linarith) (period_pos u w)
  set p₀ := finProdFinEquiv ((⟨0, hn⟩ : Fin n), i₀)
  have hp₀ : block p₀ = (⟨0, hn⟩ : Fin n) := by simp [p₀, block]
  have hblk := isPatternModel_blockPattern (P := companion u w) (Q := satellite u w hn)
    (minimalPeriod_satellite u w hn hu hw) (block_perm_satellite u w hn)
    (sub_ne_smul_offset u w hn)
  rw [hp₀] at hblk
  -- the satellite system draws the satellite word
  have hQ : (satellite u w hn).toLink.IsIsotopic
      (closedLink (toWord (n * q) (satelliteLetters q (natLetters u) (natLetters w)))) := by
    have hlen := length_toWord_natLetters hn u
    have hL' : ((toWord (n * q) (natLetters u)).length : ℝ) + w.length ≤ period u w := by
      simp [period, hlen]
    rw [satelliteLetters, toWord_append]
    refine (congrArg (fun P : StrandSystem (n * q) => P.toLink.IsIsotopic _)
      (Track.close_congr ?_ ?_ _ hL' (period_pos u w))).mpr
        (isIsotopic_close_cabled q w (toWord (n * q) (natLetters u)) hL' (period_pos u w))
    · rfl
    · intro p t
      simp [Track.appendAt, hlen]
  -- the pause and the period are taken away
  set a : ℝ → ℝ := fun v => smoothTransition v * u.length
  set L' : ℝ → ℝ := fun v =>
    (1 - smoothTransition v) * (u.length + 1) + smoothTransition v * (n * period u w)
  have hS : ∀ v, 0 ≤ smoothTransition v ∧ smoothTransition v ≤ 1 := fun v =>
    ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩
  have ha : ∀ v, 0 ≤ a v := fun v => mul_nonneg (hS v).1 hu₀
  have hL'u : ∀ v, (track u).len ≤ L' v := fun v => by
    show (u.length : ℝ) ≤ _
    simp only [L']; nlinarith [hS v]
  have hL'₀ : ∀ v, 0 < L' v := fun v => by
    simp only [L']
    rcases (hS v).1.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [hS v, mul_pos e hnL₀]
  let P : ℝ → StrandSystem n := fun v => (delayed w (a v) (ha v)).close (a v + w.length + 1)
    (by rw [delayed_len]; linarith) (by linarith [ha v])
  let U : ℝ → StrandSystem q := fun v => (track u).close (L' v) (hL'u v) (hL'₀ v)
  set f : ℝ → ℝ → ℂ := fun v t => (U v).pattern i₀ t + smoothTransition v • (-(q : ℂ))
  have hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => (P y.1).frameAlong ⟨0, hn⟩ y.2.1 y.2.2 := by
    have h : ContDiff ℝ ∞ fun y : ℝ × ℝ => (P y.1).point ⟨0, hn⟩ y.2 := by
      have e : ∀ v, (P v).point = repeatPoint (track w).perm
          (fun p s => (track w).point p (s * (a v + w.length + 1) - a v)) := fun v => by
        simp only [P, Track.close, delayed_perm, delayed_point]
      simp only [e]
      refine contDiff_repeatPoint (E := ℝ) (f := fun v p s => (track w).point p
        (s * (a v + w.length + 1) - a v)) (track w).perm
        (fun p => ((track w).contDiff p).comp ?_)
        (fun v p s hs => (track w).before p _ ?_) (fun v p s hs => (track w).after p _ ?_) _
      · simp only [a]
        have : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
        fun_prop
      · nlinarith [ha v]
      · show (w.length : ℝ) ≤ _
        nlinarith [ha v]
    exact contDiff_sweep (by fun_prop) ((h.comp (contDiff_fst.prodMk
      (contDiff_const.mul contDiff_snd.fst))).add
        (Complex.equivRealProdCLM.contDiff.comp contDiff_snd.snd))
  have hw' : ContDiff ℝ ∞ fun y : ℝ × ℝ => f y.1 y.2 := by
    have h : ContDiff ℝ ∞ fun y : ℝ × ℝ => (U y.1).point i₀ y.2 := by
      simp only [U, Track.close]
      refine contDiff_repeatPoint (E := ℝ) (f := fun v p s => (track u).point p (s * L' v))
        (track u).perm (fun p => ((track u).contDiff p).comp ?_)
        (fun v p s hs => (track u).before_scale (hL'₀ v) p hs)
        (fun v p s hs => (track u).after_scale (hL'u v) (hL'₀ v) p hs) _
      simp only [L']
      have : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
      fun_prop
    refine (Complex.equivRealProdCLM.symm.contDiff.comp
      (h.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))).add ?_
    exact (smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const
  have hGf : ∀ v ∈ Icc (0 : ℝ) 1, IsFrameMap ((P v).frameAlong ⟨0, hn⟩) := fun v _ =>
    isFrameMap_frameAlong _ ((congrArg (fun σ : Equiv.Perm (Fin n) => minimalPeriod σ _)
      (delayed_perm w (a v) (ha v))).trans hw)
  have hwf : ∀ v ∈ Icc (0 : ℝ) 1, IsSeparatedPattern q (f v) := fun v _ =>
    (isSeparatedPattern_pattern (U v) hu).add_const _
  have h0 : (P 0).frameAlong ⟨0, hn⟩ = (closedSystem w).frameAlong ⟨0, hn⟩ ∧
      f 0 = (closedSystem u).pattern i₀ := by
    have e : P 0 = closedSystem w := by
      simp only [P, closedSystem]
      refine (Track.close_congr ?_ ?_ _ (show (track w).len ≤ a 0 + w.length + 1 from ?_) _).trans
        (by simp [a, smoothTransition.zero])
      · exact delayed_perm w _ _
      · intro p t; rw [delayed_point]; simp [a, smoothTransition.zero]
      · show (w.length : ℝ) ≤ _
        linarith [ha 0]
    refine ⟨by rw [e], funext fun t => ?_⟩
    simp only [f, U, L', smoothTransition.zero, closedSystem]
    simp
  have h1 : (P 1).frameAlong ⟨0, hn⟩ = (companion u w).frameAlong ⟨0, hn⟩ ∧
      f 1 = blockPattern (companion u w) (satellite u w hn) p₀ := by
    refine ⟨?_, funext fun t => ?_⟩
    · simp [P, companion, a, smoothTransition.one, period]
    · rw [blockPattern_satellite u w hn hw (show (track u).len ≤ _ from hnL) hnL₀]
      simp [f, U, L', smoothTransition.one, sub_eq_add_neg]
  have hq : 0 < q := i₀.pos
  rw [← h0.1, ← h0.2]
  refine IsPatternModel.of_family hG hw' hGf hwf hq ?_
  rw [h1.1, h1.2]
  filter_upwards [hblk] with ε hε L hL
  exact (hε L hL).trans hQ

end satellite

end CableFormula

end Canon
