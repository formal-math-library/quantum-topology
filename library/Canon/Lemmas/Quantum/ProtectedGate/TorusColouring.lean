import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A colouring of the discrete torus by separated boxes

For each `D`, `R` and `r` the torus `(ZMod L) ^ D` can be coloured with `D + 1` colours in such a
way that the `R`-neighbourhood of each colour class falls into boxes of size bounded independently
of `L` that are more than `r` apart. For the colour `j` every coordinate circle is cut at the points
`j h + i N` with `N = (D + 1) h`. A point may have the colour `j` when all its coordinates are far
from these cuts; since cuts of different colours are far from each other, each coordinate forbids
at most one of the `D + 1` colours, so some colour is always left.
-/

namespace Quantum.ProtectedGate

variable {L : ℕ} [NeZero L]

/-- The arc containing a point of the circle cut at the multiples of `N` below `(L / N) * N`. -/
def arc (N : ℕ) (a : ZMod L) : ℕ :=
  min (a.val / N) (L / N - 1)

/-- The arcs change between `a - 1` and `a` only at a multiple of `N` below `(L / N) * N`. -/
theorem exists_of_arc_sub_one_ne {N : ℕ} (hN : 0 < N) {a : ZMod L}
    (h : arc N (a - 1) ≠ arc N a) : ∃ i < L / N, a.val = i * N := by
  have hLN : 0 < L / N := by
    by_contra h0
    simp [arc, Nat.eq_zero_of_not_pos h0] at h
  by_cases ha : a = 0
  · exact ⟨0, hLN, by simp [ha]⟩
  obtain ⟨v, hv⟩ : ∃ v, a.val = v + 1 :=
    ⟨a.val - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
      ((ZMod.val_ne_zero a).mpr ha))).symm⟩
  have hvL : v < L := by have := a.val_lt; omega
  have ha1 : (a - 1).val = v := by
    have : a - 1 = (v : ZMod L) := by
      rw [← a.natCast_zmod_val, hv, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hvL]
  simp only [arc, ha1, hv] at h
  rw [Nat.succ_div] at h
  by_cases hd : N ∣ v + 1
  · obtain ⟨i, hi⟩ := hd
    refine ⟨i, ?_, by rw [hv, hi, mul_comm]⟩
    by_contra hle
    rw [if_pos ⟨i, hi⟩] at h
    have h1 : v / N + 1 = i := by
      have h' := Nat.succ_div (a := v) (b := N)
      rw [if_pos ⟨i, hi⟩, hi, Nat.mul_div_cancel_left i hN] at h'
      exact h'.symm
    omega
  · simp [if_neg hd] at h

/-- A function that is not constant on an interval around `0` changes at some step in it. -/
theorem exists_step_ne {α : Type*} (f : ℤ → α) {s : ℕ} {z : ℤ} (hz : z.natAbs ≤ s)
    (h : f z ≠ f 0) : ∃ y : ℤ, y.natAbs ≤ s ∧ f (y - 1) ≠ f y := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  apply h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> clear h
  · induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hcon (n + 1 : ℕ) hz
      rw [Nat.cast_succ, add_sub_cancel_right] at h1
      rw [Nat.cast_succ, ← h1]
      exact ih (by omega)
  · induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hcon (-(n : ℤ)) (by omega)
      rw [Nat.cast_succ, neg_add, ← sub_eq_add_neg, h1]
      exact ih (by omega)

/-- A point of the circle is near at most one family of cuts. -/
theorem eq_of_arc_not_const {m h s j j' : ℕ} (hs : 2 * s < h) (hj : j < m) (hj' : j' < m)
    {a b b' : ZMod L} (hb : (b - a).valMinAbs.natAbs ≤ s) (hb' : (b' - a).valMinAbs.natAbs ≤ s)
    (hne : arc (m * h) (b - ((j * h : ℕ) : ZMod L)) ≠ arc (m * h) (a - ((j * h : ℕ) : ZMod L)))
    (hne' : arc (m * h) (b' - ((j' * h : ℕ) : ZMod L)) ≠
      arc (m * h) (a - ((j' * h : ℕ) : ZMod L))) : j = j' := by
  have hh : 0 < h := by omega
  have hN : 0 < m * h := Nat.mul_pos (by omega) hh
  have key : ∀ {j : ℕ} {b : ZMod L}, j < m → (b - a).valMinAbs.natAbs ≤ s →
      arc (m * h) (b - ((j * h : ℕ) : ZMod L)) ≠ arc (m * h) (a - ((j * h : ℕ) : ZMod L)) →
      ∃ i < L / (m * h), ∃ z : ℤ, z.natAbs ≤ s ∧
        ((((i * m + j) * h : ℕ) : ℤ) : ZMod L) = ((z : ℤ) : ZMod L) + a := by
    intro j b hj hb hne
    obtain ⟨y, hy, hstep⟩ := exists_step_ne
      (fun z : ℤ => arc (m * h) (a + (z : ZMod L) - ((j * h : ℕ) : ZMod L))) hb
      (by simpa [ZMod.coe_valMinAbs] using hne)
    rw [show a + ((y - 1 : ℤ) : ZMod L) - ((j * h : ℕ) : ZMod L) =
        a + (y : ZMod L) - ((j * h : ℕ) : ZMod L) - 1 by
      push_cast; ring] at hstep
    obtain ⟨i, hi, hval⟩ := exists_of_arc_sub_one_ne hN hstep
    refine ⟨i, hi, y, hy, ?_⟩
    have h1 : ((i * (m * h) : ℕ) : ZMod L) = a + (y : ZMod L) - ((j * h : ℕ) : ZMod L) := by
      rw [← hval, ZMod.natCast_zmod_val]
    rw [eq_sub_iff_add_eq] at h1
    rw [Int.cast_natCast, add_comm (y : ZMod L), ← h1]
    push_cast
    ring
  obtain ⟨i, hi, z, hz, he⟩ := key hj hb hne
  obtain ⟨i', hi', z', hz', he'⟩ := key hj' hb' hne'
  have hdvd : (L : ℤ) ∣ ((((i * m + j) * h : ℕ) : ℤ) - ((i' * m + j') * h : ℕ) - (z - z')) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, he, he']
    ring
  have hmul : ∀ {i j : ℕ}, i < L / (m * h) → j < m → (i * m + j + 1) * h ≤ L := by
    intro i j hi hj
    calc (i * m + j + 1) * h ≤ ((i + 1) * m) * h := by
            apply Nat.mul_le_mul_right
            rw [add_mul, one_mul]
            omega
      _ = (i + 1) * (m * h) := mul_assoc _ _ _
      _ ≤ L / (m * h) * (m * h) := Nat.mul_le_mul_right _ hi
      _ ≤ L := Nat.div_mul_le_self _ _
  have hp := hmul hi hj
  have hp' := hmul hi' hj'
  rw [add_mul, one_mul] at hp hp'
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
    generalize (i * m + j) * h = p at hp ⊢
    generalize (i' * m + j') * h = p' at hp' ⊢
    omega)
  have hlt : ∀ {u v : ℕ}, u * h < v * h + h → u ≤ v := by
    intro u v huv
    by_contra hc
    have : (v + 1) * h ≤ u * h := Nat.mul_le_mul_right h (by omega)
    rw [add_mul, one_mul] at this
    omega
  have heq : i * m + j = i' * m + j' := le_antisymm (hlt (by omega)) (hlt (by omega))
  calc j = (i * m + j) % m := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    _ = (i' * m + j') % m := by rw [heq]
    _ = j' := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj']

/-- An arc has at most twice as many points as the spacing of the cuts. -/
theorem card_arc_fibre_le {N : ℕ} (hN : 0 < N) (c : ZMod L) (v : ℕ) :
    (Finset.univ.filter fun a : ZMod L => arc N (a - c) = v).card ≤ 2 * N := by
  calc (Finset.univ.filter fun a : ZMod L => arc N (a - c) = v).card
      ≤ (Finset.Ico (v * N) (v * N + 2 * N)).card := by
        refine Finset.card_le_card_of_injOn (fun a => (a - c).val) (fun a ha => ?_)
          (fun a _ b _ he => sub_left_inj.mp (ZMod.val_injective L he))
        have ha' : arc N (a - c) = v := (Finset.mem_filter.mp ha).2
        rw [Finset.mem_coe, Finset.mem_Ico]
        have hlt : (a - c).val < L := ZMod.val_lt _
        have h1 := Nat.div_add_mod (a - c).val N
        have h2 := Nat.mod_lt (a - c).val hN
        have h3 := Nat.div_add_mod L N
        have h4 := Nat.mod_lt L hN
        simp only [arc] at ha'
        rcases le_total ((a - c).val / N) (L / N - 1) with hle | hle
        · rw [min_eq_left hle] at ha'
          subst ha'
          rw [mul_comm] at h1
          dsimp only
          omega
        · rw [min_eq_right hle] at ha'
          have h5 : v * N ≤ (a - c).val := by
            refine le_trans (Nat.mul_le_mul_right N (ha' ▸ hle)) ?_
            exact Nat.div_mul_le_self _ _
          have h6 : L / N * N ≤ (v + 1) * N := Nat.mul_le_mul_right N (by omega)
          rw [mul_comm] at h3
          rw [add_mul, one_mul] at h6
          dsimp only
          omega
    _ = 2 * N := by simp

/-- For each `D`, `R` and `r` there are a bound `B` and, for each `L`, a colouring of the torus
`(ZMod L) ^ D` by `D + 1` colours and for each colour a division of the torus into cells of at most
`B` points, such that two points within `R` of points of one colour, and within `r` of each other,
lie in the same cell of that colour. -/
theorem exists_colouring (D R r : ℕ) :
    ∃ B : ℕ, ∀ (L : ℕ) [NeZero L], ∃ (colour : (Fin D → ZMod L) → Fin (D + 1))
      (cell : Fin (D + 1) → (Fin D → ZMod L) → Fin D → ℕ),
      (∀ j v, (Finset.univ.filter fun x => cell j x = v).card ≤ B) ∧
      ∀ (j : Fin (D + 1)) (x x' y y' : Fin D → ZMod L), colour x = j → colour x' = j →
        (∀ i, (y i - x i).valMinAbs.natAbs ≤ R) → (∀ i, (y' i - x' i).valMinAbs.natAbs ≤ R) →
        (∀ i, (y' i - y i).valMinAbs.natAbs ≤ r) → cell j y = cell j y' := by
  classical
  refine ⟨(2 * ((D + 1) * (2 * (R + r) + 1))) ^ D, fun L _ => ?_⟩
  set h := 2 * (R + r) + 1
  let cell : Fin (D + 1) → (Fin D → ZMod L) → Fin D → ℕ :=
    fun j x i => arc ((D + 1) * h) (x i - (((j : ℕ) * h : ℕ) : ZMod L))
  have hgood : ∀ x : Fin D → ZMod L, ∃ j : Fin (D + 1), ∀ i, ∀ b : ZMod L,
      (b - x i).valMinAbs.natAbs ≤ R + r →
      arc ((D + 1) * h) (b - (((j : ℕ) * h : ℕ) : ZMod L)) = cell j x i := by
    intro x
    by_contra hcon
    simp only [not_exists, not_forall, exists_prop] at hcon
    choose f b hb hne using hcon
    obtain ⟨j, j', hjj, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    refine hjj (Fin.ext (eq_of_arc_not_const (s := R + r) (a := x (f j)) (b' := b j') (by omega)
      j.isLt j'.isLt
      (hb j) ?_ (hne j) ?_))
    · rw [hf]
      exact hb j'
    · rw [hf]
      exact hne j'
  choose colour hcolour using hgood
  refine ⟨colour, cell, fun j v => ?_, fun j x x' y y' hx _ hyx _ hyy => funext fun i => ?_⟩
  · calc (Finset.univ.filter fun x => cell j x = v).card
        ≤ (Fintype.piFinset fun i => Finset.univ.filter fun a : ZMod L =>
            arc ((D + 1) * h) (a - (((j : ℕ) * h : ℕ) : ZMod L)) = v i).card := by
          refine Finset.card_le_card fun x hx => Fintype.mem_piFinset.mpr fun i => ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp hx).2 i⟩
      _ ≤ (2 * ((D + 1) * h)) ^ D := by
          rw [Fintype.card_piFinset]
          refine (Finset.prod_le_pow_card _ _ _ fun i _ =>
            card_arc_fibre_le (Nat.mul_pos D.succ_pos (by omega)) _ (v i)).trans ?_
          simp
  · subst hx
    have hy' : (y' i - x i).valMinAbs.natAbs ≤ R + r := by
      refine le_trans ?_ (add_le_add (hyx i) (hyy i))
      rw [show y' i - x i = (y i - x i) + (y' i - y i) by ring]
      exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
    show arc _ _ = arc _ _
    rw [hcolour x i (y i) ((hyx i).trans (Nat.le_add_right R r)), hcolour x i (y' i) hy']

end Quantum.ProtectedGate
