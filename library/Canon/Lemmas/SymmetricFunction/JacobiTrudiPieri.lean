/-
The Pieri rule for Jacobi–Trudi determinants.
-/
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Pieri rule for Jacobi–Trudi determinants

Let `h 0, h 1, …` be elements of a commutative ring, read as zero at negative indices.  For a
sequence `a` of length `N` the Jacobi–Trudi determinant is `det (h (a i - i + j))`.

The product of `h m` with the determinant of a sequence whose last term is `0` is the sum, over
all the ways to add non-negative numbers `d i` with total `m`, of the determinants of the sums
`a + d`.  For a decreasing sequence the terms in which `a + d` is not obtained by adding a
horizontal strip cancel in pairs, which leaves the Pieri rule.  This holds in every commutative
ring and for every sequence `h`.

## Main results

* `JacobiTrudi.sum_jtDet_add`: the sum over all the added sequences.
* `JacobiTrudi.mul_jtDet_eq_sum_strip`: the Pieri rule.
* `JacobiTrudi.jtDet_castSucc`: a last term `0` can be left out when `h 0 = 1`.
-/

namespace JacobiTrudi

open Finset Matrix

variable {C : Type*} [CommRing C] {N : ℕ}

/-- The sequence `h` read as zero at negative indices. -/
def extend (h : ℕ → C) (p : ℤ) : C :=
  if 0 ≤ p then h p.toNat else 0

/-- The extended sequence at a natural number. -/
@[simp]
theorem extend_natCast (h : ℕ → C) (k : ℕ) : extend h (k : ℤ) = h k := by
  simp [extend]

/-- The extended sequence vanishes at negative indices. -/
theorem extend_of_neg (h : ℕ → C) {p : ℤ} (hp : p < 0) : extend h p = 0 := by
  simp [extend, not_le.2 hp]

/-- The Jacobi–Trudi determinant `det (h (a i - i + j))` of a sequence of natural numbers. -/
noncomputable def jtDet (h : ℕ → C) (a : Fin N → ℕ) : C :=
  det (Matrix.of fun i j : Fin N => extend h ((a i : ℤ) - i + j))

/-- The Jacobi–Trudi determinant of the empty sequence is `1`. -/
@[simp]
theorem jtDet_fin_zero (h : ℕ → C) (a : Fin 0 → ℕ) : jtDet h a = 1 :=
  det_fin_zero

/-- The series `∑ d, h (p + d) X ^ d` of the terms from the index `p` on. -/
noncomputable def tailSeries (h : ℕ → C) (p : ℤ) : PowerSeries C :=
  PowerSeries.mk fun d => extend h (p + d)

/-- The series from `p` on is the term at `p` plus `X` times the series from `p + 1` on. -/
theorem tailSeries_eq_add (h : ℕ → C) (p : ℤ) :
    tailSeries h p = PowerSeries.C (extend h p) + PowerSeries.X * tailSeries h (p + 1) := by
  ext d
  cases d with
  | zero => simp [tailSeries]
  | succ d =>
    rw [map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero d), zero_add,
      PowerSeries.coeff_succ_X_mul, tailSeries, tailSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    congr 1
    push_cast
    ring

/-- Adding all the multiples of `X` of the later columns does not change the determinant: only
the last column keeps its whole series. -/
theorem det_tailSeries (h : ℕ → C) (a : Fin (N + 1) → ℕ) :
    det (Matrix.of fun i j : Fin (N + 1) => tailSeries h ((a i : ℤ) - i + j)) =
      det (Matrix.of fun i j : Fin (N + 1) =>
        if j = Fin.last N then tailSeries h ((a i : ℤ) - i + j)
        else PowerSeries.C (extend h ((a i : ℤ) - i + j))) := by
  have key : ∀ M : Matrix (Fin (N + 1)) (Fin (N + 1)) (PowerSeries C),
      (M.submatrix id Fin.revPerm).det =
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (N + 1))) : ℤ) : PowerSeries C) * M.det :=
    fun M => det_permute' _ M
  have hu : IsUnit
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (N + 1))) : ℤ) : PowerSeries C) :=
    (Units.isUnit _).map (Int.castRingHom (PowerSeries C))
  apply hu.mul_left_cancel
  rw [← key, ← key]
  refine det_eq_of_forall_col_eq_smul_add_pred (fun _ => PowerSeries.X) (fun i => ?_)
    (fun i j => ?_)
  · simp [Fin.rev_zero]
  · have hne : Fin.rev j.succ ≠ Fin.last N := by
      rw [← Fin.rev_zero]
      exact fun e => Fin.succ_ne_zero j (Fin.rev_injective e)
    simp only [submatrix_apply, id_eq, Fin.revPerm_apply, of_apply, if_neg hne]
    rw [tailSeries_eq_add]
    have : (((Fin.rev j.succ : Fin (N + 1)) : ℕ) : ℤ) + 1 =
        ((Fin.rev j.castSucc : Fin (N + 1)) : ℕ) := by
      simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      have := j.isLt
      omega
    rw [← this, add_assoc _ _ (1 : ℤ)]

/-- **All added sequences.** If the last term of `a` is `0`, the sum over the sequences `d` of
natural numbers with total `m` of the determinants of `a + d` is `h m` times the determinant of
`a` without its last term. -/
theorem sum_jtDet_add (h : ℕ → C) (a : Fin (N + 1) → ℕ) (ha : a (Fin.last N) = 0) (m : ℕ) :
    ∑ d ∈ piAntidiag (univ : Finset (Fin (N + 1))) m, jtDet h (a + d) =
      h m * jtDet h fun i : Fin N => a i.castSucc := by
  have hcoeff : PowerSeries.coeff m
      (det (Matrix.of fun i j : Fin (N + 1) => tailSeries h ((a i : ℤ) - i + j))) =
      ∑ d ∈ piAntidiag (univ : Finset (Fin (N + 1))) m, jtDet h (a + d) := by
    rw [← det_transpose, det_apply', map_sum]
    simp only [jtDet]
    conv_rhs => enter [2, d]; rw [← det_transpose, det_apply']
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp only [transpose_apply, of_apply]
    rw [← map_intCast (PowerSeries.C (R := C)), PowerSeries.coeff_C_mul, PowerSeries.coeff_prod,
      mul_sum]
    refine sum_nbij' (fun l => ⇑l) (fun d => Finsupp.equivFunOnFinite.symm d) (fun l hl => ?_)
      (fun d hd => ?_) (fun l _ => Finsupp.ext fun i => rfl) (fun d _ => rfl) fun l _ => ?_
    · simpa [Finset.mem_finsuppAntidiag] using hl
    · simpa [Finset.mem_finsuppAntidiag] using hd
    · simp only [tailSeries, PowerSeries.coeff_mk, Pi.add_apply]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      congr 1
      push_cast
      ring
  have hlast : ∀ j : Fin (N + 1), j ≠ Fin.last N →
      extend h ((a (Fin.last N) : ℤ) - (Fin.last N : ℕ) + j) = 0 := fun j hj => by
    have hjN : j.val < N := Fin.val_lt_last hj
    exact extend_of_neg h (by rw [ha, Fin.val_last]; omega)
  have hser : tailSeries h ((a (Fin.last N) : ℤ) - (Fin.last N : ℕ) + (Fin.last N : ℕ)) =
      PowerSeries.mk h := by
    ext d
    simp [tailSeries, ha]
  rw [← hcoeff, det_tailSeries, det_succ_row _ (Fin.last N),
    sum_eq_single (Fin.last N) (fun j _ hj => by
      simp only [of_apply, if_neg hj, hlast j hj, map_zero, mul_zero, zero_mul])
      (fun hn => absurd (mem_univ _) hn)]
  have hsub : (Matrix.of fun i j : Fin (N + 1) =>
        if j = Fin.last N then tailSeries h ((a i : ℤ) - i + j)
        else PowerSeries.C (extend h ((a i : ℤ) - i + j))).submatrix
          (Fin.last N).succAbove (Fin.last N).succAbove =
      (Matrix.of fun i j : Fin N => extend h ((a i.castSucc : ℤ) - i + j)).map
        (PowerSeries.C (R := C)) := by
    ext i j : 2
    simp [Fin.succAbove_last, Fin.castSucc_ne_last]
  rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← two_mul (↑(Fin.last N) : ℕ), pow_mul, neg_one_sq, one_pow,
    one_mul, of_apply, if_pos rfl, hser, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, jtDet]

/-- A last term `0` can be left out when `h 0 = 1`. -/
theorem jtDet_castSucc (h : ℕ → C) (h0 : h 0 = 1) (a : Fin (N + 1) → ℕ)
    (ha : a (Fin.last N) = 0) : jtDet h (fun i : Fin N => a i.castSucc) = jtDet h a := by
  have h1 := sum_jtDet_add h a ha 0
  rw [h0, one_mul, piAntidiag_zero, sum_singleton, add_zero] at h1
  exact h1.symm

/-- The determinant vanishes when two of the shifted terms `a i - i` are equal. -/
theorem jtDet_eq_zero_of_eq (h : ℕ → C) (a : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j)
    (hcon : (a i : ℤ) - i = a j - j) : jtDet h a = 0 :=
  det_zero_of_row_eq hij (funext fun k => by simp [hcon])

/-- Exchanging two of the shifted terms `a i - i` changes the sign of the determinant. -/
theorem jtDet_add_eq_zero_of_swap (h : ℕ → C) (a b : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j)
    (hb : ∀ k, (b k : ℤ) - k = a (Equiv.swap i j k) - (Equiv.swap i j k : Fin N)) :
    jtDet h a + jtDet h b = 0 := by
  have h1 : (Matrix.of fun k l : Fin N => extend h ((b k : ℤ) - k + l)) =
      (Matrix.of fun k l : Fin N => extend h ((a k : ℤ) - k + l)).submatrix (Equiv.swap i j) id := by
    ext k l
    simp [hb k]
  rw [jtDet, jtDet, h1, det_permute, Equiv.Perm.sign_swap hij]
  simp

/-- The sequence `a + d` arises from `a` by adding a horizontal strip: each term of `a + d` is at
most the term of `a` before it. -/
def IsStrip (a d : Fin (N + 1) → ℕ) : Prop :=
  ∀ i : Fin N, a i.succ + d i.succ ≤ a i.castSucc

/-- Being a horizontal strip is decidable. -/
instance (a d : Fin (N + 1) → ℕ) : Decidable (IsStrip a d) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- **The Pieri rule.** For a decreasing sequence `a` whose last term is `0`, the product of
`h m` with the determinant of `a` is the sum of the determinants of the sequences that arise from
`a` by adding a horizontal strip of `m` cells. -/
theorem mul_jtDet_eq_sum_strip (h : ℕ → C) (a : Fin (N + 1) → ℕ) (hmono : Antitone a)
    (ha : a (Fin.last N) = 0) (m : ℕ) :
    h m * jtDet h (fun i : Fin N => a i.castSucc) =
      ∑ d ∈ (piAntidiag (univ : Finset (Fin (N + 1))) m).filter (IsStrip a),
        jtDet h (a + d) := by
  classical
  rw [← sum_jtDet_add h a ha m,
    ← sum_filter_add_sum_filter_not (piAntidiag (univ : Finset (Fin (N + 1))) m) (IsStrip a)]
  refine add_eq_left.2 ?_
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · refine sum_eq_zero fun d hd => absurd ?_ (mem_filter.1 hd).2
    exact fun i => hN.elim i
  -- the last place at which `d` fails to be a horizontal strip
  have hpick : ∀ d : Fin (N + 1) → ℕ, ¬ IsStrip a d → ∃ i : Fin N,
      a i.castSucc < a i.succ + d i.succ ∧
        ∀ j : Fin N, i < j → a j.succ + d j.succ ≤ a j.castSucc := by
    intro d hd
    simp only [IsStrip, not_forall, not_le] at hd
    have hne : (univ.filter fun i : Fin N => a i.castSucc < a i.succ + d i.succ).Nonempty :=
      hd.elim fun i hi => ⟨i, by simp [hi]⟩
    refine ⟨_, (mem_filter.1 (max'_mem _ hne)).2, fun j hj => ?_⟩
    by_contra hcon
    exact absurd (le_max' _ j (by simpa using hcon)) (not_le.2 hj)
  choose! p hp hp' using hpick
  -- exchange the two shifted terms at that place
  obtain ⟨g, hg⟩ : ∃ g : (Fin (N + 1) → ℕ) → Fin (N + 1) → ℕ, ∀ d, g d =
      Function.update (Function.update d (p d).castSucc
        (a (p d).succ + d (p d).succ - 1 - a (p d).castSucc)) (p d).succ
        (a (p d).castSucc + d (p d).castSucc + 1 - a (p d).succ) := ⟨_, fun _ => rfl⟩
  have hcs : ∀ i : Fin N, i.castSucc ≠ i.succ := fun i => (Fin.castSucc_lt_succ (i := i)).ne
  have hle : ∀ d : Fin (N + 1) → ℕ, a (p d).succ ≤ a (p d).castSucc := fun d =>
    hmono (Fin.castSucc_lt_succ (i := p d)).le
  have hg1 : ∀ d, g d (p d).castSucc =
      a (p d).succ + d (p d).succ - 1 - a (p d).castSucc := fun d => by simp [hg, hcs]
  have hg2 : ∀ d, g d (p d).succ =
      a (p d).castSucc + d (p d).castSucc + 1 - a (p d).succ := fun d => by simp [hg]
  have hg3 : ∀ d k, k ≠ (p d).castSucc → k ≠ (p d).succ → g d k = d k :=
    fun d k h1 h2 => by simp [hg, h1, h2]
  have hgbad : ∀ d, ¬ IsStrip a d → ¬ IsStrip a (g d) ∧ p (g d) = p d := by
    intro d hd
    have hlt : a (p d).castSucc < a (p d).succ + g d (p d).succ := by
      rw [hg2]
      have := hle d
      omega
    have hbad : ¬ IsStrip a (g d) := fun h' => absurd (h' (p d)) (not_le.2 hlt)
    refine ⟨hbad, le_antisymm ?_ ?_⟩
    · by_contra hcon
      have hj := hp' d hd (p (g d)) (not_le.1 hcon)
      have h2 := hp (g d) hbad
      have hval : (p d).val < (p (g d)).val := not_le.1 hcon
      rw [hg3 d _ (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)
        (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)] at h2
      omega
    · by_contra hcon
      exact absurd (hp' (g d) hbad (p d) (not_le.1 hcon)) (not_le.2 hlt)
  have hswap : ∀ d, ¬ IsStrip a d → ∀ k,
      (((a + g d) k : ℕ) : ℤ) - k =
        (((a + d) (Equiv.swap (p d).castSucc (p d).succ k) : ℕ) : ℤ) -
          ((Equiv.swap (p d).castSucc (p d).succ k : Fin (N + 1)) : ℕ) := by
    intro d hd k
    have h1 := hp d hd
    have h2 := hle d
    by_cases hk1 : k = (p d).castSucc
    · rw [hk1, Equiv.swap_apply_left, Pi.add_apply, Pi.add_apply, hg1, Fin.val_castSucc,
        Fin.val_succ]
      omega
    · by_cases hk2 : k = (p d).succ
      · rw [hk2, Equiv.swap_apply_right, Pi.add_apply, Pi.add_apply, hg2, Fin.val_castSucc,
          Fin.val_succ]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Pi.add_apply, Pi.add_apply, hg3 d k hk1 hk2]
  refine sum_involution (fun d _ => g d) (fun d hd => ?_) (fun d hd hne hfix => ?_) (fun d hd => ?_)
    (fun d hd => ?_)
  · rw [mem_filter] at hd
    exact jtDet_add_eq_zero_of_swap h _ _ (hcs (p d)) (hswap d hd.2)
  · rw [mem_filter] at hd
    refine hne (jtDet_eq_zero_of_eq h _ (hcs (p d)) ?_)
    have := hswap d hd.2 (p d).castSucc
    rwa [hfix, Equiv.swap_apply_left] at this
  · rw [mem_filter, mem_piAntidiag] at hd ⊢
    refine ⟨⟨?_, fun i _ => mem_univ i⟩, (hgbad d hd.2).1⟩
    have h1 : ∑ k, ((((a + g d) k : ℕ) : ℤ) - k) = ∑ k, ((((a + d) k : ℕ) : ℤ) - k) :=
      (sum_congr rfl fun k _ => hswap d hd.2 k).trans
        (Equiv.sum_comp (Equiv.swap (p d).castSucc (p d).succ)
          fun k => (((a + d) k : ℕ) : ℤ) - k)
    simp only [sum_sub_distrib, Pi.add_apply, Nat.cast_add, sum_add_distrib] at h1
    simp only [← Nat.cast_sum] at h1
    have : ∑ k, d k = m := hd.1.1
    change ∑ k, g d k = m
    omega
  · rw [mem_filter] at hd
    have h2 := hgbad d hd.2
    funext k
    have h1 := hswap (g d) h2.1 k
    rw [h2.2] at h1
    have h3 := hswap d hd.2 (Equiv.swap (p d).castSucc (p d).succ k)
    rw [Equiv.swap_apply_self] at h3
    simp only [Pi.add_apply] at h1 h3
    omega

end JacobiTrudi
