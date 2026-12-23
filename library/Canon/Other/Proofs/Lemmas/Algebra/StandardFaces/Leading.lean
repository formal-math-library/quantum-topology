import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Leading members of products and of monic polynomials

For leading-term data, an element leads at a standard exponent when it is a non-zero multiple of
that basis member up to lower weight. Products lead at sums, and monic polynomials of degree `N`
in a basis member of positive weight lead at `N` times the exponent. So products of
elements leading at `N` times the exponents of a decomposition lead at `N` times their sum.
-/

noncomputable section

open Finset
open scoped Polynomial

namespace Canon.StandardFaces.Data

variable {ι : Type*} {S : Shape ι} {k A : Type*} [Field k] [Ring A] [Algebra k A] (D : Data S k A)

/-- The degree of a multiple is at most the degree. -/
lemma deg_smul_le (c : k) (x : A) : D.deg (c • x) ≤ D.deg x := by
  rw [deg_le_iff]
  intro s hs
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hs
  exact D.le_deg (right_ne_zero_of_mul hs)

/-- The degree is below a weight when the expansion vanishes from that weight on. -/
lemma deg_lt_iff {x : A} {n : ℕ} :
    D.deg x < n ↔ ∀ s, D.basis.repr x s ≠ 0 → S.weight s < n := by
  simp [deg, Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < n from WithBot.bot_lt_natCast n),
    Finsupp.mem_support_iff]

/-- A multiple of a basis member up to lower weight has at most its weight. -/
lemma deg_le_of_leading {x : A} {u : k} {s : S.L}
    (h : D.deg (x - u • D.basis s) < (S.weight s : WithBot ℕ)) :
    D.deg x ≤ (S.weight s : WithBot ℕ) := by
  rw [← sub_add_cancel x (u • D.basis s)]
  exact (D.deg_add_le _ _).trans (max_le h.le ((D.deg_smul_le _ _).trans (D.deg_basis s).le))

/-- The product of two basis members differs from a multiple of the member at the sum, when that
is standard, by lower weight. -/
lemma deg_basis_mul_basis_sub_lt {s t z : S.L} (hz : (z : ι → ℕ) = s + t) :
    D.deg (D.basis s * D.basis t - D.twist s t • D.basis z) < (S.weight z : WithBot ℕ) := by
  classical
  have hw : S.weight z = S.weight s + S.weight t := by rw [hz, map_add]
  rw [deg_lt_iff]
  intro y hy
  by_contra hle
  refine hy ?_
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, D.basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  rcases (not_lt.1 hle).lt_or_eq with h | h
  · rw [D.repr_mul_above s t y (by omega), if_neg fun e => by rw [e] at h; omega]
    simp
  · rw [D.repr_mul_top s t y (by omega)]
    by_cases e : z = y
    · rw [if_pos (by rw [← e, hz]), if_pos e]
      simp
    · rw [if_neg fun e' => e (Subtype.ext (hz.trans e')), if_neg e]
      simp

/-- Elements leading at two exponents multiply to an element leading at their sum, when that is
standard. -/
theorem exists_leading_mul {x y : A} {u v : k} {s t z : S.L} (hz : (z : ι → ℕ) = s + t)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : D.deg (x - u • D.basis s) < (S.weight s : WithBot ℕ))
    (hy : D.deg (y - v • D.basis t) < (S.weight t : WithBot ℕ)) :
    ∃ w : k, w ≠ 0 ∧ D.deg (x * y - w • D.basis z) < (S.weight z : WithBot ℕ) := by
  refine ⟨u * v * D.twist s t, mul_ne_zero (mul_ne_zero hu hv) (D.twist_ne_zero _ _), ?_⟩
  have hw : (S.weight z : WithBot ℕ) = S.weight s + S.weight t := by
    rw [hz, map_add, Nat.cast_add]
  have hfin : ∀ n : ℕ, (n : WithBot ℕ) ≠ ⊥ := WithBot.natCast_ne_bot
  have e : x * y - (u * v * D.twist s t) • D.basis z = (x - u • D.basis s) * y +
      u • (D.basis s * (y - v • D.basis t)) +
        (u * v) • (D.basis s * D.basis t - D.twist s t • D.basis z) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    abel
  rw [e]
  refine (D.deg_add_le _ _).trans_lt (max_lt ((D.deg_add_le _ _).trans_lt (max_lt ?_ ?_))
    ((D.deg_smul_le _ _).trans_lt (D.deg_basis_mul_basis_sub_lt hz)))
  · rw [hw]
    exact (D.deg_mul_le _ _).trans_lt ((add_le_add_right (D.deg_le_of_leading hy) _).trans_lt
      (WithBot.add_lt_add_right (hfin _) hx))
  · rw [hw]
    refine ((D.deg_smul_le _ _).trans (D.deg_mul_le _ _)).trans_lt ?_
    rw [D.deg_basis]
    exact WithBot.add_lt_add_left (hfin _) hy

/-- A power of a basis member leads at the multiple of its exponent. -/
theorem exists_leading_pow (t : S.L) (n : ℕ) :
    ∃ u : k, u ≠ 0 ∧
      D.deg (D.basis t ^ n - u • D.basis ⟨n • (t : ι → ℕ), S.nsmul_std n t t.2⟩) <
        (S.weight (n • (t : ι → ℕ)) : WithBot ℕ) := by
  induction n with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [pow_zero, one_smul, show D.basis ⟨0 • (t : ι → ℕ), S.nsmul_std 0 t t.2⟩ = 1 from
      (congrArg D.basis (Subtype.ext (zero_smul ℕ (t : ι → ℕ)))).trans D.basis_zero, sub_self,
      D.deg_eq_bot.2 rfl]
    exact WithBot.bot_lt_natCast _
  | succ n ih =>
    obtain ⟨u, hu, hd⟩ := ih
    rw [pow_succ]
    exact D.exists_leading_mul (s := ⟨n • (t : ι → ℕ), S.nsmul_std n t t.2⟩) (t := t)
      (z := ⟨(n + 1) • (t : ι → ℕ), S.nsmul_std (n + 1) t t.2⟩) (succ_nsmul ..) hu one_ne_zero hd
      (by rw [one_smul, sub_self, D.deg_eq_bot.2 rfl]; exact WithBot.bot_lt_natCast _)

/-- A monic polynomial of degree `N` in a non-zero multiple of a basis member of positive weight
leads at `N` times its exponent. -/
theorem exists_leading_aeval {t : S.L} (ht : 0 < S.weight t) {c : k} (hc : c ≠ 0) {p : k[X]}
    (hp : p.Monic) :
    ∃ u : k, u ≠ 0 ∧
      D.deg (Polynomial.aeval (c • D.basis t) p -
          u • D.basis ⟨p.natDegree • (t : ι → ℕ), S.nsmul_std _ t t.2⟩) <
        (S.weight (p.natDegree • (t : ι → ℕ)) : WithBot ℕ) := by
  obtain ⟨u, hu, hd⟩ := D.exists_leading_pow t p.natDegree
  refine ⟨c ^ p.natDegree * u, mul_ne_zero (pow_ne_zero _ hc) hu, ?_⟩
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul,
    add_sub_assoc, smul_pow, mul_smul, ← smul_sub]
  refine (D.deg_add_le _ _).trans_lt (max_lt ?_ ((D.deg_smul_le _ _).trans_lt hd))
  rw [deg_lt_iff]
  intro y hy
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hy
  obtain ⟨i, hi, hy⟩ := exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨v, -, hv⟩ := D.exists_leading_pow t i
  have hle : (S.weight y : WithBot ℕ) ≤ (S.weight (i • (t : ι → ℕ)) : WithBot ℕ) :=
    (D.le_deg hy).trans ((D.deg_smul_le _ _).trans
      (by rw [smul_pow]; exact (D.deg_smul_le _ _).trans (D.deg_le_of_leading hv)))
  rw [Nat.cast_le, map_nsmul, smul_eq_mul] at hle
  rw [map_nsmul, smul_eq_mul]
  exact hle.trans_lt (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hi) ht)

/-- **Products lead at sums.** Elements leading at `N` times the exponents of a list that add up
to a standard one multiply to an element leading at `N` times that one. -/
theorem exists_leading_prod (N : ℕ) (f : S.L → A) (l : List S.L)
    (hf : ∀ t ∈ l, ∃ u : k, u ≠ 0 ∧
      D.deg (f t - u • D.basis ⟨N • (t : ι → ℕ), S.nsmul_std N t t.2⟩) <
        (S.weight (N • (t : ι → ℕ)) : WithBot ℕ))
    (s : S.L) (hs : (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum) :
    ∃ u : k, u ≠ 0 ∧
      D.deg ((l.map f).prod - u • D.basis ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2⟩) <
        (S.weight (N • (s : ι → ℕ)) : WithBot ℕ) := by
  induction l generalizing s with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [List.map_nil, List.prod_nil, one_smul,
      show D.basis ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2⟩ = 1 from
      (congrArg D.basis (Subtype.ext (by simp [hs]))).trans D.basis_zero, sub_self,
      D.deg_eq_bot.2 rfl]
    exact WithBot.bot_lt_natCast _
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons] at hs
    have hrest : (l.map fun t : S.L => (t : ι → ℕ)).sum ∈ S.monoid :=
      list_sum_mem fun x hx => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
        exact S.subset_closure t.2
    have hL : (l.map fun t : S.L => (t : ι → ℕ)).sum ∈ S.L :=
      S.left_mem hrest (S.subset_closure t.2) (by rw [add_comm, ← hs]; exact s.2)
    obtain ⟨u, hu, hd⟩ := hf t List.mem_cons_self
    obtain ⟨v, hv, hd'⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) ⟨_, hL⟩ rfl
    rw [List.map_cons, List.prod_cons]
    exact D.exists_leading_mul (z := ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2⟩)
      ((congrArg (N • ·) hs).trans (nsmul_add _ _ _)) hu hv hd hd'

end Canon.StandardFaces.Data

end
