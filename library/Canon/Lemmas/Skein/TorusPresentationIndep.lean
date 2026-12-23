/-
Linear independence of the normal monomials in an algebra with a threaded basis.
-/
import Canon.Lemmas.Skein.TorusAlgebraUnique
import Canon.Lemmas.Skein.TorusPresentationSpan

/-!
# Leading terms of the normal monomials in an algebra with a threaded basis

Let `t : ℤ × ℤ → K` be a threaded family in an algebra `K` over a commutative ring `R`, and write
`x = t (1, 0)`, `y = t (0, 1)`, `w = t (1, 1)`.  For the norm `max (|p|, |q|, |p - q|)` of a pair
`(p, q)`, the spans of the unit and of the `t v` with `v` of norm at most `n` form a filtration,
which multiplication by `x`, `y` or `w` raises by one step.  A normal monomial
`x ^ a * y ^ b * w ^ c`, `a b c = 0`, of degree `n = a + b + c ≥ 1` is a unit multiple of one
`t v` with `v` of norm `n`, up to the step `n - 1` of the filtration, and different normal
monomials have different leading vectors, also up to sign.  So, if the `t v` with `v ≠ 0` can be
separated from each other (up to sign) and from the unit by linear functionals, the normal
monomials are linearly independent.

## Main definitions and results

* `Skein.TorusProductToSum.hexNorm`, `Skein.TorusProductToSum.level`: the norm and the filtration.
* `Skein.TorusProductToSum.leadVec`,
  `Skein.TorusProductToSum.IsThreadedFamily.normalMonomial_sub_mem`: the leading vector of a
  normal monomial.
* `Skein.TorusProductToSum.HasCoordinates`: the functionals separating the `t v`.
* `Skein.TorusProductToSum.IsThreadedFamily.linearIndependent_normalMonomial`: the normal
  monomials are linearly independent.
-/

open Set Submodule

namespace Skein
namespace TorusProductToSum

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K]

/-! ### The norm and the filtration -/

/-- The norm `max (|p|, |q|, |p - q|)` of a pair `(p, q)` of integers. -/
def hexNorm (v : ℤ × ℤ) : ℕ := max (max v.1.natAbs v.2.natAbs) (v.1 - v.2).natAbs

theorem hexNorm_neg (v : ℤ × ℤ) : hexNorm (-v) = hexNorm v := by
  have e : -v.1 - -v.2 = -(v.1 - v.2) := by ring
  simp only [hexNorm, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg, e]

theorem hexNorm_add_le (v e : ℤ × ℤ) : hexNorm (v + e) ≤ hexNorm v + hexNorm e := by
  have h1 : v.1.natAbs ≤ hexNorm v := le_max_of_le_left (le_max_left _ _)
  have h2 : v.2.natAbs ≤ hexNorm v := le_max_of_le_left (le_max_right _ _)
  have h3 : (v.1 - v.2).natAbs ≤ hexNorm v := le_max_right _ _
  have h1' : e.1.natAbs ≤ hexNorm e := le_max_of_le_left (le_max_left _ _)
  have h2' : e.2.natAbs ≤ hexNorm e := le_max_of_le_left (le_max_right _ _)
  have h3' : (e.1 - e.2).natAbs ≤ hexNorm e := le_max_right _ _
  have e3 : v.1 + e.1 - (v.2 + e.2) = (v.1 - v.2) + (e.1 - e.2) := by ring
  show max (max (v.1 + e.1).natAbs (v.2 + e.2).natAbs) (v.1 + e.1 - (v.2 + e.2)).natAbs ≤
    hexNorm v + hexNorm e
  rw [e3]
  exact max_le (max_le ((Int.natAbs_add_le _ _).trans (add_le_add h1 h1'))
    ((Int.natAbs_add_le _ _).trans (add_le_add h2 h2')))
    ((Int.natAbs_add_le _ _).trans (add_le_add h3 h3'))

theorem hexNorm_sub_le (v e : ℤ × ℤ) : hexNorm (v - e) ≤ hexNorm v + hexNorm e := by
  rw [sub_eq_add_neg, ← hexNorm_neg e]
  exact hexNorm_add_le v (-e)

/-- The span of the unit and of the members `t v` of a family with `v` of norm at most `n`. -/
def level (R : Type*) {K : Type*} [CommRing R] [Ring K] [Algebra R K] (t : ℤ × ℤ → K) (n : ℕ) :
    Submodule R K :=
  span R (insert 1 (t '' {v | hexNorm v ≤ n}))

theorem mem_level {t : ℤ × ℤ → K} {v : ℤ × ℤ} {n : ℕ} (h : hexNorm v ≤ n) : t v ∈ level R t n :=
  subset_span (mem_insert_of_mem _ ⟨v, h, rfl⟩)

theorem level_mono (t : ℤ × ℤ → K) {m n : ℕ} (h : m ≤ n) : level R t m ≤ level R t n :=
  span_mono (insert_subset_insert (image_mono fun _ hv => le_trans hv h))

/-- Multiplication by a member of a threaded family of norm at most one raises the filtration by
one step. -/
theorem IsThreadedFamily.mul_mem_level {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t)
    {f : K} {n : ℕ} (hf : f ∈ level R t n) {e : ℤ × ℤ} (he : hexNorm e ≤ 1) :
    f * t e ∈ level R t (n + 1) := by
  induction hf using span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨v, hv, rfl⟩
    · rw [one_mul]
      exact mem_level (he.trans (by omega))
    · have hv' : hexNorm v ≤ n := hv
      rw [ht.2.2 v e]
      refine add_mem (smul_mem _ _ (mem_level ?_)) (smul_mem _ _ (mem_level ?_))
      · exact (hexNorm_add_le v e).trans (by omega)
      · exact (hexNorm_sub_le v e).trans (by omega)
  | zero =>
    rw [zero_mul]
    exact zero_mem _
  | add f g _ _ hf hg =>
    rw [add_mul]
    exact add_mem hf hg
  | smul r f _ hf =>
    rw [smul_mul_assoc]
    exact smul_mem _ _ hf

/-- The leading term of a product with a member of norm at most one, when the sum of the two
vectors leads. -/
theorem IsThreadedFamily.top_add {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t)
    {f : K} {k k' : ℤ} {v e v' : ℤ × ℤ} {n : ℕ} (hf : f - zp z k • t v ∈ level R t n)
    (he : hexNorm e ≤ 1) (hlow : hexNorm (v - e) ≤ n + 1) (hk : k' = k + det v e)
    (hv : v' = v + e) : f * t e - zp z k' • t v' ∈ level R t (n + 1) := by
  subst hk hv
  have e1 : f * t e - zp z (k + det v e) • t (v + e) =
      (f - zp z k • t v) * t e + zp z (k + -det v e) • t (v - e) := by
    rw [sub_mul, smul_mul_assoc, ht.2.2 v e]
    simp only [smul_add, zp_smul_smul]
    abel
  rw [e1]
  exact add_mem (ht.mul_mem_level hf he) (smul_mem _ _ (mem_level hlow))

/-- The leading term of a product with a member of norm at most one, when the difference of the
two vectors leads. -/
theorem IsThreadedFamily.top_sub {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t)
    {f : K} {k k' : ℤ} {v e v' : ℤ × ℤ} {n : ℕ} (hf : f - zp z k • t v ∈ level R t n)
    (he : hexNorm e ≤ 1) (hlow : hexNorm (v + e) ≤ n + 1) (hk : k' = k - det v e)
    (hv : v' = v - e) : f * t e - zp z k' • t v' ∈ level R t (n + 1) := by
  subst hk hv
  have e1 : f * t e - zp z (k - det v e) • t (v - e) =
      (f - zp z k • t v) * t e + zp z (k + det v e) • t (v + e) := by
    rw [sub_mul, smul_mul_assoc, ht.2.2 v e, sub_eq_add_neg k]
    simp only [smul_add, zp_smul_smul]
    abel
  rw [e1]
  exact add_mem (ht.mul_mem_level hf he) (smul_mem _ _ (mem_level hlow))

/-! ### Leading terms of the monomials -/

section Leading

variable {z : Rˣ} {t : ℤ × ℤ → K}

theorem hexNorm_le_of_natAbs {v : ℤ × ℤ} {n : ℕ} (h1 : v.1.natAbs ≤ n) (h2 : v.2.natAbs ≤ n)
    (h3 : (v.1 - v.2).natAbs ≤ n) : hexNorm v ≤ n :=
  max_le (max_le h1 h2) h3

/-- The leading term of a power of `t (1, 0)`. -/
theorem IsThreadedFamily.pow_left_sub_mem (ht : IsThreadedFamily z t) (a : ℕ) :
    t (1, 0) ^ (a + 1) - zp z 0 • t ((a : ℤ) + 1, 0) ∈ level R t a := by
  induction a with
  | zero => simp [zp_zero]
  | succ a ih =>
    rw [pow_succ]
    refine ht.top_add (e := (1, 0)) ih (hexNorm_le_of_natAbs ?_ ?_ ?_)
      (hexNorm_le_of_natAbs ?_ ?_ ?_) ?_ ?_
    · simp
    · simp
    · simp
    · simp only [Prod.fst_sub]; omega
    · simp
    · simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · simp [det]
    · ext <;> simp

/-- The leading term of a power of `t (0, 1)`. -/
theorem IsThreadedFamily.pow_middle_sub_mem (ht : IsThreadedFamily z t) (b : ℕ) :
    t (0, 1) ^ (b + 1) - zp z 0 • t (0, (b : ℤ) + 1) ∈ level R t b := by
  induction b with
  | zero => simp [zp_zero]
  | succ b ih =>
    rw [pow_succ]
    refine ht.top_add (e := (0, 1)) ih (hexNorm_le_of_natAbs ?_ ?_ ?_)
      (hexNorm_le_of_natAbs ?_ ?_ ?_) ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp only [Prod.snd_sub]; omega
    · simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · simp [det]
    · ext <;> simp

/-- The leading term of a power of `t (1, 1)`. -/
theorem IsThreadedFamily.pow_right_sub_mem (ht : IsThreadedFamily z t) (c : ℕ) :
    t (1, 1) ^ (c + 1) - zp z 0 • t ((c : ℤ) + 1, (c : ℤ) + 1) ∈ level R t c := by
  induction c with
  | zero => simp [zp_zero]
  | succ c ih =>
    rw [pow_succ]
    refine ht.top_add (e := (1, 1)) ih (hexNorm_le_of_natAbs ?_ ?_ ?_)
      (hexNorm_le_of_natAbs ?_ ?_ ?_) ?_ ?_
    · simp
    · simp
    · simp
    · simp only [Prod.fst_sub]; omega
    · simp only [Prod.snd_sub]; omega
    · simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · simp [det]
    · ext <;> simp

/-- The leading term of a monomial in `t (1, 0)` and `t (0, 1)`. -/
theorem IsThreadedFamily.pow_left_mul_pow_middle_sub_mem (ht : IsThreadedFamily z t) (a b : ℕ) :
    t (1, 0) ^ (a + 1) * t (0, 1) ^ b - zp z (-(((a : ℤ) + 1) * b)) • t ((a : ℤ) + 1, -(b : ℤ)) ∈
      level R t (a + b) := by
  induction b with
  | zero => simpa using ht.pow_left_sub_mem a
  | succ b ih =>
    rw [pow_succ (t (0, 1)), ← mul_assoc]
    refine ht.top_sub (e := (0, 1)) (n := a + b) ih (hexNorm_le_of_natAbs ?_ ?_ ?_)
      (hexNorm_le_of_natAbs ?_ ?_ ?_) ?_ ?_
    · simp
    · simp
    · simp
    · simp only [Prod.fst_add]; omega
    · simp only [Prod.snd_add]; omega
    · simp only [Prod.fst_add, Prod.snd_add]; omega
    · simp only [det]; push_cast; ring
    · ext <;> simp
      ring

/-- The leading term of a monomial in `t (1, 0)` and `t (1, 1)`. -/
theorem IsThreadedFamily.pow_left_mul_pow_right_sub_mem (ht : IsThreadedFamily z t) (a c : ℕ) :
    t (1, 0) ^ (a + 1) * t (1, 1) ^ c - zp z (((a : ℤ) + 1) * c) • t ((a : ℤ) + 1 + c, (c : ℤ)) ∈
      level R t (a + c) := by
  induction c with
  | zero => simpa using ht.pow_left_sub_mem a
  | succ c ih =>
    rw [pow_succ (t (1, 1)), ← mul_assoc]
    refine ht.top_add (e := (1, 1)) (n := a + c) ih (hexNorm_le_of_natAbs ?_ ?_ ?_)
      (hexNorm_le_of_natAbs ?_ ?_ ?_) ?_ ?_
    · simp
    · simp
    · simp
    · simp only [Prod.fst_sub]; omega
    · simp only [Prod.snd_sub]; omega
    · simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · simp only [det]; push_cast; ring
    · ext <;> simp
      ring

/-- The leading term of a monomial in `t (0, 1)` and `t (1, 1)`. -/
theorem IsThreadedFamily.pow_middle_mul_pow_right_sub_mem (ht : IsThreadedFamily z t) (b c : ℕ) :
    t (0, 1) ^ (b + 1) * t (1, 1) ^ c - zp z (-(((b : ℤ) + 1) * c)) • t ((c : ℤ), (b : ℤ) + 1 + c) ∈
      level R t (b + c) := by
  induction c with
  | zero => simpa using ht.pow_middle_sub_mem b
  | succ c ih =>
    rw [pow_succ (t (1, 1)), ← mul_assoc]
    refine ht.top_add (e := (1, 1)) (n := b + c) ih (hexNorm_le_of_natAbs ?_ ?_ ?_)
      (hexNorm_le_of_natAbs ?_ ?_ ?_) ?_ ?_
    · simp
    · simp
    · simp
    · simp only [Prod.fst_sub]; omega
    · simp only [Prod.snd_sub]; omega
    · simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · simp only [det]; push_cast; ring
    · ext <;> simp
      ring

end Leading

/-! ### The leading vector of a normal monomial -/

/-- The leading vector of the monomial `x ^ a * y ^ b * w ^ c`, `a b c = 0`: `(a, -b)` for
`c = 0` (read as `(0, b)` for `a = 0`), `(a + c, c)` for `b = 0` and `(c, b + c)` for `a = 0`. -/
def leadVec (n : ℕ × ℕ × ℕ) : ℤ × ℤ :=
  if n.2.2 = 0 then (if n.1 = 0 then (0, (n.2.1 : ℤ)) else ((n.1 : ℤ), -(n.2.1 : ℤ)))
  else if n.2.1 = 0 then ((n.1 : ℤ) + n.2.2, (n.2.2 : ℤ)) else ((n.2.2 : ℤ), (n.2.1 : ℤ) + n.2.2)

/-- The exponent of the leading coefficient of the monomial `x ^ a * y ^ b * w ^ c`. -/
def leadExp (n : ℕ × ℕ × ℕ) : ℤ :=
  if n.2.2 = 0 then (if n.1 = 0 then 0 else -((n.1 : ℤ) * n.2.1))
  else if n.2.1 = 0 then (n.1 : ℤ) * n.2.2 else -((n.2.1 : ℤ) * n.2.2)

/-- The degree of a normal monomial. -/
def NormalIndex.degree (n : NormalIndex) : ℕ := n.1.1 + n.1.2.1 + n.1.2.2

theorem NormalIndex.eq_zero_or (n : NormalIndex) : n.1.1 = 0 ∨ n.1.2.1 = 0 ∨ n.1.2.2 = 0 := by
  have h := n.2
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The leading vector of a normal monomial has the degree of the monomial for norm. -/
theorem hexNorm_leadVec (n : NormalIndex) : hexNorm (leadVec n.1) = n.degree := by
  obtain ⟨⟨a, b, c⟩, h0⟩ := n
  have h := NormalIndex.eq_zero_or ⟨⟨a, b, c⟩, h0⟩
  simp only at h
  simp only [leadVec, NormalIndex.degree, hexNorm]
  split_ifs <;> simp only <;> omega

/-- Different normal monomials have different leading vectors. -/
theorem leadVec_ne (n n' : NormalIndex) (hn : n ≠ n') : leadVec n.1 ≠ leadVec n'.1 := by
  obtain ⟨⟨a, b, c⟩, h0⟩ := n
  obtain ⟨⟨a', b', c'⟩, h0'⟩ := n'
  have h := NormalIndex.eq_zero_or ⟨⟨a, b, c⟩, h0⟩
  have h' := NormalIndex.eq_zero_or ⟨⟨a', b', c'⟩, h0'⟩
  simp only at h h'
  have hne : ¬ (a = a' ∧ b = b' ∧ c = c') := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hn rfl
  simp only [leadVec]
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- The leading vectors of two normal monomials of positive degree are not opposite. -/
theorem leadVec_ne_neg (n n' : NormalIndex) (hn : n.degree ≠ 0) :
    leadVec n.1 ≠ -leadVec n'.1 := by
  obtain ⟨⟨a, b, c⟩, h0⟩ := n
  obtain ⟨⟨a', b', c'⟩, h0'⟩ := n'
  have h := NormalIndex.eq_zero_or ⟨⟨a, b, c⟩, h0⟩
  have h' := NormalIndex.eq_zero_or ⟨⟨a', b', c'⟩, h0'⟩
  simp only [NormalIndex.degree] at h h' hn
  simp only [leadVec]
  split_ifs <;> simp only [ne_eq, Prod.neg_mk, Prod.mk.injEq] <;> omega

/-- **The leading term of a normal monomial.**  A normal monomial of degree `d + 1` in the members
`t (1, 0)`, `t (0, 1)`, `t (1, 1)` of a threaded family is a unit multiple of the member of its
leading vector, up to the unit and the members of norm at most `d`. -/
theorem IsThreadedFamily.normalMonomial_sub_mem {z : Rˣ} {t : ℤ × ℤ → K}
    (ht : IsThreadedFamily z t) (n : NormalIndex) {d : ℕ} (hd : n.degree = d + 1) :
    normalMonomial (t (1, 0)) (t (0, 1)) (t (1, 1)) n - zp z (leadExp n.1) • t (leadVec n.1) ∈
      level R t d := by
  obtain ⟨⟨a, b, c⟩, h0⟩ := n
  have h := NormalIndex.eq_zero_or ⟨⟨a, b, c⟩, h0⟩
  simp only [NormalIndex.degree] at h hd
  simp only [normalMonomial, leadExp, leadVec]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain rfl : b = d + 1 := by omega
      simpa using ht.pow_middle_sub_mem d
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      obtain rfl : d = a + b := by omega
      simpa using ht.pow_left_mul_pow_middle_sub_mem a b
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · obtain rfl : d = c := by omega
        simpa using ht.pow_right_sub_mem d
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        obtain rfl : d = a + (c + 1) := by omega
        simpa using ht.pow_left_mul_pow_right_sub_mem a (c + 1)
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      obtain rfl : a = 0 := by omega
      obtain rfl : d = b + (c + 1) := by omega
      simpa using ht.pow_middle_mul_pow_right_sub_mem b (c + 1)

/-! ### Linear independence -/

/-- A family `m` with a degree is linearly independent if every member `m i` has a linear
functional which takes a unit value at `m i` and vanishes at the other members of at most the
degree of `m i`. -/
theorem linearIndependent_of_functionals {ι : Type*} (m : ι → K) (deg : ι → ℕ)
    (c : ι → K →ₗ[R] R) (h1 : ∀ i, IsUnit (c i (m i)))
    (h0 : ∀ i j, j ≠ i → deg j ≤ deg i → c i (m j) = 0) : LinearIndependent R m := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, hgi⟩ := hcon
  have hne : (s.filter fun i => g i ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ deg hne
  rw [Finset.mem_filter] at hj
  have h := congrArg (c j) hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hj.1] at h
  · rw [map_smul, smul_eq_mul] at h
    exact hj.2 ((h1 j).mul_left_eq_zero.1 h)
  · intro k hk hkj
    rw [map_smul, smul_eq_mul]
    by_cases hgk : g k = 0
    · rw [hgk, zero_mul]
    · rw [h0 j k hkj (hmax k (Finset.mem_filter.2 ⟨hk, hgk⟩)), mul_zero]

/-- Linear functionals which separate the members `t v`, `v ≠ 0`, of a family from the unit and
from each other up to the sign of `v`. -/
def HasCoordinates (R : Type*) {K : Type*} [CommRing R] [Ring K] [Algebra R K]
    (t : ℤ × ℤ → K) : Prop :=
  (∃ c : K →ₗ[R] R, c 1 = 1 ∧ ∀ v, v ≠ 0 → c (t v) = 0) ∧
    ∀ v₀ : ℤ × ℤ, v₀ ≠ 0 → ∃ c : K →ₗ[R] R, c 1 = 0 ∧ c (t v₀) = 1 ∧
      ∀ v, v ≠ v₀ → v ≠ -v₀ → c (t v) = 0

/-- **Linear independence of the normal monomials.**  In an algebra with a threaded family `t`
whose members are separated by linear functionals, the monomials
`t (1, 0) ^ a * t (0, 1) ^ b * t (1, 1) ^ c` with `a b c = 0` are linearly independent. -/
theorem IsThreadedFamily.linearIndependent_normalMonomial {z : Rˣ} {t : ℤ × ℤ → K}
    (ht : IsThreadedFamily z t) (hc : HasCoordinates R t) :
    LinearIndependent R (normalMonomial (t (1, 0)) (t (0, 1)) (t (1, 1))) := by
  have hex : ∀ n : NormalIndex, ∃ c : K →ₗ[R] R,
      IsUnit (c (normalMonomial (t (1, 0)) (t (0, 1)) (t (1, 1)) n)) ∧
      ∀ j : NormalIndex, j ≠ n → j.degree ≤ n.degree →
        c (normalMonomial (t (1, 0)) (t (0, 1)) (t (1, 1)) j) = 0 := by
    intro n
    have hone : ∀ j : NormalIndex, j.degree = 0 →
        normalMonomial (t (1, 0)) (t (0, 1)) (t (1, 1)) j = 1 := by
      rintro ⟨⟨a, b, c⟩, h0⟩ hj
      simp only [NormalIndex.degree] at hj
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      simp [normalMonomial]
    by_cases hn : n.degree = 0
    · obtain ⟨c, c1, -⟩ := hc.1
      refine ⟨c, ?_, fun j hj hle => absurd ?_ hj⟩
      · rw [hone n hn, c1]
        exact isUnit_one
      · obtain ⟨⟨a, b, c⟩, h0⟩ := j
        obtain ⟨⟨a', b', c'⟩, h0'⟩ := n
        simp only [NormalIndex.degree] at hn hle
        obtain ⟨rfl, rfl, rfl⟩ : a' = 0 ∧ b' = 0 ∧ c' = 0 := by omega
        obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
        rfl
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hnorm : hexNorm (leadVec n.1) = d + 1 := (hexNorm_leadVec n).trans hd
      have hv₀ : leadVec n.1 ≠ 0 := by
        intro h0
        rw [h0] at hnorm
        simp [hexNorm] at hnorm
      obtain ⟨c, c1, cv, c0⟩ := hc.2 _ hv₀
      have hlev : ∀ f ∈ level R t d, c f = 0 := by
        intro f hf
        induction hf using span_induction with
        | mem f hf =>
          rcases hf with rfl | ⟨v, hv, rfl⟩
          · exact c1
          · have hv' : hexNorm v ≤ d := hv
            refine c0 v ?_ ?_
            · rintro rfl
              omega
            · rintro rfl
              rw [hexNorm_neg] at hv'
              omega
        | zero => exact map_zero c
        | add f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
        | smul r f _ hf => rw [map_smul, hf, smul_zero]
      refine ⟨c, ?_, fun j hj hle => ?_⟩
      · have h1 := hlev _ (ht.normalMonomial_sub_mem n hd)
        rw [map_sub, map_smul, cv, sub_eq_zero] at h1
        rw [h1, smul_eq_mul, mul_one]
        exact Units.isUnit _
      · by_cases hj0 : j.degree = 0
        · rw [hone j hj0, c1]
        · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          have h1 := hlev _ (level_mono t (by omega : e ≤ d) (ht.normalMonomial_sub_mem j he))
          rw [map_sub, map_smul, sub_eq_zero] at h1
          rw [h1, c0 _ (leadVec_ne j n hj) (leadVec_ne_neg j n hj0), smul_zero]
  choose c hc1 hc0 using hex
  exact linearIndependent_of_functionals _ NormalIndex.degree c hc1 hc0

end TorusProductToSum
end Skein
