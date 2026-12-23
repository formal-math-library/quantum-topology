import Canon.Lemmas.SmallIndexSubfactors.Duality.Reflection

/-!
# Two reflections make a translation

Let `f` be the `k`-step Jones projection of a standard λ-lattice and `f' = shift^[i] f` the one of
the row `k = 2 i`. The product `f * f'` carries `x` in `A 0 k` to its `k`-fold 2-shift in
`A (2 k) (3 k)`: the words of `f` and `f'` meet in a parallelogram of Jones projections, which is
the product of the `k` words that define the shift. So reflecting about `k` and then about `2 k`
is the translation by `2 k`.

## Main results

* `SmallIndexSubfactors.reflect_eq_iterate_shift_of_reflect`: if the reflection of `x` about
  `k = 2 i` is the `i`-fold shift of `w`, that of `w` is the `i`-fold shift of `x`.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The upper half of the `k`-step Jones projection of the row `m`: the product of the words
`e (m + j + 1) ⋯ e (m + 2 j + 1)`, `j < k`, the later to the left. -/
def halfWord (m : ℕ) : ℕ → 𝔄
  | 0 => 1
  | k + 1 => L.asc (m + k) (k + 1) * halfWord m k

variable (L) in
/-- The product of the words `e (2 j + 1) ⋯ e (2 j + n + 1)`, `j < k`, the later to the left: it
carries an element of `A 0 n` to its `k`-fold 2-shift. -/
def ladderWord (n : ℕ) : ℕ → 𝔄
  | 0 => 1
  | k + 1 => L.asc (2 * k) (n + 1) * ladderWord n k

variable (L) in
/-- The product of the words `e (2 j + 1) ⋯ e (j + n)`, `j < k`, the later to the left. -/
def prefixWord (n : ℕ) : ℕ → 𝔄
  | 0 => 1
  | k + 1 => L.asc (2 * k) (n - k) * prefixWord n k

variable (L) in
/-- Ascending words concatenate. -/
theorem asc_add (i s t : ℕ) : L.asc i (s + t) = L.asc i s * L.asc (i + s) t := by
  induction t with
  | zero => rw [Nat.add_zero, asc_zero, mul_one]
  | succ t ih =>
    rw [← Nat.add_assoc, asc_succ, ih, asc_succ, mul_assoc, show i + (s + t) + 1 = i + s + t + 1
      by omega]

/-- The product of the first `k` words lies in `A 0 (n + k)`, for `k ≤ n`. -/
theorem prefixWord_mem (n : ℕ) : ∀ k, k ≤ n → prefixWord L n k ∈ L.alg 0 (n + k)
  | 0, _ => one_mem _
  | k + 1, h =>
    mul_mem (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.asc_mem (2 * k) (n - k)))
      (L.alg_mono _ _ _ _ le_rfl (by omega) (prefixWord_mem n k (by omega)))

/-- The half word of the row `m` lies in `A m (m + 2 k)`. -/
theorem halfWord_mem (m : ℕ) : ∀ k, halfWord L m k ∈ L.alg m (m + 2 * k)
  | 0 => one_mem _
  | k + 1 =>
    mul_mem (L.alg_mono _ _ _ _ (by omega) (by omega) (L.asc_mem (m + k) (k + 1)))
      (L.alg_mono _ _ _ _ le_rfl (by omega) (halfWord_mem m k))

/-- The ladder splits into the prefixes and a half word. -/
theorem ladderWord_eq (n : ℕ) : ∀ k, k ≤ n →
    ladderWord L n k = prefixWord L n k * halfWord L n k
  | 0, _ => (one_mul _).symm
  | k + 1, h => by
    have hc : L.asc (n + k) (k + 1) * prefixWord L n k = prefixWord L n k * L.asc (n + k) (k + 1) :=
      (asc_commute_of_mem L le_rfl (k + 1) (prefixWord_mem n k (by omega))).eq
    rw [ladderWord, prefixWord, halfWord, ladderWord_eq n k (by omega),
      show n + 1 = (n - k) + (k + 1) by omega, asc_add, show 2 * k + (n - k) = n + k by omega]
    simp only [mul_assoc]
    rw [← mul_assoc _ (prefixWord L n k), hc, mul_assoc]

/-- Lengthening the words of the prefixes by one letter each. -/
theorem prefixWord_succ_left (n : ℕ) : ∀ k, k ≤ n + 1 →
    prefixWord L (n + 1) k = prefixWord L n k * star (L.asc n k)
  | 0, _ => by rw [asc_zero, star_one, mul_one]; rfl
  | k + 1, h => by
    have he : L.e (n + k + 1) * prefixWord L n k = prefixWord L n k * L.e (n + k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [show prefixWord L n 0 = 1 from rfl, one_mul, mul_one]
      · exact L.e_mul_comm_of_mem le_rfl (prefixWord_mem n k (by omega))
    rw [prefixWord, prefixWord, prefixWord_succ_left n k (by omega),
      show n + 1 - k = (n - k) + 1 by omega, L.asc_succ (2 * k), L.asc_succ n, star_mul,
      (L.e_isStarProjection (n + k + 1) (by omega)).isSelfAdjoint.star_eq,
      show 2 * k + (n - k) + 1 = n + k + 1 by omega]
    simp only [mul_assoc]
    rw [← mul_assoc (L.e _), he, mul_assoc]

/-- All the prefixes together are the adjoint of the half word of the row `0`. -/
theorem prefixWord_self : ∀ n, prefixWord L n n = star (halfWord L 0 n)
  | 0 => (star_one _).symm
  | n + 1 => by
    rw [prefixWord_succ_left n (n + 1) le_rfl, halfWord, star_mul, Nat.zero_add,
      prefixWord, Nat.sub_self, asc_zero, one_mul, prefixWord_self n]

/-- The ladder carries an element of `A 0 n` to its iterated 2-shift. -/
theorem iterate_shift_mul_ladderWord {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 n) :
    ∀ k, L.shift^[k] x * ladderWord L n k = ladderWord L n k * x
  | 0 => by rw [show ladderWord L n 0 = 1 from rfl, mul_one, one_mul]; rfl
  | k + 1 => by
    have hm : L.shift^[k] x ∈ L.alg (2 * k) (2 * k + n) := by
      have := (iterate_shift_mem_iff k).2 hx
      rwa [Nat.zero_add, Nat.add_comm n] at this
    obtain ⟨y, hy⟩ := exists_isShift hm
    have hs : L.shift^[k + 1] x = y := by
      rw [Function.iterate_succ_apply']
      exact shift_eq hm hy
    rw [hs, ladderWord, ← mul_assoc, hy.2, mul_assoc, iterate_shift_mul_ladderWord hx k, mul_assoc]

variable (L) in
/-- The `k`-step Jones projection is a multiple of the half word times its adjoint. -/
theorem exists_multiJones_eq_smul_halfWord : ∀ k,
    ∃ c : ℂ, L.multiJones k = c • (halfWord L 0 k * star (halfWord L 0 k))
  | 0 => ⟨1, by rw [one_smul, multiJones_zero, show halfWord L 0 0 = 1 from rfl, star_one,
      one_mul]⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := exists_multiJones_eq_smul_halfWord k
    refine ⟨((L.modulus : ℂ) ^ 2) ^ k * c, ?_⟩
    rw [multiJones_succ, hc, halfWord, star_mul, Nat.zero_add, mul_smul_comm, smul_mul_assoc,
      smul_smul]
    simp only [mul_assoc]

/-- The shift carries an ascending word to the one two letters higher. -/
theorem shift_asc (i : ℕ) : ∀ n, L.shift (L.asc i n) = L.asc (i + 2) n
  | 0 => shift_one
  | n + 1 => by
    rw [asc_succ, asc_succ, shift_mul, shift_asc i n, shift_e (by omega)]
    congr 2
    omega

/-- The shift carries a half word to that of the row two higher. -/
theorem shift_halfWord (m : ℕ) : ∀ k, L.shift (halfWord L m k) = halfWord L (m + 2) k
  | 0 => shift_one
  | k + 1 => by
    rw [halfWord, halfWord, shift_mul, shift_asc, shift_halfWord m k,
      show m + k + 2 = m + 2 + k by omega]

/-- The iterated shift of the half word of the row `0`. -/
theorem iterate_shift_halfWord (k : ℕ) :
    ∀ i, L.shift^[i] (halfWord L 0 k) = halfWord L (2 * i) k
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', iterate_shift_halfWord k i, shift_halfWord]
    rfl

/-- The iterates of the shift are multiplicative. -/
theorem iterate_shift_mul (i : ℕ) (x y : 𝔄) :
    L.shift^[i] (x * y) = L.shift^[i] x * L.shift^[i] y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply, shift_mul, ih]

/-- The iterates of the shift are homogeneous. -/
theorem iterate_shift_smul (i : ℕ) (c : ℂ) (x : 𝔄) :
    L.shift^[i] (c • x) = c • L.shift^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply, shift_smul, ih]

/-- The iterates of the shift commute with the involution. -/
theorem iterate_shift_star (i : ℕ) (x : 𝔄) :
    L.shift^[i] (star x) = star (L.shift^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply, shift_star, ih]

/-- The trace against the `k`-step Jones projection on `A k l`, for `2 k ≤ l`. -/
theorem tr_multiJones_mul_of_two_mul_le {k l : ℕ} (hl : 2 * k ≤ l) {a : 𝔄} (ha : a ∈ L.alg k l) :
    L.tr (L.multiJones k * a) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr a := by
  have h1 : L.cond 0 (2 * k) a = L.cond k (2 * k) a := by
    conv_lhs => rw [← L.cond_of_mem ha]
    exact L.cond_cond 0 (2 * k) k l (Nat.zero_le _) (by omega) hl a
  rw [L.tr_mul_comm, ← L.tr_cond_mul 0 (2 * k) a _ (L.multiJones_mem k), h1, L.tr_mul_comm,
    L.tr_multiJones_mul (L.cond_mem _ _ _), L.tr_cond]

/-- Reflecting about `k = 2 i` and then about `2 k` translates by `2 k`: if the reflection of `x`
is the `i`-fold shift of `w`, that of `w` is the `i`-fold shift of `x`. -/
theorem reflect_eq_iterate_shift_of_reflect (hst : L.IsStandard) {i k : ℕ} (hk : k = 2 * i)
    {x w : 𝔄} (hx : x ∈ L.alg 0 k) (hw : w ∈ L.alg 0 k) (h : reflect L k x = L.shift^[i] w) :
    reflect L k w = L.shift^[i] x := by
  set f := L.multiJones k with hf
  set F := L.shift^[i] f with hF
  set y := L.shift^[k] x with hy'
  set z := L.shift^[i] (reflect L k w) with hz'
  have hy : y ∈ L.alg (2 * k) (3 * k) :=
    L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff k).2 hx)
  have hz : z ∈ L.alg (2 * k) (3 * k) :=
    L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff i).2 (reflect_mem k w))
  have hFm : F ∈ L.alg k (3 * k) :=
    L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff i).2 (L.multiJones_mem k))
  have hFx : F * x = x * F := (hst 0 k k (3 * k) le_rfl (Nat.zero_le _) (by omega) x hx F hFm).symm
  have hcf : ∀ u ∈ L.alg (2 * k) (3 * k), f * u = u * f := fun u hu =>
    hst 0 (2 * k) (2 * k) (3 * k) le_rfl (Nat.zero_le _) (by omega) f (L.multiJones_mem k) u hu
  have hzF : z * F = L.shift^[i] w * F := by
    rw [hz', hF, ← iterate_shift_mul, reflect_mul_multiJones (mem_alg_two_mul hw),
      iterate_shift_mul]
  have hfx : f * x = f * reflect L k x := by
    have e := congrArg star (reflect_mul_multiJones (L := L) (mem_alg_two_mul (star_mem hx)))
    rw [star_mul, star_mul, L.star_multiJones, reflect_star hst hx, star_star, star_star] at e
    exact e.symm
  have hzfF : z * (f * F) = f * F * x := by
    rw [← mul_assoc, ← hcf z hz, mul_assoc, hzF, ← h, ← mul_assoc, ← hfx, mul_assoc, ← hFx,
      mul_assoc]
  have hyfF : y * (f * F) = f * F * x := by
    obtain ⟨c, hc⟩ := exists_multiJones_eq_smul_halfWord L k
    set T := halfWord L 0 k with hT
    set S := halfWord L k k with hS
    have hFS : F = c • (S * star S) := by
      rw [hF, hf, hc, iterate_shift_smul, iterate_shift_mul, iterate_shift_star,
        iterate_shift_halfWord, ← hk]
    have hM : star T * S = ladderWord L k k := by
      rw [ladderWord_eq k k le_rfl, prefixWord_self]
    have hyM : y * (star T * S) = star T * S * x := by
      rw [hM]
      exact iterate_shift_mul_ladderWord hx k
    have hyT : y * T = T * y :=
      (hst 0 (2 * k) (2 * k) (3 * k) le_rfl (Nat.zero_le _) (by omega) T
        (L.alg_mono _ _ _ _ le_rfl (by omega) (halfWord_mem 0 k)) y hy).symm
    have hxS : x * star S = star S * x :=
      hst 0 k k (3 * k) le_rfl (Nat.zero_le _) (by omega) x hx (star S)
        (star_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (halfWord_mem k k)))
    have hprod : f * F = (c * c) • (T * (star T * S) * star S) := by
      rw [hFS, hf, hc, smul_mul_smul_comm]
      simp only [mul_assoc]
    rw [hprod, mul_smul_comm, smul_mul_assoc, ← mul_assoc y, ← mul_assoc y, hyT, mul_assoc T,
      hyM, ← mul_assoc T, mul_assoc _ x, hxS]
    simp only [mul_assoc]
  set D := z - y with hD'
  have hD : D ∈ L.alg (2 * k) (3 * k) := sub_mem hz hy
  have h0 : f * (D * F) = 0 := by
    rw [← mul_assoc, hcf D hD, mul_assoc, hD', sub_mul, hzfF, hyfF, sub_self]
  have hDF : D * F ∈ L.alg k (3 * k) :=
    mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl hD) hFm
  have hDF0 : D * F = 0 := by
    apply L.eq_zero_of_tr_star_mul_self
    have h2 := tr_multiJones_mul_of_two_mul_le (L := L) (k := k) (by omega)
      (mul_mem hDF (star_mem hDF))
    rw [← mul_assoc, ← hf, h0, zero_mul, map_zero] at h2
    rw [L.tr_mul_comm]
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero k L.inv_modulus_sq_ne_zero)
  have h3 : L.shift^[i] (reflect L k w * f) = L.shift^[i] (L.shift^[i] x * f) := by
    rw [iterate_shift_mul, iterate_shift_mul, ← Function.iterate_add_apply,
      show i + i = k by omega]
    exact sub_eq_zero.1 (by rw [← sub_mul]; exact hDF0)
  refine eq_of_mul_multiJones_eq (reflect_mem k w) ?_ (iterate_shift_injective i h3)
  exact L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff i).2 hx)

end SmallIndexSubfactors
