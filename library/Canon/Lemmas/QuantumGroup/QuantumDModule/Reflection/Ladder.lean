import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The reflection equation algebra of `SL₂` by generators

The entries `a = x₀₀`, `b = x₀₁`, `c = x₁₀` of a matrix that satisfies the reflection equation of
`SL₂`, and its central element `z`, generate an algebra that the products `bʲ aⁱ zˡ` and `cʲ aⁱ zˡ`
span. The products are independent as soon as there are highest weight vectors of all weights.

## Main definitions

* `QuantumGroup.IsLadder`: the relations between `a`, `b`, `c` and `z`.
* `QuantumGroup.ladderMonomial`: the products.

## Main results

* `QuantumGroup.IsLadder.adjoin_le`: the products span.
* `QuantumGroup.IsLadder.linearIndependent`: they are independent.
-/

namespace QuantumGroup

variable {k : Type*} [Field k] {X : Type*} [Ring X] [Algebra k X]

/-- The relations of the reflection equation algebra of `SL₂` between the entries `a = x₀₀`,
`b = x₀₁`, `c = x₁₀` of a matrix and its central element `z = x₁₁ + p⁻¹ x₀₀`, with `p = t²`. -/
structure IsLadder (p : k) (a b c z : X) : Prop where
  a_b : a * b = p⁻¹ • (b * a)
  a_c : a * c = p • (c * a)
  z_a : z * a = a * z
  z_b : z * b = b * z
  z_c : z * c = c * z
  b_c : b * c = a * z - a * a - p⁻¹ • 1
  c_b : c * b = p⁻¹ • (a * z - p⁻¹ • (a * a) - 1)

/-- The powers of `b`, and those of `c` at the negative integers. -/
def ladder (b c : X) : ℤ → X
  | .ofNat n => b ^ n
  | .negSucc n => c ^ (n + 1)

/-- The products `bʲ aⁱ zˡ` and `cʲ aⁱ zˡ`. -/
def ladderMonomial (a b c z : X) (i : ℤ × ℕ × ℕ) : X :=
  ladder b c i.1 * a ^ i.2.1 * z ^ i.2.2

/-- A subspace with `1` that the elements of a set multiply into itself contains the subalgebra
that the set generates. -/
theorem adjoin_le_of_mul_mem {S : Set X} {N : Submodule k X} (h1 : 1 ∈ N)
    (hS : ∀ s ∈ S, ∀ n ∈ N, s * n ∈ N) : Subalgebra.toSubmodule (Algebra.adjoin k S) ≤ N := by
  intro x hx
  suffices h : ∀ n ∈ N, x * n ∈ N by simpa using h 1 h1
  refine Algebra.adjoin_induction (p := fun x _ => ∀ n ∈ N, x * n ∈ N) hS (fun r n hn => ?_)
    (fun x y _ _ hx hy n hn => ?_) (fun x y _ _ hx hy n hn => ?_) hx
  · rw [← Algebra.smul_def]
    exact N.smul_mem r hn
  · rw [add_mul]
    exact add_mem (hx n hn) (hy n hn)
  · rw [mul_assoc]
    exact hx _ (hy n hn)

namespace IsLadder

variable {p : k} {a b c z : X}

theorem a_mul_ladder (h : IsLadder p a b c z) (j : ℤ) :
    a * ladder b c j = p ^ (-j) • (ladder b c j * a) := by
  have hb : ∀ n : ℕ, a * b ^ n = p⁻¹ ^ n • (b ^ n * a) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h.a_b, mul_smul_comm, smul_smul,
        pow_succ, mul_assoc]
  have hc : ∀ n : ℕ, a * c ^ n = p ^ n • (c ^ n * a) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h.a_c, mul_smul_comm, smul_smul,
        pow_succ, mul_assoc]
  cases j with
  | ofNat n =>
    refine (hb n).trans ?_
    rw [Int.ofNat_eq_natCast, zpow_neg, zpow_natCast, inv_pow]
    rfl
  | negSucc n =>
    refine (hc (n + 1)).trans ?_
    rw [Int.neg_negSucc, zpow_natCast]
    rfl

theorem z_mul_ladder (h : IsLadder p a b c z) (j : ℤ) :
    z * ladder b c j = ladder b c j * z := by
  cases j with
  | ofNat n => exact (Commute.pow_right h.z_b n : _)
  | negSucc n => exact (Commute.pow_right h.z_c (n + 1) : _)

/-- The products are closed under multiplication by the generators from the left. -/
theorem mul_mem_span (h : IsLadder p a b c z) {s : X} (hs : s ∈ ({a, b, c, z} : Set X)) {x : X}
    (hx : x ∈ Submodule.span k (Set.range (ladderMonomial a b c z))) :
    s * x ∈ Submodule.span k (Set.range (ladderMonomial a b c z)) := by
  set N := Submodule.span k (Set.range (ladderMonomial a b c z)) with hN
  have hmem : ∀ j i l, ladder b c j * a ^ i * z ^ l ∈ N := fun j i l =>
    Submodule.subset_span ⟨(j, i, l), rfl⟩
  -- it is enough to multiply the products
  have key : ∀ {s : X}, (∀ j i l, s * (ladder b c j * a ^ i * z ^ l) ∈ N) → ∀ x ∈ N, s * x ∈ N :=
    fun {s} hs x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨j, i, l⟩, rfl⟩ := hx
        exact hs j i l
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [mul_smul_comm]
        exact N.smul_mem r hx
  have ha : ∀ x ∈ N, a * x ∈ N := key fun j i l => by
    have e : a * (ladder b c j * a ^ i * z ^ l) =
        p ^ (-j) • (ladder b c j * a ^ (i + 1) * z ^ l) := by
      rw [← mul_assoc, ← mul_assoc, h.a_mul_ladder, smul_mul_assoc, smul_mul_assoc, pow_succ',
        mul_assoc (ladder b c j) a]
    rw [e]
    exact N.smul_mem _ (hmem _ _ _)
  have hz : ∀ x ∈ N, z * x ∈ N := key fun j i l => by
    have e : z * (ladder b c j * a ^ i * z ^ l) = ladder b c j * a ^ i * z ^ (l + 1) := by
      rw [← mul_assoc, ← mul_assoc, h.z_mul_ladder, mul_assoc (ladder b c j) z,
        (Commute.pow_right h.z_a i : z * a ^ i = a ^ i * z), pow_succ', mul_assoc, mul_assoc,
        mul_assoc]
    rw [e]
    exact hmem _ _ _
  have hbc : ∀ x ∈ N, b * c * x ∈ N := fun x hx => by
    rw [h.b_c, sub_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc, mul_assoc]
    exact sub_mem (sub_mem (ha _ (hz _ hx)) (ha _ (ha _ hx))) (N.smul_mem _ hx)
  have hcb : ∀ x ∈ N, c * b * x ∈ N := fun x hx => by
    rw [h.c_b, smul_mul_assoc, sub_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc, mul_assoc]
    exact N.smul_mem _ (sub_mem (sub_mem (ha _ (hz _ hx)) (N.smul_mem _ (ha _ (ha _ hx)))) hx)
  obtain rfl | rfl | rfl | rfl := hs
  · exact ha x hx
  · refine key (fun j i l => ?_) x hx
    cases j with
    | ofNat n =>
      have e : s * (ladder s c (Int.ofNat n) * a ^ i * z ^ l) =
          ladder s c (Int.ofNat (n + 1)) * a ^ i * z ^ l := by
        simp only [ladder, pow_succ', mul_assoc]
      rw [e]
      exact hmem _ _ _
    | negSucc n =>
      have e : s * (ladder s c (Int.negSucc n) * a ^ i * z ^ l) =
          (s * c) * (c ^ n * a ^ i * z ^ l) := by
        simp only [ladder, pow_succ', mul_assoc]
      have hn : c ^ n * a ^ i * z ^ l ∈ N := by
        cases n with
        | zero => simpa [ladder] using hmem 0 i l
        | succ n => exact hmem (Int.negSucc n) i l
      exact e ▸ hbc _ hn
  · refine key (fun j i l => ?_) x hx
    cases j with
    | negSucc n =>
      have e : s * (ladder b s (Int.negSucc n) * a ^ i * z ^ l) =
          ladder b s (Int.negSucc (n + 1)) * a ^ i * z ^ l := by
        simp only [ladder, pow_succ', mul_assoc]
      rw [e]
      exact hmem _ _ _
    | ofNat n =>
      cases n with
      | zero =>
        have e : s * (ladder b s (Int.ofNat 0) * a ^ i * z ^ l) =
            ladder b s (Int.negSucc 0) * a ^ i * z ^ l := by
          simp [ladder, mul_assoc]
        rw [e]
        exact hmem _ _ _
      | succ n =>
        have e : s * (ladder b s (Int.ofNat (n + 1)) * a ^ i * z ^ l) =
            (s * b) * (ladder b s (Int.ofNat n) * a ^ i * z ^ l) := by
          simp only [ladder, pow_succ', mul_assoc]
        exact e ▸ hcb _ (hmem _ _ _)
  · exact hz x hx

/-- **The products span** the subalgebra that the entries generate. -/
theorem adjoin_le (h : IsLadder p a b c z) :
    Subalgebra.toSubmodule (Algebra.adjoin k {a, b, c, z}) ≤
      Submodule.span k (Set.range (ladderMonomial a b c z)) :=
  adjoin_le_of_mul_mem (Submodule.subset_span ⟨(0, 0, 0), by simp [ladderMonomial, ladder]⟩)
    fun _ hs _ hx => h.mul_mem_span hs hx

end IsLadder

/-- A combination of powers that vanishes at infinitely many points is zero. -/
private theorem eq_zero_of_sum_pow {L : Finset ℕ} {g f : ℕ → k} (hf : Function.Injective f)
    (h : ∀ s, ∑ l ∈ L, g l * f s ^ l = 0) {l : ℕ} (hl : l ∈ L) : g l = 0 := by
  have hP : ∑ l ∈ L, Polynomial.monomial l (g l) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem hf fun s => by
      simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum] using h s)
  have := congrArg (Polynomial.coeff · l) hP
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hl] using this

/-- The powers of an element that is not a root of unity are different. -/
private theorem pow_injective_of_ne_one {t : k} (ht0 : t ≠ 0) (ht : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) :
    Function.Injective fun n : ℕ => t ^ n := by
  have key : ∀ m n : ℕ, t ^ m = t ^ (m + n) → n = 0 := fun m n e => by
    by_contra hn
    refine ht n hn (mul_left_cancel₀ (pow_ne_zero m ht0) ?_)
    rw [← pow_add, ← e, mul_one]
  intro m n e
  obtain ⟨r, rfl⟩ | ⟨r, rfl⟩ := (le_total m n).imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le
  · rw [key m r e, add_zero]
  · rw [key n r e.symm, add_zero]

/-- The values of the central element at the highest weights are different. -/
private theorem central_injective {t : k} (ht0 : t ≠ 0) (ht : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) :
    Function.Injective fun n : ℕ => t ^ n + (t ^ (n + 2))⁻¹ := by
  intro m n e
  have h : (t ^ m - t ^ n) * (1 - (t ^ (m + n + 2))⁻¹) = 0 := by
    rw [← sub_eq_zero] at e
    rw [← e]
    simp only [pow_add]
    field_simp
    ring
  rcases mul_eq_zero.1 h with h | h
  · exact pow_injective_of_ne_one ht0 ht (sub_eq_zero.1 h)
  · exact absurd (inv_eq_one.1 (sub_eq_zero.1 h).symm) (ht _ (by omega))

namespace IsLadder

section Highest

variable {t : k} {a b c z : X} (h : IsLadder (t ^ 2) a b c z) (ht0 : t ≠ 0)
  (ht : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) {M : Type*} [AddCommGroup M] [Module k M]
  (φ : X →ₐ[k] Module.End k M) {v : M} {n : ℕ} (hc : φ c v = 0) (ha : φ a v = t ^ n • v)

include h ha

/-- The entry `a` on the translates of a highest weight vector. -/
private theorem a_apply_pow (s : ℕ) :
    φ a (φ (b ^ s) v) = (t ^ n * (t ^ (2 * s))⁻¹) • φ (b ^ s) v := by
  have e := congrArg (fun x => φ x v) (h.a_mul_ladder s)
  simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, ha, smul_smul] at e
  refine e.trans (congrArg (· • _) ?_)
  rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm]

include ht0 hc

/-- The central element on a highest weight vector. -/
private theorem z_apply : φ z v = (t ^ n + (t ^ (n + 2))⁻¹) • v := by
  have e := congrArg (fun x => φ x v) h.b_c
  simp only [map_mul, map_sub, map_smul, map_one, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, hc, map_zero, ha] at e
  rw [← Module.End.mul_apply (φ a), ← map_mul, ← h.z_a, map_mul, Module.End.mul_apply, ha,
    map_smul, smul_smul] at e
  have hn := pow_ne_zero n ht0
  refine smul_right_injective M hn (sub_eq_zero.1 (Eq.trans ?_ e.symm))
  simp only [smul_smul]
  rw [sub_sub, ← add_smul]
  congr 2
  rw [pow_add]
  field_simp

/-- The central element on the translates of a highest weight vector. -/
private theorem z_apply_pow (s : ℕ) :
    φ z (φ (b ^ s) v) = (t ^ n + (t ^ (n + 2))⁻¹) • φ (b ^ s) v := by
  have e := congrArg (fun x => φ x v) (h.z_mul_ladder s)
  simp only [map_mul, Module.End.mul_apply, z_apply h ht0 φ hc ha, map_smul] at e
  exact e

/-- The entry `c` lowers the translates of a highest weight vector. -/
private theorem c_apply_pow (s : ℕ) : φ c (φ (b ^ (s + 1)) v) =
    ((t ^ 2)⁻¹ * ((t ^ n) ^ 2 * (t ^ (2 * s))⁻¹ - 1) * (1 - (t ^ (2 * (s + 1)))⁻¹)) •
      φ (b ^ s) v := by
  have e := congrArg (fun x => φ x (φ (b ^ s) v)) h.c_b
  simp only [map_mul, map_sub, map_smul, map_one, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, z_apply_pow h ht0 φ hc ha,
    a_apply_pow h φ ha, smul_smul] at e
  rw [pow_succ', map_mul, Module.End.mul_apply, e, ← sub_smul]
  nth_rewrite 2 [← one_smul k (φ (b ^ s) v)]
  rw [← sub_smul, smul_smul]
  congr 1
  simp only [pow_add, pow_mul, mul_add, pow_one]
  field_simp
  ring

include ht

/-- A translate of a highest weight vector goes down by `c` to a multiple that is not zero. -/
private theorem exists_c_apply_pow {s : ℕ} (hs : s < n) :
    ∃ r : k, r ≠ 0 ∧ φ c (φ (b ^ (s + 1)) v) = r • φ (b ^ s) v := by
  refine ⟨_, ?_, c_apply_pow h ht0 φ hc ha s⟩
  have h₁ : (t ^ n) ^ 2 * (t ^ (2 * s))⁻¹ ≠ 1 := fun e => by
    have e' := (mul_inv_eq_one₀ (pow_ne_zero _ ht0)).1 e
    rw [← pow_mul] at e'
    have := pow_injective_of_ne_one ht0 ht e'
    omega
  have h₂ : (t ^ (2 * (s + 1)))⁻¹ ≠ 1 := fun e => ht (2 * (s + 1)) (by omega) (inv_eq_one.1 e)
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ ht0)) (sub_ne_zero.2 h₁))
    (sub_ne_zero.2 h₂.symm)

/-- No element of the ladder kills a translate in the middle of the string of a highest weight
vector. -/
private theorem ladder_apply_ne_zero (hv : v ≠ 0) {s : ℕ} {j : ℤ} (hj : j.natAbs ≤ s)
    (hs : 2 * s ≤ n) : φ (ladder b c j) (φ (b ^ s) v) ≠ 0 := by
  have hb : ∀ r ≤ n, φ (b ^ r) v ≠ 0 := fun r => by
    induction r with
    | zero => simpa using hv
    | succ r ih =>
      intro hr h0
      obtain ⟨κ, hκ, e⟩ := exists_c_apply_pow h ht0 ht φ hc ha hr
      rw [h0, map_zero] at e
      exact smul_ne_zero hκ (ih (by omega)) e.symm
  cases j with
  | ofNat i =>
    have e : φ (ladder b c (Int.ofNat i)) (φ (b ^ s) v) = φ (b ^ (i + s)) v := by
      rw [pow_add, map_mul]
      rfl
    rw [e]
    refine hb _ ?_
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hj
    omega
  | negSucc i =>
    have key : ∀ r ≤ s, ∃ κ : k, κ ≠ 0 ∧ φ (c ^ r) (φ (b ^ s) v) = κ • φ (b ^ (s - r)) v :=
      fun r => by
        induction r with
        | zero => exact fun _ => ⟨1, one_ne_zero, by simp⟩
        | succ r ih =>
          intro hr
          obtain ⟨κ, hκ, e⟩ := ih (by omega)
          obtain ⟨κ', hκ', e'⟩ := exists_c_apply_pow h ht0 ht φ hc ha
            (show s - (r + 1) < n by omega)
          refine ⟨κ * κ', mul_ne_zero hκ hκ', ?_⟩
          rw [pow_succ', map_mul, Module.End.mul_apply, e, map_smul,
            show s - r = s - (r + 1) + 1 by omega, e', smul_smul]
    obtain ⟨κ, hκ, e⟩ := key (i + 1) (by simpa using hj)
    exact e ▸ smul_ne_zero hκ (hb _ (by omega))

end Highest

/-- **The products are independent** if there are highest weight vectors of all weights. -/
theorem linearIndependent {t : k} {a b c z : X} (h : IsLadder (t ^ 2) a b c z) (ht0 : t ≠ 0)
    (ht : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]
    [∀ n, Module k (M n)] (φ : ∀ n, X →ₐ[k] Module.End k (M n)) (v : ∀ n, M n)
    (hv : ∀ n, v n ≠ 0) (hc : ∀ n, φ n c (v n) = 0) (ha : ∀ n, φ n a (v n) = t ^ n • v n) :
    LinearIndependent k (ladderMonomial a b c z) := by
  rw [linearIndependent_iff'']
  intro s g hg hs
  let J := s.image Prod.fst
  let I := s.image (·.2.1)
  let L := s.image (·.2.2)
  have hsum : ∑ j ∈ J, ∑ i ∈ I, ∑ l ∈ L, g (j, i, l) • ladderMonomial a b c z (j, i, l) = 0 := by
    simp only [← Finset.sum_product']
    refine (Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_).symm.trans hs
    · exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_product.2
        ⟨Finset.mem_image_of_mem (·.2.1) hx, Finset.mem_image_of_mem (·.2.2) hx⟩⟩
    · rw [hg x hx, zero_smul]
  have hpow : ∀ {n : ℕ} {f : Module.End k (M n)} {w : M n} {r : k}, f w = r • w →
      ∀ l : ℕ, (f ^ l) w = r ^ l • w := fun {n f w r} e l => by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ, Module.End.mul_apply, e, map_smul, ih, smul_smul, pow_succ']
  have hinj := pow_injective_of_ne_one ht0 ht
  -- the part of the sum in one degree vanishes at many points
  have key : ∀ j ∈ J, ∀ m σ : ℕ, ∑ l ∈ L, (∑ i ∈ I, g (j, i, l) * (t ^ m) ^ i) *
      (t ^ (m + 2 * (σ + j.natAbs)) + (t ^ (m + 2 * (σ + j.natAbs) + 2))⁻¹) ^ l = 0 := by
    intro j hj m σ
    set r := σ + j.natAbs with hr
    set n := m + 2 * r with hn
    set y := t ^ n + (t ^ (n + 2))⁻¹ with hy
    set w := φ n (b ^ r) (v n) with hw
    have haw : φ n a w = t ^ m • w := by
      refine (a_apply_pow h (φ n) (ha n) r).trans (congrArg (· • w) ?_)
      rw [hn, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), mul_one]
    have hzw : φ n z w = y • w := z_apply_pow h ht0 (φ n) (hc n) (ha n) r
    have hu : ∑ j ∈ J, (∑ l ∈ L, (∑ i ∈ I, g (j, i, l) * (t ^ m) ^ i) * y ^ l) •
        φ n (ladder b c j) w = 0 := by
      have e := congrArg (fun x => φ n x w) hsum
      simp only [map_zero, LinearMap.zero_apply] at e
      rw [← e]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, ladderMonomial,
        map_mul, map_pow, Module.End.mul_apply, hpow hzw, hpow haw, smul_smul, Finset.sum_smul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => congrArg (· • _) ?_
      ring
    have hμ : Function.Injective fun j : ℤ => (t ^ 2) ^ (-j) * t ^ m := fun i j e => by
      have e' : (t ^ 2) ^ (-i) = (t ^ 2) ^ (-j) := mul_right_cancel₀ (pow_ne_zero m ht0) e
      by_contra hne
      have h1 : (t ^ 2) ^ (j - i) = 1 := by
        rw [sub_eq_add_neg, zpow_add₀ (pow_ne_zero 2 ht0), e', ← zpow_add₀ (pow_ne_zero 2 ht0),
          add_neg_cancel, zpow_zero]
      have h2 : (t ^ 2) ^ (j - i).natAbs = 1 := by
        rcases Int.natAbs_eq (j - i) with e₁ | e₁
        · rwa [e₁, zpow_natCast] at h1
        · rwa [e₁, zpow_neg, zpow_natCast, inv_eq_one] at h1
      rw [← pow_mul] at h2
      exact ht _ (mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.2 (sub_ne_zero.2 (Ne.symm hne)))) h2
    have hmem : ∀ j ∈ J, (∑ l ∈ L, (∑ i ∈ I, g (j, i, l) * (t ^ m) ^ i) * y ^ l) •
        φ n (ladder b c j) w ∈ (φ n a).eigenspace ((t ^ 2) ^ (-j) * t ^ m) := fun j _ => by
      refine Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.2 ?_)
      have e := congrArg (fun x => φ n x w) (h.a_mul_ladder j)
      simpa only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, haw,
        smul_smul] using e
    exact (smul_eq_zero.1 ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      ((φ n a).eigenspaces_iSupIndep.comp hμ) J _ hmem hu j hj)).resolve_right
        (ladder_apply_ne_zero h ht0 ht (φ n) (hc n) (ha n) (hv n) (by omega) (by omega))
  intro x
  by_cases hx : x ∈ s
  · have hy : ∀ m : ℕ, Function.Injective fun σ : ℕ =>
        t ^ (m + 2 * (σ + x.1.natAbs)) + (t ^ (m + 2 * (σ + x.1.natAbs) + 2))⁻¹ := by
      intro m σ τ e
      have := central_injective ht0 ht e
      omega
    refine eq_zero_of_sum_pow (g := fun i => g (x.1, i, x.2.2)) hinj (fun m => ?_)
      (Finset.mem_image_of_mem (·.2.1) hx)
    exact eq_zero_of_sum_pow (g := fun l => ∑ i ∈ I, g (x.1, i, l) * (t ^ m) ^ i) (hy m)
      (key x.1 (Finset.mem_image_of_mem _ hx) m) (Finset.mem_image_of_mem (·.2.2) hx)
  · exact hg x hx

end IsLadder

end QuantumGroup
