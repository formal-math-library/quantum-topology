import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# Local fields and their products

Two fields `A(x)` and `B(y)` on a module are local when a power of `x - y` kills their commutator.
Their `r`-th product is the residue of `(x - y) ^ r` times the commutator, and the products of local
fields satisfy the Borcherds identity.
-/

noncomputable section

namespace VertexOperator.Local

section Expansion

variable {W : Type*} [AddCommGroup W]

/-- The expansion of `x ^ m * y ^ n * (x - y) ^ r` in non-negative powers of `y`, with the monomial
`x ^ p * y ^ q` replaced by `F p q`. -/
def expansion (F : ℤ → ℤ → W) (r m n : ℤ) : W :=
  ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose r j : ℤ) • F (m + r - j) (n + j)

/-- A double sequence vanishes for large second index, uniformly in the first one. -/
def IsBounded (F : ℤ → ℤ → W) : Prop := ∃ N : ℤ, ∀ p q, N ≤ q → F p q = 0

theorem expansion_eq_sum {F : ℤ → ℤ → W} {N : ℤ} (h : ∀ p q, N ≤ q → F p q = 0) (r m n : ℤ)
    {M : ℕ} (hM : N ≤ n + M) : expansion F r m n =
      ∑ j ∈ Finset.range M, ((-1) ^ j * Ring.choose r j : ℤ) • F (m + r - j) (n + j) := by
  refine finsum_eq_finsetSum_of_support_subset _ fun j hj => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hjM
  refine hj ?_
  dsimp only
  rw [h _ _ (by omega), smul_zero]

/-- Multiplying by `x - y` raises the exponent. -/
theorem expansion_sub_expansion {F : ℤ → ℤ → W} (h : IsBounded F) (r m n : ℤ) :
    expansion F r (m + 1) n - expansion F r m (n + 1) = expansion F (r + 1) m n := by
  obtain ⟨N, hN⟩ := h
  have hM : N ≤ n + ((N - n).toNat : ℕ) := by omega
  rw [expansion_eq_sum hN r (m + 1) n (M := (N - n).toNat + 1) (by omega),
    expansion_eq_sum hN r m (n + 1) (M := (N - n).toNat) (by omega),
    expansion_eq_sum hN (r + 1) m n (M := (N - n).toNat + 1) (by omega),
    Finset.sum_range_succ', Finset.sum_range_succ', add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ring.choose_succ_succ, show m + 1 + r - ((j + 1 : ℕ) : ℤ) = m + r - j by push_cast; ring,
      show m + (r + 1) - ((j + 1 : ℕ) : ℤ) = m + r - j by push_cast; ring,
      show n + ((j + 1 : ℕ) : ℤ) = n + 1 + j by push_cast; ring, ← sub_smul]
    congr 1
    ring
  · simp only [Ring.choose_zero_right, Nat.cast_zero, add_assoc, add_comm 1 r]

/-- With exponent zero nothing is expanded. -/
theorem expansion_zero (F : ℤ → ℤ → W) (m n : ℤ) : expansion F 0 m n = F m n := by
  rw [expansion, finsum_eq_single _ 0 fun j hj => by
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul] ]
  simp

theorem expansion_add {F G : ℤ → ℤ → W} (hF : IsBounded F) (hG : IsBounded G) (r m n : ℤ) :
    expansion (fun p q => F p q + G p q) r m n = expansion F r m n + expansion G r m n := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨N', hN'⟩ := hG
  have h : ∀ p q, max N N' ≤ q → F p q + G p q = 0 := fun p q hq => by
    rw [hN _ _ (le_of_max_le_left hq), hN' _ _ (le_of_max_le_right hq), add_zero]
  rw [expansion_eq_sum h r m n (M := (max N N' - n).toNat) (by omega),
    expansion_eq_sum hN r m n (M := (max N N' - n).toNat) (by omega),
    expansion_eq_sum hN' r m n (M := (max N N' - n).toNat) (by omega), ← Finset.sum_add_distrib]
  simp only [smul_add]

theorem isBounded_map {W' : Type*} [AddCommGroup W'] (f : W →+ W') {F : ℤ → ℤ → W}
    (hF : IsBounded F) : IsBounded fun p q => f (F p q) := by
  obtain ⟨N, hN⟩ := hF
  exact ⟨N, fun p q hq => by simp only [hN p q hq, map_zero]⟩

/-- An additive map may be taken out of an expansion. -/
theorem map_expansion {W' : Type*} [AddCommGroup W'] (f : W →+ W') {F : ℤ → ℤ → W}
    (hF : IsBounded F) (r m n : ℤ) :
    f (expansion F r m n) = expansion (fun p q => f (F p q)) r m n := by
  obtain ⟨N, hN⟩ := hF
  rw [expansion_eq_sum hN r m n (M := (N - n).toNat) (by omega),
    expansion_eq_sum (N := N) (fun p q hq => by rw [hN _ _ hq, map_zero]) r m n
      (M := (N - n).toNat) (by omega), map_sum]
  simp only [map_zsmul]

theorem expansion_sub {F G : ℤ → ℤ → W} (hF : IsBounded F) (hG : IsBounded G) (r m n : ℤ) :
    expansion (fun p q => F p q - G p q) r m n = expansion F r m n - expansion G r m n := by
  obtain ⟨N, hN⟩ := hG
  have h := expansion_add hF (G := fun p q => -G p q)
    ⟨N, fun p q hq => by simp only [hN p q hq, neg_zero]⟩ r m n
  have h' := map_expansion (-AddMonoidHom.id W) ⟨N, hN⟩ r m n
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at h'
  simp only [sub_eq_add_neg]
  rw [h, h']

/-- A bounded double sequence with vanishing expansions is zero. -/
theorem eq_zero_of_expansion_eq_zero {F : ℤ → ℤ → W} (hF : IsBounded F) {r : ℤ}
    (h : ∀ m n, expansion F r m n = 0) (p q : ℤ) : F p q = 0 := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N ≤ q + k := ⟨(N - q).toNat, by omega⟩
  induction k using Nat.strong_induction_on generalizing p q with
  | _ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk0
    · exact hN p q (by simpa using hk)
    · have h1 := h (p - r) q
      rw [expansion, finsum_eq_single _ 0 fun j hj => by
        rw [ih (k - 1) (by omega) _ (q + j) (by omega), smul_zero] ] at h1
      simpa using h1

theorem isBounded_derivative {F : ℤ → ℤ → W} (hF : IsBounded F) :
    IsBounded fun p q => p • F (p - 1) q + q • F p (q - 1) := by
  obtain ⟨N, hN⟩ := hF
  exact ⟨N + 1, fun p q hq => by
    dsimp only
    rw [hN _ _ (by omega), hN _ _ (by omega), smul_zero, smul_zero, add_zero]⟩

/-- The expansions of the derivative `∂ₓ + ∂ᵧ` of a double series. -/
theorem expansion_derivative {F : ℤ → ℤ → W} (hF : IsBounded F) (r m n : ℤ) :
    expansion (fun p q => p • F (p - 1) q + q • F p (q - 1)) r m n =
      m • expansion F r (m - 1) n + n • expansion F r m (n - 1) := by
  obtain ⟨N, hN⟩ := hF
  have h : ∀ p q, N + 1 ≤ q → p • F (p - 1) q + q • F p (q - 1) = 0 := fun p q hq => by
    rw [hN _ _ (by omega), hN _ _ (by omega), smul_zero, smul_zero, add_zero]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, N + 1 ≤ n + M := ⟨(N + 1 - n).toNat, by omega⟩
  let u : ℕ → W := fun j => ((-1) ^ j * (j * Ring.choose r j) : ℤ) • F (m + r - j) (n + j - 1)
  have hu : u M = 0 := by
    simp only [u]
    rw [hN _ _ (by omega), smul_zero]
  rw [expansion_eq_sum h r m n hM, expansion_eq_sum hN r (m - 1) n (M := M) (by omega),
    expansion_eq_sum hN r m (n - 1) (M := M) (by omega), ← sub_eq_zero, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (g := fun j => u j - u (j + 1)) fun j _ => ?_, Finset.sum_range_sub', hu]
  · simp [u]
  · have hc := Ring.choose_smul_choose r (Nat.le_succ j)
    rw [Nat.choose_succ_self_right, Nat.succ_sub (le_refl j), Nat.sub_self, Ring.choose_one_right,
      nsmul_eq_mul, Nat.succ_eq_add_one] at hc
    simp only [u]
    rw [hc, show m - 1 + r - (j : ℤ) = m + r - j - 1 by ring,
      show n - 1 + (j : ℤ) = n + j - 1 by ring,
      show m + r - ((j + 1 : ℕ) : ℤ) = m + r - j - 1 by push_cast; ring,
      show n + ((j + 1 : ℕ) : ℤ) - 1 = n + j by push_cast; ring]
    module

/-- The expansion of a sequence in a subgroup lies in the subgroup. -/
theorem expansion_mem {S : AddSubgroup W} {F : ℤ → ℤ → W} (h : ∀ p q, F p q ∈ S) (r m n : ℤ) :
    expansion F r m n ∈ S :=
  finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) fun _ => S.zsmul_mem (h _ _) _

end Expansion

section Product

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The modes of a field kill every vector from some index on. -/
theorem exists_ncoeff_eq_zero (A : VertexOperator R V) (v : V) :
    ∃ N : ℤ, ∀ n, N ≤ n → ncoeff A n v = 0 :=
  ⟨-((HahnModule.of R).symm (A v)).order, fun n hn =>
    ncoeff_eq_zero_of_lt_order _ _ _ (by omega)⟩

theorem isBounded_comp (A B : VertexOperator R V) (v : V) :
    IsBounded fun p q => ncoeff A p (ncoeff B q v) := by
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero B v
  exact ⟨N, fun p q hq => by simp only [hN q hq, map_zero]⟩

/-- The coefficients of `(x - y) ^ r` times the commutator of `A(x)` and `B(y)`, the power being
expanded in the direction of the product it multiplies. -/
def commutatorExpansion (A B : VertexOperator R V) (r m n : ℤ) : Module.End R V where
  toFun v := expansion (fun p q => ncoeff A p (ncoeff B q v)) r m n -
    (r.negOnePow : ℤ) • expansion (fun q p => ncoeff B q (ncoeff A p v)) r n m
  map_add' v w := by
    simp only [map_add]
    rw [expansion_add (isBounded_comp A B v) (isBounded_comp A B w),
      expansion_add (isBounded_comp B A v) (isBounded_comp B A w), smul_add]
    abel
  map_smul' c v := by
    have h := map_expansion (DistribSMul.toAddMonoidHom V c) (isBounded_comp A B v) r m n
    have h' := map_expansion (DistribSMul.toAddMonoidHom V c) (isBounded_comp B A v) r n m
    simp only [DistribSMul.toAddMonoidHom_apply] at h h'
    simp only [map_smul, RingHom.id_apply, smul_sub]
    rw [← h, ← h', smul_comm]

theorem commutatorExpansion_apply (A B : VertexOperator R V) (r m n : ℤ) (v : V) :
    commutatorExpansion A B r m n v = expansion (fun p q => ncoeff A p (ncoeff B q v)) r m n -
      (r.negOnePow : ℤ) • expansion (fun q p => ncoeff B q (ncoeff A p v)) r n m := rfl

theorem commutatorExpansion_zero (A B : VertexOperator R V) (m n : ℤ) :
    commutatorExpansion A B 0 m n = ncoeff A m * ncoeff B n - ncoeff B n * ncoeff A m := by
  ext v
  rw [commutatorExpansion_apply, expansion_zero, expansion_zero]
  simp

theorem commutatorExpansion_sub (A B : VertexOperator R V) (r m n : ℤ) :
    commutatorExpansion A B r (m + 1) n - commutatorExpansion A B r m (n + 1) =
      commutatorExpansion A B (r + 1) m n := by
  ext v
  have h := expansion_sub_expansion (isBounded_comp A B v) r m n
  have h' := expansion_sub_expansion (isBounded_comp B A v) r n m
  rw [LinearMap.sub_apply, commutatorExpansion_apply, commutatorExpansion_apply,
    commutatorExpansion_apply, ← h, ← h', Int.negOnePow_succ, Units.val_neg, neg_smul, smul_sub]
  abel

theorem commutatorExpansion_swap (A B : VertexOperator R V) (r m n : ℤ) :
    commutatorExpansion B A r n m = -(r.negOnePow : ℤ) • commutatorExpansion A B r m n := by
  ext v
  rw [LinearMap.smul_apply, commutatorExpansion_apply, commutatorExpansion_apply, smul_sub,
    smul_smul, neg_mul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨r, rfl⟩,
    Units.val_one, neg_smul, neg_smul, one_smul]
  abel

theorem commutatorExpansion_add (A A' B : VertexOperator R V) (r m n : ℤ) :
    commutatorExpansion (A + A') B r m n =
      commutatorExpansion A B r m n + commutatorExpansion A' B r m n := by
  ext v
  simp only [commutatorExpansion_apply, LinearMap.add_apply, map_add, Pi.add_apply]
  rw [expansion_add (isBounded_comp A B v) (isBounded_comp A' B v),
    expansion_add (isBounded_comp B A v) (isBounded_comp B A' v), smul_add]
  abel

theorem commutatorExpansion_smul (c : R) (A B : VertexOperator R V) (r m n : ℤ) :
    commutatorExpansion (c • A) B r m n = c • commutatorExpansion A B r m n := by
  ext v
  have h := map_expansion (DistribSMul.toAddMonoidHom V c) (isBounded_comp A B v) r m n
  have h' := map_expansion (DistribSMul.toAddMonoidHom V c) (isBounded_comp B A v) r n m
  simp only [DistribSMul.toAddMonoidHom_apply] at h h'
  simp only [commutatorExpansion_apply, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_sub]
  rw [← h, ← h', smul_comm]

/-- Two fields are mutually local: a power of `x - y` kills their commutator. -/
def IsLocal (A B : VertexOperator R V) : Prop :=
  ∃ N : ℤ, ∀ r, N ≤ r → ∀ m n, commutatorExpansion A B r m n = 0

theorem IsLocal.symm {A B : VertexOperator R V} (h : IsLocal A B) : IsLocal B A := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun r hr m n => by rw [commutatorExpansion_swap, hN r hr, smul_zero]⟩

/-- One vanishing power of `x - y` is enough. -/
theorem isLocal_of_forall {A B : VertexOperator R V} (N : ℤ)
    (h : ∀ m n, commutatorExpansion A B N m n = 0) : IsLocal A B := by
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨k, rfl⟩ := Int.le.dest hr
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro m n
    rw [Nat.cast_succ, ← add_assoc, ← commutatorExpansion_sub, ih (by omega), ih (by omega),
      sub_zero]

theorem IsLocal.add {A A' B : VertexOperator R V} (h : IsLocal A B) (h' : IsLocal A' B) :
    IsLocal (A + A') B := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  exact ⟨max N N', fun r hr m n => by
    rw [commutatorExpansion_add, hN r (le_of_max_le_left hr), hN' r (le_of_max_le_right hr),
      add_zero]⟩

theorem IsLocal.smul (c : R) {A B : VertexOperator R V} (h : IsLocal A B) : IsLocal (c • A) B := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun r hr m n => by rw [commutatorExpansion_smul, hN r hr, smul_zero]⟩

theorem bddBelow_commutatorExpansion (A B : VertexOperator R V) (r : ℤ) (v : V) :
    BddBelow (Function.support fun k : ℤ => commutatorExpansion A B r 0 (-k - 1) v) := by
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero A v
  obtain ⟨N', hN'⟩ := exists_ncoeff_eq_zero B v
  choose f hf using fun j : ℕ => exists_ncoeff_eq_zero B (ncoeff A (0 + j) v)
  obtain ⟨L, hL⟩ := ((Finset.range N.toNat).image fun j => f j + j - r).exists_le
  refine ⟨-max N' L - 1, fun k hk => ?_⟩
  by_contra hlt
  refine hk ?_
  have h : N' ≤ -k - 1 ∧ L ≤ -k - 1 := max_le_iff.1 (by omega)
  dsimp only
  rw [commutatorExpansion_apply,
    expansion_eq_sum (N := N') (fun p q hq => by rw [hN' q hq, map_zero]) r 0 (-k - 1) (M := 0)
      (by simpa using h.1),
    expansion_eq_sum (N := N) (fun p q hq => by rw [hN q hq, map_zero]) r (-k - 1) 0
      (M := N.toNat) (by omega), Finset.sum_range_zero, Finset.sum_eq_zero fun j hj => ?_,
    smul_zero, sub_zero]
  rw [hf j _ (by
    have := hL _ (Finset.mem_image_of_mem _ hj)
    omega), smul_zero]

/-- The `r`-th product of two fields, `Res (x - y) ^ r [A(x), B(y)]`. -/
def product (A B : VertexOperator R V) (r : ℤ) : VertexOperator R V :=
  VertexOperator.of_coeff (fun k => commutatorExpansion A B r 0 (-k - 1))
    (bddBelow_commutatorExpansion A B r)

theorem ncoeff_product (A B : VertexOperator R V) (r n : ℤ) :
    ncoeff (product A B r) n = commutatorExpansion A B r 0 n := by
  rw [product, ncoeff_of_coeff]
  congr 1
  ring

/-- A function of three indices is zero if it satisfies the rule of Pascal's triangle, vanishes
where the first index is zero and vanishes for large last index. -/
theorem eq_zero_of_pascal {W : Type*} [AddCommGroup W] {D : ℤ → ℤ → ℤ → W}
    (h : ∀ m n r, D (m + 1) n r = D m (n + 1) r + D m n (r + 1)) (h0 : ∀ n r, D 0 n r = 0) {N : ℤ}
    (hN : ∀ m n r, N ≤ r → D m n r = 0) (m n r : ℤ) : D m n r = 0 := by
  induction m using Int.induction_on generalizing n r with
  | zero => exact h0 n r
  | succ i ih => rw [h, ih, ih, add_zero]
  | pred i ih =>
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N ≤ r + k := ⟨(N - r).toNat, by omega⟩
    induction k generalizing n r with
    | zero => exact hN _ _ _ (by simpa using hk)
    | succ k ihk =>
      have h1 := h (-i - 1) (n - 1) r
      rw [sub_add_cancel, sub_add_cancel, ih,
        ihk (n - 1) (r + 1) (by push_cast at hk; omega), add_zero] at h1
      exact h1.symm

/-- **Borcherds identity** for two mutually local fields. -/
theorem IsLocal.borcherds {A B : VertexOperator R V} (h : IsLocal A B) (m n r : ℤ) (v : V) :
    ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ncoeff (product A B (r + j)) (m + n - j) v =
      commutatorExpansion A B r m n v := by
  obtain ⟨N, hN⟩ := h
  let F : ℤ → ℤ → V := fun p q => (q.negOnePow : ℤ) • ncoeff (product A B q) p v
  have hF : ∀ p q, N ≤ q → F p q = 0 := fun p q hq => by
    simp only [F, ncoeff_product, hN q hq, LinearMap.zero_apply, smul_zero]
  have hsum : ∀ m n r : ℤ,
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ncoeff (product A B (r + j)) (m + n - j) v =
        (r.negOnePow : ℤ) • expansion F m n r := fun m n r => by
    rw [expansion_eq_sum hF m n r (M := (N - r).toNat) (by omega),
      finsum_eq_finsetSum_of_support_subset (s := Finset.range (N - r).toNat) _ fun j hj => ?_,
      Finset.smul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F, smul_smul]
      rw [add_comm n m]
      congr 1
      rw [Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
      have h1 : (r.negOnePow : ℤ) * r.negOnePow = 1 := by
        rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨r, rfl⟩, Units.val_one]
      have h2 : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      linear_combination (-(Ring.choose m j) * ((-1) ^ j) ^ 2) * h1 - Ring.choose m j * h2
    · rw [Finset.coe_range, Set.mem_Iio]
      by_contra hjN
      refine hj ?_
      dsimp only
      rw [ncoeff_product, hN _ (by omega), LinearMap.zero_apply, smul_zero]
  rw [← sub_eq_zero]
  refine eq_zero_of_pascal (N := N) (D := fun m n r =>
    ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ncoeff (product A B (r + j)) (m + n - j) v -
      commutatorExpansion A B r m n v) (fun m n r => ?_) (fun n r => ?_) (fun m n r hr => ?_) m n r
  · have h1 := expansion_sub_expansion ⟨N, hF⟩ m n r
    have h2 := LinearMap.congr_fun (commutatorExpansion_sub A B r m n) v
    rw [LinearMap.sub_apply] at h2
    simp only [hsum]
    rw [← h1, ← h2, Int.negOnePow_succ, Units.val_neg, neg_smul, smul_sub]
    abel
  · rw [hsum, expansion_zero, sub_eq_zero]
    simp only [F]
    rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨r, rfl⟩,
      Units.val_one, one_smul, ncoeff_product]
  · rw [hN r hr, LinearMap.zero_apply, sub_zero, finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [ncoeff_product, hN _ (by omega), LinearMap.zero_apply, smul_zero] ]

end Product

end VertexOperator.Local
