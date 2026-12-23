/-
The elements `Q^ev(n)` of the h-adic quantum group and the binomial elements of the Cartan part.
-/
import Canon.Lemmas.QuantumGroup.EvenPart.Hadic
import Canon.Published3.QuantumGroup.LusztigEvenForm

/-!
# The elements `Q^ev(n)` as products of binomial elements

The element `Q^ev(n)` of the `h`-adic quantum group is a product over the simple roots.  Up to a
power of `v`, its factor at a simple root corresponds to the element
`K_i^(n i mod 2) [K_i; ⌊n i / 2⌋ choose n i]` of the quantum group over the field of fractions of
`k⟦h⟧` (`corresponds_cartanFactor`, `exists_corresponds_cartanQEv`).
-/

open PowerSeries TensorProduct AddMonoidAlgebra

namespace Published3.EvenPart

open _root_.QuantumGroup _root_.QuantumGroup.UhB _root_.QuantumGroup.KBinomial

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {ht : constantCoeff t ≠ 0}

/-- Quantum integers at the powers of `v`, as elements of the field of fractions. -/
theorem qInt_qFrac (d : ℕ) (n : ℤ) :
    qInt (qFrac k t ^ d) n = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (qInt (q k t ^ d) n) := by
  rw [map_qInt, map_pow]
  rfl

/-- Integral powers of the powers of `v`, as elements of the field of fractions. -/
theorem zpow_qFrac (d : ℕ) (n : ℤ) :
    (((qFrac k t ^ d) ^ n : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (((q k t ^ d) ^ n : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  rw [qFrac, ← map_pow, ← map_zpow]
  rfl

/-- Two ways to write a linear combination of two vectors. -/
theorem inv_smul_sub_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (d p p' : K)
    (x y : V) : d⁻¹ • (p • x - p' • y) = p • d⁻¹ • (x - y) + ((p - p') / d) • y := by
  module

/-- The quotient `(1 - q_i ^ b K_i ^ 2) / (1 - q_i ^ (s + 1))` corresponds to
`v_i ^ (b - s - 1) [s + 1]⁻¹ K_i [K_i; b]`. -/
theorem corresponds_cartanRatio (i : I) (b : ℤ) (s : ℕ) :
    Corresponds ht (Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C)
      (((((qFrac k t ^ C.d i) ^ (b - s - 1) : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) *
        (qInt (qFrac k t ^ C.d i) (s + 1))⁻¹) •
        (var _ i 1 * kBracket (qFrac k t ^ C.d i) (var _ i 1) (var _ i (-1)) b)))
      (LusztigForm.cartanRatio k C t i b s) := by
  have hu : IsUnit (qInt (q k t ^ C.d i) ((s : ℤ) + 1)) := by
    have h := isUnit_qFactorial_q_pow k t (C.d i) (s + 1)
    rw [qFactorial_succ] at h
    exact isUnit_of_mul_isUnit_right h
  obtain ⟨u, hu⟩ := hu
  have e1 : (qInt (qFrac k t ^ C.d i) ((s : ℤ) + 1))⁻¹ =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (Ring.inverse (qInt (q k t ^ C.d i) ((s : ℤ) + 1))) := by
    rw [qInt_qFrac, ← hu, Ring.inverse_unit, map_units_inv]
  rw [map_smul, e1, zpow_qFrac, ← map_mul, LusztigForm.cartanRatio]
  refine Corresponds.smul ?_ _
  have hq (n : ℕ) (hn : n ≠ 0) : (qFrac k t ^ C.d i) ^ n ≠ 1 := by
    rw [← pow_mul]
    exact qFrac_pow_ne_one k t ht _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)
  have h1 := Uq.E_mul_F_sub' (qFrac k t) (RootDatum.rootLattice C) i
  have h2 : Uq.K _ (qFrac k t) (RootDatum.rootLattice C) (Finsupp.single i 1) *
      Uq.K _ (qFrac k t) (RootDatum.rootLattice C) (Finsupp.single i (-1)) = 1 := by
    rw [Uq.K_mul_K, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, Uq.K_zero]
  have h3 : (RootDatum.rootLattice C).root i = Finsupp.single i (1 : ℤ) := rfl
  rw [h3, ← Finsupp.single_neg] at h1
  have h4 : Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C)
      (var _ i 1 * kBracket (qFrac k t ^ C.d i) (var _ i 1) (var _ i (-1)) b) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (((q k t ^ C.d i) ^ b : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (Uq.K _ (qFrac k t) (RootDatum.rootLattice C) (Finsupp.single i 1) *
          (Uq.E _ _ _ i * Uq.F _ _ _ i - Uq.F _ _ _ i * Uq.E _ _ _ i)) +
        algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (qInt (q k t ^ C.d i) b) • 1 := by
    rw [map_mul, map_kBracket, Uq.cartanHom_single, Uq.cartanHom_single, one_smul, one_smul, h1,
      ← zpow_qFrac, ← qInt_qFrac, qInt_eq_div _ (sub_inv_ne_zero hq), kBracket,
      Units.val_zpow_eq_zpow_val, mul_smul_comm, mul_smul_comm, mul_sub, mul_sub, mul_smul_comm,
      mul_smul_comm, h2, inv_smul_sub_smul]
  rw [h4, Algebra.algebraMap_eq_smul_one (A := UhB k C t)]
  have hE := corresponds_E (C := C) (ht := ht) i
  have hF := corresponds_F (C := C) (ht := ht) i
  have hK := corresponds_K (C := C) (ht := ht) i
  exact ((hK.mul ((hE.mul hF).sub (hF.mul hE))).smul _).add (corresponds_one.smul _)

/-- The product of the quotients `(1 - q_i ^ (s - m) K_i ^ 2) / (1 - q_i ^ (s + 1))` over `s < n`
corresponds to `v_i ^ (- (m + 1) n) K_i ^ n [K_i; n - 1 - m choose n]`. -/
theorem corresponds_prod_cartanRatio (i : I) (m n : ℕ) :
    Corresponds ht (Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C)
      ((((qFrac k t ^ C.d i) ^ (-(((m : ℤ) + 1) * n)) : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) •
        (var _ i 1 ^ n *
          kBinom (qFrac k t ^ C.d i) (var _ i 1) (var _ i (-1)) ((n : ℤ) - 1 - m) n)))
      ((List.range n).map fun s : ℕ => LusztigForm.cartanRatio k C t i (s - m) s).prod := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul, pow_zero, one_mul,
      kBinom, map_one]
    exact corresponds_one
  | succ n ih =>
    have h := ih.mul (corresponds_cartanRatio i ((n : ℤ) - m) n)
    rw [← map_mul] at h
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    refine Eq.trans (congrArg _ (congrArg _ ?_)) h
    have e1 : ((n + 1 : ℕ) : ℤ) - 1 - m = n - m := by push_cast; ring
    have e2 : (n : ℤ) - m - 1 = n - 1 - m := by ring
    have e3 : (-(((m : ℤ) + 1) * (n + 1 : ℕ))) = -(((m : ℤ) + 1) * n) + (n - m - n - 1) := by
      push_cast
      ring
    rw [e1, kBinom_succ_left, e2, e3, zpow_add, Units.val_mul, pow_succ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1 <;> ring

/-- The factor of `Q^ev(n)` at a simple root corresponds, up to a power of `v`, to the element
`K_i^(n mod 2) [K_i; ⌊n / 2⌋ choose n]`. -/
theorem corresponds_cartanFactor (i : I) (n : ℕ) :
    Corresponds ht (Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C)
      ((((qFrac k t ^ C.d i) ^ (-(((((n - 1) / 2 : ℕ) : ℤ) + 1) * n)) : (FractionRing k⟦X⟧)ˣ) :
          FractionRing k⟦X⟧) • evenBinom (qFrac k t ^ C.d i) (var _ i 1) (var _ i (-1)) n))
      (LusztigForm.cartanFactor k C t i n) := by
  have h1 := ((corresponds_K_inv (C := C) (ht := ht) i).pow (2 * (n / 2))).mul
    (corresponds_prod_cartanRatio i ((n - 1) / 2) n)
  have h2 : (var (FractionRing k⟦X⟧) i (-1)) * var _ i 1 = 1 := by
    rw [single_mul_single, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, one_mul,
      one_def]
  refine Eq.trans (congrArg _ ?_) h1
  rw [show Uq.K _ (qFrac k t) (RootDatum.rootLattice C) (Finsupp.single i (-1)) =
    Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C) (var _ i (-1)) by
      rw [Uq.cartanHom_single, one_smul], ← map_pow, ← map_mul]
  refine congrArg _ ?_
  rw [mul_smul_comm, ← mul_assoc]
  congr 1
  have h3 : var (FractionRing k⟦X⟧) i (-1) ^ (2 * (n / 2)) * var _ i 1 ^ n =
      var _ i 1 ^ (n % 2) := by
    have e : var (FractionRing k⟦X⟧) i 1 ^ n =
        var _ i 1 ^ (2 * (n / 2)) * var _ i 1 ^ (n % 2) := by
      rw [← pow_add, Nat.div_add_mod]
    rw [e, ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]
  rw [h3, evenBinom]
  congr 1
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · rfl
  · congr 1
    omega

/-- Products of commuting elements that correspond to elements of the Cartan part. -/
theorem corresponds_noncommProd {s : Finset I}
    {g : I → AddMonoidAlgebra (FractionRing k⟦X⟧) (I →₀ ℤ)} {f : I → UhB k C t}
    (hc : (s : Set I).Pairwise (Function.onFun Commute f))
    (h : ∀ i, Corresponds ht (Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C) (g i)) (f i)) :
    Corresponds ht (Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C) (∏ i ∈ s, g i))
      (s.noncommProd f hc) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.noncommProd_empty, map_one]
    exact corresponds_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, map_mul]
    exact (h a).mul (ih _)

variable [Fintype I]

/-- The element `Q^ev(n)` corresponds, up to a power of `v`, to the product of the elements
`K_i^(n i mod 2) [K_i; ⌊n i / 2⌋ choose n i]`. -/
theorem exists_corresponds_cartanQEv (n : I →₀ ℕ) :
    ∃ m : ℤ, Corresponds ht (Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C)
      (((qFrac k t ^ m : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) •
        ∏ i, evenBinom (qFrac k t ^ C.d i) (var _ i 1) (var _ i (-1)) (n i)))
      (LusztigForm.cartanQEv k C t n) := by
  have h := corresponds_noncommProd (ht := ht)
    (LusztigForm.pairwise_commute_cartanFactor k C t n) fun i => corresponds_cartanFactor i (n i)
  rw [Finset.prod_subset (Finset.subset_univ n.support) (fun i _ hi => by
    rw [Finsupp.notMem_support_iff.1 hi, Nat.cast_zero, mul_zero, neg_zero, zpow_zero,
      Units.val_one, one_smul, evenBinom, kBinom, Nat.zero_mod, pow_zero, mul_one]),
    Finset.prod_smul,
    ← Units.coe_prod] at h
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.prod_mem
    (Subgroup.zpowers (qFrac k t)) (t := Finset.univ) fun i _ => zpow_mem (pow_mem
      (Subgroup.mem_zpowers (qFrac k t)) (C.d i)) (-(((((n i - 1) / 2 : ℕ) : ℤ) + 1) * n i)))
  exact ⟨m, hm ▸ h⟩

end Published3.EvenPart
