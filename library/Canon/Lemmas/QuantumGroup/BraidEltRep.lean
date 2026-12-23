/-
Lusztig's braid element of a module over a quantum group implements the braid operator.
-/
import Canon.Lemmas.QuantumGroup.BraidEltConj
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat

/-!
# Braid elements of a module over a quantum group

Let `ρ` be a module over the quantum group `Uq k q (RootDatum.rootLattice C)`, given by an
algebra map to the endomorphisms of a vector space `V`, at a parameter `q` which is not a root
of unity, and let `i` be an index for which the quantum `sl₂` of `E_i`, `F_i`, `K_i`, `K_i⁻¹`
makes `V` a module with finitely many weights (`QuantumGroup.IsSl2WeightModule`, with the
weight projections `P`).  Lusztig's braid element `T_i` of `V` (`QuantumGroup.braidElt`, his
`T''_{i,1}`) implements the braid operator `T_i` of the quantum group (Lusztig, Introduction to
Quantum Groups, 37.1.2 and 37.2.3):

* `Uq.braidElt_mul_map_E_of_isSl2WeightModule`, `Uq.braidElt_mul_map_F_of_isSl2WeightModule`,
  `Uq.braidElt_mul_map_K_of_isSl2WeightModule`: `T_i ρ(E_j) = ρ(T_i E_j) T_i`,
  `T_i ρ(F_j) = ρ(T_i F_j) T_i` and `T_i ρ(K_μ) = ρ(K_(s_i μ)) T_i`, with the values
  `Uq.braidE`, `Uq.braidF` of the braid operator on the generators;
* `Uq.braidElt_mul_map_lift_of_isSl2WeightModule`: `T_i ρ(x) = ρ(T_i x) T_i` for every
  polynomial `x` in the symbols of the generators, where `T_i x` is the substitution
  `QuantumGroup.braidSubst`.

No finiteness of the dimension of `V` and no weight decomposition for the other indices is
assumed.  The values of the substitution on the symbols are computed first
(`Uq.lift_braidSubst_symbolE`, `Uq.lift_braidSubst_symbolF`, `Uq.lift_braidSubst_symbolK`,
`Uq.lift_braidSubst_symbolKinv`).
-/

namespace QuantumGroup

open Finsupp

namespace Uq

section Symbols

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The value of the substitution `T_i` on the symbol of `E_j` evaluates to the value
`braidE` of the braid operator on `E_j`. -/
theorem lift_braidSubst_symbolE (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i j : I) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubst k q C i (FreeAlgebra.ι k (Sum.inl j))) = braidE k q C i j := by
  simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  by_cases hji : j = i
  · subst hji
    simp [braidE]
  · rw [if_neg hji, braidE_eq_sum hq hji]
    simp [map_sum, map_dividedPower]

/-- The value of the substitution `T_i` on the symbol of `F_j` evaluates to the value
`braidF` of the braid operator on `F_j`. -/
theorem lift_braidSubst_symbolF (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i j : I) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))) = braidF k q C i j := by
  simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
  by_cases hji : j = i
  · subst hji
    simp [braidF]
  · rw [if_neg hji, braidF_eq_sum hq hji]
    simp [map_sum, map_dividedPower]

omit [DecidableEq I] in
/-- The value of the substitution `T_i` on the symbols of `K_j` and of `K_j⁻¹` (for `ε = 1`
and `ε = -1`) evaluates to `K` at the reflected element of the root lattice. -/
theorem K_single_mul_pow_mul_pow (i j : I) (ε : ℤ) :
    K k q (RootDatum.rootLattice C) (single j ε) *
        K k q (RootDatum.rootLattice C) (single i ε) ^ (-C.cartan i j).toNat *
        K k q (RootDatum.rootLattice C) (single i (-ε)) ^ (C.cartan i j).toNat =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j ε)) := by
  have hexp : ∀ a : ℤ, ((-a).toNat : ℤ) - (a.toNat : ℤ) = -a := fun a => by omega
  rw [← K_nsmul, ← K_nsmul, K_mul_K, K_mul_K, C.rootLatticeReflection_single, smul_single,
    smul_single, add_assoc, ← single_add, sub_eq_add_neg, ← single_neg]
  congr 3
  rw [nsmul_eq_mul, nsmul_eq_mul]
  linear_combination ε * hexp (C.cartan i j)

/-- The value of the substitution `T_i` on the symbol of `K_j` evaluates to `K` at the
reflection `s_i α_j` of the simple root. -/
theorem lift_braidSubst_symbolK (i j : I) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j 1)) := by
  simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, map_mul, map_pow]
  exact K_single_mul_pow_mul_pow i j 1

/-- The value of the substitution `T_i` on the symbol of `K_j⁻¹` evaluates to `K` at the
reflection `-s_i α_j` of the negative of the simple root. -/
theorem lift_braidSubst_symbolKinv (i j : I) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubst k q C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j (-1))) := by
  simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, map_mul, map_pow]
  have h := K_single_mul_pow_mul_pow (k := k) (q := q) (C := C) i j (-1)
  rwa [neg_neg] at h

end Symbols

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V} {i : I} {P : ℤ → Module.End k V}

omit [DecidableEq I] in
/-- In a module over a quantum group which is a module with finitely many weights over the
quantum `sl₂` of the index `i`, the element `K_i^m` multiplies the vectors of weight `n` by
`q_i^(m n)`, for all integers `m` and `n`. -/
theorem map_K_single_mul_proj
    (hP : IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) P) (m n : ℤ) :
    ρ (K k q (RootDatum.rootLattice C) (single i m)) * P n =
      (((q ^ C.d i : kˣ)) : k) ^ (m * n) • P n := by
  have hv0 : (((q ^ C.d i : kˣ)) : k) ≠ 0 := (q ^ C.d i).ne_zero
  have hnat : ∀ (ε : ℤ) (a : ℕ),
      ρ (K k q (RootDatum.rootLattice C) (single i ε)) * P n =
        (((q ^ C.d i : kˣ)) : k) ^ (ε * n) • P n →
      ρ (K k q (RootDatum.rootLattice C) (single i ((a : ℤ) * ε))) * P n =
        (((q ^ C.d i : kˣ)) : k) ^ ((a : ℤ) * ε * n) • P n := by
    intro ε a h1
    induction a with
    | zero => simp [K_zero]
    | succ a ih =>
      have e1 : single i (((a + 1 : ℕ) : ℤ) * ε) = single i ((a : ℤ) * ε) + single i ε := by
        rw [← single_add]
        congr 1
        push_cast
        ring
      rw [e1, ← K_mul_K, map_mul, mul_assoc, h1, mul_smul_comm, ih, smul_smul,
        ← zpow_add₀ hv0]
      congr 2
      push_cast
      ring
  have hneg : ρ (K k q (RootDatum.rootLattice C) (single i (-1))) * P n =
      (((q ^ C.d i : kˣ)) : k) ^ (-1 * n) • P n := by
    have h1 := hP.swap.K_mul_proj (-n)
    rw [neg_neg] at h1
    rw [neg_one_mul]
    exact h1
  have hpos : ρ (K k q (RootDatum.rootLattice C) (single i 1)) * P n =
      (((q ^ C.d i : kˣ)) : k) ^ (1 * n) • P n := by
    rw [one_mul]
    exact hP.K_mul_proj n
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have h := hnat 1 a hpos
    rwa [mul_one] at h
  · have h := hnat (-1) a hneg
    rwa [mul_neg, mul_one] at h

/-- **Lusztig's braid element and the raising generators** (Lusztig, 37.1.2 and 37.2.3): in a
module over a quantum group at a parameter which is not a root of unity, which is a module with
finitely many weights over the quantum `sl₂` of the index `i`, `T_i E_j = T_i(E_j) T_i`, where
`T_i(E_j)` is the value `Uq.braidE` of the braid operator on `E_j`. -/
theorem braidElt_mul_map_E_of_isSl2WeightModule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hP : IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) P) (j : I) :
    braidElt (q ^ C.d i)
        (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
        (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P *
        ρ (E k q (RootDatum.rootLattice C) j) =
      ρ (braidE k q C i j) *
        braidElt (q ^ C.d i)
          (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
          (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P := by
  by_cases hji : j = i
  · subst hji
    rw [braidE, if_pos rfl, map_neg, map_mul]
    refine hP.braidElt_mul_E.trans ?_
    exact (neg_mul (α := Module.End k V) _ _).symm
  · have hij : i ≠ j := fun h' => hji h'.symm
    have hnn := neg_nonneg.mpr (C.cartan_nonpos i j hij)
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (-C.cartan i j).toNat = r := ⟨_, rfl⟩
    have har : C.cartan i j = -(r : ℤ) := by
      have := Int.toNat_of_nonneg hnn
      omega
    have hXF : ρ (E k q (RootDatum.rootLattice C) j) * ρ (F k q (RootDatum.rootLattice C) i) =
        ρ (F k q (RootDatum.rootLattice C) i) * ρ (E k q (RootDatum.rootLattice C) j) := by
      rw [← map_mul, ← map_mul, E_mul_F_comm hji]
    have hKX : ρ (K k q (RootDatum.rootLattice C) (single i 1)) *
        ρ (E k q (RootDatum.rootLattice C) j) =
        (((q ^ C.d i : kˣ)) : k) ^ (-(r : ℤ)) •
          (ρ (E k q (RootDatum.rootLattice C) j) *
            ρ (K k q (RootDatum.rootLattice C) (single i 1))) := by
      rw [← map_mul, ← map_mul, ← map_smul, K_single_mul_E i j 1, one_mul, har,
        Units.val_zpow_eq_zpow_val]
    have hS : ∑ l ∈ Finset.range (r + 2), (-1 : k) ^ l •
        (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)) (r + 1 - l) *
          ρ (E k q (RootDatum.rootLattice C) j) *
          dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)) l) = 0 := by
      refine sum_dividedPower_mul_dividedPower_eq_zero hP.not_root (n := r + 1) ?_
      have h1 := qSerre_E (k := k) (q := q) (R := RootDatum.rootLattice C) hij
      have h2 : C.serreExp i j = r + 1 := by
        rw [CartanDatum.serreExp, har]
        omega
      rw [h2] at h1
      rw [← map_qSerre, h1, map_zero]
    rw [hP.braidElt_mul_of_commute_F r hXF hKX hS, braidE_eq_sum hq hji, hr]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_mul, map_mul, map_dividedPower, map_dividedPower,
      Units.val_zpow_eq_zpow_val]

/-- **Lusztig's braid element and the lowering generators** (Lusztig, 37.1.2 and 37.2.3):
`T_i F_j = T_i(F_j) T_i`, where `T_i(F_j)` is the value `Uq.braidF` of the braid operator on
`F_j`. -/
theorem braidElt_mul_map_F_of_isSl2WeightModule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hP : IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) P) (j : I) :
    braidElt (q ^ C.d i)
        (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
        (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P *
        ρ (F k q (RootDatum.rootLattice C) j) =
      ρ (braidF k q C i j) *
        braidElt (q ^ C.d i)
          (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
          (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P := by
  by_cases hji : j = i
  · subst hji
    rw [braidF, if_pos rfl, map_neg, map_mul]
    refine hP.braidElt_mul_F.trans ?_
    exact (neg_mul (α := Module.End k V) _ _).symm
  · have hij : i ≠ j := fun h' => hji h'.symm
    have hnn := neg_nonneg.mpr (C.cartan_nonpos i j hij)
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (-C.cartan i j).toNat = r := ⟨_, rfl⟩
    have har : C.cartan i j = -(r : ℤ) := by
      have := Int.toNat_of_nonneg hnn
      omega
    have hXE : ρ (F k q (RootDatum.rootLattice C) j) * ρ (E k q (RootDatum.rootLattice C) i) =
        ρ (E k q (RootDatum.rootLattice C) i) * ρ (F k q (RootDatum.rootLattice C) j) := by
      rw [← map_mul, ← map_mul, E_mul_F_comm hij]
    have hKX : ρ (K k q (RootDatum.rootLattice C) (single i 1)) *
        ρ (F k q (RootDatum.rootLattice C) j) =
        (((q ^ C.d i : kˣ)) : k) ^ (r : ℤ) •
          (ρ (F k q (RootDatum.rootLattice C) j) *
            ρ (K k q (RootDatum.rootLattice C) (single i 1))) := by
      rw [← map_mul, ← map_mul, ← map_smul, K_single_mul_F i j 1, one_mul, har, neg_neg,
        Units.val_zpow_eq_zpow_val]
    have hS : ∑ l ∈ Finset.range (r + 2), (-1 : k) ^ l •
        (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i)) (r + 1 - l) *
          ρ (F k q (RootDatum.rootLattice C) j) *
          dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i)) l) = 0 := by
      refine sum_dividedPower_mul_dividedPower_eq_zero hP.not_root (n := r + 1) ?_
      have h1 := qSerre_F (k := k) (q := q) (R := RootDatum.rootLattice C) hij
      have h2 : C.serreExp i j = r + 1 := by
        rw [CartanDatum.serreExp, har]
        omega
      rw [h2] at h1
      rw [← map_qSerre, h1, map_zero]
    rw [hP.braidElt_mul_of_commute_E r hXE hKX hS, braidF_eq_sum hq hji, hr]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_mul, map_mul, map_dividedPower, map_dividedPower,
      Units.val_zpow_eq_zpow_val]

omit [DecidableEq I] in
/-- **Lusztig's braid element and the torus** (Lusztig, 37.1.2 and 37.2.3):
`T_i K_μ = K_(s_i μ) T_i` for all `μ` in the root lattice. -/
theorem braidElt_mul_map_K_of_isSl2WeightModule
    (hP : IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) P) (μ : I →₀ ℤ) :
    braidElt (q ^ C.d i)
        (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
        (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P *
        ρ (K k q (RootDatum.rootLattice C) μ) =
      ρ (K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) *
        braidElt (q ^ C.d i)
          (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
          (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P := by
  have hGE : ρ (K k q (RootDatum.rootLattice C) μ) * ρ (E k q (RootDatum.rootLattice C) i) =
      (((q ^ C.d i : kˣ)) : k) ^ (C.simpleCoroot i μ) •
        (ρ (E k q (RootDatum.rootLattice C) i) * ρ (K k q (RootDatum.rootLattice C) μ)) := by
    rw [← map_mul, ← map_mul, ← map_smul, K_mul_E, rootLattice_pairing_eq, zpow_mul,
      zpow_natCast, Units.val_zpow_eq_zpow_val]
  have hGF : ρ (K k q (RootDatum.rootLattice C) μ) * ρ (F k q (RootDatum.rootLattice C) i) =
      (((q ^ C.d i : kˣ)) : k) ^ (-C.simpleCoroot i μ) •
        (ρ (F k q (RootDatum.rootLattice C) i) * ρ (K k q (RootDatum.rootLattice C) μ)) := by
    rw [← map_mul, ← map_mul, ← map_smul, K_mul_F, rootLattice_pairing_eq, ← mul_neg,
      zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]
  have hGK : ρ (K k q (RootDatum.rootLattice C) μ) *
      ρ (K k q (RootDatum.rootLattice C) (single i 1)) =
      ρ (K k q (RootDatum.rootLattice C) (single i 1)) *
        ρ (K k q (RootDatum.rootLattice C) μ) := by
    rw [← map_mul, ← map_mul, K_comm]
  have hDP : ∀ n : ℤ,
      ρ (K k q (RootDatum.rootLattice C) (single i (-C.simpleCoroot i μ))) * P n =
      (((q ^ C.d i : kˣ)) : k) ^ (-(C.simpleCoroot i μ * n)) • P n := by
    intro n
    rw [map_K_single_mul_proj hP, neg_mul]
  rw [hP.braidElt_mul_of_torus (C.simpleCoroot i μ) hGE hGF hGK hDP, ← map_mul, K_mul_K,
    C.rootLatticeReflection_apply, sub_eq_add_neg, ← single_neg]

/-- **Lusztig's braid elements implement the braid operators** (Lusztig, 37.1.2 and 37.2.3).
Let `ρ` be a module over a quantum group at a parameter which is not a root of unity, given by
an algebra map to the endomorphisms of a vector space, and let the projections `P` make it a
module with finitely many weights over the quantum `sl₂` of the index `i`.  Then conjugation by
the braid element of the index `i` is the substitution `T_i`: for every polynomial `x` in the
symbols of the generators, `T_i x = T_i(x) T_i` in the module. -/
theorem braidElt_mul_map_lift_of_isSl2WeightModule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V) (i : I)
    (P : ℤ → Module.End k V)
    (hP : IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) P)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    braidElt (q ^ C.d i)
        (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
        (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P *
        ρ (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
          (Sum.elim (F k q (RootDatum.rootLattice C))
            (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x) =
      ρ (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
          (Sum.elim (F k q (RootDatum.rootLattice C))
            (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
          (braidSubst k q C i x)) *
        braidElt (q ^ C.d i)
          (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
          (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) P := by
  refine FreeAlgebra.induction k _ (fun c => ?_) (fun a => ?_) (fun a b ha hb => ?_)
    (fun a b ha hb => ?_) x
  · rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes c _).symm
  · rcases a with j | j | j | j
    · rw [lift_braidSubst_symbolE hq, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      exact braidElt_mul_map_E_of_isSl2WeightModule hq hP j
    · rw [lift_braidSubst_symbolF hq, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
      exact braidElt_mul_map_F_of_isSl2WeightModule hq hP j
    · rw [lift_braidSubst_symbolK, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr,
        Sum.elim_inl]
      exact braidElt_mul_map_K_of_isSl2WeightModule hP _
    · rw [lift_braidSubst_symbolKinv, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr,
        Sum.elim_inr]
      exact braidElt_mul_map_K_of_isSl2WeightModule hP _
  · rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul,
      map_mul]
  · rw [map_add, map_add, mul_add, ha, hb, map_add, map_add, map_add, add_mul]

end Uq

end QuantumGroup
