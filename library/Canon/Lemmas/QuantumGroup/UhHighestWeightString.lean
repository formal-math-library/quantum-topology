/-
The string of a highest weight vector of the h-adic quantum group of `sl₂`.
-/
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Canon.Lemmas.QuantumGroup.UhTwistedString
import Canon.Lemmas.QuantumGroup.UhStandardRep
import Canon.Lemmas.QuantumGroup.UhCyclicVector

/-!
# Highest weight vectors of `U_h(sl₂)` in free modules of finite rank

Let `U_h(sl₂)`, at `v = e^{h/2}`, act on a free module `V` of finite rank over `k⟦X⟧`, for a
field `k` of characteristic zero, and let `v₀ ≠ 0` be a vector with `E v₀ = 0` and
`H v₀ = n v₀` that generates `V` under the algebra.

* `QuantumGroup.UhB.highestWeight_string`: `F^(n+1) v₀ = 0`, and `v₀, F v₀, …, F^n v₀` are
  linearly independent and span `V`.  The vectors `F^l v₀` are eigenvectors of `K` for the
  pairwise distinct eigenvalues `v^(n-2l)`, so only finitely many are non-zero; the first that
  vanishes is `F^(n+1) v₀`, since `E F^(l+1) v₀ = [l+1] [n-l] F^l v₀`; and their span is stable
  under `E`, `F`, `H` and contains `v₀`.
* `QuantumGroup.UhB.exists_basis_twistedDividedPower_apply`: the vectors `F̃^(a) v₀`,
  `0 ≤ a ≤ n`, with `F̃^(a) = v^(-a(a-1)/2) F^(a) K^a`, are a basis of `V`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section Injective

variable (k : Type*) [Field k] [CharZero k]

/-- The powers of `v = e^{h/2}` are pairwise distinct. -/
theorem q_halfParameter_zpow_injective {a b : ℤ}
    (h : ((q k (halfParameter k) ^ a : (k⟦X⟧)ˣ) : k⟦X⟧) =
      ((q k (halfParameter k) ^ b : (k⟦X⟧)ˣ) : k⟦X⟧)) : a = b := by
  by_contra hab
  refine q_zpow_sub_one_ne_zero (constantCoeff_halfParameter_ne_zero k)
    (a := a - b) (sub_ne_zero.2 hab) ?_
  rw [zpow_sub, Units.ext h, mul_inv_cancel, Units.val_one, sub_self]

end Injective

section WeightVectors

variable {k : Type*} [CommRing k] [Algebra ℚ k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
  {ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V} {v₀ : V}

/-- **The action of `H` on the string.**  If `H v₀ = c v₀` then `H F^a v₀ = (c - 2a) F^a v₀`. -/
theorem map_H_apply_map_F_pow {c : k⟦X⟧}
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = c • v₀) (a : ℕ) :
    ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0)
        ((ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀) =
      (c - 2 * (a : k⟦X⟧)) • (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀ := by
  induction a with
  | zero => simpa using hH
  | succ a ih =>
    have h1 := congrArg (fun u => ρ u
        ((ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀))
      (H_mul_F_sub k (CartanDatum.typeA 1) (halfParameter k) 0 0)
    simp only [map_sub, map_mul, map_neg, map_zsmul, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      (CartanDatum.typeA 1).cartan_diag] at h1
    rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.1 h1, ih, map_smul,
      ← Int.cast_smul_eq_zsmul k⟦X⟧ (2 : ℤ), ← neg_smul, ← add_smul]
    congr 1
    push_cast
    ring

end WeightVectors

variable {k : Type*} [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
  [Module.Free k⟦X⟧ V] [Module.Finite k⟦X⟧ V]
  {ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V} {n : ℕ} {v₀ : V}

omit [Module.Free k⟦X⟧ V] in
/-- `K = v^H`: in a finitely generated module, a vector with `H v₀ = n v₀` satisfies
`K v₀ = v^n v₀`. -/
theorem map_K_apply_of_map_H_apply_of_finite
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = (n : k⟦X⟧) • v₀) :
    ρ (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) v₀ =
      ((q k (halfParameter k) ^ (n : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • v₀ := by
  have hHd : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V := by
    rw [← PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have hK := map_K_apply_of_map_H_apply_natCast hH
  rwa [q_pow_d_typeA_one] at hK

/-- **The action of `E` on the string.**  If `E v₀ = 0` and `H v₀ = n v₀` then
`E F^(a+1) v₀ = [a+1] [n-a] F^a v₀`, with the quantum integers at `v`. -/
theorem map_E_apply_map_F_pow_succ
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = 0)
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = (n : k⟦X⟧) • v₀) (a : ℕ) :
    ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0)
        ((ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a + 1)) v₀) =
      (qInt (q k (halfParameter k)) ((a : ℤ) + 1) *
          qInt (q k (halfParameter k)) ((n : ℤ) - a)) •
        (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀ := by
  have hK := map_K_apply_of_map_H_apply_of_finite hH
  have hKF := map_K_mul_map_F (CartanDatum.typeA 1) (halfParameter k) ρ 0
  have hK'K := map_K_inv_mul_map_K (CartanDatum.typeA 1) (halfParameter k) ρ 0
  have hef := map_smul_E_mul_map_F_sub (CartanDatum.typeA 1) (halfParameter k) ρ 0
  rw [q_pow_d_typeA_one] at hKF hef
  have hv : ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) -
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ≠ 0 := by
    intro h
    have h1 : ((q k (halfParameter k) ^ (1 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) =
        ((q k (halfParameter k) ^ (-1 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) := by
      rw [zpow_one, zpow_neg_one]
      exact sub_eq_zero.1 h
    exact absurd (q_halfParameter_zpow_injective k h1) (by norm_num)
  have hE' : ρ ((((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) -
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        E k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = 0 := by
    rw [map_smul, LinearMap.smul_apply, hE, smul_zero]
  have h1 := raise_pow_succ_apply hKF hK'K hef hE' hK a
  rw [map_smul, LinearMap.smul_apply, ← sub_inv_mul_qInt, ← mul_assoc,
    mul_comm (qInt _ _), mul_assoc, mul_smul] at h1
  exact smul_right_injective V hv h1

/-- **The string of a highest weight vector of `U_h(sl₂)`.**  Let `U_h(sl₂)`, at `v = e^{h/2}`,
act on a free module `V` of finite rank over `k⟦X⟧`, and let `v₀ ≠ 0` be a vector with
`E v₀ = 0` and `H v₀ = n v₀` that generates `V`.  Then `F^(n+1) v₀ = 0`, and the vectors
`v₀, F v₀, …, F^n v₀` are linearly independent and span `V`. -/
theorem highestWeight_string (h0 : v₀ ≠ 0)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = 0)
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = (n : k⟦X⟧) • v₀)
    (hgen : ∀ w : V, ∃ x : UhB k (CartanDatum.typeA 1) (halfParameter k), ρ x v₀ = w) :
    (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (n + 1)) v₀ = 0 ∧
      LinearIndependent k⟦X⟧ (fun a : Fin (n + 1) =>
        (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀) ∧
      Submodule.span k⟦X⟧ (Set.range fun a : Fin (n + 1) =>
        (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀) = ⊤ := by
  classical
  have hK := map_K_apply_of_map_H_apply_of_finite hH
  have hKF := map_K_mul_map_F (CartanDatum.typeA 1) (halfParameter k) ρ 0
  rw [q_pow_d_typeA_one] at hKF
  -- the weights of the string and the action of `E`
  have hw := fun l : ℕ => weight_pow_apply hKF hK l
  have he := fun l : ℕ => map_E_apply_map_F_pow_succ hE hH l
  have hqInt : ∀ a : ℤ, a ≠ 0 → qInt (q k (halfParameter k)) a ≠ 0 := by
    intro a ha h
    have h1 := sub_inv_mul_qInt (q k (halfParameter k)) a
    rw [h, mul_zero] at h1
    have h2 := q_halfParameter_zpow_injective k (sub_eq_zero.1 h1.symm)
    omega
  -- the string is finite
  have hfin : ∃ N : ℕ, (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ N) v₀ = 0 := by
    by_contra hne
    have hne' : ∀ N : ℕ, (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ N) v₀ ≠ 0 :=
      fun N hN => hne ⟨N, hN⟩
    have hli : LinearIndependent k⟦X⟧ (fun a : Fin (Module.finrank k⟦X⟧ V + 1) =>
        (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀) := by
      refine Module.End.eigenvectors_linearIndependent'
        (ρ (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)))
        (fun a : Fin (Module.finrank k⟦X⟧ V + 1) =>
          ((q k (halfParameter k) ^ ((n : ℤ) - 2 * ((a : ℕ) : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧))
        (fun a b hab => ?_) _ fun a => ⟨Module.End.mem_eigenspace_iff.2 (hw a), hne' a⟩
      have h1 := q_halfParameter_zpow_injective k hab
      exact Fin.ext (by omega)
    have h1 := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at h1
    omega
  -- its length is `n + 1`
  have hlen : (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ n) v₀ ≠ 0 ∧
      (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (n + 1)) v₀ = 0 := by
    have hj := Nat.find_spec hfin
    cases hj' : Nat.find hfin with
    | zero =>
      rw [hj'] at hj
      exact absurd (by simpa using hj) h0
    | succ l =>
      rw [hj'] at hj
      have hl0 : (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ l) v₀ ≠ 0 :=
        Nat.find_min hfin (by omega)
      have h1 := he l
      rw [hj, map_zero] at h1
      have h2 := (smul_eq_zero_iff_left hl0).1 h1.symm
      have h3 := (mul_eq_zero.1 h2).resolve_left (hqInt _ (by omega))
      have h4 : (n : ℤ) - l = 0 := by
        by_contra h5
        exact hqInt _ h5 h3
      obtain rfl : l = n := by omega
      exact ⟨hl0, hj⟩
  have hne : ∀ a : ℕ, a ≤ n →
      (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀ ≠ 0 := by
    intro a ha h
    refine hlen.1 ?_
    obtain ⟨c, rfl⟩ : ∃ c, n = c + a := ⟨n - a, by omega⟩
    rw [pow_add, Module.End.mul_apply, h, map_zero]
  refine ⟨hlen.2, ?_, ?_⟩
  · refine Module.End.eigenvectors_linearIndependent'
      (ρ (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
        UhB k (CartanDatum.typeA 1) (halfParameter k)))
      (fun a : Fin (n + 1) =>
        ((q k (halfParameter k) ^ ((n : ℤ) - 2 * ((a : ℕ) : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧))
      (fun a b hab => ?_) _
      fun a => ⟨Module.End.mem_eigenspace_iff.2 (hw a), hne a (Nat.lt_succ_iff.1 a.isLt)⟩
    have h1 := q_halfParameter_zpow_injective k hab
    exact Fin.ext (by omega)
  · -- the span of the string is stable under the generators
    have hmem : ∀ a : ℕ, (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀ ∈
        Submodule.span k⟦X⟧ (Set.range fun a : Fin (n + 1) =>
          (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀) := by
      intro a
      by_cases ha : a ≤ n
      · exact Submodule.subset_span ⟨⟨a, Nat.lt_succ_iff.2 ha⟩, rfl⟩
      · obtain ⟨c, rfl⟩ : ∃ c, a = c + (n + 1) := ⟨a - (n + 1), by omega⟩
        rw [pow_add, Module.End.mul_apply, hlen.2, map_zero]
        exact Submodule.zero_mem _
    have hstab : ∀ T : Module.End k⟦X⟧ V,
        (∀ a : ℕ, T ((ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀) ∈
          Submodule.span k⟦X⟧ (Set.range fun a : Fin (n + 1) =>
            (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀)) →
        ∀ w ∈ Submodule.span k⟦X⟧ (Set.range fun a : Fin (n + 1) =>
            (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀),
          T w ∈ Submodule.span k⟦X⟧ (Set.range fun a : Fin (n + 1) =>
            (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀) := by
      intro T hT w hw'
      have hle : Submodule.span k⟦X⟧ (Set.range fun a : Fin (n + 1) =>
          (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀) ≤
          (Submodule.span k⟦X⟧ (Set.range fun a : Fin (n + 1) =>
            (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ (a : ℕ)) v₀)).comap T := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, rfl⟩
        exact hT a
      exact hle hw'
    refine eq_top_of_generator_mem ρ (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (by simpa using hmem 0) hgen
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine hstab _ fun a => ?_
      cases a with
      | zero =>
        rw [pow_zero, Module.End.one_apply, hE]
        exact Submodule.zero_mem _
      | succ a =>
        rw [he a]
        exact Submodule.smul_mem _ _ (hmem a)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine hstab _ fun a => ?_
      rw [← Module.End.mul_apply, ← pow_succ']
      exact hmem (a + 1)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine hstab _ fun a => ?_
      rw [map_H_apply_map_F_pow hH]
      exact Submodule.smul_mem _ _ (hmem a)

/-- **The weight basis of a highest weight vector of `U_h(sl₂)`.**  Under the hypotheses of
`QuantumGroup.UhB.highestWeight_string`, the vectors `F̃^(a) v₀`, `0 ≤ a ≤ n`, where
`F̃^(a) = v^(-a(a-1)/2) F^(a) K^a`, are a basis of `V`. -/
theorem exists_basis_twistedDividedPower_apply (h0 : v₀ ≠ 0)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = 0)
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = (n : k⟦X⟧) • v₀)
    (hgen : ∀ w : V, ∃ x : UhB k (CartanDatum.typeA 1) (halfParameter k), ρ x v₀ = w) :
    ∃ b : Module.Basis (Fin (n + 1)) k⟦X⟧ V, ∀ a : Fin (n + 1),
      b a = ρ (twistedDividedPower (q k (halfParameter k))
        (F k (CartanDatum.typeA 1) (halfParameter k) 0)
        (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) (a : ℕ)) v₀ := by
  obtain ⟨-, hli, hsp⟩ := highestWeight_string h0 hE hH hgen
  have hK := map_K_apply_of_map_H_apply_of_finite hH
  have hu := fun j : ℕ => isUnit_qFactorial_q_pow k (halfParameter k) 1 j
  simp only [pow_one] at hu
  refine ⟨(Module.Basis.mk hli (le_of_eq hsp.symm)).unitsSMul fun a =>
    (q k (halfParameter k))⁻¹ ^ ((a : ℕ) * ((a : ℕ) - 1) / 2) * (hu a).unit⁻¹ *
      q k (halfParameter k) ^ ((n : ℤ) * ((a : ℕ) : ℤ)), fun a => ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.mk_apply, map_twistedDividedPower,
    twistedDividedPower_apply_of_weight hK, Units.smul_def, Units.val_mul, Units.val_mul,
    ← Ring.inverse_unit, IsUnit.unit_spec]

/-- **Uniqueness of the module of a highest weight vector of `U_h(sl₂)`.**  Two free modules of
finite rank over `k⟦X⟧`, each generated by a non-zero vector killed by `E` on which `H` acts by
the same natural number `n`, are isomorphic as representations of `U_h(sl₂)`, by an isomorphism
that carries one of the two vectors to the other. -/
theorem exists_linearEquiv_of_highestWeight {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W]
    [Module.Free k⟦X⟧ W] [Module.Finite k⟦X⟧ W]
    {σ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ W} {w₀ : W}
    (h0 : v₀ ≠ 0) (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = 0)
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = (n : k⟦X⟧) • v₀)
    (hgen : ∀ w : V, ∃ x : UhB k (CartanDatum.typeA 1) (halfParameter k), ρ x v₀ = w)
    (h0' : w₀ ≠ 0) (hE' : σ (E k (CartanDatum.typeA 1) (halfParameter k) 0) w₀ = 0)
    (hH' : σ (H k (CartanDatum.typeA 1) (halfParameter k) 0) w₀ = (n : k⟦X⟧) • w₀)
    (hgen' : ∀ w : W, ∃ x : UhB k (CartanDatum.typeA 1) (halfParameter k), σ x w₀ = w) :
    ∃ e : V ≃ₗ[k⟦X⟧] W, e v₀ = w₀ ∧
      ∀ (x : UhB k (CartanDatum.typeA 1) (halfParameter k)) (v : V), e (ρ x v) = σ x (e v) := by
  obtain ⟨hF, hli, hsp⟩ := highestWeight_string h0 hE hH hgen
  obtain ⟨hF', hli', hsp'⟩ := highestWeight_string h0' hE' hH' hgen'
  -- the equivalence carrying the string of `v₀` to the string of `w₀`
  have heb : ∀ a : ℕ, a ≤ n →
      (Module.Basis.mk hli (le_of_eq hsp.symm)).equiv (Module.Basis.mk hli' (le_of_eq hsp'.symm))
          (Equiv.refl _) ((ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀) =
        (σ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) w₀ := by
    intro a ha
    have h1 := (Module.Basis.mk hli (le_of_eq hsp.symm)).equiv_apply
      (⟨a, Nat.lt_succ_iff.2 ha⟩ : Fin (n + 1)) (Module.Basis.mk hli' (le_of_eq hsp'.symm))
      (Equiv.refl _)
    rwa [Module.Basis.mk_apply, Equiv.refl_apply, Module.Basis.mk_apply] at h1
  generalize (Module.Basis.mk hli (le_of_eq hsp.symm)).equiv
    (Module.Basis.mk hli' (le_of_eq hsp'.symm)) (Equiv.refl _) = e at heb
  -- it commutes with the generators
  have hext : ∀ (T : Module.End k⟦X⟧ V) (T' : Module.End k⟦X⟧ W),
      (∀ a : ℕ, a ≤ n → e (T ((ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) v₀)) =
        T' ((σ (F k (CartanDatum.typeA 1) (halfParameter k) 0) ^ a) w₀)) →
      ∀ v : V, e (T v) = T' (e v) := by
    intro T T' hT v
    have h1 : e.toLinearMap ∘ₗ T = T' ∘ₗ e.toLinearMap := by
      refine (Module.Basis.mk hli (le_of_eq hsp.symm)).ext fun a => ?_
      rw [Module.Basis.mk_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      exact (hT a (Nat.lt_succ_iff.1 a.isLt)).trans
        (congrArg T' (heb a (Nat.lt_succ_iff.1 a.isLt)).symm)
    exact congrArg (fun g : V →ₗ[k⟦X⟧] W => g v) h1
  have hEe := hext (ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0))
    (σ (E k (CartanDatum.typeA 1) (halfParameter k) 0)) fun a ha => by
      cases a with
      | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply, hE, hE',
          map_zero]
      | succ a =>
        rw [map_E_apply_map_F_pow_succ hE hH, map_E_apply_map_F_pow_succ hE' hH', map_smul,
          heb a (by omega)]
  have hFe := hext (ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0))
    (σ (F k (CartanDatum.typeA 1) (halfParameter k) 0)) fun a ha => by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ']
      by_cases ha' : a + 1 ≤ n
      · exact heb (a + 1) ha'
      · obtain rfl : a = n := by omega
        rw [hF, hF', map_zero]
  have hHe := hext (ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0))
    (σ (H k (CartanDatum.typeA 1) (halfParameter k) 0)) fun a ha => by
      rw [map_H_apply_map_F_pow hH, map_H_apply_map_F_pow hH', map_smul, heb a ha]
  -- hence with the whole algebra
  have hHd : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) (Module.End k⟦X⟧ W) := by
    rw [← PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have hconj : ∀ (g : UhB k (CartanDatum.typeA 1) (halfParameter k)),
      (∀ v : V, e (ρ g v) = σ g (e v)) →
      ((e.conjAlgEquiv k⟦X⟧ : Module.End k⟦X⟧ V ≃ₐ[k⟦X⟧] Module.End k⟦X⟧ W) :
          Module.End k⟦X⟧ V →ₐ[k⟦X⟧] Module.End k⟦X⟧ W).comp ρ g = σ g := by
    intro g hg
    refine LinearMap.ext fun w => ?_
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hg,
      LinearEquiv.apply_symm_apply]
  have key : ((e.conjAlgEquiv k⟦X⟧ : Module.End k⟦X⟧ V ≃ₐ[k⟦X⟧] Module.End k⟦X⟧ W) :
      Module.End k⟦X⟧ V →ₐ[k⟦X⟧] Module.End k⟦X⟧ W).comp ρ = σ := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hconj _ hEe
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hconj _ hFe
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hconj _ hHe
  refine ⟨e, by simpa using heb 0 (Nat.zero_le n), fun x v => ?_⟩
  have h1 := congrArg (fun φ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧]
    Module.End k⟦X⟧ W => φ x (e v)) key
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
  exact h1

end UhB

end QuantumGroup
