/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.HopfAutomorphism.GroupLike
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Operator
import Canon.QuantumGroup.IntegrableRep

/-!
# Twisting finite-dimensional representations by bialgebra automorphisms

Let `ψ` be an injective algebra endomorphism of `U_q(𝔤)` that commutes with the comultiplication,
for instance a Hopf algebra automorphism, and let `q` be no root of unity.  The twist `ρ ∘ ψ` of
a finite-dimensional sum of weight spaces is again one, and the `E_i`, `F_i` act nilpotently.  So
twisting preserves the finite-dimensional objects of `O_int`.

## Main statements

* `QuantumGroup.Uq.iSup_weightSpace_comp_eq_top`.
* `QuantumGroup.Uq.exists_pow_comp_E_eq_zero`, `QuantumGroup.Uq.exists_pow_comp_F_eq_zero`.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {V : Type*}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- In a finite-dimensional representation every `E_i` composed with `ψ` is nilpotent. -/
theorem exists_pow_comp_E_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (ψ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) (i : I)
    (v : V) : ∃ n : ℕ, (ρ (ψ (E k q (RootDatum.rootLattice C) i)) ^ n) v = 0 := by
  have : FiniteDimensional k (RepModule (ρ.comp ψ)) := inferInstanceAs (FiniteDimensional k V)
  obtain ⟨n, hn⟩ := exists_E_pow_smul_eq_zero_of_finiteDimensional
    (M := RepModule (ρ.comp ψ)) (C := C) hq i v
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_pow]
  exact hn

/-- In a finite-dimensional representation every `F_i` composed with `ψ` is nilpotent. -/
theorem exists_pow_comp_F_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (ψ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) (i : I)
    (v : V) : ∃ n : ℕ, (ρ (ψ (F k q (RootDatum.rootLattice C) i)) ^ n) v = 0 := by
  have : FiniteDimensional k (RepModule (ρ.comp ψ)) := inferInstanceAs (FiniteDimensional k V)
  obtain ⟨n, hn⟩ := exists_F_pow_smul_eq_zero_of_finiteDimensional
    (M := RepModule (ρ.comp ψ)) (C := C) hq i v
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_pow]
  exact hn

/-- **The twist of a finite-dimensional sum of weight spaces is one.** -/
theorem iSup_weightSpace_comp_eq_top (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (hV : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) = ⊤)
    (ψ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hψ : Function.Injective ψ)
    (hΔ : (comulOp k q (RootDatum.rootLattice C)).comp ψ =
      (Algebra.TensorProduct.map ψ ψ).comp (comulOp k q (RootDatum.rootLattice C))) :
    ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule (ρ.comp ψ)) (C.weight x) =
      ⊤ := by
  classical
  obtain ⟨f, -, hf⟩ := exists_addMonoidHom_map_K
    (h := (Finsupp.liftAddHom fun _ : I => AddMonoidHom.id ℤ)) (fun i => by
      simp [RootDatum.rootLattice]) ψ hψ hΔ
  have : FiniteDimensional k (RepModule (ρ.comp ψ)) := inferInstanceAs (FiniteDimensional k V)
  refine eq_top_iff.2 ((le_of_eq hV.symm).trans (iSup_le fun x v hv => ?_))
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  let wt : (I →₀ ℤ) →+ ℤ := (C.weight x).comp f
  have hw : (v : RepModule (ρ.comp ψ)) ∈
      weightSpace q (RootDatum.rootLattice C) (RepModule (ρ.comp ψ)) wt := fun μ => by
    change ρ (ψ (K k q (RootDatum.rootLattice C) μ)) v = _
    rw [hf]
    exact hv (f μ)
  have hdvd : ∀ j, (C.d j : ℤ) ∣ wt ((RootDatum.rootLattice C).root j) := fun j =>
    dvd_weight_root (V := RepModule (ρ.comp ψ)) (zpow_ne_one_of_pow_ne_one hq) j
      (exists_E_pow_smul_eq_zero_of_finiteDimensional (M := RepModule (ρ.comp ψ)) hq j)
      (exists_F_pow_smul_eq_zero_of_finiteDimensional (M := RepModule (ρ.comp ψ)) hq j) hw hv0
  rw [eq_weight_div_of_dvd hdvd] at hw
  exact le_iSup (fun y : I → ℤ =>
    weightSpace q (RootDatum.rootLattice C) (RepModule (ρ.comp ψ)) (C.weight y)) _ hw

end QuantumGroup.Uq

end
