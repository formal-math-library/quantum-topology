/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.SymmetricPairClassical
import Mathlib.Algebra.Lie.Classical

/-!
# The generators of Serre's Lie algebra of a Cartan datum

The generators satisfy Serre's relations, and for the datum of type `A₁` they form a basis of a
three-dimensional Lie algebra isomorphic to `𝔰𝔩₂`.

## Main statements

* `QuantumGroup.CartanDatum.ad_pow_serreGenerator_E`, `..._F`: Serre's relations.
* `QuantumGroup.CartanDatum.finrank_serre_typeA_one`: `𝔰𝔩₂` has dimension `3`.
* `QuantumGroup.CartanDatum.exists_lieEquiv_sl_two`: it is `𝔰𝔩₂` of matrices, generator by
  generator.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

open CartanMatrix Gauge

section Serre

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- Serre's relation between the `e`'s: `ad (e_i) ^ (1 - a_ij) e_j = 0` for `i ≠ j`. -/
theorem ad_pow_serreGenerator_E {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ _ (C.serreGenerator (.E i)) ^ (1 - C.cartan i j).toNat)
      (C.serreGenerator (.E j)) = 0 := by
  have hmem : Relations.adE ℂ C.cartan (i, j) ∈ Relations.toSet ℂ C.cartan :=
    Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have h0 := serreMk_eq_zero_of_mem C.cartan hmem
  rw [Relations.adE, Function.uncurry_apply_pair] at h0
  have hk : ∀ (n : ℕ) (y : FreeLieAlgebra ℂ (Generators I)),
      serreMk C.cartan ((LieAlgebra.ad ℂ _ (FreeLieAlgebra.of ℂ (Generators.E i)) ^ n) y) =
        (LieAlgebra.ad ℂ _ (C.serreGenerator (.E i)) ^ n) (serreMk C.cartan y) := fun n => by
    induction n with
    | zero => exact fun y => rfl
    | succ n ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  have hn : (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 := by
    have := C.cartan_nonpos i j hij
    omega
  rw [hn, pow_succ, Module.End.mul_apply]
  exact (hk _ _).symm.trans h0

/-- Serre's relation between the `f`'s: `ad (f_i) ^ (1 - a_ij) f_j = 0` for `i ≠ j`. -/
theorem ad_pow_serreGenerator_F {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ _ (C.serreGenerator (.F i)) ^ (1 - C.cartan i j).toNat)
      (C.serreGenerator (.F j)) = 0 := by
  have hmem : Relations.adF ℂ C.cartan (i, j) ∈ Relations.toSet ℂ C.cartan :=
    Or.inr ⟨(i, j), rfl⟩
  have h0 := serreMk_eq_zero_of_mem C.cartan hmem
  rw [Relations.adF, Function.uncurry_apply_pair] at h0
  have hk : ∀ (n : ℕ) (y : FreeLieAlgebra ℂ (Generators I)),
      serreMk C.cartan ((LieAlgebra.ad ℂ _ (FreeLieAlgebra.of ℂ (Generators.F i)) ^ n) y) =
        (LieAlgebra.ad ℂ _ (C.serreGenerator (.F i)) ^ n) (serreMk C.cartan y) := fun n => by
    induction n with
    | zero => exact fun y => rfl
    | succ n ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  have hn : (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 := by
    have := C.cartan_nonpos i j hij
    omega
  rw [hn, pow_succ, Module.End.mul_apply]
  exact (hk _ _).symm.trans h0

end Serre

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of `A₁` is `𝔰𝔩₂`, with `e`, `f`, `h` going to the standard matrices. -/
theorem exists_lieEquiv_sl_two :
    ∃ φ : Matrix.ToLieAlgebra ℂ (typeA 1).cartan ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ,
      (φ ((typeA 1).serreGenerator (.E 0)) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 0, 0] ∧
      (φ ((typeA 1).serreGenerator (.F 0)) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] ∧
      (φ ((typeA 1).serreGenerator (.H 0)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] := by
  obtain ⟨φ, hφ, hH, hE, hF⟩ := Gauge.exists_serre_lift_sl2
  have hinj := injective_of_serre_lift_sl2 φ hH hE hF
  have hmem : ∀ x, φ x ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := fun x =>
    trace_eq_zero_of_serre_lift_A1 φ hφ x
  let ψ : Matrix.ToLieAlgebra ℂ (typeA 1).cartan →ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
    { toFun := fun x => ⟨φ x, hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add φ x y)
      map_smul' := fun c x => Subtype.ext (map_smul φ c x)
      map_lie' := fun {x y} => Subtype.ext ((hφ x y).trans (Ring.lie_def _ _).symm) }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun x y h => hinj (congrArg Subtype.val h), fun M => ?_⟩
    have hM := (span_sl2_eq (M : Matrix (Fin 2) (Fin 2) ℂ)).2 M.2
    obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.1 hM
    refine ⟨a • serreH (CartanMatrix.A 1) 0 + b • serreE (CartanMatrix.A 1) 0 +
      c • serreF (CartanMatrix.A 1) 0, Subtype.ext ?_⟩
    show φ _ = _
    rw [map_add, map_add, map_smul, map_smul, map_smul, hH, hE, hF]
    exact habc
  exact ⟨LieEquiv.ofBijective ψ hbij, hE, hF, hH⟩

/-- The Lie algebra of `A₁` is spanned by `e`, `f` and `h` and has dimension `3`. -/
theorem finrank_serre_typeA_one :
    Module.finrank ℂ (Matrix.ToLieAlgebra ℂ (typeA 1).cartan) = 3 ∧
      Submodule.span ℂ (Set.range fun x => (typeA 1).serreGenerator x) = ⊤ := by
  have hle : Submodule.span ℂ (Set.range fun x => (typeA 1).serreGenerator x) = ⊤ := by
    refine eq_top_iff.2 (serreA1_span_eq_top.ge.trans (Submodule.span_mono ?_))
    rintro x (rfl | rfl | rfl)
    exacts [⟨.H 0, rfl⟩, ⟨.E 0, rfl⟩, ⟨.F 0, rfl⟩]
  obtain ⟨φ, -⟩ := exists_lieEquiv_sl_two
  refine ⟨?_, hle⟩
  rw [φ.toLinearEquiv.finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin 2) ℂ ℂ) = ⊤ :=
    LinearMap.range_eq_top.2 fun z => ⟨!![z, 0; 0, 0], by simp [Matrix.trace_fin_two]⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin] at h
  change Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)) = 3
  omega

end QuantumGroup.CartanDatum

end
