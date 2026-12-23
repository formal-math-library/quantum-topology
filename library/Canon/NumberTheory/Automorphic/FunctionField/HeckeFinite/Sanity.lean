import Canon.NumberTheory.Automorphic.FunctionField.HeckeFinite
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Finiteness.Nakayama

noncomputable section

open scoped TensorProduct

namespace AlgebraicGeometry.Chtouca.Sanity

open AlgebraicGeometry.Chtouca

/-- The single Hecke operator `v ↦ v/2` on a `ℚ`-module. -/
abbrev halfOp (V : Type*) [AddCommGroup V] [Module ℚ V] : Unit → Module.End ℚ V :=
  fun _ => (2⁻¹ : ℚ) • LinearMap.id

/-- The single Hecke operator `v ↦ 2v` on a `ℚ`-module. -/
abbrev doubleOp (V : Type*) [AddCommGroup V] [Module ℚ V] : Unit → Module.End ℚ V :=
  fun _ => (2 : ℚ) • LinearMap.id

/-- The constant stalks `ℚ` over the points `Unit → Unit` and truncations `Unit`. -/
abbrev constStalk : (Unit → Unit) → Unit → Type := fun _ _ => ℚ

/-- The identity transition maps of `constStalk`. -/
abbrev constTr : ∀ x μ ν, μ ≤ ν → constStalk x μ →ₗ[ℚ] constStalk x ν :=
  fun _ _ _ _ => LinearMap.id

instance : DirectedSystem (constStalk fun _ => ()) fun i j h => constTr (fun _ => ()) i j h :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- For `O_E = ℤ` and the operator `1/2` on a `ℚ`-module, only `0` is Hecke-finite (finiteness is
over `O_E`: a `ℚ`-line is stable under `1/2`, a finitely generated `ℤ`-module is not).
Catalogue: nt-def-hecke-finite-element-of-the-cohomology-of-chtoucas. -/
theorem isHeckeFinite_half_iff {V : Type*} [AddCommGroup V] [Module ℚ V] (v : V) :
    IsHeckeFinite ℤ (halfOp V) v ↔ v = 0 := by
  constructor
  · rintro ⟨M, hM, hT, hv⟩
    have hle : M ≤ Ideal.span {(2 : ℤ)} • M := by
      intro m hm
      have h2 : m = (2 : ℤ) • halfOp V () m := by
        show m = (2 : ℤ) • ((2⁻¹ : ℚ) • m)
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
        norm_num
      rw [h2]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) (hT () m hm)
    obtain ⟨r, hr, hr0⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ M hM hle
    have hrv : (r : ℚ) • v = 0 := by rw [Int.cast_smul_eq_zsmul]; exact hr0 v hv
    have hr' : (r : ℚ) ≠ 0 := by
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨k, hk⟩ := hr
      exact Int.cast_ne_zero.2 (by omega)
    rw [← inv_smul_smul₀ hr' v, hrv, smul_zero]
  · rintro rfl
    exact ⟨⊥, Submodule.fg_bot, fun _ m hm => by
      rw [Submodule.mem_bot] at hm ⊢
      rw [hm, map_zero], Submodule.zero_mem _⟩

/-- For the operator `2`, every vector `v` of a `ℚ`-module is Hecke-finite (`ℤ ∙ v` is stable).
Catalogue: nt-def-hecke-finite-element-of-the-cohomology-of-chtoucas. -/
theorem isHeckeFinite_double {V : Type*} [AddCommGroup V] [Module ℚ V] (v : V) :
    IsHeckeFinite ℤ (doubleOp V) v :=
  ⟨ℤ ∙ v, Submodule.fg_span_singleton v, fun _ m hm => by
    show (2 : ℚ) • m ∈ ℤ ∙ v
    rw [two_smul]
    exact Submodule.add_mem _ hm hm, Submodule.mem_span_singleton_self v⟩

/-- With no Hecke operators every vector is Hecke-finite.
Catalogue: nt-def-hecke-finite-element-of-the-cohomology-of-chtoucas. -/
theorem isHeckeFinite_of_isEmpty {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : Empty → Module.End ℚ V) (v : V) : IsHeckeFinite ℤ T v :=
  ⟨ℤ ∙ v, Submodule.fg_span_singleton v, fun i => i.elim, Submodule.mem_span_singleton_self v⟩

/-- The Hecke-finite part of `ℚ` for `O_E = ℤ` and `T = 1/2` is `0`.
Catalogue: nt-def-hecke-finite-subspace-of-the-generalized-cohomology-chapter. -/
theorem heckeFinitePart_half : heckeFinitePart ℤ (halfOp ℚ) = ⊥ :=
  eq_bot_iff.2 fun v hv => (Submodule.mem_bot ℚ).2 ((isHeckeFinite_half_iff v).1 hv)

/-- The Hecke-finite part of `ℚ` for `O_E = ℤ` and `T = 2` is all of `ℚ`.
Catalogue: nt-def-hecke-finite-subspace-of-the-generalized-cohomology-chapter. -/
theorem heckeFinitePart_double : heckeFinitePart ℤ (doubleOp ℚ) = ⊤ :=
  eq_top_iff.2 fun v _ => isHeckeFinite_double v

/-- For constant stalks `ℚ` and `T = 1/2`, the class of `1` in the colimit at the diagonal point is
not in `H_{I,W}` (it is nonzero, and `H_{I,W} = 0`).
Catalogue: nt-def-the-e-vector-space-h-i-w. -/
theorem diagonalHeckeFinitePart_half :
    Module.DirectLimit.of ℚ Unit _ (constTr fun _ => ()) () (1 : ℚ) ∉
      diagonalHeckeFinitePart ℤ constStalk constTr () (halfOp _) := by
  intro h
  obtain ⟨j, hj, hj0⟩ := Module.DirectLimit.of.zero_exact ((isHeckeFinite_half_iff _).1 h)
  exact one_ne_zero hj0

/-- For constant stalks `ℚ` and `T = 2`, `H_{I,W}` is the whole colimit at the diagonal point.
Catalogue: nt-def-the-e-vector-space-h-i-w. -/
theorem diagonalHeckeFinitePart_double :
    diagonalHeckeFinitePart ℤ constStalk constTr () (doubleOp _) = ⊤ :=
  eq_top_iff.2 fun v _ => isHeckeFinite_double v

/-- For `M = ℤ`, the integral structure of `ℚ ⊗_ℤ ℤ ≅ ℚ` is `ℤ ⊆ ℚ`, not all of `ℚ`.
Catalogue: nt-con-o-e-integral-structure-on-the-cohomology-sheaves-h-0-e-n-i-w. -/
theorem integralStructure_int :
    (integralStructure ℤ ℚ ℤ).map (TensorProduct.rid ℤ ℚ).toLinearMap =
      LinearMap.range (Algebra.linearMap ℤ ℚ) := by
  rw [integralStructure, ← LinearMap.range_comp]
  congr 1
  ext
  simp

/-- The integral structure kills torsion: for `M = ℤ/2` it is `0`.
Catalogue: nt-con-o-e-integral-structure-on-the-cohomology-sheaves-h-0-e-n-i-w. -/
theorem integralStructure_zmod_two : integralStructure ℤ ℚ (ZMod 2) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨m, rfl⟩
  rw [Submodule.mem_bot, TensorProduct.mk_apply]
  have h2 : (2 : ℤ) • m = 0 := by
    rw [zsmul_eq_mul, Int.cast_ofNat]
    exact mul_eq_zero_of_left (by decide) m
  have h : (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] m) = 0 := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      show (2 : ℚ) = (2 : ℤ) • (1 : ℚ) by norm_num, TensorProduct.smul_tmul, h2,
      TensorProduct.tmul_zero]
  rw [← inv_smul_smul₀ (two_ne_zero : (2 : ℚ) ≠ 0) ((1 : ℚ) ⊗ₜ[ℤ] m), h, smul_zero]

/-- For `T = 2` on `ℚ` with integral structure `ℤ`, the Hecke-finite `ℤ`-submodule is `ℤ` (so it
does not contain `1/2`, which is Hecke-finite).
Catalogue: nt-def-hecke-finite-o-e-submodule-of-the-o-e-integral-cohomology-sh. -/
theorem heckeFiniteIntegralPart_double :
    heckeFiniteIntegralPart ℤ (doubleOp ℚ) (LinearMap.range (Algebra.linearMap ℤ ℚ)) =
      LinearMap.range (Algebra.linearMap ℤ ℚ) :=
  inf_eq_right.2 fun v _ => isHeckeFinite_double v

/-- For `T = 1/2` on `ℚ` with integral structure `ℤ`, the Hecke-finite `ℤ`-submodule is `0`
(although the integral structure `ℤ` is not).
Catalogue: nt-def-hecke-finite-o-e-submodule-of-the-o-e-integral-cohomology-sh. -/
theorem heckeFiniteIntegralPart_half :
    heckeFiniteIntegralPart ℤ (halfOp ℚ) (LinearMap.range (Algebra.linearMap ℤ ℚ)) = ⊥ :=
  eq_bot_iff.2 fun v hv =>
    (Submodule.mem_bot ℤ).2 ((isHeckeFinite_half_iff v).1 (Submodule.mem_inf.1 hv).1)

end AlgebraicGeometry.Chtouca.Sanity
