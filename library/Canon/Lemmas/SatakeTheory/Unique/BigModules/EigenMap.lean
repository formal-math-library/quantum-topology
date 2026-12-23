/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SliceEigen

/-!
# Maps from the delta module of a slice

On a slice with differentially simple functions the delta module maps to every module, simple or
not, with an eigenvector of the tangent derivations for the same functions: a function times the
eigenvector is horizontal, and the delta module is the universal one with such a generator.

## Main results

* `SatakeTheory.exists_linearMap_ne_zero_of_eigen`
-/

universe u

noncomputable section

namespace SatakeTheory

open DifferentialFrame DifferentialFrame.Slice

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r}
  (S : Φ.Slice Φ₀) [Algebra ℚ R] {N : Type u} [AddCommGroup N] [Module D N] {v : N}
  (hv : v ∈ S.kernel N) (hop : ∀ i, Φ.op (Fin.castAdd s i) • v = 0)

include hv hop in
/-- **The delta module of the slice maps to every module with an eigenvector of the tangent
derivations for the same functions.** -/
theorem exists_linearMap_ne_zero_of_eigen
    (hR₀ : ∀ J : Ideal R₀, (∀ i, ∀ a ∈ J, Φ₀.der i a ∈ J) → J = ⊥ ∨ J = ⊤) (hv0 : v ≠ 0)
    [IsSimpleModule D N] {M : Type u} [AddCommGroup M] [Module D M]
    {ν : Fin r → R} {w' : N} (hw'0 : w' ≠ 0) (hw' : w' ∈ S.kernel N)
    (hw'ν : ∀ i, Φ.op (Fin.castAdd s i) • w' = Φ.coeff (ν i) • w') {w : M} (hw0 : w ≠ 0)
    (hw : w ∈ S.kernel M) (hwν : ∀ i, Φ.op (Fin.castAdd s i) • w = Φ.coeff (ν i) • w) :
    ∃ φ : N →ₗ[D] M, φ ≠ 0 := by
  have hgen : Submodule.span D {v} = ⊤ := by
    rw [LinearMap.span_singleton_eq_range]
    exact LinearMap.range_eq_top.2 (IsSimpleModule.toSpanSingleton_surjective D hv0)
  obtain ⟨h, hh⟩ := exists_coeff_smul_eq_of_mem_kernel S hv hop hgen hw'
  have hfree := fun f => proj_eq_zero_of_coeff_smul_eq_zero S hv hop hR₀ hv0 (f := f)
  have hh0 : S.proj h ≠ 0 := fun h0 => hw'0 (hh ▸ S.coeff_smul_eq_zero_of_proj h0 hv)
  have hder : ∀ i, Φ₀.der i (S.proj h) = S.proj (ν i) * S.proj h := fun i => by
    have h' := congrArg (· • v) (Φ.op_coeff (Fin.castAdd s i) h)
    simp only [mul_smul, add_smul, hop, smul_zero, zero_add, hh, hw'ν] at h'
    rw [← hh, ← mul_smul, ← map_mul, ← sub_eq_zero, ← sub_smul, ← map_sub] at h'
    rw [← S.proj_der, ← map_mul]
    exact (sub_eq_zero.1 ((map_sub S.proj _ _).symm.trans (hfree _ h'))).symm
  obtain ⟨h₁, hh₁⟩ : ∃ h₁, S.proj h * S.proj h₁ = 1 := by
    rcases hR₀ (Ideal.span {S.proj h}) fun i a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      refine Ideal.mem_span_singleton'.2 ⟨Φ₀.der i b + b * S.proj (ν i), ?_⟩
      rw [Derivation.leibniz, hder, smul_eq_mul, smul_eq_mul]
      ring with h' | h'
    · exact absurd (Ideal.span_singleton_eq_bot.1 h') hh0
    · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (h' ▸ Submodule.mem_top : (1 : R₀) ∈ _)
      obtain ⟨h₁, rfl⟩ := S.proj_surjective b
      exact ⟨h₁, by rw [mul_comm]; exact hb⟩
  let u : M := Φ.coeff h₁ • w
  have hu : u ∈ S.kernel M := S.coeff_smul_mem_kernel h₁ hw
  have hu0 : u ≠ 0 := fun h0 => hw0 <| by
    have := S.coeff_smul_congr (f := h * h₁) (g := 1) (by rw [map_mul, hh₁, map_one]) hw
    rwa [map_mul, mul_smul, show Φ.coeff h₁ • w = 0 from h0, smul_zero, map_one, one_smul,
      eq_comm] at this
  have hopu : ∀ i, Φ.op (Fin.castAdd s i) • u = 0 := fun i => by
    change Φ.op _ • Φ.coeff h₁ • w = 0
    rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul, hwν, ← mul_smul, ← map_mul, ← add_smul,
      ← map_add]
    refine S.coeff_smul_eq_zero_of_proj ?_ hw
    rw [map_add, map_mul, S.proj_der]
    have hd := congrArg (Φ₀.der i) hh₁
    rw [Derivation.leibniz, hder, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hd
    linear_combination S.proj h₁ * hd -
      (Φ₀.der i (S.proj h₁) + S.proj h₁ * S.proj (ν i)) * hh₁
  have hker := S.ker_toSpanSingleton_eq hv hop hfree hgen
  have hle : LinearMap.ker (LinearMap.toSpanSingleton D N v) ≤
      LinearMap.ker (LinearMap.toSpanSingleton D M u) := by
    rw [hker, Submodule.span_le]
    rintro _ (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    exacts [hu j, hopu i]
  let e := (LinearMap.toSpanSingleton D N v).quotKerEquivOfSurjective
    (IsSimpleModule.toSpanSingleton_surjective D hv0)
  let φ := (Submodule.liftQ _ (LinearMap.toSpanSingleton D M u) hle).comp e.symm.toLinearMap
  have hφ : φ v = u := by
    have : e.symm v = Submodule.Quotient.mk 1 :=
      e.symm_apply_eq.2 (one_smul D v).symm
    simp [φ, this]
  exact ⟨φ, fun h0 => hu0 (hφ ▸ by rw [h0]; rfl)⟩

end SatakeTheory
