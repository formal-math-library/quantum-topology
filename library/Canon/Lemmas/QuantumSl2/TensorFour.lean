/-
The invariants of quantum `sl₂` in the fourth tensor power of the fundamental module.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Canon.Lemmas.QuantumSl2.TensorVector

/-!
# The fourth tensor power of the fundamental module of quantum `sl₂`

The vectors of `V ⊗ V ⊗ V ⊗ V` killed by `E` and `F` and fixed by `K` form a plane when
`q ^ 2 ≠ 1`: such a vector is determined by its coordinates at `v₁ ⊗ v₀ ⊗ v₁ ⊗ v₀` and
`v₁ ⊗ v₁ ⊗ v₀ ⊗ v₀`, and these coordinates are arbitrary.
-/

namespace QuantumSl2

open WeightModuleB

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The fourth tensor power of the fundamental module, bracketed to the right and ending in the
unit module. -/
abbrev tensorFour (q : kˣ) : WeightModuleB q :=
  tensorObj (stdModule q)
    (tensorObj (stdModule q) (tensorObj (stdModule q) (tensorObj (stdModule q) unit)))

/-- A scalar fixed up to the factor `q ^ 2` or `q ^ (-2)` vanishes when `q ^ 2 ≠ 1`. -/
theorem eq_zero_of_zpow_mul_eq (hq : (q : k) ^ 2 ≠ 1) {n : ℤ} (hn : n = 2 ∨ n = -2) {x : k}
    (h : ((q ^ n : kˣ) : k) * x = x) : x = 0 := by
  by_contra hx
  have h1 : ((q ^ n : kˣ) : k) = 1 := (mul_eq_right₀ hx).mp h
  rcases hn with rfl | rfl
  · exact hq (by simpa using h1)
  · refine hq ?_
    have h2 : ((q : k) ^ 2)⁻¹ = 1 := by simpa using h1
    exact inv_eq_one.mp h2

/-- A vector of `V ⊗ V ⊗ V ⊗ V` killed by `E` and `F` and fixed by `K` vanishes as soon as its
coordinates at `v₁ ⊗ v₀ ⊗ v₁ ⊗ v₀` and `v₁ ⊗ v₁ ⊗ v₀ ⊗ v₀` do, when `q ^ 2 ≠ 1`. -/
theorem tensorFour_eq_zero (hq : (q : k) ^ 2 ≠ 1) (v : (tensorFour q).ι → k)
    (hE : (tensorFour q).E.mulVec v = 0) (hF : (tensorFour q).F.mulVec v = 0)
    (hK : (tensorFour q).K.mulVec v = v)
    (h1 : v ((1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), ()) = 0)
    (h2 : v ((1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), ()) = 0) : v = 0 := by
  rw [funext_iff] at hE hF hK
  simp only [std_prod_forall, unit_forall, K, std_coprod_E_mulVec_zero, std_coprod_E_mulVec_one,
    stdModule_wt_zero, stdModule_wt_one, Matrix.zero_mulVec, Pi.zero_apply, add_zero, zpow_zero,
    Units.val_one, one_mul, zpow_one] at hE
  simp only [std_prod_forall, unit_forall, std_coprod_F_mulVec_zero, std_coprod_F_mulVec_one,
    Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero] at hF
  simp only [std_prod_forall, unit_forall, K, Matrix.mulVec_diagonal, stdModule_wt_zero,
    stdModule_wt_one, add_zero] at hK
  obtain ⟨⟨⟨⟨-, -⟩, e3, -⟩, ⟨e5, -⟩, -, -⟩, ⟨⟨e9, -⟩, -, -⟩, ⟨-, -⟩, e15, -⟩ := hE
  obtain ⟨⟨⟨⟨-, -⟩, -, -⟩, ⟨-, -⟩, -, -⟩, ⟨⟨f9, -⟩, -, -⟩, ⟨-, -⟩, f15, -⟩ := hF
  obtain ⟨⟨⟨⟨-, k2⟩, k3, -⟩, ⟨k5, -⟩, -, k8⟩, ⟨⟨k9, -⟩, -, k12⟩, ⟨-, k14⟩, k15, -⟩ := hK
  rw [h1, h2, mul_zero, add_zero, mul_zero, add_zero] at f15
  rw [h1, h2, mul_zero, mul_zero, zero_add, zero_add] at e9
  rw [h1, f15, mul_zero, mul_zero, zero_add, zero_add] at e3
  rw [h2, f15, mul_zero, mul_zero, zero_add, zero_add] at e5
  have k2' := eq_zero_of_zpow_mul_eq hq (by decide) k2
  have k3' := eq_zero_of_zpow_mul_eq hq (by decide) k3
  have k5' := eq_zero_of_zpow_mul_eq hq (by decide) k5
  have k8' := eq_zero_of_zpow_mul_eq hq (by decide) k8
  have k9' := eq_zero_of_zpow_mul_eq hq (by decide) k9
  have k12' := eq_zero_of_zpow_mul_eq hq (by decide) k12
  have k14' := eq_zero_of_zpow_mul_eq hq (by decide) k14
  have k15' := eq_zero_of_zpow_mul_eq hq (by decide) k15
  funext p
  revert p
  simp only [std_prod_forall, unit_forall, Pi.zero_apply]
  exact ⟨⟨⟨⟨f9, k2'⟩, k3', e3⟩, ⟨k5', e5⟩, f15, k8'⟩, ⟨⟨k9', e9⟩, h1, k12'⟩, ⟨h2, k14'⟩, k15',
    e15⟩

/-- The vector `(v₁ ⊗ v₀ - q v₀ ⊗ v₁) ⊗ (v₁ ⊗ v₀ - q v₀ ⊗ v₁)` of the fourth tensor power of the
fundamental module, in coordinates. -/
def fourCup (q : kˣ) : (tensorFour q).ι → k := fun p =>
  ![![![![0, 0], ![0, 0]], ![![0, (q : k) ^ 2], ![-(q : k), 0]]],
    ![![![0, -(q : k)], ![1, 0]], ![![0, 0], ![0, 0]]]] p.1 p.2.1 p.2.2.1 p.2.2.2.1

/-- The vector of the fourth tensor power of the fundamental module that pairs the outer two and
the inner two tensor factors, in coordinates: it is killed by `E` and `F`, and its coordinates at
`v₁ ⊗ v₀ ⊗ v₁ ⊗ v₀` and `v₁ ⊗ v₁ ⊗ v₀ ⊗ v₀` are `0` and `1`. -/
def fourNest (q : kˣ) : (tensorFour q).ι → k := fun p =>
  ![![![![0, 0], ![0, (q : k) ^ 2]], ![![0, (q : k) ^ 3 - q], ![-(q : k) ^ 2, 0]]],
    ![![![0, -(q : k) ^ 2], ![0, 0]], ![![1, 0], ![0, 0]]]] p.1 p.2.1 p.2.2.1 p.2.2.2.1

/-- `E` kills the vector `fourCup`. -/
theorem tensorFour_E_mulVec_fourCup : (tensorFour q).E.mulVec (fourCup q) = 0 := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, K, std_coprod_E_mulVec_zero, std_coprod_E_mulVec_one,
    stdModule_wt_zero, stdModule_wt_one, Matrix.zero_mulVec, Pi.zero_apply, add_zero, zpow_zero,
    Units.val_one, one_mul, zpow_one]
  simp [fourCup]
  ring

/-- `F` kills the vector `fourCup`. -/
theorem tensorFour_F_mulVec_fourCup : (tensorFour q).F.mulVec (fourCup q) = 0 := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, std_coprod_F_mulVec_zero, std_coprod_F_mulVec_one,
    Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero]
  simp [fourCup]
  ring

/-- `K` fixes the vector `fourCup`. -/
theorem tensorFour_K_mulVec_fourCup : (tensorFour q).K.mulVec (fourCup q) = fourCup q := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, K, Matrix.mulVec_diagonal, stdModule_wt_zero,
    stdModule_wt_one, add_zero]
  simp [fourCup]

/-- `E` kills the vector `fourNest`. -/
theorem tensorFour_E_mulVec_fourNest : (tensorFour q).E.mulVec (fourNest q) = 0 := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, K, std_coprod_E_mulVec_zero, std_coprod_E_mulVec_one,
    stdModule_wt_zero, stdModule_wt_one, Matrix.zero_mulVec, Pi.zero_apply, add_zero, zpow_zero,
    Units.val_one, one_mul, zpow_one]
  simp [fourNest]
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  constructor
  · field_simp
    ring
  · ring

/-- `F` kills the vector `fourNest`. -/
theorem tensorFour_F_mulVec_fourNest : (tensorFour q).F.mulVec (fourNest q) = 0 := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, std_coprod_F_mulVec_zero, std_coprod_F_mulVec_one,
    Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero]
  simp [fourNest]
  exact ⟨by ring, by ring, by ring⟩

/-- `K` fixes the vector `fourNest`. -/
theorem tensorFour_K_mulVec_fourNest : (tensorFour q).K.mulVec (fourNest q) = fourNest q := by
  rw [funext_iff]
  simp only [std_prod_forall, unit_forall, K, Matrix.mulVec_diagonal, stdModule_wt_zero,
    stdModule_wt_one, add_zero]
  simp [fourNest]

/-- The vectors of `V ⊗ V ⊗ V ⊗ V` killed by `E` and `F` and fixed by `K` form a plane when
`q ^ 2 ≠ 1`. -/
theorem finrank_tensorFour_invariants (hq : (q : k) ^ 2 ≠ 1) :
    Module.finrank k ↥(LinearMap.ker (Matrix.mulVecLin (tensorFour q).E) ⊓
      LinearMap.ker (Matrix.mulVecLin (tensorFour q).F) ⊓
        LinearMap.ker (Matrix.mulVecLin ((tensorFour q).K - 1))) = 2 := by
  have hmem := mem_ker_inf_iff (tensorFour q)
  let S := LinearMap.ker (Matrix.mulVecLin (tensorFour q).E) ⊓
    LinearMap.ker (Matrix.mulVecLin (tensorFour q).F) ⊓
      LinearMap.ker (Matrix.mulVecLin ((tensorFour q).K - 1))
  let ψ : S →ₗ[k] k × k :=
    ((LinearMap.proj ((1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), ())).prod
      (LinearMap.proj ((1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), ()))).comp S.subtype
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun x hx => Subtype.ext ?_
    obtain ⟨hE, hF, hK⟩ := (hmem x.1).mp x.2
    exact tensorFour_eq_zero hq x.1 hE hF hK (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨a, b⟩
    let u₁ : S := ⟨fourCup q, (hmem _).mpr ⟨tensorFour_E_mulVec_fourCup,
      tensorFour_F_mulVec_fourCup, tensorFour_K_mulVec_fourCup⟩⟩
    let u₂ : S := ⟨fourNest q, (hmem _).mpr ⟨tensorFour_E_mulVec_fourNest,
      tensorFour_F_mulVec_fourNest, tensorFour_K_mulVec_fourNest⟩⟩
    have h1 : ψ u₁ = (1, 0) := rfl
    have h2 : ψ u₂ = (0, 1) := rfl
    refine ⟨a • u₁ + b • u₂, ?_⟩
    rw [map_add, map_smul, map_smul, h1, h2]
    simp
  rw [(LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

end QuantumSl2
