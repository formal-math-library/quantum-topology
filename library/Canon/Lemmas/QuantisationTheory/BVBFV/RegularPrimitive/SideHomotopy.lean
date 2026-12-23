/-
Homotopies between the identity and a projection of finite rank on the forms of a part.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.OneFieldState
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.PairKernel

/-!
# Homotopies with a kernel

A homotopy of a union of components `s` of a closed oriented manifold is a form on pairs with
logarithmic corners whose operator `h`, times a constant and a sign that changes with the degree
in odd dimension, satisfies `d h + h d = 1 - π` on the forms of `s`, where `π` pairs with finitely
many closed forms and puts closed forms of `s` in their place.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.SideHomotopy`: the data and the identities.
* `QuantisationTheory.BVBFV.RegularPrimitive.SideHomotopy.homotopy`: the operator `h`.
* `QuantisationTheory.BVBFV.RegularPrimitive.SideHomotopy.projection`: the operator `π`.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (PowerVector sideForms)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- A kernel and closed forms that make a homotopy from the identity to a projection of finite
rank on the forms of the part `s`. -/
structure SideHomotopy (oN : Manifold.Orientation (𝓡 n) N) (s : Set N) where
  /-- The kernel. -/
  kernel : (Fin 2 → N) → PowerVector n 2 [⋀^Fin (n - 1)]→L[ℝ] ℝ
  isLogForm_kernel : IsLogForm kernel
  /-- The coefficient of the operator in degree zero. -/
  coeff : ℝ
  /-- The rank of the projection in each degree. -/
  rank : ℕ → ℕ
  /-- The forms put in. -/
  left : ∀ q, Fin (rank q) → sideForms n N s q
  /-- The forms paired with. -/
  right : ∀ q, Fin (rank q) → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (n - q)]→L[ℝ] ℝ
  isSmoothForm_right : ∀ q i, IsSmoothForm (𝓡 n) (right q i)
  extDeriv_left : ∀ q i, extDeriv (𝓡 n) (left q i).1 = 0
  extDeriv_right : ∀ q i, extDeriv (𝓡 n) (right q i) = 0
  kernelValue_mem : ∀ q, ∀ α ∈ sideForms n N s (q + 1),
    kernelValue oN kernel q α ∈ sideForms n N s q
  homotopy_zero : ∀ α ∈ sideForms n N s 0,
    coeff • kernelValue oN kernel 0 (extDeriv (𝓡 n) α) =
      α - ∑ i, formPairing oN (right 0 i) α • (left 0 i).1
  homotopy_succ : ∀ q, ∀ α ∈ sideForms n N s (q + 1),
    (coeff * (-1) ^ (n * q)) • extDeriv (𝓡 n) (kernelValue oN kernel q α) +
        (coeff * (-1) ^ (n * (q + 1))) • kernelValue oN kernel (q + 1) (extDeriv (𝓡 n) α) =
      α - ∑ i, formPairing oN (right (q + 1) i) α • (left (q + 1) i).1

variable {oN : Manifold.Orientation (𝓡 n) N} {s : Set N} (H : SideHomotopy oN s)

/-- The operator `h` of a homotopy. -/
def SideHomotopy.homotopy (q : ℕ) : sideForms n N s (q + 1) →ₗ[ℝ] sideForms n N s q where
  toFun α := (H.coeff * (-1) ^ (n * q)) • ⟨kernelValue oN H.kernel q α.1, H.kernelValue_mem q _ α.2⟩
  map_add' α β := Subtype.ext <| by
    show _ • kernelValue oN H.kernel q (α.1 + β.1) =
      _ • kernelValue oN H.kernel q α.1 + _ • kernelValue oN H.kernel q β.1
    have h := kernelValue_add_smul oN H.isLogForm_kernel α.2.1 β.2.1 1 q
    rw [one_smul, one_smul] at h
    rw [h, smul_add]
  map_smul' c α := Subtype.ext <| by
    show _ • kernelValue oN H.kernel q (c • α.1) = c • (_ • kernelValue oN H.kernel q α.1)
    have h0 := kernelValue_add_smul oN H.isLogForm_kernel α.2.1 α.2.1 (c - 1) q
    rw [show α.1 + (c - 1) • α.1 = c • α.1 by rw [sub_smul, one_smul]; abel,
      show kernelValue oN H.kernel q α.1 + (c - 1) • kernelValue oN H.kernel q α.1 =
        c • kernelValue oN H.kernel q α.1 by rw [sub_smul, one_smul]; abel] at h0
    rw [h0, smul_comm]

/-- The operator `π` of a homotopy. -/
def SideHomotopy.projection (q : ℕ) : sideForms n N s q →ₗ[ℝ] sideForms n N s q where
  toFun α := ∑ i, formPairing oN (H.right q i) α.1 • H.left q i
  map_add' α β := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := formPairing_add_smul oN (H.isSmoothForm_right q i) α.2.1 β.2.1 1
    rw [one_smul, one_mul] at h
    rw [show ((α + β : sideForms n N s q) : (y : N) → _) = α.1 + β.1 from rfl, h, add_smul]
  map_smul' c α := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := formPairing_add_smul oN (H.isSmoothForm_right q i) α.2.1 α.2.1 (c - 1)
    rw [show α.1 + (c - 1) • α.1 = c • α.1 by rw [sub_smul, one_smul]; abel] at h
    rw [show ((c • α : sideForms n N s q) : (y : N) → _) = c • α.1 from rfl, h, smul_smul]
    congr 1
    ring

end QuantisationTheory.BVBFV.RegularPrimitive

end
