/-
Invariant multilinear forms on the bundles associated with a torsor.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Rows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.InvariantForms
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Invariant forms on associated bundles

A multilinear form on a representation that is invariant under the group gives a multilinear form on
the bundle associated with a torsor, with values in the functions on the base.

## Main definitions

* `HopfAlgebra.AffineTorsor.rowForm`: the form on an associated bundle.
-/

noncomputable section

open TensorProduct
open SatakeTheory.CoarseFunctor.Lambda (IsInvariantForm)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n p : ℕ} {c : Fin n → Fin n → H} {β : (Fin p → Fin n) → k}
  (P : AffineTorsor k H B)

/-- The values of an invariant form on sections are functions on the base. -/
theorem exists_algebraMap_eq_sum_prod (hβ : IsInvariantForm c β) (v : Fin p → P.rows c) :
    ∃ b, algebraMap B P b = ∑ I, β I • ∏ s, (v s : Fin n → P) (I s) := by
  refine Set.mem_range.1 (P.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.mpr ?_))
  have hv s := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (v s).2
  have h1 (I : Fin p → Fin n) : P.coaction.coact (∏ s, (v s : Fin n → P) (I s)) =
      ∑ J : Fin p → Fin n, (∏ s, (v s : Fin n → P) (J s)) ⊗ₜ ∏ s, c (J s) (I s) := by
    rw [← P.isAlgebraCoaction.algHom_apply, map_prod]
    simp only [P.isAlgebraCoaction.algHom_apply, hv]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have h2 (x : P) (y : H) : x ⊗ₜ[k] y =
        Algebra.TensorProduct.includeLeft (S := k) x * Algebra.TensorProduct.includeRight y := by
      simp
    simp only [h2, map_prod, Finset.prod_mul_distrib]
  simp only [map_sum, map_smul, h1, Finset.smul_sum]
  rw [Finset.sum_comm, sum_tmul]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp_rw [← tmul_smul, ← tmul_sum, hβ J]
  rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']

/-- The form on an associated bundle that an invariant form gives. -/
def rowForm (hβ : IsInvariantForm c β) : MultilinearMap B (fun _ : Fin p ↦ P.rows c) B :=
  (LinearEquiv.ofInjective (Algebra.linearMap B P)
    P.algebraMap_injective).symm.toLinearMap.compMultilinearMap
    ((∑ I, algebraMap k B (β I) • (MultilinearMap.mkPiAlgebra B (Fin p) P).compLinearMap fun s ↦
      LinearMap.proj (I s) ∘ₗ (P.rows c).subtype).codRestrict _ fun v ↦ by
        obtain ⟨b, hb⟩ := P.exists_algebraMap_eq_sum_prod hβ v
        exact ⟨b, hb.trans (by simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k B P])⟩)

/-- The values of the form on an associated bundle. -/
theorem algebraMap_rowForm (hβ : IsInvariantForm c β) (v : Fin p → P.rows c) :
    algebraMap B P (P.rowForm hβ v) = ∑ I, β I • ∏ s, (v s : Fin n → P) (I s) := by
  refine (LinearEquiv.ofInjective_symm_apply (f := Algebra.linearMap B P)
    (h := P.algebraMap_injective) _).trans ?_
  simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k B P]

variable {P} in
/-- Maps of torsors keep the forms. -/
theorem Hom.rowForm_mapRows {φ : B →ₐ[k] B'} {P' : AffineTorsor k H B'} (f : Hom φ P P')
    (hβ : IsInvariantForm c β) (v : Fin p → P.rows c) :
    P'.rowForm hβ (fun s ↦ f.mapRows (v s)) = φ (P.rowForm hβ v) := by
  refine P'.algebraMap_injective ?_
  rw [← f.map_algebraMap, algebraMap_rowForm, algebraMap_rowForm, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [map_smul, map_prod]
  rfl

end HopfAlgebra.AffineTorsor
