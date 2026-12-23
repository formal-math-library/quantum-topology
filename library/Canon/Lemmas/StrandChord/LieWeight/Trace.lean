/-
The trace of a product of factors followed by a move of the factors.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Canon.Lemmas.InvariantTheory.MatrixInvariants
import Canon.Lemmas.StrandChord.LieWeight.Operator

/-!
# Traces of operators on tensor powers, cycle by cycle

On the tensor power of a finite-dimensional space the trace of a tensor product of operators
followed by a move of the factors along a permutation is the product over the cycles of the
traces of the products along the cycles (`trace_tensorEnd_tprod_mul_permEnd`).  The cycles are
given by lists, each listed against the move: from a factor to the factor that the move sends
to it.
-/

open scoped TensorProduct

noncomputable section

namespace StrandChord

section Cycles

open InvariantTheory

variable {M A : Type*} [Monoid M] [CommMonoid A] (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a))

/-- A trace monomial written with lists of the cycles. -/
theorem permTrace_eq_prod_lists {α : Type*} [Fintype α] {k : ℕ} (σ : Equiv.Perm α) (s : α → M)
    {comp : α → Fin k} {o : Fin k → List α} (ho : ∀ a i, a ∈ o i ↔ comp a = i)
    (hnd : ∀ i, (o i).Nodup) (hne : ∀ i, o i ≠ []) (hcyc : ∀ i, (o i).map σ = (o i).rotate 1) :
    permTrace t ht σ s = ∏ i, t ((o i).map s).prod := by
  have hlen : ∀ i, 0 < (o i).length := fun i => List.length_pos_iff.mpr (hne i)
  set c : Fin k → α := fun i => (o i)[0]'(hlen i) with hc_def
  have hit : ∀ i (j : ℕ), σ^[j] (c i) = (o i)[j % (o i).length]'(Nat.mod_lt _ (hlen i)) := by
    intro i j
    induction j with
    | zero => simp [hc_def]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      have h := congrArg (fun l => l[j % (o i).length]?) (hcyc i)
      rw [List.getElem?_map, List.getElem?_eq_getElem (Nat.mod_lt _ (hlen i)),
        List.getElem?_eq_getElem (by rw [List.length_rotate]; exact Nat.mod_lt _ (hlen i)),
        List.getElem_rotate] at h
      simpa [Nat.add_mod] using h
  have hperiod : ∀ i, Function.minimalPeriod σ (c i) = (o i).length := by
    intro i
    have hper : Function.IsPeriodicPt σ (o i).length (c i) := by
      show σ^[(o i).length] (c i) = c i
      rw [hit]
      simp [hc_def]
    have hpos := hper.minimalPeriod_pos (hlen i)
    refine le_antisymm (hper.minimalPeriod_le (hlen i)) (not_lt.mp fun hlt => ?_)
    have h : σ^[Function.minimalPeriod σ (c i)] (c i) = c i :=
      Function.isPeriodicPt_minimalPeriod σ (c i)
    rw [hit] at h
    have := (List.Nodup.getElem_inj_iff (hnd i)).mp h
    rw [Nat.mod_eq_of_lt hlt] at this
    omega
  have hcomp : ∀ i, comp (c i) = i := fun i => (ho _ i).mp (List.getElem_mem _)
  have hbij : Function.Bijective fun i => (⟦c i⟧ : Cycles σ) := by
    constructor
    · intro i j hij
      obtain ⟨m, hm⟩ := (sameCycle_iff_exists_iterate σ _ _).mp (Quotient.exact hij)
      rw [hit] at hm
      rw [← hcomp j, ← hm]
      exact ((ho _ i).mp (List.getElem_mem _)).symm
    · intro q
      induction q using Quotient.inductionOn with
      | h a =>
        obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ((ho a (comp a)).mpr rfl)
        refine ⟨comp a, Quotient.sound ((sameCycle_iff_exists_iterate σ _ _).mpr ⟨j, ?_⟩)⟩
        rw [hit]
        simp [Nat.mod_eq_of_lt hj, hja]
  unfold permTrace
  refine (Fintype.prod_bijective _ hbij _ _ fun i => ?_).symm
  show t ((o i).map s).prod = cycleTrace t σ s (c i)
  rw [cycleTrace, orbitProd, hperiod]
  refine congrArg (fun l : List M => t l.prod) ?_
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range])
    fun j hj hj' => ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_range, hit]
  rw [List.length_map] at hj
  simp [Nat.mod_eq_of_lt hj]

end Cycles

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {V : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The trace of a product of factors followed by a move.**  It is the product over the cycles
of the traces of the products along the cycles. -/
theorem trace_tensorEnd_tprod_mul_permEnd {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (η : A →ₐ[K] Module.End K V) (σ : Equiv.Perm ι) (m : ι → A) {comp : ι → Fin k}
    {o : Fin k → List ι} (ho : ∀ a i, a ∈ o i ↔ comp a = i) (hnd : ∀ i, (o i).Nodup)
    (hne : ∀ i, o i ≠ []) (hcyc : ∀ i, (o i).map σ.symm = (o i).rotate 1) :
    LinearMap.trace K _ (tensorEnd η (PiTensorProduct.tprod K m) * permEnd σ) =
      ∏ i, LinearMap.trace K V ((o i).map fun a => η (m a)).prod := by
  classical
  set b := Module.finBasis K V with hb
  set Y : ι → Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K :=
    fun a => LinearMap.toMatrixAlgEquiv b (η (m a)) with hY
  set B := Basis.piTensorProduct fun _ : ι => b with hB
  have h1 : LinearMap.trace K _ (tensorEnd η (PiTensorProduct.tprod K m) * permEnd σ) =
      ∑ p : ι → Fin (Module.finrank K V), ∏ a, Y a (p a) (p (σ.symm a)) := by
    rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hB, Basis.piTensorProduct_apply,
      Module.End.mul_apply, permEnd]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
      tensorEnd_tprod, Basis.piTensorProduct_repr_tprod_apply]
    exact Finset.prod_congr rfl fun a _ => (LinearMap.toMatrix_apply b b _ _ _).symm
  rw [h1, InvariantTheory.sum_prod_entries_eq_permTrace, permTrace_eq_prod_lists _ _ _ _ ho hnd hne
    hcyc]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace K b]
  refine congrArg Matrix.trace ?_
  show ((o i).map Y).prod = LinearMap.toMatrixAlgEquiv b ((o i).map fun a => η (m a)).prod
  rw [map_list_prod, List.map_map]
  rfl

end StrandChord

end
