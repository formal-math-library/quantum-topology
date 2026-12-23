/-
The index sum read over other index types.
-/
import Canon.Lemmas.KnotResurgence.IndexConvergence
import Canon.Lemmas.KnotResurgence.TetrahedronIndex
import Canon.ThreeDIndex.Index

/-!
# Reading the state sum over other index types

The summand does not see the names of the edges and tetrahedra, nor the order of the three pairs
of opposite edges of a tetrahedron.
-/

noncomputable section

open Finset Equiv HahnSeries ThreeDIndex

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- The symmetric index does not see the order of its arguments. -/
theorem symmetricIndex_apply_perm (σ : Perm (Fin 3)) (g : Fin 3 → ℤ) :
    symmetricIndex (g (σ 0)) (g (σ 1)) (g (σ 2)) = symmetricIndex (g 0) (g 1) (g 2) := by
  have key : ∀ σ : Perm (Fin 3), (σ 0, σ 1, σ 2) ∈ ({(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0),
      (2, 0, 1), (2, 1, 0)} : Finset (Fin 3 × Fin 3 × Fin 3)) := by decide
  have h := key σ
  generalize σ 0 = a, σ 1 = b, σ 2 = c at h
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h
  · rfl
  · rw [symmetricIndex_comm_left, symmetricIndex_rev, symmetricIndex_comm_left]
  · rw [symmetricIndex_comm_left]
  · rw [symmetricIndex_rev, symmetricIndex_comm_left, symmetricIndex_rev, symmetricIndex_comm_left]
  · rw [symmetricIndex_comm_left, symmetricIndex_rev, symmetricIndex_comm_left, symmetricIndex_rev]
  · rw [symmetricIndex_rev]

/-- The summand over other index types for the edges and tetrahedra and with the parameters of
each tetrahedron in another order. -/
theorem indexSummand_eq_summand (T : GluedTetrahedra M) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ T.Edge) (f : κ ≃ T.Tet) (σ : κ → Perm (Fin 3)) (ω : T.Tet → Fin 3 → ℤ)
    (k : T.Edge → ℤ) :
    T.indexSummand ω k = Convergence.summand
      (fun i x c => (T.edgeCount (e i) (f x) (σ x c) : ℤ)) (fun _ => 2) 0
      (fun x c => ω (f x) (σ x c)) (fun i => k (e i)) := by
  have ha (x : κ) (c : Fin 3) : Convergence.argument
      (fun i x c => (T.edgeCount (e i) (f x) (σ x c) : ℤ)) (fun x c => ω (f x) (σ x c))
      (fun i => k (e i)) x c = T.weightedRow k ω (f x) (σ x c) := by
    simp only [Convergence.argument, Convergence.linearRow, Int.cast_id, weightedRow]
    rw [Equiv.sum_comp e (fun y => k y * (T.edgeCount y (f x) (σ x c) : ℤ)), add_comm]
  simp only [Convergence.summand, ha, zero_add,
    symmetricIndex_apply_perm (σ _) (T.weightedRow k ω (f _)), indexSummand]
  rw [Equiv.prod_comp f (fun t => symmetricIndex (T.weightedRow k ω t 0) (T.weightedRow k ω t 1)
    (T.weightedRow k ω t 2)), Equiv.sum_comp e (fun y => 2 * k y), ← mul_sum]

/-- An index sum is the sum of a family of summands, one for each class. -/
theorem IsIndexSum.exists_family {T : GluedTetrahedra M} {ω : T.Tet → Fin 3 → ℤ}
    {I : LaurentSeries ℤ} (h : T.IsIndexSum ω I) (hω : ∀ k, ∀ s ∈ T.cuspLattice,
        T.indexSummand ω (k + s) = T.indexSummand ω k) :
    ∃ s : SummableFamily ℤ ℤ ((T.Edge → ℤ) ⧸ T.cuspLattice),
      (∀ k, s (QuotientAddGroup.mk k) = T.indexSummand ω k) ∧ s.hsum = I := by
  obtain ⟨s, hs, hI⟩ := h _ fun x => Quotient.out_eq x
  refine ⟨s, fun k => ?_, hI⟩
  rw [hs]
  have hk : -k + Quotient.out (QuotientAddGroup.mk k : (T.Edge → ℤ) ⧸ T.cuspLattice) ∈
      T.cuspLattice := QuotientAddGroup.eq.1 (Quotient.out_eq _).symm
  have := hω k _ hk
  rwa [add_neg_cancel_left] at this

/-- The cusp lattice as weights on a type that names the edges. -/
def namedLattice (T : GluedTetrahedra M) {ι : Type*} (e : ι ≃ T.Edge) : AddSubgroup (ι → ℤ) :=
  T.cuspLattice.comap (AddEquiv.arrowCongr e (AddEquiv.refl ℤ)).toAddMonoidHom

/-- An index sum as the sum of a family of summands over other index types. -/
theorem IsIndexSum.exists_family_equiv {T : GluedTetrahedra M} {ω : T.Tet → Fin 3 → ℤ}
    {I : LaurentSeries ℤ} (h : T.IsIndexSum ω I) (hω : ∀ k, ∀ s ∈ T.cuspLattice,
        T.indexSummand ω (k + s) = T.indexSummand ω k) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (e : ι ≃ T.Edge) (f : κ ≃ T.Tet) (σ : κ → Perm (Fin 3)) :
    ∃ s : SummableFamily ℤ ℤ ((ι → ℤ) ⧸ T.namedLattice e),
      (∀ k, s (QuotientAddGroup.mk k) = Convergence.summand
        (fun i x c => (T.edgeCount (e i) (f x) (σ x c) : ℤ)) (fun _ => 2) 0
        (fun x c => ω (f x) (σ x c)) k) ∧ s.hsum = I := by
  obtain ⟨s, hs, rfl⟩ := h.exists_family hω
  let P : (ι → ℤ) ≃+ (T.Edge → ℤ) := AddEquiv.arrowCongr e (AddEquiv.refl ℤ)
  let q : ((ι → ℤ) ⧸ T.namedLattice e) ≃+ ((T.Edge → ℤ) ⧸ T.cuspLattice) :=
    QuotientAddGroup.congr (T.namedLattice e) T.cuspLattice P
      (AddSubgroup.map_comap_eq_self_of_surjective P.surjective _)
  refine ⟨SummableFamily.Equiv q.symm.toEquiv s, fun k => ?_, SummableFamily.hsum_equiv _ _⟩
  rw [SummableFamily.Equiv_toFun]
  show s (q (QuotientAddGroup.mk k)) = _
  rw [show q (QuotientAddGroup.mk k) = QuotientAddGroup.mk (P k) from rfl, hs,
    indexSummand_eq_summand T e f σ _ (P k)]
  congr 1
  exact funext fun i => congrArg k (e.symm_apply_apply i)

end TuraevViro.GluedTetrahedra

end
