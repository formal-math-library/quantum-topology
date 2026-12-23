import Canon.Lemmas.LanglandsStatement.Satake.CellOrder

/-!
# Strata through a family of lattices

A Schubert variety is the union of finitely many strata, the intersections of semi-infinite cells
with Schubert cells. A continuous family of its points over an irreducible space lies in one of them
over a non-empty open set.

## Main result

* `SatakeTheory.exists_opens_subset_strata`
-/

noncomputable section

open AlgebraicGeometry HopfAlgebra LanglandsStatement TopologicalSpace

universe u

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

/-- One of finitely many locally closed sets that cover an irreducible space is open and not
empty. -/
private theorem exists_isOpen_of_forall_exists_mem {Y ι : Type*} [TopologicalSpace Y]
    [IrreducibleSpace Y] {s : Set ι} (hs : s.Finite) {A : ι → Set Y}
    (hA : ∀ i, IsLocallyClosed (A i)) (h : ∀ y, ∃ i ∈ s, y ∈ A i) :
    ∃ i ∈ s, IsOpen (A i) ∧ (A i).Nonempty := by
  classical
  obtain ⟨z, hz, hzY⟩ := isIrreducible_iff_sUnion_isClosed.1 (IrreducibleSpace.isIrreducible_univ Y)
    (hs.toFinset.image fun i ↦ closure (A i)) (by simp) fun y _ ↦ by
      obtain ⟨i, hi, hy⟩ := h y
      simpa using ⟨i, hi, subset_closure hy⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
  replace hzY : closure (A i) = Set.univ := Set.univ_subset_iff.1 hzY
  refine ⟨i, hs.mem_toFinset.1 hi, ?_, closure_nonempty_iff.1 (hzY ▸ Set.univ_nonempty)⟩
  have h₁ := (hA i).isOpen_coborder
  rwa [coborder, hzY, ← Set.compl_eq_univ_sdiff, compl_compl] at h₁

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H) {ρ : MatrixRealisation k H} {N : ℕ} {ν : X →+ ℤ}

include hH in
/-- **Strata through a family of lattices**: on a non-empty open set the family lies in one
semi-infinite cell and one Schubert cell. -/
theorem exists_opens_subset_strata (hν : P.IsDominant ν) (hN : ρ.IsBounded N (P.loopPoint ν))
    {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y] {f : Y → (ρ.latticeAmbient N k).left}
    (hf : Continuous f) (h : ∀ y, f y ∈ ρ.schubertVariety P N ν) :
    ∃ V : Opens Y, (V : Set Y).Nonempty ∧ ∃ μ η, P.IsDominant η ∧ P.DominanceLE η ν ∧
      ∀ y ∈ V, f y ∈ ρ.semiInfiniteCell P N μ ∩ ρ.schubertCell P N η := by
  obtain ⟨s, hs, hsν⟩ := ρ.exists_finset_schubertVariety_eq hH P hν
    ⟨_, P.loopPoint ν, ⟨hN, 1, by simp⟩, rfl⟩
  obtain ⟨i, hi, hi₁, hi₂⟩ := exists_isOpen_of_forall_exists_mem
    ((ρ.finite_setOf_semiInfiniteCell_nonempty hH P (N := N)).prod s.finite_toSet)
    (fun i ↦ (ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P i.1 i.2).preimage hf)
    fun y ↦ by
      obtain ⟨η, hη, hyη⟩ := Set.mem_iUnion₂.1 (hsν ▸ h y)
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 (ρ.schubertVariety_subset_iUnion_cells hH P ν (h y))
      exact ⟨(μ, η), ⟨⟨_, hμ⟩, hη⟩, hμ, hyη⟩
  have h₁ := (hs i.2).1 hi.2
  exact ⟨⟨_, hi₁⟩, hi₂, i.1, i.2, h₁.1, h₁.2, fun y hy ↦ hy⟩

end SatakeTheory
