import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Transport of a CW structure along a homeomorphism
-/

universe u

open Metric Set

namespace Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism carries a CW structure on the whole of a space to a CW structure on the
whole of the other space, with the same cells: the characteristic maps are composed with the
homeomorphism. -/
@[instance_reducible]
noncomputable def cwComplexOfHomeomorph (c : CWComplex (univ : Set X)) (e : X ≃ₜ Y) :
    CWComplex (univ : Set Y) where
  cell := c.cell
  map n i := (c.map n i).trans e.toEquiv.toPartialEquiv
  source_eq n i := by
    rw [PartialEquiv.trans_source, Equiv.toPartialEquiv_source, preimage_univ, inter_univ,
      c.source_eq]
  continuousOn n i := e.continuous.comp_continuousOn (c.continuousOn n i)
  continuousOn_symm n i := by
    have h := c.continuousOn_symm n i
    refine (h.comp e.symm.continuous.continuousOn ?_).congr fun y _ => rfl
    intro y hy
    simpa using hy
  pairwiseDisjoint' := by
    intro a _ b _ hab
    have h := c.pairwiseDisjoint' (mem_univ a) (mem_univ b) hab
    simp only [Function.onFun] at h ⊢
    rw [disjoint_left] at h ⊢
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    exact h ⟨x, hx, rfl⟩ ⟨x', hx', e.injective hxx'⟩
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := c.mapsTo' n i
    refine ⟨I, fun x hx => ?_⟩
    have h := hI hx
    simp only [mem_iUnion] at h ⊢
    obtain ⟨m, hm, j, hj, z, hz, hzx⟩ := h
    exact ⟨m, hm, j, hj, z, hz, congrArg e hzx⟩
  closed' A _ h := by
    have hA : IsClosed (e ⁻¹' A) := by
      refine c.closed' _ (subset_univ _) fun n j => ?_
      have h' := (h n j).preimage e.continuous
      convert h' using 1
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hx, z, hz, rfl⟩
        exact ⟨hx, z, hz, rfl⟩
      · rintro ⟨hx, z, hz, hzx⟩
        exact ⟨hx, z, hz, e.injective hzx⟩
    have := hA.preimage e.symm.continuous
    rwa [← preimage_comp, e.self_comp_symm, preimage_id] at this
  union' := by
    refine eq_univ_of_forall fun y => ?_
    have h : e.symm y ∈ ⋃ (n : ℕ) (j : c.cell n), c.map n j '' closedBall 0 1 := by
      rw [c.union']
      exact mem_univ _
    simp only [mem_iUnion] at h ⊢
    obtain ⟨n, j, z, hz, hzy⟩ := h
    exact ⟨n, j, z, hz, by
      change e (c.map n j z) = y
      rw [hzy, e.apply_symm_apply]⟩

/-- A space homeomorphic to one with a CW structure on the whole space has such a structure. -/
theorem nonempty_cwComplex_of_homeomorph (h : Nonempty (CWComplex (univ : Set X))) (e : X ≃ₜ Y) :
    Nonempty (CWComplex (univ : Set Y)) :=
  h.map fun c => cwComplexOfHomeomorph c e

end Topology
