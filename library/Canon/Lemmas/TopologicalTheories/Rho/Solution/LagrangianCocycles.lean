/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.FramingClass
import Canon.Surface.Basic

/-!
# Neighbourhoods of surfaces

A tube of a surface shrinks into every neighbourhood of the surface, and disjoint surfaces have
disjoint neighbourhoods.

## Main results

* `FarTopology.Rho.exists_closedBall_subset`: thin tubes.
* `FarTopology.Rho.exists_disjoint_open_nhds`: disjoint neighbourhoods.
-/

open Metric Set Topology TopManifold

noncomputable section

namespace FarTopology.Rho

variable {W : Type} [TopologicalSpace W]

/-- A product neighbourhood shrinks into any neighbourhood of the compact zero section. -/
theorem exists_closedBall_subset {S : Type} [TopologicalSpace S] [CompactSpace S]
    (ν : C(S × Framing.Plane, W)) {O : Set W} (hO : IsOpen O) (h : ∀ s, ν (s, 0) ∈ O) :
    ∃ r > 0, ∀ s, ∀ p ∈ closedBall (0 : Framing.Plane) r, ν (s, p) ∈ O := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (s := (univ : Set S)) isCompact_univ
    (t := {(0 : Framing.Plane)}) isCompact_singleton (hO.preimage ν.continuous)
    (fun p hp => by rw [mem_preimage, ← Prod.mk.eta (p := p), hp.2]; exact h _)
  obtain ⟨r, hr, hrv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (singleton_subset_iff.1 hv0))
  exact ⟨r, hr, fun s p hp => huv ⟨hu (mem_univ s), hrv hp⟩⟩

/-- Finitely many disjoint compact sets have disjoint open neighbourhoods. -/
theorem exists_disjoint_open_nhds [T2Space W] {k : ℕ} {L : Fin k → Set W}
    (hL : ∀ j, IsCompact (L j)) (hd : Pairwise fun j l => Disjoint (L j) (L l)) :
    ∃ O : Fin k → Set W, (∀ j, IsOpen (O j) ∧ L j ⊆ O j) ∧
      Pairwise fun j l => Disjoint (O j) (O l) := by
  have hsep : ∀ q : {q : Fin k × Fin k // q.1 ≠ q.2}, SeparatedNhds (L q.1.1) (L q.1.2) :=
    fun q => SeparatedNhds.of_isCompact_isCompact (hL _) (hL _) (hd q.2)
  choose A B hA hB hLA hLB hAB using hsep
  refine ⟨fun j => ⋂ l : {l // l ≠ j}, A ⟨(j, l.1), Ne.symm l.2⟩ ∩ B ⟨(l.1, j), l.2⟩,
    fun j => ⟨isOpen_iInter_of_finite fun l => (hA _).inter (hB _),
      subset_iInter fun l => subset_inter (hLA ⟨(j, l.1), Ne.symm l.2⟩) (hLB ⟨(l.1, j), l.2⟩)⟩,
    fun j l hjl => ?_⟩
  exact (hAB ⟨(j, l), hjl⟩).mono (fun x hx => (mem_iInter.1 hx ⟨l, Ne.symm hjl⟩).1)
    fun x hx => (mem_iInter.1 hx ⟨j, hjl⟩).2

end FarTopology.Rho

end
