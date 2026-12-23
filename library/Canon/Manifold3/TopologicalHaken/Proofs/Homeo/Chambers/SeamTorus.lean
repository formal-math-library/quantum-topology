/-
Boundary tori of a chamber that lie in the seam.
-/
import Canon.Lemmas.FundamentalGroup.Peripheral

/-!
# Tori in the seam

A torus of the boundary that lies in the seam and that no path of the seam leaves is a region by
itself: exactly one representative lies on it, and the group of its region is conjugate to that
of the torus.  Among finitely many disjoint compact pieces, a preconnected part of their union
that meets one of them lies in it.

## Main results

* `LowDimensionalTopology.Chambers.subset_range_of_isPreconnected`: connected sets stay in one piece.
* `LowDimensionalTopology.Chambers.exists_seamTorus`: the region of a torus in the seam.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fundamentalGroupMulEquivOfPath peripheralSubgroupB)

namespace LowDimensionalTopology.Chambers

/-- **A preconnected set in a finite disjoint union of compact pieces stays in one of them.** -/
theorem subset_range_of_isPreconnected {Y Q κ : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Q] [T2Space Q] [Finite κ] (φ : κ → C(Y, Q))
    (hd : Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) {A : Set Q}
    (hA : IsPreconnected A) (hcov : A ⊆ ⋃ i, range (φ i)) {i : κ}
    (hne : (A ∩ range (φ i)).Nonempty) : A ⊆ range (φ i) := by
  have hc : ∀ k, IsClosed (range (φ k)) := fun k => (isCompact_range (φ k).continuous).isClosed
  set R := ⋃ k : {k // k ≠ i}, range (φ k.1) with hR
  have hdR : Disjoint (range (φ i)) R :=
    disjoint_iUnion_right.2 fun k => hd (Ne.symm k.2 : i ≠ k.1)
  have hsub : A ⊆ range (φ i) ∪ R := fun q hq => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hq)
    rcases eq_or_ne k i with rfl | hki
    exacts [Or.inl hk, Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)]
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _ (hc i)
      (isClosed_iUnion_of_finite fun k : {k // k ≠ i} => hc k.1) hsub
      (by rw [hdR.inter_eq, inter_empty]) with h | h
  · exact h
  · obtain ⟨q, hqA, hqi⟩ := hne
    exact absurd (h hqA) (disjoint_left.1 hdR hqi)

/-- **The region of a torus in the seam.** -/
theorem exists_seamTorus {Q : Type*} [TopologicalSpace Q] {x : Q} {S : Set Q} {ι : Type*}
    (a : ι → S) (δ : ∀ r, Path (a r : Q) x) (ha : ∀ s, ∃! r, Joined (a r) s)
    (φ : C(Circle × Circle, Q)) (hφ : IsEmbedding φ) (hin : range φ ⊆ S)
    (hstay : ∀ {u v : Q} (l : Path u v), (∀ t, l t ∈ S) → u ∈ range φ → ∀ t, l t ∈ range φ)
    (p : Path (φ (1, 1)) x) :
    ∃ (r : ι) (h : FundamentalGroup Q x), (∀ r', (a r' : Q) ∈ range φ ↔ r' = r) ∧
      ∀ z, z ∈ peripheralSubgroupB S (a r) (δ r) ↔
        h * z * h⁻¹ ∈ (FundamentalGroup.map φ (1, 1)).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let s : S := ⟨φ (1, 1), hin (mem_range_self _)⟩
  obtain ⟨r, ⟨d⟩, huniq⟩ := ha s
  -- the loops of the seam at the base point are loops of the torus
  have hgrp : peripheralSubgroupB S s p = (FundamentalGroup.map φ (1, 1)).range.map
      (fundamentalGroupMulEquivOfPath p).toMonoidHom := by
    refine congrArg (Subgroup.map _) (le_antisymm ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      induction l using Quotient.inductionOn with
      | _ l =>
        have hl : ∀ t, (l t : Q) ∈ range φ :=
          hstay (l.map continuous_subtype_val) (fun t => (l t).2) (mem_range_self _)
        let e := hφ.toHomeomorph
        let l' : Path ((1, 1) : Circle × Circle) (1, 1) :=
          { toFun := fun t => e.symm ⟨l t, hl t⟩
            continuous_toFun := e.symm.continuous.comp
              ((continuous_subtype_val.comp l.continuous).subtype_mk hl)
            source' := e.symm_apply_eq.2 (Subtype.ext (by simp [e, s]))
            target' := e.symm_apply_eq.2 (Subtype.ext (by simp [e, s])) }
        refine ⟨FundamentalGroup.fromPath (qmk l'), ?_⟩
        refine congrArg (fun q => FundamentalGroup.fromPath (qmk q)) (Path.ext (funext fun t => ?_))
        exact congrArg Subtype.val (e.apply_symm_apply ⟨l t, hl t⟩)
    · rintro _ ⟨l, rfl⟩
      refine ⟨FundamentalGroup.map
        (⟨fun q => ⟨φ q, hin (mem_range_self q)⟩, by fun_prop⟩ : C(Circle × Circle, S)) (1, 1) l,
        ?_⟩
      induction l using Quotient.inductionOn with
      | _ l => rfl
  refine ⟨r, (FundamentalGroup.fromPath
    (qmk (((d.map continuous_subtype_val).trans p).symm.trans (δ r))))⁻¹,
      fun r' => ⟨fun hr' => huniq r' ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨q, hq⟩ := hr'
    exact ⟨((PathConnectedSpace.somePath q ((1, 1) : Circle × Circle)).map
      (f := fun q => (⟨φ q, hin (mem_range_self q)⟩ : S)) (by fun_prop)).cast
        (Subtype.ext hq.symm) rfl⟩
  · rintro rfl
    have h := hstay (d.symm.map continuous_subtype_val) (fun t => (d.symm t).2)
      (mem_range_self _) 1
    simpa using h
  · rw [← hgrp, ← FundamentalGroup.peripheralSubgroup_path_in S d p,
      FundamentalGroup.peripheralSubgroup_eq_map_conj S (a r)
        ((d.map continuous_subtype_val).trans p) (δ r),
      Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv]

end LowDimensionalTopology.Chambers
