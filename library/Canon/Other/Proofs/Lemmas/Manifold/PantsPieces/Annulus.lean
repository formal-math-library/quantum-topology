import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Pants

/-!
# The region off a pants decomposition with one curve is an annulus

On a connected closed oriented surface a pants decomposition with one curve leaves a single
region, with one end at each side of the curve.

## Main results

* `Canon.CappedRegion.numEnds_eq_two`: the region has two ends;
* `Canon.SimpleDiagram.IsPantsDecomposition.connectedComponentIn_eq_compl`: it is all of the
  complement.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]
  {P : SimpleDiagram (𝓡 2) F} {x : F}

namespace CappedRegion

variable (C : CappedRegion P (connectedComponentIn P.supportᶜ x))

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] in
/-- Two other ends at the curve of a given end are equal. -/
theorem eq_of_curve_eq {k l l' : Fin C.numEnds} (hl : k ≠ l) (hl' : k ≠ l')
    (h : C.curve k = C.curve l) (h' : C.curve k = C.curve l') : l = l' := by
  by_contra hne
  set v : EuclideanSpace ℝ (Fin 2) := turnPolar (0, 1)
  have hv : v ≠ 0 := fun h => by simpa [v, norm_turnPolar] using congrArg norm h
  have hmem : ∀ j, C.chart j v ∈ (Set.range fun i => C.chart i 0)ᶜ := by
    rintro j ⟨i, hi⟩
    rcases eq_or_ne i j with rfl | hne'
    · exact hv (C.injective_chart _ hi).symm
    · exact disjoint_left.1 (C.disjoint_chart hne') ⟨0, hi⟩ (mem_range_self v)
  have hband : C.band l (0, 1) = C.band l' (0, 1) :=
    (C.band_neg k _ hl h 0 1).trans (C.band_neg k _ hl' h' 0 1).symm
  have hpt : ∀ j, C.toRegion (C.chart j v) = C.band j (0, 1) := fun j => by
    rw [C.toRegion_chart _ _ hv, (C.isAnnularBand_band _).bandPolar_turnPolar one_pos]
  have := C.injOn_toRegion (hmem l) (hmem l') (by rw [hpt, hpt, hband])
  exact disjoint_left.1 (C.disjoint_chart hne) ⟨v, this⟩ (mem_range_self v)

/-- **A region off a pants decomposition with one curve has two ends.** -/
theorem numEnds_eq_two (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    (hn : P.numComponents = 1) (hx : x ∉ P.support) : C.numEnds = 2 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hsub : Subsingleton (Fin P.numComponents) := Fin.subsingleton_iff_le_one.2 hn.le
  have hle : C.numEnds ≤ 2 := by
    by_contra h
    have := C.eq_of_curve_eq (k := ⟨0, by omega⟩) (l := ⟨1, by omega⟩) (l' := ⟨2, by omega⟩)
      (by simp) (by simp) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simp at this
  obtain ⟨m, hm⟩ : ∃ m, C.numEnds = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have hR : IsClosed (connectedComponentIn P.supportᶜ x) :=
      isClosed_of_closure_subset fun y hy => (C.closure_subset hy).resolve_right fun h => by
        obtain ⟨l, -⟩ := mem_iUnion.1 h
        exact (Fin.cast h0 l).elim0
    have huniv := IsClopen.eq_univ
      ⟨hR, P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn⟩
      ⟨x, mem_connectedComponentIn hx⟩
    exact connectedComponentIn_subset _ _ (huniv.ge (mem_univ (P.component ⟨0, by omega⟩ 0)))
      (mem_iUnion.2 ⟨_, 0, rfl⟩)
  by_contra h2
  obtain rfl : m = 0 := by omega
  obtain ⟨k, others, hoi, hor⟩ := exists_range_eq_compl hm
  exact C.false_of_one_end hP o k hor

end CappedRegion

/-- **With one curve the region is the whole complement.** -/
theorem SimpleDiagram.IsPantsDecomposition.connectedComponentIn_eq_compl
    (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F) (hn : P.numComponents = 1)
    (hx : x ∉ P.support) : connectedComponentIn P.supportᶜ x = P.supportᶜ := by
  obtain ⟨C⟩ := P.nonempty_cappedRegion o (by omega) hx
  have hsub : Subsingleton (Fin P.numComponents) := Fin.subsingleton_iff_le_one.2 hn.le
  have h2 := C.numEnds_eq_two hP o hn hx
  let k : Fin C.numEnds := ⟨0, by omega⟩
  let i := C.curve k
  have hsupp : P.support = (P.component i).range :=
    (iUnion_subset fun j => by rw [Subsingleton.elim j i]).antisymm
      (subset_iUnion (fun j => (P.component j).range) i)
  have hclosed : IsClosed (connectedComponentIn P.supportᶜ x ∪ (P.component i).range) :=
    isClosed_of_closure_subset <| by
      rw [closure_union, (P.component i).isCompact_range.isClosed.closure_eq]
      exact union_subset (C.closure_subset.trans (union_subset_union_right _
        (iUnion_subset fun l => by rw [Subsingleton.elim (C.curve l) i]))) subset_union_right
  have huniv := IsClopen.eq_univ ⟨hclosed, C.isOpen_union_curve (k := k) (l := ⟨1, by omega⟩)
    (by simp [k]) (Subsingleton.elim _ _)⟩ ⟨x, .inl (mem_connectedComponentIn hx)⟩
  refine (connectedComponentIn_subset _ _).antisymm fun y hy =>
    (huniv.ge (mem_univ y)).resolve_right ?_
  rwa [← hsupp]

end Canon

end
