/-
The finite based complex of a nerve.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveChains
import Mathlib.Data.Fintype.Pi

/-!
# The finite based complex of a nerve

In each degree the tuples of a nerve that span simplices are a finite basis.  The chain maps
between singular chains and tuples restrict to this basis, and straightening after taking nearest
tuples is homotopic to the identity of the singular chains.

## Main definitions

* `TopologicalFour.LTwo.Nerve.Tuple`: the basis, with positions `tuplePos`.
* `TopologicalFour.LTwo.Nerve.tupleBdry`: the boundary.
* `TopologicalFour.LTwo.Nerve.toTuples`, `TopologicalFour.LTwo.Nerve.ofTuples`: the chain maps.
-/

open Finsupp SingularSubdivision

noncomputable section

namespace TopologicalFour.LTwo.Nerve

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) {n : ℕ}

/-- The vertices of a nerve are finitely many. -/
instance instFintypeVertex : Fintype N.Vertex := N.fintype

/-- The tuples of a nerve that span a simplex of dimension `n`. -/
abbrev Tuple (n : ℕ) : Type := {w : Fin (n + 1) → N.Vertex // N.IsSimplex w}

/-- There are finitely many in each dimension. -/
instance instFintypeTuple (n : ℕ) : Fintype (N.Tuple n) := Fintype.ofFinite _

/-- A tuple sits at its first vertex. -/
def tuplePos (w : N.Tuple n) : X := N.pos (w.1 0)

/-- Tuples that span simplices as tuples of vertices. -/
def inclusion (n : ℕ) : (N.Tuple n →₀ ℤ) →ₗ[ℤ] TupleComplex.Chain N.Vertex (n + 1) :=
  lmapDomain ℤ ℤ Subtype.val

/-- A chain of tuples on those that span simplices. -/
def restriction (n : ℕ) : TupleComplex.Chain N.Vertex (n + 1) →ₗ[ℤ] (N.Tuple n →₀ ℤ) :=
  lsubtypeDomain {w | N.IsSimplex w}

/-- The inclusion is injective. -/
theorem inclusion_injective (n : ℕ) : Function.Injective (N.inclusion n) :=
  mapDomain_injective Subtype.val_injective

/-- The inclusion of a tuple. -/
theorem inclusion_single (w : N.Tuple n) :
    N.inclusion n (single w 1) = single (w.1 : Fin (n + 1) → N.Vertex) 1 := by
  simp [inclusion, lmapDomain_apply, mapDomain_single]

/-- Included chains are supported on simplices. -/
theorem isSupported_inclusion (c : N.Tuple n →₀ ℤ) : N.IsSupported (N.inclusion n c) := by
  classical
  intro w hw
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hw)
  exact v.2

/-- A chain supported on simplices is the inclusion of its restriction. -/
theorem inclusion_restriction {c : TupleComplex.Chain N.Vertex (n + 1)} (hc : N.IsSupported c) :
    N.inclusion n (N.restriction n c) = c := by
  classical
  ext w
  by_cases hw : N.IsSimplex w
  · exact mapDomain_apply Subtype.val_injective (N.restriction n c) ⟨w, hw⟩
  · rw [inclusion, lmapDomain_apply, mapDomain_of_notMem_range _ _ (by simpa using hw)]
    exact (Finsupp.notMem_support_iff.1 fun h => hw (hc w h)).symm

/-- The boundary of a supported chain is supported. -/
theorem isSupported_bdry {c : TupleComplex.Chain N.Vertex (n + 2)} (hc : N.IsSupported c) :
    N.IsSupported (TupleComplex.bdry N.Vertex (n + 1) c) := by
  classical
  intro w hw
  obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (support_apply_subset _ _ hw)
  rw [TupleComplex.bdry_single] at hwv
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hwv)
  rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hi))]
  exact N.isSimplex_comp (hc v hv) _

/-- The boundary of the complex of tuples. -/
def tupleBdry (n : ℕ) : (N.Tuple (n + 1) →₀ ℤ) →ₗ[ℤ] (N.Tuple n →₀ ℤ) :=
  N.restriction n ∘ₗ TupleComplex.bdry N.Vertex (n + 1) ∘ₗ N.inclusion (n + 1)

/-- The boundary is that of the tuples of vertices. -/
theorem inclusion_tupleBdry (c : N.Tuple (n + 1) →₀ ℤ) :
    N.inclusion n (N.tupleBdry n c) =
      TupleComplex.bdry N.Vertex (n + 1) (N.inclusion (n + 1) c) :=
  N.inclusion_restriction (N.isSupported_bdry (N.isSupported_inclusion c))

/-- The boundary squares to zero. -/
theorem tupleBdry_tupleBdry (c : N.Tuple (n + 2) →₀ ℤ) :
    N.tupleBdry n (N.tupleBdry (n + 1) c) = 0 :=
  N.inclusion_injective n (by rw [inclusion_tupleBdry, inclusion_tupleBdry,
    TupleComplex.bdry_bdry, map_zero])

/-- The chain map to the complex of tuples. -/
def toTuples (n : ℕ) : SChain X n →ₗ[ℤ] (N.Tuple n →₀ ℤ) :=
  N.restriction n ∘ₗ N.toNerve n

/-- It gives the nearest tuples of the small chain. -/
theorem inclusion_toTuples (c : SChain X n) :
    N.inclusion n (N.toTuples n c) = N.toNerve n c :=
  N.inclusion_restriction (N.isSupported_toNerve c)

/-- It is a chain map. -/
theorem tupleBdry_toTuples (c : SChain X (n + 1)) :
    N.tupleBdry n (N.toTuples (n + 1) c) = N.toTuples n (sbdry X n c) :=
  N.inclusion_injective n (by
    rw [inclusion_tupleBdry, inclusion_toTuples, inclusion_toTuples, bdry_toNerve])

/-- The straight simplices of tuples. -/
def ofTuples (n : ℕ) : (N.Tuple n →₀ ℤ) →ₗ[ℤ] SChain X n :=
  N.realiseChain n ∘ₗ N.inclusion n

/-- The straight simplex of one tuple. -/
theorem ofTuples_single (w : N.Tuple n) :
    N.ofTuples n (single w 1) = single (N.realise w.1) 1 := by
  rw [ofTuples, LinearMap.comp_apply, inclusion_single, realiseChain_single]

/-- Straightening is a chain map. -/
theorem sbdry_ofTuples (c : N.Tuple (n + 1) →₀ ℤ) :
    sbdry X n (N.ofTuples (n + 1) c) = N.ofTuples n (N.tupleBdry n c) := by
  simp only [ofTuples, LinearMap.comp_apply, inclusion_tupleBdry]
  exact N.sbdry_realiseChain (N.isSupported_inclusion c)

/-- The singular chains are dominated by the tuples, in degree zero. -/
theorem ofTuples_toTuples_zero (c : SChain X 0) :
    N.ofTuples 0 (N.toTuples 0 c) = c + sbdry X 0 (N.retractionHomotopy 0 c) := by
  rw [ofTuples, LinearMap.comp_apply, inclusion_toTuples, sbdry_retractionHomotopy_zero,
    add_sub_cancel]

/-- The singular chains are dominated by the tuples, in positive degrees. -/
theorem ofTuples_toTuples (c : SChain X (n + 1)) :
    N.ofTuples (n + 1) (N.toTuples (n + 1) c) = c + (sbdry X (n + 1)
      (N.retractionHomotopy (n + 1) c) + N.retractionHomotopy n (sbdry X n c)) := by
  rw [ofTuples, LinearMap.comp_apply, inclusion_toTuples, sbdry_retractionHomotopy,
    add_sub_cancel]

/-- The vertices of the tuples in the boundary are among those of the tuple. -/
theorem exists_of_mem_tupleBdry {w : N.Tuple (n + 1)} {v : N.Tuple n}
    (hv : v ∈ (N.tupleBdry n (single w 1)).support) (i : Fin (n + 1)) :
    ∃ j, v.1 i = w.1 j := by
  classical
  have h : v.1 ∈ (TupleComplex.bdry N.Vertex (n + 1) (single w.1 1)).support := by
    rw [← inclusion_single, ← inclusion_tupleBdry, Finsupp.mem_support_iff, inclusion,
      lmapDomain_apply, mapDomain_apply Subtype.val_injective]
    exact Finsupp.mem_support_iff.1 hv
  rw [TupleComplex.bdry_single] at h
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hk))]
  exact ⟨_, rfl⟩

/-- Taking nearest tuples of a chain in `V` stays within `ε` of `V`. -/
theorem dist_lt_of_mem_toTuples {V : Set X} {c : SChain X n} (hc : SmallSupp {V} c)
    {w : N.Tuple n} (hw : w ∈ (N.toTuples n c).support) (i : Fin (n + 1)) :
    ∃ x ∈ V, dist (N.pos (w.1 i)) x < ε :=
  N.dist_lt_of_mem_toNerve hc (Finsupp.mem_support_iff.2 (Finsupp.mem_support_iff.1 hw :)) i

end TopologicalFour.LTwo.Nerve
