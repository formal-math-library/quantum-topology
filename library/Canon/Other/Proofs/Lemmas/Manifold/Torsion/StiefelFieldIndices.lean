import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldIndices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CorrespondsSubdivide
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldIndex

/-!
# Chains of indices of changed singular fields

The centres of the cells of a barycentric cell structure are the barycentres. So a field that
agrees with the singular field of a triangulation next to some barycentres and vanishes nowhere
else has as chain of indices their signed sum, and the boundary of an Euler chain at the centres is
the chain of indices of the singular field itself.

## Main results

* `Canon.SmoothTriangulation.IsBarycentricCellStructure.exists_cellEquiv`
* `Canon.SmoothTriangulation.hasFieldIndices_of_eventuallyEq`
* `Canon.SmoothTriangulation.hasFieldIndices_stiefelField`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation

open FieldDegree

/-- The barycentre determines the simplex. -/
theorem simplexBarycentre_injective {V : Type*} [DecidableEq V] :
    Function.Injective (simplexBarycentre : Finset V → V → ℝ) := fun s t h => by
  ext v
  have hv := congrFun h v
  simp only [simplexBarycentre] at hv
  by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp only [hs, ht, if_true, if_false] at hv ⊢
  · exact absurd hv (inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨v, hs⟩)))
  · exact absurd hv.symm (inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨v, ht⟩)))

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : SmoothTriangulation n M)

omit [Nonempty M] in
/-- The barycentre of a face is a point of the realisation. -/
theorem simplexBarycentre_mem_realization {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : simplexBarycentre s ∈ geometricRealization T.complex := by
  have hne := (T.complex.isRelLowerSet_faces hs).1
  refine mem_iUnion₂.2 ⟨s, hs, ⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
  · simp only [simplexBarycentre]
    split_ifs <;> positivity
  · simp [simplexBarycentre, Finset.sum_ite_mem, hne.card_pos.ne']

/-- Distinct faces have distinct barycentres in the manifold. -/
theorem eq_of_extend_simplexBarycentre_eq {s t : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) (ht : t ∈ T.complex.faces)
    (h : T.extend (simplexBarycentre s) = T.extend (simplexBarycentre t)) : s = t := by
  rw [show simplexBarycentre s = ((⟨_, T.simplexBarycentre_mem_realization hs⟩ :
      geometricRealization T.complex) : Fin T.numVertices → ℝ) from rfl,
    show simplexBarycentre t = ((⟨_, T.simplexBarycentre_mem_realization ht⟩ :
      geometricRealization T.complex) : Fin T.numVertices → ℝ) from rfl,
    T.extend_apply, T.extend_apply] at h
  exact simplexBarycentre_injective (congrArg Subtype.val (T.homeo.injective h))

/-- In a barycentric cell structure the cells correspond to the faces and are centred at their
barycentres. -/
theorem IsBarycentricCellStructure.exists_cellEquiv [CWComplex (univ : Set M)]
    {T : SmoothTriangulation n M} (hT : T.IsBarycentricCellStructure) :
    ∃ cell : (Σ k, RelCWComplex.cell (univ : Set M) k) ≃ {s // s ∈ T.complex.faces},
      ∀ a, (cell a).1.card = a.1 + 1 ∧
        RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1 ∧
        cellCenter a.1 a.2 = T.extend (simplexBarycentre (cell a).1) := by
  classical
  obtain ⟨⟨cell, hcell⟩, hctr⟩ := hT
  refine ⟨cell, fun a => ⟨(hcell a).1, (hcell a).2, ?_⟩⟩
  have hmem : cellCenter a.1 a.2 ∈ T.openSimplexImage (cell a).1 :=
    (hcell a).2 ▸ cellCenter_mem_openCell a
  obtain ⟨y, ⟨s, hs, hy⟩, hy'⟩ := hctr a
  obtain ⟨z, hz, hz'⟩ := hmem
  obtain rfl : z = y := T.homeo.injective (hz'.trans hy'.symm)
  suffices hsa : s = (cell a).1 by
    rw [← hsa, ← hy, T.extend_apply]
    exact hz'.symm
  ext v
  constructor <;> intro hv
  · by_contra hva
    have := hz.1.2 v hva
    rw [hy] at this
    have h0 : s = ∅ := by simpa [simplexBarycentre, hv] using this
    simp [h0] at hv
  · by_contra hvs
    have := hz.2 v hv
    rw [hy] at this
    simp [simplexBarycentre, hvs] at this

end General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [Nonempty M] (T : SmoothTriangulation 3 M)

/-- A field that is the singular field next to the barycentres of some faces, and has no other
zeros, has their signed sum as a chain of indices. -/
theorem hasFieldIndices_of_eventuallyEq {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (S : Finset (Finset (Fin T.numVertices))) (hS : ∀ s ∈ S, s ∈ T.complex.faces)
    (hzero : ∀ q, X q = 0 → ∃ s ∈ S, q = T.extend (simplexBarycentre s))
    (hnear : ∀ s ∈ S, ∀ᶠ q in 𝓝 (T.extend (simplexBarycentre s)), X q = T.stiefelField q) :
    HasFieldIndices X (∑ s ∈ S,
      (-1 : ℤ) ^ (s.card - 1) • Hurewicz.pointChain (T.extend (simplexBarycentre s))) := by
  classical
  let b := fun s : Finset (Fin T.numVertices) => T.extend (simplexBarycentre s)
  have hb : InjOn b S := fun s hs t ht h =>
    T.eq_of_extend_simplexBarycentre_eq (hS s hs) (hS t ht) h
  have hsum : ∀ s ∈ S, ∑ t ∈ S.filter (fun t => b t = b s), (-1 : ℤ) ^ (t.card - 1) =
      (-1) ^ (s.card - 1) := fun s hs => by
    rw [Finset.sum_eq_single s]
    · exact fun t ht hts => absurd (hb (Finset.mem_filter.1 ht).1 hs (Finset.mem_filter.1 ht).2) hts
    · exact fun h => absurd (by simp [hs]) h
  refine ⟨S.image b, fun p => ∑ t ∈ S.filter (fun t => b t = p), (-1 : ℤ) ^ (t.card - 1),
    fun q => ⟨fun h => ?_, fun h => ?_⟩, ?_, fun p hp f x hf hfx => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hzero q h
    exact Finset.mem_image_of_mem b hs
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    rw [(hnear s hs).self_of_nhds]
    refine T.stiefelField_eq_zero_of_mem_barycentres ⟨⟨_, T.simplexBarycentre_mem_realization
      (hS s hs)⟩, ⟨s, hS s hs, rfl⟩, (T.extend_apply _).symm⟩
  · rw [Finset.sum_image hb]
    exact Finset.sum_congr rfl fun s hs => by beta_reduce; rw [hsum s hs]
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    beta_reduce
    rw [hsum s hs, ← T.fieldIndex_pullVector_stiefelField hf (hS s hs) hfx]
    refine fieldIndex_congr ?_
    filter_upwards [hf.contMDiffAt.continuousAt.eventually
      ((show f x = T.extend (simplexBarycentre s) from hfx).symm ▸ hnear s hs)] with y hy
    simp [pullVector, hy]

/-- The boundary of an Euler chain at the centres is a chain of indices of the singular field. -/
theorem hasFieldIndices_stiefelField [CWComplex (univ : Set M)]
    [RelCWComplex.Finite (univ : Set M)] (hT : T.IsBarycentricCellStructure) (ξ : EulerChain M)
    (hξ : ∀ a, ξ.point a = cellCenter a.1 a.2) :
    HasFieldIndices T.stiefelField (singularBoundary M 0 ξ.chain) := by
  classical
  obtain ⟨cell, hcell⟩ := hT.exists_cellEquiv
  have := Fintype.ofFinite (Σ k, Cell M k)
  set S := Finset.univ.filter fun s => s ∈ T.complex.faces
  have hmem : ∀ s, s ∈ S ↔ s ∈ T.complex.faces := by simp [S]
  convert T.hasFieldIndices_of_eventuallyEq S (fun s hs => (hmem s).1 hs) (fun q hq => ?_)
    fun s _ => Eventually.of_forall fun q => rfl using 1
  · rw [ξ.boundary_eq, finsum_eq_sum_of_fintype]
    refine Finset.sum_bij (fun a _ => (cell a).1) (fun a _ => (hmem _).2 (cell a).2)
      (fun a _ b _ h => cell.injective (Subtype.ext h))
      (fun s hs => ⟨cell.symm ⟨s, (hmem s).1 hs⟩, Finset.mem_univ _, by simp⟩) fun a _ => ?_
    rw [hξ, (hcell a).2.2, (hcell a).1, Nat.add_sub_cancel]
    rfl
  · by_contra h
    refine T.stiefelField_ne_zero_of_notMem_barycentres (p := q) (fun hb => h ?_) hq
    obtain ⟨y, ⟨s, hs, hy⟩, rfl⟩ := hb
    exact ⟨s, (hmem s).2 hs, by rw [← hy, T.extend_apply]⟩

end Canon.SmoothTriangulation

end
