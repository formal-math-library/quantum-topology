import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffWeight

/-!
# The barycentres of the simplices of flags

In the coordinates of a triangulation the barycentre of the simplex of a flag of its subdivision
along flags has as support the last face of the flag and as greatest coordinates those of the
first.

## Main results

* `Canon.EndingFlag.sum_smul_ne_zero_iff`, `Canon.EndingFlag.forall_le_iff_mem_first`
* `Canon.SmoothTriangulation.IsFlagSubdivision.homeo_symm_extend_simplexOf`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

namespace EndingFlag

variable {V W ι : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]
  {face : ι → Finset V} {F : W → Finset V} {q : ι → Prop} {m : ℕ}
  {f : EndingFlag (fun r s => face r ⊂ face s) q m}

theorem sum_smul_apply (i : V) :
    (∑ v, simplexBarycentre (simplexOf F f) v • simplexBarycentre (F v)) i =
      ∑ v ∈ simplexOf F f, simplexBarycentre (simplexOf F f) v *
        (if i ∈ F v then ((F v).card : ℝ)⁻¹ else 0) := by
  rw [Finset.sum_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm.trans
    (Finset.sum_congr rfl fun v _ => ?_)
  · simp [simplexBarycentre, hv]
  · simp [simplexBarycentre]

variable [Fintype V] (hrange : ∀ r, ∃ v, F v = face r) (hne : ∀ v, (F v).Nonempty)
include hrange hne

omit [Fintype V] in
/-- The support of the barycentre of the simplex of a flag is the last face. -/
theorem sum_smul_ne_zero_iff (i : V) :
    (∑ v, simplexBarycentre (simplexOf F f) v • simplexBarycentre (F v)) i ≠ 0 ↔
      i ∈ face f.last := by
  rw [sum_smul_apply]
  constructor
  · intro h
    obtain ⟨v, hv, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (first_subset_of_mem hv).2 (by_contra fun hi => h0 (by rw [if_neg hi, mul_zero]))
  · intro hi
    obtain ⟨v, hv⟩ := hrange (f.seq rfl (Fin.last _))
    have hvs : v ∈ simplexOf F f := mem_simplexOf.2 ⟨_, hv⟩
    refine (Finset.sum_pos' (fun w hw => ?_) ⟨v, hvs, mul_pos ?_ ?_⟩).ne'
    · refine mul_nonneg ?_ ?_
      · simp only [simplexBarycentre]
        split_ifs; positivity
      · split_ifs <;> positivity
    · simp only [simplexBarycentre, if_pos hvs]
      exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hvs⟩))
    · rw [if_pos (by rwa [hv, f.seq_last rfl])]
      exact inv_pos.2 (Nat.cast_pos.2 (hne v).card_pos)

/-- The greatest coordinates of the barycentre of the simplex of a flag are those of the first
face. -/
theorem forall_le_iff_mem_first (i : V) :
    (∀ j, (∑ v, simplexBarycentre (simplexOf F f) v • simplexBarycentre (F v)) j ≤
      (∑ v, simplexBarycentre (simplexOf F f) v • simplexBarycentre (F v)) i) ↔
      i ∈ face f.first := by
  refine ⟨mem_first_of_forall_le hrange hne, fun hi j => ?_⟩
  rw [sum_smul_apply, sum_smul_apply]
  refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ ?_
  · rw [if_pos ((first_subset_of_mem hv).1 hi)]
    split_ifs <;> first | exact le_rfl | positivity
  · simp only [simplexBarycentre]
    split_ifs; positivity

end EndingFlag

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- The barycentre of a simplex of a subdivision along flags in the coordinates of the
triangulation. -/
theorem IsFlagSubdivision.homeo_symm_extend_simplexOf (h : T.IsFlagSubdivision T' F)
    {σ : Finset (Fin T'.numVertices)} (hσ : σ ∈ T'.complex.faces) :
    (T.homeo.symm (T'.extend (simplexBarycentre σ))).1 =
      ∑ v, simplexBarycentre σ v • simplexBarycentre (F v) := by
  let z : geometricRealization T'.complex := ⟨simplexBarycentre σ, mem_iUnion₂.2 ⟨σ, hσ,
    simplexBarycentre_mem_closedSimplex (T'.complex.isRelLowerSet_faces hσ).1⟩⟩
  funext i
  rw [show T'.extend (simplexBarycentre σ) = T'.homeo z from T'.extend_apply z,
    h.homeo_symm_apply, T'.homeo.symm_apply_apply]
  simp [z]

end SmoothTriangulation

end Canon

end
