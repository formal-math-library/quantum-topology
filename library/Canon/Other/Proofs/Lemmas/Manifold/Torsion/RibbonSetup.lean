import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTubeLift
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreSecants
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffWeight
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCurve

/-!
# Ribbons in a shifted setup

When the curves of finitely many disjoint shifted tubes fill the subcomplex of a flag subdivision,
each ribbon cycle runs along one of them.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.exists_core`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon


variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]

namespace SmoothTriangulation

variable [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- If the curves of disjoint shifted tubes fill the subcomplex then each cycle runs along one of
them. -/
theorem RibbonCycle.exists_core [T2Space M] (h : T.IsFlagSubdivision T' F)
    {C : Finset (Fin T.numVertices)} {δ : ℝ} (R : RibbonCycle F C δ) {ι : Type*} [Finite ι]
    (S : ι → ShiftedTube M) (hC : T.simplex C = ⋃ a, (S a).core)
    (hdisj : Pairwise fun a b => Disjoint (S a).core (S b).core) :
    ∃ a, (∀ t, T'.extend (R.coreWeight t) ∈ (S a).core) ∧
      ∀ q ∈ (S a).core, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0 := by
  have h0 : ∀ t, R.loop 0 t = T'.extend (R.coreWeight t) := fun t => by simp [loop, curve]
  have hmem : ∀ t, R.loop 0 t ∈ ⋃ a, (S a).core := fun t => by
    rw [← hC, ← h.offWeight_eq_zero_iff, R.offWeight_loop (l := 0) ⟨le_rfl, zero_le_one⟩]
  have hl : Continuous (R.loop 0) := R.continuous_loop ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hmem 0)
  have hclosed : ∀ b, IsClosed (R.loop 0 ⁻¹' (S b).core) := fun b =>
    (S b).isCompact_core.isClosed.preimage hl
  have hcompl : (R.loop 0 ⁻¹' (S a).core)ᶜ = ⋃ b : {b // b ≠ a}, R.loop 0 ⁻¹' (S b).core := by
    ext t
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    refine ⟨fun ht => ?_, fun ⟨b, hb, hbt⟩ ht => disjoint_left.1 (hdisj hb) hbt ht⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hmem t)
    exact ⟨b, fun e => ht (e ▸ hb), hb⟩
  have hclopen : IsClopen (R.loop 0 ⁻¹' (S a).core) :=
    ⟨hclosed a, isClosed_compl_iff.1 (hcompl ▸ isClosed_iUnion_of_finite fun b => hclosed b.1)⟩
  have huniv := hclopen.eq_univ ⟨0, ha⟩
  exact ⟨a, fun t => h0 t ▸ (eq_univ_iff_forall.1 huniv t :), fun q hq =>
    (h.offWeight_eq_zero_iff C q).2 (hC ▸ mem_iUnion.2 ⟨a, hq⟩)⟩

end SmoothTriangulation

end Canon

end
