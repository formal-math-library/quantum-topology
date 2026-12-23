import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.InDisc
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.InertComponent
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TreeOfADegree
import Canon.Other.Proofs.Lemmas.Manifold.Link.Complement

/-!
# A move of higher A-degree is one of lower A-degree

In a three-manifold with boundary a small ball near the boundary misses a clasper and a link, and
holds an inert tame tree of any positive A-degree. So `A_l`-equivalence implies `A_k`-equivalence
for `1 ≤ k ≤ l`.

## Main results

* `Canon.GraphClasper.IsSurgeryResult.isAkMove_of_le`
* `Canon.ProperLink.IsAkEquivalent.of_le`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] {o : ManifoldOrientation J M}

/-- The vectors of a positive frame are independent. -/
theorem IsPositiveFrame.linearIndependent {r : Orientation ℝ V (Fin (finrank ℝ V))}
    {v : Fin (finrank ℝ V) → V} (hv : IsPositiveFrame r v) : LinearIndependent ℝ v := by
  induction r using Module.Ray.ind with | h g hg =>
  rw [isPositiveFrame_rayOfNeZero] at hv
  by_contra hdep
  rw [g.map_linearDependent _ hdep] at hv
  exact lt_irrefl _ hv

/-- An embedding of an open set of space lands in the interior. -/
theorem Clasper.IsPositiveEmbeddingOn.isInteriorPoint {U : Set V} {e : V → M}
    (he : IsPositiveEmbeddingOn o U e) (hU : IsOpen U) {p : V} (hp : p ∈ U) :
    J.IsInteriorPoint (e p) := by
  obtain ⟨h, hv⟩ := he.2.2
  refine ((he.2.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv ?_ BoundarylessManifold.isInteriorPoint
  show Function.Surjective (differential (𝓡 3) J e p).toLinearMap
  rw [← LinearMap.range_eq_top, ← top_le_iff,
    ← ((hv p hp).linearIndependent).span_eq_top_of_card_eq_finrank' (by simp)]
  exact Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨_, rfl⟩)

namespace GraphClasper

/-- The neighbourhood of a clasper lies in the interior. -/
theorem isInteriorPoint_of_mem_region (G : GraphClasper o) {x : M} (hx : x ∈ G.region) :
    J.IsInteriorPoint x := by
  rcases hx with hx | hx <;> obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  · exact (G.constituentChart_isPositiveEmbeddingOn i).isInteriorPoint
      (Clasper.Constituent.isOpen_chartDomain _) ((G.kind i).region_subset_domain hp)
  · exact (G.edgeChart_isPositiveEmbeddingOn i).isInteriorPoint isOpen_univ (mem_univ p)

variable [T2Space M] {c a : ℕ} {L L' : ProperLink J M c a}

/-- With a boundary point about, surgery of A-degree at least `k ≥ 1` is an `A_k`-move. -/
theorem IsSurgeryResult.isAkMove_of_le {G : GraphClasper o} (hG : G.IsAdmissible)
    (hr : G.IsSurgeryResult L L') {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ G.aDegree) {x : M}
    (hx : J.IsBoundaryPoint x) : L.IsAkMove o k L' := by
  have hxG : G.regionᶜ ∈ 𝓝 x := G.isCompact_region.isClosed.isOpen_compl.mem_nhds fun h =>
    (J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx (G.isInteriorPoint_of_mem_region h)
  obtain ⟨y, hyG, hyi, hyL⟩ :=
    L.exists_mem_interior_notMem_image finrank_euclideanSpace_fin hxG
  obtain ⟨g, hg, h0⟩ := exists_isOrientedDisc o hyi
  obtain ⟨T, φ, hT, hTa, hTk, hφ⟩ := ClasperModels.exists_tame_tree_aDegree hk
  -- shrink the disc until it misses the clasper and the link
  obtain ⟨hcs, hper, -, -, has, -⟩ := L.isProperLinkFamily.toIsProperImmersionFamily
  have himage : IsCompact L.image :=
    (isCompact_iUnion fun i =>
      Function.Periodic.compact_of_continuous (hper i) one_ne_zero (hcs i).continuous).union
        (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (has i).continuousOn)
  have hopen : IsOpen (G.region ∪ L.image)ᶜ :=
    (G.isCompact_region.union himage).isClosed.isOpen_compl
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hg.isOpenEmbedding.continuous) 0
    (by simp only [mem_preimage, h0, mem_compl_iff, mem_union]; tauto)
  obtain ⟨s, hs0, hs⟩ := T.isCompact_region.isBounded.subset_ball_lt 0 0
  let D : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 (r / s) (by positivity))
  have hD : IsOrientedDisc o (g ∘ D) := hg.comp_diffeomorph D.toDiffeomorph fun v =>
    preservesOrientationAt_affine D.hasFDerivAt (by
      rw [show (D : V →L[ℝ] V).toLinearMap = (r / s) • LinearMap.id from
        LinearMap.ext fun v => rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
  obtain ⟨ψ, hψ⟩ := hφ.exists_inDisc T.isCompact_region hD
  have hmiss : Disjoint (T.inDisc hD).region (G.region ∪ L.image) := by
    rw [region_inDisc, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hm
    refine hball (mem_ball_zero_iff.2 ?_) hm
    have := mem_ball_zero_iff.1 (hs hp)
    show ‖(r / s) • p‖ < r
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hs0]
    exact mul_lt_mul_of_pos_left this hr0
  exact hr.isAkMove_of_inert hG hle (hTa.inDisc hD) hTk hT.1.1 hψ
    (hmiss.mono_right subset_union_left).symm (hmiss.mono_right subset_union_right)

end GraphClasper

namespace ProperLink

variable [T2Space M] {c a : ℕ} {L L' : ProperLink J M c a}

/-- With a boundary point about, `A_l`-equivalence implies `A_k`-equivalence for `1 ≤ k ≤ l`. -/
theorem IsAkEquivalent.of_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) {x : M}
    (hx : J.IsBoundaryPoint x) (h : L.IsAkEquivalent o l L') : L.IsAkEquivalent o k L' :=
  h.mono fun _ _ => Or.imp_left fun ⟨_, hG, hd, hr⟩ =>
    hr.isAkMove_of_le hG hk (hd ▸ hkl) hx

end ProperLink

end Canon
