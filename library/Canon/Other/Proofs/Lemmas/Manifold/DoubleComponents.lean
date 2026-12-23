import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.OpensOrientation
import Canon.Other.Proofs.Manifold.Double
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Doubles of clopen parts

Preserving orientation in the topological sense passes to open subsets. If `D` is a double of `M`
along `i` and `j` and `U ⊆ M` is open and closed, then `i(U) ∪ j(U)` is open and closed in `D`,
and it is a double of `U`.

## Main results

* `Canon.IsTopologicallyOrientationPreserving.restrict`;
* `Canon.IsDoubleAlong.exists_isDouble_part`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped Manifold

namespace Canon

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- A map that preserves orientation does so from an open subset into an open subset. -/
theorem IsTopologicallyOrientationPreserving.restrict {o : ManifoldOrientation I M}
    {o' : ManifoldOrientation J N} {f : M → N} (h : IsTopologicallyOrientationPreserving o o' f)
    (U : Opens M) (V : Opens N) (g : U → V) (hg : ∀ x, (g x : N) = f x) :
    IsTopologicallyOrientationPreserving (o.restrict U) (o'.restrict V) g := by
  refine ⟨continuous_induced_rng.2 ((h.1.comp continuous_subtype_val).congr fun x => (hg x).symm),
    fun x hx => ?_⟩
  obtain ⟨L, hL, hd⟩ := h.2 x.val (I.isInteriorPoint_iff_isInteriorPoint_val.1 hx)
  refine ⟨L, by rwa [o.orient_restrict, o'.orient_restrict, hg], ?_⟩
  have hx₀ : extChartAt I x x = extChartAt I x.val x.val := by
    simp [extChartAt, U.chartAt_eq]
  rw [hx₀, isOrientationPreservingAt_iff]
  refine (isOrientationPreservingAt_iff.1 hd).congr ?_
  have ht : Tendsto I.symm (𝓝 (extChartAt I x.val x.val)) (𝓝 (chartAt H x.val x.val)) :=
    I.continuous_symm.tendsto' _ _ (by simp [extChartAt])
  filter_upwards [ht.eventually (U.chartAt_subtype_val_symm_eventuallyEq (x := x))] with v hv
  simp only [comp_apply] at hv
  refine congrArg L.symm ?_
  simp only [extChartAt_coe, extChartAt_coe_symm, comp_apply, V.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, hg, hv]

namespace IsDoubleAlong

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) D] [IsManifold (𝓡 n) 1 D]
  {o : ManifoldOrientation (𝓡∂ n) M} {oD : ManifoldOrientation (𝓡 n) D} {i j : M → D}

/-- Two points of the two copies that coincide come from one point. -/
theorem eq_of_apply_eq (h : IsDoubleAlong o oD i j) {x y : M} (e : i x = j y) : x = y := by
  obtain ⟨z, hz, hzx⟩ : i x ∈ i '' (𝓡∂ n).boundary M := h.inter_eq ▸ ⟨⟨x, rfl⟩, y, e.symm⟩
  obtain rfl := h.isClosedEmbedding_left.injective hzx
  exact h.isClosedEmbedding_right.injective ((h.eq_on_boundary z hz).symm.trans e)

/-- The copies of a part of `M` and those of its complement make up complementary parts of the
double. -/
theorem compl_image_union_image (h : IsDoubleAlong o oD i j) (s : Set M) :
    (i '' s ∪ j '' s)ᶜ = i '' sᶜ ∪ j '' sᶜ := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · rcases (h.union_eq.symm ▸ mem_univ z : z ∈ range i ∪ range j) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨x, fun hx => hz (Or.inl ⟨x, hx, rfl⟩), rfl⟩
    · exact Or.inr ⟨x, fun hx => hz (Or.inr ⟨x, hx, rfl⟩), rfl⟩
  rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
  · exact hx (h.isClosedEmbedding_left.injective e ▸ hy)
  · exact hx ((h.eq_of_apply_eq e.symm).symm ▸ hy)
  · exact hx (h.eq_of_apply_eq e ▸ hy)
  · exact hx (h.isClosedEmbedding_right.injective e ▸ hy)

/-- The two copies of an open and closed part of `M` form an open and closed part of the double
which is a double of that part. -/
theorem exists_isDouble_part (h : IsDoubleAlong o oD i j) (U : Opens M)
    (hU : IsClosed (U : Set M)) :
    ∃ W : Opens D, IsClosed (W : Set D) ∧ (W : Set D) = i '' U ∪ j '' U ∧
      IsDouble (o.restrict U) (oD.restrict W) := by
  have hclosed : ∀ s : Set M, IsClosed s → IsClosed (i '' s ∪ j '' s) := fun s hs =>
    (h.isClosedEmbedding_left.isClosedMap s hs).union (h.isClosedEmbedding_right.isClosedMap s hs)
  have hopen : IsOpen (i '' (U : Set M) ∪ j '' U) := by
    rw [← compl_compl (i '' (U : Set M) ∪ j '' U), isOpen_compl_iff, h.compl_image_union_image]
    exact hclosed _ U.isOpen.isClosed_compl
  let W : Opens D := ⟨_, hopen⟩
  let i' : U → W := fun x => ⟨i x, Or.inl ⟨x, x.2, rfl⟩⟩
  let j' : U → W := fun x => ⟨j x, Or.inr ⟨x, x.2, rfl⟩⟩
  have hemb : ∀ (f : M → D) (f' : U → W), IsClosedEmbedding f → (∀ x, (f' x : D) = f x) →
      IsClosedEmbedding f' := fun f f' hf hf' => by
    refine IsClosedEmbedding.of_comp_iff (hclosed _ hU).isClosedEmbedding_subtypeVal |>.1 ?_
    have hc : IsClosedEmbedding fun x : U => f x := hf.comp hU.isClosedEmbedding_subtypeVal
    simp_rw [← hf'] at hc
    exact hc
  have hrev : IsTopologicallyOrientationPreserving (-o.restrict U) (oD.restrict W) j' := by
    have e : (-o).restrict U = -o.restrict U := by
      ext1
      funext x
      rw [ManifoldOrientation.orient_restrict]
      exact (congrArg Neg.neg (o.orient_restrict U x)).symm
    exact e ▸ h.reversing.restrict U W j' fun _ => rfl
  refine ⟨W, hclosed _ hU, rfl, i', j', hemb i i' h.isClosedEmbedding_left fun _ => rfl,
    hemb j j' h.isClosedEmbedding_right fun _ => rfl, h.preserving.restrict U W i' fun _ => rfl,
    hrev, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall ?_
    rintro ⟨z, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩⟩
    exacts [Or.inl ⟨⟨x, hx⟩, rfl⟩, Or.inr ⟨⟨x, hx⟩, rfl⟩]
  · ext z
    rw [ModelWithCorners.boundary_open]
    constructor
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      have hy' : j y.val = i x.val := congrArg Subtype.val hy
      obtain ⟨w, hw, e⟩ : i x.val ∈ i '' (𝓡∂ n).boundary M :=
        h.inter_eq ▸ ⟨⟨_, rfl⟩, y.val, hy'⟩
      refine ⟨x, ?_, rfl⟩
      rw [mem_preimage, ← h.isClosedEmbedding_left.injective e]
      exact hw
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x, Subtype.ext (h.eq_on_boundary _ hx).symm⟩
  · intro x hx
    rw [ModelWithCorners.boundary_open] at hx
    exact Subtype.ext (h.eq_on_boundary _ hx)

end IsDoubleAlong

end Canon

end
