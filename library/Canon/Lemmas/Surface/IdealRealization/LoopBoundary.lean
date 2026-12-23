/-
The boundary circles of the compactification of a glued space of ideal triangles whose boundary
sides are loops.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.TreeCover
import Canon.Lemmas.Surface.IdealRealization.VertexLimit

/-!
# Boundary sides that are loops

Let finitely many ideal triangles be glued along some of their sides, in such a way that the two
ends of every boundary side are the same ideal vertex and that different boundary sides end at
different ideal vertices.  Let the glued space be the complement of a finite set `P` in a compact
Hausdorff surface `K` with boundary.  Then the boundary circles of `K` are the closures of the
boundary sides: each of them is a boundary side together with the one point of `P` to which its
two ends converge.  So every boundary circle of `K` contains exactly one point of `P`, and the
points of `P` on the boundary are as many as the boundary sides.

The closure of a side adds only the limits of its two ends, because the part of the side away
from its ends is compact.  The closures of the boundary sides are closed connected subsets of
the boundary of `K`, pairwise disjoint, and they cover it: a point of `P` on the boundary is a
limit of boundary points outside `P`, since the boundary has no isolated point.

## Main statements

* `Surface.IdealRealization.closure_image_sideSet_subset`: the closure of a side in a
  compactification.
* `Surface.IdealRealization.existsUnique_mem_connectedComponentIn_boundary_of_isOpenEmbedding`:
  one added point on every boundary circle, for an open embedding.
* `Surface.IdealRealization.existsUnique_mem_connectedComponentIn_boundary`: the same for a
  diffeomorphism onto the complement of `P`, with the number of the added points.
-/

open Filter Topology Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}
  {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {P : Set K}
  {j : IdealRealization side → K}

/-! ### The closure of a side -/

/-- The limit of the corner at which a side starts lies in the closure of the side. -/
theorem cornerLimit_mem_closure_image_sideSet (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) (f : F) (k : Fin 3) :
    cornerLimit hP hj hr (f, k) ∈ closure (j '' sideSet side f k) := by
  have ht := one_div_add_one_div_two_mem
  let a : ℕ → idealTriangle := fun n =>
    ⟨sideAt k (1 / ((n : ℝ) + 1) / 2), sideAt_mem k (ht n).1 (ht n).2⟩
  refine mem_closure_of_tendsto
    (tendsto_sideAt_cornerLimit hP hj hr f k a fun n => sideAt_self k _)
    (Eventually.of_forall fun n => ⟨mk side f (a n), ⟨a n, sideAt_add_two k _, rfl⟩, rfl⟩)

/-- **The closure of a side in a compactification.**  The closure of the side `k` of the
triangle `f` consists of the side and of the limits of its two ends: the points of the side
whose coordinates are bounded away from `1` form a compact set, and the others are near one of
the two ends. -/
theorem closure_image_sideSet_subset (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) (f : F) (k : Fin 3) :
    closure (j '' sideSet side f k) ⊆
      insert (cornerLimit hP hj hr (f, k))
        (insert (cornerLimit hP hj hr (f, k + 1)) (j '' sideSet side f k)) := by
  intro y hy
  by_contra hcon
  simp only [mem_insert_iff, not_or] at hcon
  obtain ⟨hy0, hy1, hyS⟩ := hcon
  -- neighbourhoods of `y` that the points near the two ends avoid
  obtain ⟨V₀, U₀, hV₀, hU₀, hyV₀, hcU₀, hVU₀⟩ := t2_separation hy0
  obtain ⟨V₁, U₁, hV₁, hU₁, hyV₁, hcU₁, hVU₁⟩ := t2_separation hy1
  obtain ⟨ε₀, hε₀, hεU₀⟩ := exists_pos_forall_mem_of_mem_nhds hP hj hr (f, k)
    (hU₀.mem_nhds hcU₀)
  obtain ⟨ε₁, hε₁, hεU₁⟩ := exists_pos_forall_mem_of_mem_nhds hP hj hr (f, k + 1)
    (hU₁.mem_nhds hcU₁)
  set δ : ℝ := min (min ε₀ ε₁) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hδε₀ : δ ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδε₁ : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  -- the part of the side away from its ends is compact
  set A : Set idealTriangle :=
    {x | (x : Fin 3 → ℝ) (k + 2) = 0 ∧ ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ} with hA
  have hAc : IsCompact A := by
    refine (isCompact_truncated hδ0).of_isClosed_subset ?_ fun x hx => hx.2
    have e : A = {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} ∩
        ⋂ i : Fin 3, {x : idealTriangle | (x : Fin 3 → ℝ) i ≤ 1 - δ} := by
      ext x
      simp only [hA, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val)
      continuous_const).inter (isClosed_iInter fun i =>
        isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const)
  have hjA : IsClosed ((fun x => j (mk side f x)) '' A) :=
    (hAc.image (hj.continuous.comp (continuous_mk side f))).isClosed
  have hyA : y ∉ (fun x => j (mk side f x)) '' A := by
    rintro ⟨x, hx, rfl⟩
    exact hyS ⟨mk side f x, ⟨x, hx.1, rfl⟩, rfl⟩
  have hW : V₀ ∩ V₁ ∩ ((fun x => j (mk side f x)) '' A)ᶜ ∈ 𝓝 y :=
    inter_mem (inter_mem (hV₀.mem_nhds hyV₀) (hV₁.mem_nhds hyV₁))
      (hjA.isOpen_compl.mem_nhds hyA)
  obtain ⟨_, ⟨⟨hzV₀, hzV₁⟩, hzA⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_closure_iff_nhds.1 hy _ hW
  change (x : Fin 3 → ℝ) (k + 2) = 0 at hx
  have hxA : ¬ ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ := fun h => hzA ⟨x, ⟨hx, h⟩, rfl⟩
  push Not at hxA
  obtain ⟨i, hi⟩ := hxA
  rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
  · exact disjoint_left.1 hVU₀ hzV₀ (hεU₀ x (by change 1 - ε₀ < (x : Fin 3 → ℝ) i; linarith))
  · exact disjoint_left.1 hVU₁ hzV₁
      (hεU₁ x (by change 1 - ε₁ < (x : Fin 3 → ℝ) (k + 1); linarith))
  · rw [hx] at hi
    linarith

/-! ### The boundary circles -/

section Boundary

variable [hs : Fact (SideLeTwo side)] [Finite F] [ChartedSpace (EuclideanHalfSpace 2) K]

omit [CompactSpace K] [T2Space K] [Finite F] in
/-- An open embedding of the glued space into a surface sends boundary points, and only them, to
boundary points. -/
theorem apply_mem_boundary_iff (hj : IsOpenEmbedding j) (z : IdealRealization side) :
    j z ∈ (𝓡∂ 2).boundary K ↔ z ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.mem_boundary_iff_of_isOpenEmbedding hj z

omit [Finite F] in
/-- Two different boundary sides have no common point. -/
theorem eq_of_mem_sideSet_of_isBoundarySide {f f' : F} {k k' : Fin 3}
    (hb : IsBoundarySide side f k) {z : IdealRealization side} (hz : z ∈ sideSet side f k)
    (hz' : z ∈ sideSet side f' k') : (f, k) = (f', k') := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨x', hx', hxx'⟩ := hz'
  change (x : Fin 3 → ℝ) (k + 2) = 0 at hx
  change (x' : Fin 3 → ℝ) (k' + 2) = 0 at hx'
  rcases (mk_eq_mk_iff hs.out).1 hxx' with ⟨rfl, rfl⟩ | ⟨l', l, hne, hside, hl', hl, -, -⟩
  · rw [side_unique x'.2 hx' hx]
  · change (x' : Fin 3 → ℝ) (l' + 2) = 0 at hl'
    change (x : Fin 3 → ℝ) (l + 2) = 0 at hl
    obtain rfl : l = k := side_unique x.2 hl hx
    exact absurd (hb (f', l') hside) hne

/-- **One added point on every boundary circle.**  Let finitely many ideal triangles be glued so
that the two ends of every boundary side are the same ideal vertex and different boundary sides
end at different ideal vertices, and let the glued space be an open subset of a compact
Hausdorff surface `K`, with finite complement `P`.  Then every connected component of the
boundary of `K` contains exactly one point of `P`, and the points of `P` on the boundary of `K`
are as many as the boundary sides. -/
theorem existsUnique_mem_connectedComponentIn_boundary_of_isOpenEmbedding
    (hloop : ∀ f k, IsBoundarySide side f k →
      Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f, k + 1))
    (hinj : ∀ f k f' k', IsBoundarySide side f k → IsBoundarySide side f' k' →
      Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f', k') →
        (f, k) = (f', k'))
    (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) :
    (∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ P) ∧
    (P ∩ (𝓡∂ 2).boundary K).ncard =
      Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} := by
  -- the closed boundary sides
  let c : {p : F × Fin 3 // IsBoundarySide side p.1 p.2} → K := fun s =>
    cornerLimit hP hj hr s.1
  let T : {p : F × Fin 3 // IsBoundarySide side p.1 p.2} → Set K := fun s =>
    insert (c s) (j '' sideSet side s.1.1 s.1.2)
  have hcP : ∀ s, c s ∈ P := fun s => cornerLimit_mem hP hj hr s.1
  have hSP : ∀ s : {p : F × Fin 3 // IsBoundarySide side p.1 p.2},
      ∀ y ∈ j '' sideSet side s.1.1 s.1.2, y ∉ P := by
    rintro s _ ⟨z, -, rfl⟩
    have hmem : j z ∈ range j := mem_range_self z
    rw [hr] at hmem
    exact hmem
  have hTcl : ∀ s, T s = closure (j '' sideSet side s.1.1 s.1.2) := by
    intro s
    refine Subset.antisymm (insert_subset
      (cornerLimit_mem_closure_image_sideSet hP hj hr s.1.1 s.1.2) subset_closure) ?_
    refine (closure_image_sideSet_subset hP hj hr s.1.1 s.1.2).trans ?_
    have hend : cornerLimit hP hj hr (s.1.1, s.1.2 + 1) = c s :=
      (cornerLimit_eq_of_quot_eq hP hj hr (hloop s.1.1 s.1.2 s.2)).symm
    rw [hend]
    exact insert_subset (mem_insert _ _) (insert_subset (mem_insert _ _) (subset_insert _ _))
  have hTclosed : ∀ s, IsClosed (T s) := fun s => by
    rw [hTcl]
    exact isClosed_closure
  have hTconn : ∀ s, IsConnected (T s) := fun s => by
    rw [hTcl]
    exact ((((isConnected_side s.1.2).image _ (continuous_mk side s.1.1).continuousOn).image _
      hj.continuous.continuousOn)).closure
  have hSbd : ∀ s : {p : F × Fin 3 // IsBoundarySide side p.1 p.2},
      j '' sideSet side s.1.1 s.1.2 ⊆ (𝓡∂ 2).boundary K := by
    rintro s _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (apply_mem_boundary_iff hj _).2 ((mk_mem_boundary_iff s.1.1 x).2 ⟨s.1.2, hx, s.2⟩)
  have hTbd : ∀ s, T s ⊆ (𝓡∂ 2).boundary K := fun s => by
    rw [hTcl]
    exact closure_minimal (hSbd s) isClosed_boundary
  have hcinj : Injective c := by
    intro s s' h
    have h1 := quot_eq_of_cornerLimit_eq hs.out hP hj hr h
    exact Subtype.ext (hinj s.1.1 s.1.2 s'.1.1 s'.1.2 s.2 s'.2 h1)
  have hTdisj : Pairwise (Disjoint on T) := by
    intro s s' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y (rfl | hy) (hy' | hy')
    · exact hne (hcinj hy')
    · exact hSP s' _ hy' (hcP s)
    · exact hSP s y hy (hy' ▸ hcP s')
    · obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', hzz'⟩ := hy'
      obtain rfl : z' = z := hj.injective hzz'
      exact hne (Subtype.ext (eq_of_mem_sideSet_of_isBoundarySide s.2 hz hz'))
  -- they cover the boundary
  have hcov₀ : ∀ y ∈ (𝓡∂ 2).boundary K, y ∉ P → y ∈ ⋃ s, T s := by
    intro y hy hyP
    have hyr : y ∈ range j := by
      rw [hr]
      exact hyP
    obtain ⟨z, rfl⟩ := hyr
    obtain ⟨g, x, rfl⟩ := exists_rep z
    obtain ⟨i, hi, hb⟩ := (mk_mem_boundary_iff g x).1 ((apply_mem_boundary_iff hj _).1 hy)
    exact mem_iUnion.2 ⟨⟨(g, i), hb⟩, Or.inr ⟨_, ⟨x, hi, rfl⟩, rfl⟩⟩
  have hUcl : IsClosed (⋃ s, T s) := isClosed_iUnion_of_finite hTclosed
  have hcov : (𝓡∂ 2).boundary K ⊆ ⋃ s, T s := by
    intro y hy
    by_contra hyT
    have hyP : y ∈ P := by
      by_contra hyP
      exact hyT (hcov₀ y hy hyP)
    have hW : (⋃ s, T s)ᶜ ∩ (P \ {y})ᶜ ∈ 𝓝 y :=
      inter_mem (hUcl.isOpen_compl.mem_nhds hyT)
        ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨y', ⟨hy'T, hy'P⟩, hy'y, hy'b⟩ := exists_mem_ne_and_mem_boundary_iff y hW
    exact hy'T (hcov₀ y' (hy'b.2 hy) fun h => hy'P ⟨h, hy'y⟩)
  have hTP : ∀ s, ∀ y ∈ T s, y ∈ P → y = c s := by
    rintro s y (rfl | hy) hyP
    · rfl
    · exact absurd hyP (hSP s y hy)
  constructor
  · intro y hy
    obtain ⟨s, hys⟩ := mem_iUnion.1 (hcov hy)
    have hB : connectedComponentIn ((𝓡∂ 2).boundary K) y = T s := by
      refine Subset.antisymm ?_ ((hTconn s).isPreconnected.subset_connectedComponentIn hys
        (hTbd s))
      exact FinitePieces.subset_of_inter_nonempty hTclosed hTdisj
        isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hcov) ⟨y, mem_connectedComponentIn hy, hys⟩
    rw [hB]
    exact ⟨c s, ⟨mem_insert _ _, hcP s⟩, fun x hx => hTP s x hx.1 hx.2⟩
  · have hrange : P ∩ (𝓡∂ 2).boundary K = range c := by
      ext y
      constructor
      · rintro ⟨hyP, hy⟩
        obtain ⟨s, hys⟩ := mem_iUnion.1 (hcov hy)
        exact ⟨s, (hTP s y hys hyP).symm⟩
      · rintro ⟨s, rfl⟩
        exact ⟨hcP s, hTbd s (mem_insert _ _)⟩
    rw [hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hcinj]

/-- **The boundary circles of the compactification of a glued space with loops.**  Let finitely
many ideal triangles be glued so that the two ends of every boundary side are the same ideal
vertex and different boundary sides end at different ideal vertices.  If the glued space is
diffeomorphic to the complement of a finite set `P` in a compact Hausdorff surface `K` with
boundary, then every boundary circle of `K` contains exactly one point of `P`, the points of `P`
are as many as the ideal vertices, and those on the boundary as many as the boundary sides. -/
theorem existsUnique_mem_connectedComponentIn_boundary
    (hloop : ∀ f k, IsBoundarySide side f k →
      Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f, k + 1))
    (hinj : ∀ f k f' k', IsBoundarySide side f k → IsBoundarySide side f' k' →
      Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f', k') →
        (f, k) = (f', k'))
    (hP : P.Finite) {U : TopologicalSpace.Opens K}
    (e : IdealRealization side ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U) (hU : (U : Set K) = Pᶜ) :
    (∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ P) ∧
    P.ncard = Nat.card (Quot (CornerGlued side)) ∧
    (P ∩ (𝓡∂ 2).boundary K).ncard =
      Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} := by
  have hj : IsOpenEmbedding fun x => (e x : K) :=
    U.2.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  have hr : range (fun x => (e x : K)) = Pᶜ := by
    rw [← hU]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  obtain ⟨h1, h2⟩ := existsUnique_mem_connectedComponentIn_boundary_of_isOpenEmbedding
    hloop hinj hP hj hr
  exact ⟨h1, ncard_eq_card_quot_cornerGlued hs.out hP hj hr, h2⟩

end Boundary

end IdealRealization

end Surface
