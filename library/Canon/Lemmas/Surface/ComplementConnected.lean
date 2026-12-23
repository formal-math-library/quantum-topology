/-
Removing open discs and points from a connected surface leaves a connected space.
-/
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel

/-!
# Connectedness of a surface with discs and points removed

Let `M` be a connected Hausdorff space, `D j` finitely many open embeddings of the plane into `M`
whose images of the closed unit disc are pairwise disjoint, and `P` a finite set of planar points
of `M` off these closed discs.  Then the complement of the images of the open unit disc and of
`P` is connected.

## Main statements

* `Surface.isPreconnected_diff_singleton_of_isOpen`: removing a point with a neighbourhood that
  stays preconnected without it does not disconnect a set.
* `Surface.isConnected_compl_discs`: removing the open discs leaves a connected set.
* `Surface.isConnected_compl_discs_union`: removing the open discs and the points leaves a
  connected set.
* `Surface.StandardModel.isConnected_compl_discs_union`: the same for the standard surface of
  genus `g`, where all hypotheses on the ambient space hold.
-/

open Topology Set Metric

namespace Surface

variable {M : Type*} [TopologicalSpace M]

/-- Let `Z` be a preconnected set in a `T₁` space and `q` a point with an open neighbourhood
`U` inside `Z` such that `U \ {q}` is preconnected.  Then `Z \ {q}` is preconnected. -/
theorem isPreconnected_diff_singleton_of_isOpen [T1Space M] {Z U : Set M} {q : M}
    (hZ : IsPreconnected Z) (hU : IsOpen U) (hqU : q ∈ U) (hUZ : U ⊆ Z)
    (hUq : IsPreconnected (U \ {q})) : IsPreconnected (Z \ {q}) := by
  -- if `U \ {q}` lies in `u` and `u`, `v` are disjoint on `Z \ {q}`, then `Z \ {q}` lies in `u`
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → Z \ {q} ⊆ u ∪ v →
      (Z \ {q}) ∩ (u ∩ v) = ∅ → U \ {q} ⊆ u → Z \ {q} ⊆ u := by
    intro u v hu hv hsub hdisj hUu x hx
    by_contra hxu
    have hxv : x ∈ v := (hsub hx).resolve_left hxu
    have hv' : IsOpen (v ∩ {q}ᶜ) := hv.inter isOpen_compl_singleton
    have hcover : Z ⊆ (u ∪ U) ∪ (v ∩ {q}ᶜ) := by
      intro y hy
      by_cases hyq : y = q
      · exact Or.inl (Or.inr (hyq ▸ hqU))
      · rcases hsub ⟨hy, hyq⟩ with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨h, hyq⟩
    obtain ⟨y, hyZ, hy1, hyv, hyq⟩ := hZ (u ∪ U) (v ∩ {q}ᶜ) (hu.union hU) hv' hcover
      ⟨q, hUZ hqU, Or.inr hqU⟩ ⟨x, hx.1, hxv, hx.2⟩
    have hyu : y ∈ u := by
      rcases hy1 with h | h
      · exact h
      · exact hUu ⟨h, hyq⟩
    have hmem : y ∈ (Z \ {q}) ∩ (u ∩ v) := ⟨⟨hyZ, hyq⟩, hyu, hyv⟩
    rw [hdisj] at hmem
    exact hmem
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub hdisj
  have hUsub : U \ {q} ⊆ u ∪ v := fun x hx => hsub ⟨hUZ hx.1, hx.2⟩
  have hUdisj : (U \ {q}) ∩ (u ∩ v) = ∅ := by
    rw [← subset_empty_iff, ← hdisj]
    exact inter_subset_inter_left _ (sdiff_subset_sdiff_left hUZ)
  rcases isPreconnected_iff_subset_of_disjoint.1 hUq u v hu hv hUsub hUdisj with h | h
  · exact Or.inl (key u v hu hv hsub hdisj h)
  · refine Or.inr (key v u hv hu ?_ ?_ h)
    · rwa [union_comm]
    · rwa [inter_comm v u]

/-- Let `M` be a connected Hausdorff space and `D j` finitely many open embeddings of the plane
into `M` such that the images of the closed unit disc are pairwise disjoint.  Removing the
images of the open unit disc leaves a connected set: a splitting of it into two closed pieces
would extend to `M`, by adding to each piece the closed discs whose boundary circles it
contains. -/
theorem isConnected_compl_discs [T2Space M] [ConnectedSpace M] {n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :
    IsConnected (⋃ j, D j '' ball 0 1)ᶜ := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    simp
  have hC : ∀ j, IsConnected (D j '' sphere 0 1) := fun j =>
    (isConnected_sphere hrank 0 zero_le_one).image _ (hD j).continuous.continuousOn
  have hCY : ∀ j, D j '' sphere 0 1 ⊆ (⋃ j, D j '' ball 0 1)ᶜ := by
    intro j
    have h := circles_subset_compl_discs D ∅ (fun j => (hD j).injective) hdisj
      (fun j => disjoint_empty _)
    rw [union_empty] at h
    exact (subset_iUnion (fun j => D j '' sphere 0 1) j).trans h
  have hKC : ∀ j, D j '' closedBall 0 1 ∩ (⋃ j, D j '' ball 0 1)ᶜ ⊆ D j '' sphere 0 1 := by
    rintro j x ⟨⟨u, hu, rfl⟩, hx⟩
    refine ⟨u, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    rw [mem_closedBall_zero_iff] at hu
    refine le_antisymm hu (not_lt.1 fun hlt => hx ?_)
    exact mem_iUnion.2 ⟨j, u, mem_ball_zero_iff.2 hlt, rfl⟩
  have hK : ∀ j, IsClosed (D j '' closedBall 0 1) := fun j =>
    ((isCompact_closedBall _ _).image (hD j).continuous).isClosed
  have hY : IsClosed (⋃ j, D j '' ball 0 1)ᶜ :=
    (isOpen_iUnion fun j => (hD j).isOpenMap _ isOpen_ball).isClosed_compl
  refine ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨j⟩⟩
    · rw [iUnion_of_empty, compl_empty]
      exact univ_nonempty
    · exact (hC j).nonempty.mono (hCY j)
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro t t' ht ht' hsub hdisj'
  have hno : ∀ x, x ∈ (⋃ j, D j '' ball 0 1)ᶜ → x ∈ t → x ∈ t' → False := by
    intro x hx h1 h2
    have hmem : x ∈ (⋃ j, D j '' ball 0 1)ᶜ ∩ (t ∩ t') := ⟨hx, h1, h2⟩
    rw [hdisj'] at hmem
    exact hmem
  -- each boundary circle lies in `t` or in `t'`
  have hdich : ∀ j, D j '' sphere 0 1 ⊆ t ∨ D j '' sphere 0 1 ⊆ t' := by
    intro j
    refine isPreconnected_iff_subset_of_disjoint_closed.1 (hC j).isPreconnected t t' ht ht'
      ((hCY j).trans hsub) ?_
    rw [← subset_empty_iff, ← hdisj']
    exact inter_subset_inter_left _ (hCY j)
  let J : Set (Fin n) := {j | D j '' sphere 0 1 ⊆ t}
  have hT : IsClosed (((⋃ j, D j '' ball 0 1)ᶜ ∩ t) ∪ ⋃ j ∈ J, D j '' closedBall 0 1) :=
    (hY.inter ht).union ((Set.toFinite J).isClosed_biUnion fun j _ => hK j)
  have hT' : IsClosed (((⋃ j, D j '' ball 0 1)ᶜ ∩ t') ∪ ⋃ j ∈ Jᶜ, D j '' closedBall 0 1) :=
    (hY.inter ht').union ((Set.toFinite Jᶜ).isClosed_biUnion fun j _ => hK j)
  have hcover : (univ : Set M) ⊆
      (((⋃ j, D j '' ball 0 1)ᶜ ∩ t) ∪ ⋃ j ∈ J, D j '' closedBall 0 1) ∪
        (((⋃ j, D j '' ball 0 1)ᶜ ∩ t') ∪ ⋃ j ∈ Jᶜ, D j '' closedBall 0 1) := by
    intro x _
    by_cases hx : x ∈ (⋃ j, D j '' ball 0 1)ᶜ
    · rcases hsub hx with h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    · rw [notMem_compl_iff, mem_iUnion] at hx
      obtain ⟨j, hj⟩ := hx
      have hj' : x ∈ D j '' closedBall 0 1 := image_mono ball_subset_closedBall hj
      by_cases hjJ : j ∈ J
      · exact Or.inl (Or.inr (mem_biUnion hjJ hj'))
      · exact Or.inr (Or.inr (mem_biUnion (show j ∈ Jᶜ from hjJ) hj'))
  have hinter : univ ∩
      ((((⋃ j, D j '' ball 0 1)ᶜ ∩ t) ∪ ⋃ j ∈ J, D j '' closedBall 0 1) ∩
        (((⋃ j, D j '' ball 0 1)ᶜ ∩ t') ∪ ⋃ j ∈ Jᶜ, D j '' closedBall 0 1)) = ∅ := by
    rw [← subset_empty_iff]
    rintro x ⟨-, h1, h2⟩
    rcases h1 with ⟨hxY, hxt⟩ | h1
    · rcases h2 with ⟨-, hxt'⟩ | h2
      · exact hno x hxY hxt hxt'
      · obtain ⟨j, hjJ, hxj⟩ := mem_iUnion₂.1 h2
        exact hno x hxY hxt ((hdich j).resolve_left hjJ (hKC j ⟨hxj, hxY⟩))
    · obtain ⟨i, hiJ, hxi⟩ := mem_iUnion₂.1 h1
      rcases h2 with ⟨hxY, hxt'⟩ | h2
      · exact hno x hxY (hiJ (hKC i ⟨hxi, hxY⟩)) hxt'
      · obtain ⟨j, hjJ, hxj⟩ := mem_iUnion₂.1 h2
        have hij : i ≠ j := fun h => hjJ (h ▸ hiJ)
        exact (hdisj hij).le_bot ⟨hxi, hxj⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_univ _ _ hT hT' hcover
    hinter with h | h
  · left
    intro x hx
    rcases h (mem_univ x) with ⟨-, hxt⟩ | h1
    · exact hxt
    · obtain ⟨i, hiJ, hxi⟩ := mem_iUnion₂.1 h1
      exact hiJ (hKC i ⟨hxi, hx⟩)
  · right
    intro x hx
    rcases h (mem_univ x) with ⟨-, hxt⟩ | h1
    · exact hxt
    · obtain ⟨j, hjJ, hxj⟩ := mem_iUnion₂.1 h1
      exact (hdich j).resolve_left hjJ (hKC j ⟨hxj, hx⟩)

/-- Let `M` be a connected Hausdorff space, `D j` finitely many open embeddings of the plane
into `M` such that the images of the closed unit disc are pairwise disjoint, and `P` a finite set
of planar points off these closed discs.  Removing the images of the open unit disc and the
points of `P` leaves a connected set. -/
theorem isConnected_compl_discs_union [T2Space M] [ConnectedSpace M] {n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {P : Set M} (hP : P.Finite) (hplanar : ∀ x ∈ P, IsPlanarAt x)
    (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) :
    IsConnected ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    rw [union_empty]
    exact isConnected_compl_discs D hD hdisj
  | @insert q P hq hP ih =>
    have hZ := ih (fun x hx => hplanar x (mem_insert_of_mem _ hx))
      (fun j => (hDP j).mono_right (subset_insert _ _))
    have heq : ((⋃ j, D j '' ball 0 1) ∪ insert q P)ᶜ =
        ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ \ {q} := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      tauto
    rw [heq]
    have hqint : ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ ∈ 𝓝 q := by
      rw [compl_union]
      refine Filter.inter_mem (mem_interior_iff_mem_nhds.1 ?_)
        (hP.isClosed.isOpen_compl.mem_nhds hq)
      exact subset_interior_compl_discs D {q} (fun j => (hD j).continuous)
        (fun j => (hDP j).mono_right (singleton_subset_iff.2 (mem_insert _ _))) rfl
    obtain ⟨N, hNo, hqN, hNsub, hNconn⟩ :=
      (hplanar q (mem_insert _ _)).exists_isOpen_isConnected_diff hqint
    exact ⟨hNconn.nonempty.mono (sdiff_subset_sdiff_left hNsub),
      isPreconnected_diff_singleton_of_isOpen hZ.isPreconnected hNo hqN hNsub
        hNconn.isPreconnected⟩

/-- What is left of the standard surface of genus `g` after removing finitely many open discs
with pairwise disjoint closures and finitely many points off the closed discs is connected. -/
theorem StandardModel.isConnected_compl_discs_union (g : ℕ) {n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → StandardModel.carrier g)
    (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {P : Set (StandardModel.carrier g)} (hP : P.Finite)
    (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) :
    IsConnected ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ := by
  have : ConnectedSpace (StandardModel.carrier g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  exact Surface.isConnected_compl_discs_union D hD hdisj hP
    (fun x _ => StandardModel.exists_chart g x) hDP

end Surface
