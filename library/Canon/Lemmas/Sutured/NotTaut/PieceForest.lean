/-
The forest of closed pieces left by two disjoint families of circles of a balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.NotTaut.CircleHalves
import Canon.Lemmas.Sutured.NotTaut.PieceSides
import Mathlib.Topology.Separation.Connected

/-!
# The forest of closed pieces

Let some lower circles `Pl` of a balanced diagram miss some upper ones `Pu`.  A piece is a
component of the surface without them; it is closed if its closure misses the boundary of `M`.
There are finitely many pieces.  The surface without the lower circles reaches the boundary from
every point, so a closed piece leads across circles of `Pu` to a piece that is not closed.  The
first steps of the shortest such ways make the closed pieces a forest, and a piece is joined to
its parent by a circle of `Pu` that no other piece uses.

## Main results

* `Sutured.BalancedDiagram.finite_pieces`: finitely many components.
* `Sutured.BalancedDiagram.exists_pieceRank`: every closed piece has a lower neighbour.
* `Sutured.BalancedDiagram.exists_pieceForest`: the forest, with a disc across each of its
  circles.
-/

open Set Metric Filter Topology Function HeegaardFloer
open Manifold3 (circleSet)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The circles of a balanced diagram have no interior. -/
theorem interior_circles : interior (circleSet D.lower ∪ circleSet D.upper) = ∅ := by
  have hone : ∀ {c : Fin D.size → Circle → D.Surface},
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) →
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
        interior (circleSet c) = ∅ := by
    intro c hc hd
    have hclosed : ∀ k, IsClosed (range (c k)) := fun k =>
      (isCompact_range (hc k).isEmbedding.continuous).isClosed
    have hk : ∀ k, interior (range (c k)) = ∅ := fun k => eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨ψ, O, -, -, -, hsub, hax⟩ := exists_disc_axis hc hd (interior_subset hp)
        (isOpen_interior.mem_nhds hp)
      have hh : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num [mem_ball_zero_iff]
      simpa using (hax _ hh).1 (interior_subset (hsub _ hh))
    have : ∀ s : Finset (Fin D.size), interior (⋃ k ∈ s, range (c k)) = ∅ := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert k s hks ih =>
        rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty (hclosed k) ih,
          hk k]
    simpa [circleSet] using this Finset.univ
  have hcl : IsClosed (circleSet D.lower) :=
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed
  rw [interior_union_isClosed_of_interior_empty hcl
      (hone D.upper_isSmoothEmbedding D.upper_pairwise_disjoint)]
  exact hone D.lower_isSmoothEmbedding D.lower_pairwise_disjoint

/-- The circles of two sets of indices form a closed set. -/
theorem isClosed_walls (Pl Pu : Finset (Fin D.size)) :
    IsClosed ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j)) :=
  (isClosed_biUnion_finset fun i _ =>
    (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed).union
      (isClosed_biUnion_finset fun j _ =>
        (isCompact_range (D.isCurveFamily_upper.continuous j)).isClosed)

/-- A component of the complement of some circles has a point off all circles. -/
theorem exists_mem_piece_notMem (Pl Pu : Finset (Fin D.size)) {x : D.Surface}
    (hx : x ∉ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j)) :
    ∃ y ∈ connectedComponentIn ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x,
      y ∉ circleSet D.lower ∪ circleSet D.upper := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  by_contra! h
  exact (D.interior_circles.subset (interior_maximal h
    (D.isClosed_walls Pl Pu).isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hx))).elim

/-- Some circles of a balanced diagram cut the surface into finitely many components. -/
theorem finite_pieces (Pl Pu : Finset (Fin D.size)) :
    (connectedComponentIn ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ ''
      ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ).Finite := by
  obtain ⟨B, hB, -, hmeet⟩ := D.exists_finite_meetsEveryRegion
  refine (hB.image (connectedComponentIn
    ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyc⟩ := D.exists_mem_piece_notMem Pl Pu hx
  obtain ⟨z, hzB, hz⟩ := hmeet y (by simpa [circleSet, iUnion_union_distrib] using hyc)
  refine ⟨z, hzB, ?_⟩
  rw [connectedComponentIn_eq hy]
  refine (connectedComponentIn_eq (connectedComponentIn_mono y (compl_subset_compl.2 ?_) hz)).symm
  simp only [Function.comp_apply]
  rintro w (hw | hw) <;> obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hw
  · exact mem_iUnion.2 ⟨k, Or.inl hk⟩
  · exact mem_iUnion.2 ⟨k, Or.inr hk⟩

variable {Pl Pu : Finset (Fin D.size)}
  (hsep : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j)))

include hsep

/-- Near a circle of the second set the two families are that circle alone. -/
theorem eventually_mem_walls_iff {j : Fin D.size} (hj : j ∈ Pu) {q : D.Surface}
    (hq : q ∈ range (D.upper j)) :
    ∀ᶠ y in 𝓝 q, y ∈ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ k ∈ Pu, range (D.upper k) ↔
      y ∈ range (D.upper j) := by
  have hl : ∀ᶠ y in 𝓝 q, ∀ i, i ∈ Pl → y ∉ range (D.lower i) := eventually_all.2 fun i => by
    by_cases hi : i ∈ Pl
    · exact ((isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed.isOpen_compl
        |>.eventually_mem (disjoint_right.1 (hsep i hi j hj) hq)).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h => absurd h hi
  have hu : ∀ᶠ y in 𝓝 q, ∀ k, y ∈ range (D.upper k) → k = j := eventually_all.2 fun k => by
    rcases eq_or_ne k j with hk | hk
    · exact Eventually.of_forall fun _ _ => hk
    · exact ((isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed.isOpen_compl
        |>.eventually_mem (disjoint_right.1 (D.upper_pairwise_disjoint hk) hq)).mono
          fun y hy h => absurd h hy
  filter_upwards [hl, hu] with y hyl hyu
  refine ⟨?_, fun h => Or.inr (mem_biUnion hj h)⟩
  rintro (h | h) <;> obtain ⟨k, hk, hky⟩ := mem_iUnion₂.1 h
  · exact absurd hky (hyl k hk)
  · exact hyu k hky ▸ hky

/-- **A closed piece has a lower neighbour.**  Some rank makes every closed piece lie across a
circle of the second set from a piece that is not closed or has smaller rank. -/
theorem exists_pieceRank :
    ∃ r : Set D.Surface → ℕ, ∀ x ∉ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j),
      Disjoint (closure (D.inclusion '' connectedComponentIn
        ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x))
          ((𝓡∂ 3).boundary M) →
      ∃ j ∈ Pu, ∃ y ∉ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j),
        range (D.upper j) ⊆ closure (connectedComponentIn
          ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x) ∧
        range (D.upper j) ⊆ closure (connectedComponentIn
          ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ y) ∧
        (Disjoint (closure (D.inclusion '' connectedComponentIn
            ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ y))
              ((𝓡∂ 3).boundary M) →
          r (connectedComponentIn ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ y)
            < r (connectedComponentIn
              ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x)) := by
  classical
  set W := (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j) with hW
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hWc : IsClosed W := D.isClosed_walls Pl Pu
  let Cl : Set D.Surface → Prop := fun K =>
    Disjoint (closure (D.inclusion '' K)) ((𝓡∂ 3).boundary M)
  let Reach : ℕ → Set D.Surface → Prop := fun k =>
    Nat.rec (fun K => ¬ Cl K) (fun _ R K => R K ∨ ∃ j ∈ Pu, ∃ y ∉ W,
      range (D.upper j) ⊆ closure K ∧
      range (D.upper j) ⊆ closure (connectedComponentIn Wᶜ y) ∧
      R (connectedComponentIn Wᶜ y)) k
  have hall : ∀ x ∉ W, ∃ k, Reach k (connectedComponentIn Wᶜ x) := by
    by_contra! hcon
    obtain ⟨x₀, hx₀W, hx₀⟩ := hcon
    set 𝔅 : Set (Set D.Surface) :=
      {K | K ∈ connectedComponentIn Wᶜ '' Wᶜ ∧ ∀ k, ¬ Reach k K}
    have h𝔅 : 𝔅.Finite := (D.finite_pieces Pl Pu).subset fun K hK => hK.1
    set J := {j | j ∈ Pu ∧ ∃ K ∈ 𝔅, range (D.upper j) ⊆ closure K}
    set U := ⋃ j ∈ J, range (D.upper j)
    set V := ⋃₀ 𝔅 ∪ U
    have hUc : IsCompact U := J.toFinite.isCompact_biUnion fun j _ =>
      isCompact_range (D.isCurveFamily_upper.continuous j)
    have hspread : ∀ j ∈ J, ∀ y ∉ W,
        range (D.upper j) ⊆ closure (connectedComponentIn Wᶜ y) →
          connectedComponentIn Wᶜ y ∈ 𝔅 := fun j ⟨hj, K, ⟨_, hK⟩, hKj⟩ y hy hyj =>
      ⟨mem_image_of_mem _ hy, fun k hk => hK (k + 1) (Or.inr ⟨j, hj, y, hy, hKj, hyj, hk⟩)⟩
    have hopen : IsOpen V := by
      refine isOpen_iff_mem_nhds.2 fun q hq => ?_
      rcases hq with hq | hq
      · refine mem_of_superset ((isOpen_sUnion fun K hK => ?_).mem_nhds hq) subset_union_left
        obtain ⟨y, -, rfl⟩ := hK.1
        exact hWc.isOpen_compl.connectedComponentIn
      obtain ⟨j, hjJ, hqj⟩ := mem_iUnion₂.1 hq
      obtain ⟨ψ, O, hψ, hO, h0, -, hax⟩ := exists_disc_axis_walls D.upper_isSmoothEmbedding
        D.upper_pairwise_disjoint (fun y hy => D.eventually_mem_walls_iff hsep hjJ.1 hy) hqj
        (univ_mem (f := 𝓝 q))
      refine mem_of_superset ((hψ.isOpen_image isOpen_ball hO).mem_nhds
        ⟨0, mem_ball_self one_pos, h0⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      by_cases hz0 : z.re = 0
      · exact Or.inr (mem_biUnion hjJ ((hax z hz).1.2 hz0))
      have hzW : ψ z ∉ W := fun h => hz0 ((hax z hz).2.1 h)
      refine Or.inl ⟨_, hspread j hjJ _ hzW ?_, mem_connectedComponentIn hzW⟩
      refine range_subset_closure_component D.upper_isSmoothEmbedding
        D.upper_pairwise_disjoint (fun y hy => D.eventually_mem_walls_iff hsep hjJ.1 hy) hqj ?_
      rw [← h0, mem_closure_component_iff hψ hO (fun w hw => (hax w hw).2)
        (mem_ball_self one_pos) (by simp)]
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · exact Or.inr (connectedComponentIn_half hψ hO (fun w hw => (hax w hw).2) hz
          (by norm_num [mem_ball_zero_iff]) (by norm_num; linarith))
      · exact Or.inl (connectedComponentIn_half hψ hO (fun w hw => (hax w hw).2) hz
          (by norm_num [mem_ball_zero_iff]) (by norm_num; linarith))
    have hclV : closure V = (⋃ K ∈ 𝔅, closure K) ∪ U := by
      rw [closure_union, hUc.isClosed.closure_eq, sUnion_eq_biUnion, h𝔅.closure_biUnion]
    obtain ⟨p, hpx, hp⟩ := D.exists_mem_piece_notMem Pl Pu hx₀W
    set C := connectedComponentIn (circleSet D.lower)ᶜ p
    have hCV : C ⊆ V := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
        ⟨p, mem_connectedComponentIn fun h => hp (Or.inl h),
          Or.inl ⟨_, ⟨mem_image_of_mem _ hx₀W, hx₀⟩, hpx⟩⟩ ?_
      rintro q ⟨hq, hqC⟩
      rw [hclV] at hq
      rcases hq with hq | hq
      · obtain ⟨K, hK, hqK⟩ := mem_iUnion₂.1 hq
        obtain ⟨y, -, rfl⟩ := hK.1
        by_cases hqW : q ∈ W
        · obtain h | h := hqW <;> obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 h
          · exact absurd (mem_iUnion.2 ⟨j, hqj⟩) (connectedComponentIn_subset _ _ hqC)
          · exact Or.inr (mem_biUnion ⟨hj, _, hK, range_subset_closure_component
              D.upper_isSmoothEmbedding D.upper_pairwise_disjoint
              (fun y hy => D.eventually_mem_walls_iff hsep hj hy) hqj hqK⟩ hqj)
        · exact Or.inl ⟨_, hK, mem_component_of_mem_closure hWc hqK hqW⟩
      · exact Or.inr hq
    obtain ⟨b, hb, hbM⟩ := D.lower_reaches p fun h => hp (Or.inl h)
    have hb' := closure_mono (image_mono hCV) hb
    rw [image_union, closure_union,
      (hUc.image D.isEmbedding.continuous).isClosed.closure_eq, image_sUnion, sUnion_image] at hb'
    rcases hb' with hb' | hb'
    · rw [h𝔅.closure_biUnion] at hb'
      obtain ⟨K, ⟨_, hK⟩, hbK⟩ := mem_iUnion₂.1 hb'
      exact disjoint_left.1 (not_not.1 (hK 0)) hbK hbM
    · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint b).1
        (D.range_inclusion.subset (image_subset_range _ _ hb')).1 hbM
  refine ⟨fun K => sInf {k | Reach k K}, fun x hx hcl => ?_⟩
  have hmem : Reach (sInf {k | Reach k (connectedComponentIn Wᶜ x)}) (connectedComponentIn Wᶜ x) :=
    Nat.sInf_mem (hall x hx)
  obtain ⟨k, hk⟩ : ∃ k, sInf {k | Reach k (connectedComponentIn Wᶜ x)} = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => (h0 ▸ hmem : Reach 0 _) hcl
  rw [hk] at hmem
  have hnot : ¬ Reach k (connectedComponentIn Wᶜ x) := fun h => by
    have := Nat.sInf_le (s := {k | Reach k (connectedComponentIn Wᶜ x)}) h
    omega
  obtain ⟨j, hj, y, hy, hxj, hyj, hyk⟩ := hmem.resolve_left hnot
  refine ⟨j, hj, y, hy, hxj, hyj, fun _ => ?_⟩
  calc sInf {k | Reach k (connectedComponentIn Wᶜ y)} ≤ k := Nat.sInf_le hyk
    _ < sInf {k | Reach k (connectedComponentIn Wᶜ x)} := hk.symm ▸ Nat.lt_succ_self k

/-- **The forest of closed pieces.**  The closed pieces left by `Pl` and `Pu` are numbered, each
is given a parent, `none` for a piece that is not closed, and a circle of `Pu` of its own, and a
disc off the lower circles has that circle as its imaginary axis, the piece on the right and the
parent on the left. -/
theorem exists_pieceForest :
    ∃ (n : ℕ) (piece : Fin n → Set D.Surface) (parent : Fin n → Option (Fin n))
      (arc : Fin n → Fin D.size),
      (∀ C, ∃ y ∉ circleSet D.lower ∪ circleSet D.upper, piece C = connectedComponentIn
        ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ y) ∧
      Injective piece ∧
      (∀ C, Disjoint (closure (D.inclusion '' piece C)) ((𝓡∂ 3).boundary M)) ∧
      (∀ x ∉ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j),
        Disjoint (closure (D.inclusion '' connectedComponentIn
          ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x))
            ((𝓡∂ 3).boundary M) → ∃ C, x ∈ piece C) ∧
      WellFounded (fun C' C => parent C = some C') ∧ (∀ C, arc C ∈ Pu) ∧ Injective arc ∧
      ∀ C, ∃ ψ O, FloerAnalysis.BP.IsDisc ψ O ∧ ball (0 : ℂ) 1 ⊆ O ∧
        ∀ z ∈ ball (0 : ℂ) 1, ψ z ∉ circleSet D.lower ∧
          (∀ j, ψ z ∈ range (D.upper j) ↔ j = arc C ∧ z.re = 0) ∧
          (0 < z.re → ψ z ∈ piece C) ∧
          (z.re < 0 → ∀ C', ψ z ∈ piece C' ↔ parent C = some C') := by
  classical
  set W := (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j) with hW
  obtain ⟨r, hr⟩ := D.exists_pieceRank hsep
  let 𝒞 : Set (Set D.Surface) := {K | K ∈ connectedComponentIn Wᶜ '' Wᶜ ∧
    Disjoint (closure (D.inclusion '' K)) ((𝓡∂ 3).boundary M)}
  have : Fintype 𝒞 := ((D.finite_pieces Pl Pu).subset fun K hK => hK.1).fintype
  let e := (Fintype.equivFin 𝒞).symm
  let piece : Fin (Fintype.card 𝒞) → Set D.Surface := fun C => (e C).1
  have hinj : Injective piece := Subtype.val_injective.comp e.injective
  choose x hx hxpiece using fun C => (e C).2.1
  choose arc harc y hy hxarc hyarc hrank using fun C =>
    hr (x C) (hx C) (by rw [hxpiece C]; exact (e C).2.2)
  have hpiece : ∀ C, piece C = connectedComponentIn Wᶜ (x C) := fun C => (hxpiece C).symm
  let parent : Fin (Fintype.card 𝒞) → Option (Fin (Fintype.card 𝒞)) := fun C =>
    if h : connectedComponentIn Wᶜ (y C) ∈ 𝒞 then some (e.symm ⟨_, h⟩) else none
  have hparent : ∀ C C', parent C = some C' ↔ piece C' = connectedComponentIn Wᶜ (y C) := by
    intro C C'
    simp only [parent]
    split_ifs with h
    · refine ⟨fun he => ?_, fun he => congrArg some ?_⟩
      · rw [← Option.some.inj he]
        simp [piece]
      · exact hinj (by simp [piece] at he ⊢; rw [he])
    · exact ⟨fun he => (by cases he), fun he => absurd (he ▸ (e C').2) h⟩
  have hne : ∀ C, connectedComponentIn Wᶜ (x C) ≠ connectedComponentIn Wᶜ (y C) := fun C h => by
    have := hrank C (by rw [← h, hxpiece C]; exact (e C).2.2)
    rw [h] at this
    exact this.false
  have hnear : ∀ C, ∀ q ∈ range (D.upper (arc C)),
      ∀ᶠ z in 𝓝 q, z ∈ W ↔ z ∈ range (D.upper (arc C)) := fun C q hq =>
    D.eventually_mem_walls_iff hsep (harc C) hq
  refine ⟨_, piece, parent, arc, fun C => ?_, hinj, fun C => (e C).2.2, fun z hz hzc => ?_, ?_,
    harc, fun C C' h => ?_, fun C => ?_⟩
  · obtain ⟨w, hw, hwc⟩ := D.exists_mem_piece_notMem Pl Pu (hx C)
    exact ⟨w, hwc, (hpiece C).trans (connectedComponentIn_eq hw)⟩
  · refine ⟨e.symm ⟨_, mem_image_of_mem _ hz, hzc⟩, ?_⟩
    simpa [piece] using mem_connectedComponentIn hz
  · refine Subrelation.wf (r := InvImage (· < ·) fun C => r (piece C)) ?_
      (InvImage.wf _ wellFounded_lt)
    intro C' C h
    have h' := (hparent C C').1 h
    show r (piece C') < r (piece C)
    rw [h', hpiece C]
    exact hrank C (h' ▸ (e C').2.2)
  · by_contra hCC
    have hne' : connectedComponentIn Wᶜ (x C) ≠ connectedComponentIn Wᶜ (x C') := fun he =>
      hCC (hinj ((hpiece C).trans (he.trans (hpiece C').symm)))
    have h₁ : connectedComponentIn Wᶜ (x C') = connectedComponentIn Wᶜ (y C) :=
      (component_eq_or_of_adjacent D.upper_isSmoothEmbedding D.upper_pairwise_disjoint (hnear C)
        (hxarc C) (hyarc C) (h.symm ▸ hxarc C') (hne C)).resolve_left hne'.symm
    have h₂ : connectedComponentIn Wᶜ (x C) = connectedComponentIn Wᶜ (y C') :=
      (component_eq_or_of_adjacent D.upper_isSmoothEmbedding D.upper_pairwise_disjoint (hnear C')
        (hxarc C') (hyarc C') (h ▸ hxarc C) (hne C')).resolve_left hne'
    have h₃ := hrank C (by rw [← h₁, hxpiece C']; exact (e C').2.2)
    have h₄ := hrank C' (by rw [← h₂, hxpiece C]; exact (e C).2.2)
    rw [← h₁] at h₃
    rw [← h₂] at h₄
    exact Nat.lt_asymm h₃ h₄
  obtain ⟨p, hp, hpl⟩ : ∃ p ∈ range (D.upper (arc C)), p ∉ circleSet D.lower := by
    by_contra! h
    have hpi : (1 : Circle) ≠ Circle.exp Real.pi := fun he => by
      have := congrArg (fun u : Circle => (u : ℂ)) he
      norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    refine (isPreconnected_range (D.isCurveFamily_upper.continuous (arc C))).infinite_of_nontrivial
      ⟨_, mem_range_self 1, _, mem_range_self _, (D.isCurveFamily_upper.injective _).ne hpi⟩
      ((FloerAnalysis.finite_curves_inter
        D.isCurveFamily_lower D.isCurveFamily_upper D.transverse).subset fun q hq =>
          ⟨h q hq, mem_iUnion.2 ⟨_, hq⟩⟩)
  have hU : ∀ᶠ q in 𝓝 p, q ∉ circleSet D.lower ∧
      ∀ j, q ∈ range (D.upper j) → j = arc C := by
    refine Eventually.and ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed).isOpen_compl.eventually_mem
        hpl) (eventually_all.2 fun j => ?_)
    rcases eq_or_ne j (arc C) with hj | hj
    · exact Eventually.of_forall fun _ _ => hj
    · exact ((isCompact_range (D.isCurveFamily_upper.continuous j)).isClosed.isOpen_compl
        |>.eventually_mem (disjoint_right.1 (D.upper_pairwise_disjoint hj) hp)).mono
          fun q hq h => absurd h hq
  obtain ⟨ψ, O, hψ, hO, h0, hsub, hax⟩ := exists_disc_axis_walls D.upper_isSmoothEmbedding
    D.upper_pairwise_disjoint (hnear C) hp hU
  have hWψ := fun z hz => (hax z hz).2
  have hadj : ∀ {q}, range (D.upper (arc C)) ⊆ closure (connectedComponentIn Wᶜ q) →
      connectedComponentIn Wᶜ q = connectedComponentIn Wᶜ (ψ (1 / 2)) ∨
        connectedComponentIn Wᶜ q = connectedComponentIn Wᶜ (ψ (-1 / 2)) := fun hq =>
    (mem_closure_component_iff hψ hO hWψ (mem_ball_self one_pos) (by simp)).1 (h0 ▸ hq hp)
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧ (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    constructor <;> norm_num [mem_ball_zero_iff]
  obtain ⟨a, ha, hae⟩ : ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
      connectedComponentIn Wᶜ (x C) = connectedComponentIn Wᶜ (ψ (a * (1 / 2))) ∧
        connectedComponentIn Wᶜ (y C) = connectedComponentIn Wᶜ (ψ (a * (-1 / 2))) := by
    rcases hadj (hxarc C) with h₁ | h₁ <;> rcases hadj (hyarc C) with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) (hne C)
    · exact ⟨1, Or.inl rfl, by simp only [one_mul]; exact ⟨h₁, h₂⟩⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [show (-1 : ℂ) * (1 / 2) = -1 / 2 by ring, show (-1 : ℂ) * (-1 / 2) = 1 / 2 by ring]
      exact ⟨h₁, h₂⟩
    · exact absurd (h₁.trans h₂.symm) (hne C)
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hball : ∀ z ∈ ball (0 : ℂ) 1, a * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rcases ha with rfl | rfl <;> simpa [mem_ball_zero_iff] using hz
  refine ⟨fun z => ψ (a * z), _, hψ.comp_mul ha0, fun z hz => hO (hball z hz),
    fun z hz => ⟨(hsub _ (hball z hz)).1, fun j => ?_, fun hzr => ?_, fun hzr C' => ?_⟩⟩
  · have hre : (a * z).re = 0 ↔ z.re = 0 := by rcases ha with rfl | rfl <;> simp
    refine ⟨fun hj => ?_, fun ⟨hj, hz0⟩ => hj ▸ (hax _ (hball z hz)).1.2 (hre.2 hz0)⟩
    obtain rfl := (hsub _ (hball z hz)).2 j hj
    exact ⟨rfl, hre.1 ((hax _ (hball z hz)).1.1 hj)⟩
  · have hne0 : (a * z).re ≠ 0 := by rcases ha with rfl | rfl <;> simpa using hzr.ne'
    rw [hpiece, hae.1, ← connectedComponentIn_half hψ hO hWψ (hball z hz)
      (hball _ hhalf.1) (by rcases ha with rfl | rfl <;> norm_num <;> linarith)]
    exact mem_connectedComponentIn fun h => hne0 ((hWψ _ (hball z hz)).1 h)
  · have hne0 : (a * z).re ≠ 0 := by rcases ha with rfl | rfl <;> simpa using hzr.ne
    have hzW : ψ (a * z) ∈ Wᶜ := fun h => hne0 ((hWψ _ (hball z hz)).1 h)
    rw [hparent, hae.2, ← connectedComponentIn_half hψ hO hWψ (hball z hz)
      (hball _ hhalf.2) (by rcases ha with rfl | rfl <;> norm_num <;> linarith), hpiece]
    exact ⟨fun h => connectedComponentIn_eq h, fun h => h ▸ mem_connectedComponentIn hzW⟩

end Sutured.BalancedDiagram

end
