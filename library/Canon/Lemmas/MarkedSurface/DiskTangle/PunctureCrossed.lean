/-
A loop around a marked point that the rest of the diagram crosses: the assembly of the move.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonMoveExists
import Canon.Lemmas.MarkedSurface.DiskTangle.InnermostLoop
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.DiskTangle.Radial
import Canon.Lemmas.MarkedSurface.DiskTangle.Thickening
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Canon.Lemmas.MarkedSurface.Numbering.Hom
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# A loop around a marked point, crossed by the rest of the diagram

A state sum takes the value `2 N K₀` on a diagram `K₀ ∪ C` whose loop `C` bounds a disc with
exactly one marked point `p`, off `C`, also when the rest `K₀` of the diagram passes through the
disc, crossing `C`.  This file has the induction that proves it from the local moves of a tangle
in a disc, over all discs around `p` inside the given one: on the number of crossings of `K₀`
inside the disc, then on the number of its loops there, then on the number of its points on the
boundary circle.

* A crossing inside the disc is resolved, in `K₀ ∪ C` and in `K₀`.
* An innermost loop `J` of `K₀` is removed from both: by the relation of a loop that bounds a
  disc without marked points if `p` is not inside `J`, and by the statement itself for the disc
  bounded by `J`, twice, if it is.
* Without crossings and loops, `K₀` meets the disc in finitely many arcs and loops through `p`.
  If one of them is a loop through `p`, both sides vanish.
* If one of them is an arc that joins two points of `C`, an outermost arc on its side without
  `p` is pushed out of the disc by a bigon move; the disc gets smaller.
* Otherwise they are rays from `p`, the disc has a parametrisation in which they are radii, and
  this is the standard picture.

The tangle of a crossed loop, the resolution of a crossing, the innermost loop, the arcs of a
tangle without crossings and loops, the cut of a disc along an arc, the outermost arc and the
radial parametrisation and the bigon move are used from their files, and the room around the
disc comes from its thickening; the other moves (the monogon and the standard picture) are
hypotheses of `MarkedSurface.IsStateSum.puncture_of_crosses_of`, each in the form in which its
own file states it.

## Main definitions

* `MarkedSurface.IsPunctureLoop M p B C K₀`: the disc `B` with boundary circle `C` has the one
  marked point `p`, off `C`, and `K₀` crosses `C`; `K₀` and `K₀ ∪ C` are curve diagrams.

## Main results

* `MarkedSurface.IsStateSum.puncture_of_noLoop_of`: the value without crossings and loops inside
  the disc, by induction on the number of points of `K₀` on the circle.
* `MarkedSurface.IsStateSum.puncture_of_noCrossing_of`: the value without crossings inside the
  disc, by induction on the number of loops.
* `MarkedSurface.IsStateSum.puncture_of_crosses_of`: `N (K₀ ∪ C) = 2 N K₀`, from the moves.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A *loop around a marked point, crossed by a diagram*: the disc `B` with boundary circle `C`
has open interior and exactly one marked point `p`, which is not on `C`; the closed set `K₀`
crosses `C` at every common point; and `K₀`, `K₀ ∪ C` are curve diagrams. -/
structure IsPunctureLoop (M : Set S) (p : S) (B C K₀ : Set S) : Prop where
  /-- The disc. -/
  disk : IsDisk B C
  /-- The interior of the disc is open. -/
  isOpen : IsOpen (B \ C)
  /-- The disc has exactly one marked point. -/
  marked : B ∩ M = {p}
  /-- The marked point is not on the loop. -/
  notMem : p ∉ C
  /-- The rest of the diagram is closed. -/
  closed : IsClosed K₀
  /-- The rest of the diagram crosses the loop. -/
  crosses : ∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x
  /-- The rest of the diagram is a curve diagram. -/
  diagram : IsCurveDiagram M K₀
  /-- The diagram with the loop. -/
  diagram_union : IsCurveDiagram M (K₀ ∪ C)

namespace IsPunctureLoop

variable {p : S} {B C K₀ : Set S}

/-- The marked point lies inside the disc. -/
theorem mem_diff (h : IsPunctureLoop M p B C K₀) : p ∈ B \ C :=
  ⟨(h.marked.symm ▸ mem_singleton p : p ∈ B ∩ M).1, h.notMem⟩

/-- The point inside the disc is marked. -/
theorem mem_marked (h : IsPunctureLoop M p B C K₀) : p ∈ M :=
  (h.marked.symm ▸ mem_singleton p : p ∈ B ∩ M).2

/-- A marked point of the disc is the marked point. -/
theorem eq_of_mem (h : IsPunctureLoop M p B C K₀) {x : S} (hxB : x ∈ B) (hxM : x ∈ M) : x = p :=
  (h.marked ▸ (⟨hxB, hxM⟩ : x ∈ B ∩ M) : x ∈ ({p} : Set S))

/-- A smaller disc around the marked point has this one marked point. -/
theorem marked_of_subset (h : IsPunctureLoop M p B C K₀) {E : Set S} (hE : E ⊆ B) (hp : p ∈ E) :
    E ∩ M = {p} :=
  Subset.antisymm (fun _ hx => h.eq_of_mem (hE hx.1) hx.2)
    (singleton_subset_iff.2 ⟨hp, h.mem_marked⟩)

/-- A part of the disc that misses the marked point has no marked point. -/
theorem marked_of_notMem (h : IsPunctureLoop M p B C K₀) {E : Set S} (hE : E ⊆ B) (hp : p ∉ E) :
    E ∩ M = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => hp (h.eq_of_mem (hE hx.1) hx.2 ▸ hx.1)

/-- No marked point lies on the loop. -/
theorem circle_inter_marked (h : IsPunctureLoop M p B C K₀) : C ∩ M ⊆ ∅ := fun _ hx =>
  h.notMem (h.eq_of_mem (h.disk.boundary_subset hx.1) hx.2 ▸ hx.1)

/-- The rest of the diagram is a tangle in the disc, without corners. -/
theorem isDiskTangle (h : IsPunctureLoop M p B C K₀) : IsDiskTangle M B C K₀ ∅ :=
  isDiskTangle_of_crosses h.disk h.isOpen h.closed finite_empty (fun x hx _ => h.crosses x hx)
    h.diagram_union

end IsPunctureLoop

/-- The crossings inside a smaller disc of a set that agrees with `K` inside the larger disc are
crossings of `K` inside the larger disc. -/
theorem tangleCrossings_subset_of_inter_eq {B C B' C' K K' : Set S} (hBo : IsOpen (B \ C))
    (h : B' \ C' ⊆ B \ C) (hK : K' ∩ (B \ C) = K ∩ (B \ C)) :
    tangleCrossings M B' C' K' ⊆ tangleCrossings M B C K := fun _ hx =>
  ⟨h hx.1, hx.2.1, hx.2.2.of_inter_eq hBo (h hx.1) hK⟩

/-- The loops inside a smaller disc of a set that agrees with `K` inside the larger disc are
loops of `K` inside the larger disc. -/
theorem tangleLoops_subset_of_inter_eq {B C B' C' K K' : Set S} (h : B' \ C' ⊆ B \ C)
    (hK : K' ∩ (B \ C) = K ∩ (B \ C)) : tangleLoops M B' C' K' ⊆ tangleLoops M B C K :=
  fun _ hJ => ⟨hJ.1, fun _ hx => hK ▸ (⟨(hJ.2.1 hx).1, h (hJ.2.1 hx).2⟩ : _ ∈ K' ∩ (B \ C)),
    hJ.2.2⟩

section Moves

variable [T2Space S] {N : Set S → StateModule M}

variable
  (hMONO : ∀ {B C K₀ : Set S} {p : S}, IsDisk B C → IsOpen (B \ C) → B ∩ M = {p} → p ∈ C →
    IsClosed K₀ → (∀ x ∈ K₀ ∩ C, x ≠ p → CrossesAt K₀ C x) → IsCurveDiagram M (K₀ ∪ C) →
    N (K₀ ∪ C) = 0)
  (hP0 : ∀ {B C K₀ : Set S} {p : S} (f : closedBall (0 : ℂ) 1 → S), IsEmbedding f →
    range f = B → f '' {z | ‖(z : ℂ)‖ = 1} = C → IsOpen (B \ C) →
    f ⟨0, mem_closedBall_self zero_le_one⟩ = p → B ∩ M = {p} → ∀ dirs : Finset ℂ,
    (∀ u ∈ dirs, ‖u‖ = 1) →
    f ⁻¹' K₀ = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ MarkedSurface.star dirs} →
    IsClosed K₀ → (∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x) → IsCurveDiagram M K₀ →
    IsCurveDiagram M (K₀ ∪ C) → N (K₀ ∪ C) = (2 : ℤ) • N K₀)

include hMONO in
/-- **A loop through the marked point.**  If one of the finitely many arcs and loops in which
`K₀` meets the disc is a loop through a marked point, both `N (K₀ ∪ C)` and `N K₀` vanish: the
loop bounds a disc inside `B`, a monogon at `p` which the rest of either diagram may enter only
at `p`. -/
theorem IsPunctureLoop.eq_of_loop {p : S} {B C K₀ J : Set S} (h : IsPunctureLoop M p B C K₀)
    {𝒜 : Set (Set S)} (hfin : 𝒜.Finite) (hun : ⋃₀ 𝒜 = K₀ ∩ B)
    (hdisj : ∀ σ ∈ 𝒜, ∀ σ' ∈ 𝒜, σ ≠ σ' → σ ∩ σ' ⊆ M) (hcomp : ∀ σ ∈ 𝒜, IsCompact σ)
    (hJ𝒜 : J ∈ 𝒜) (hJ : Jordan.IsJordanCurve J) (hJB : J ⊆ B \ C) (hJM : (J ∩ M).Nonempty) :
    N (K₀ ∪ C) = (2 : ℤ) • N K₀ := by
  obtain ⟨q, hqJ, hqM⟩ := hJM
  have hpJ : p ∈ J := h.eq_of_mem (hJB hqJ).1 hqM ▸ hqJ
  obtain ⟨E, hE, hEB, hEo⟩ := h.disk.exists_isDisk_of_isJordanCurve h.isOpen hJ hJB
  have hEM : E ∩ M = {p} := h.marked_of_subset (hEB.trans sdiff_subset) (hE.boundary_subset hpJ)
  have hJK : J ⊆ K₀ := fun x hx => (hun ▸ mem_sUnion_of_mem hx hJ𝒜 : x ∈ K₀ ∩ B).1
  -- the rest of `K₀` is closed: outside the disc, and the other arcs and loops inside
  have hK' : K₀ \ (J \ {p}) = K₀ \ (B \ C) ∪ (⋃ σ ∈ 𝒜 \ {J}, σ) ∪ {p} := by
    ext x
    constructor
    · rintro ⟨hxK, hxJ⟩
      by_cases hxB : x ∈ B \ C
      · obtain ⟨σ, hσ, hxσ⟩ : x ∈ ⋃₀ 𝒜 := hun ▸ ⟨hxK, hxB.1⟩
        by_cases hσJ : σ = J
        · exact Or.inr (by_contra fun hne => hxJ ⟨hσJ ▸ hxσ, hne⟩)
        · exact Or.inl (Or.inr (mem_biUnion (⟨hσ, hσJ⟩ : σ ∈ 𝒜 \ {J}) hxσ))
      · exact Or.inl (Or.inl ⟨hxK, hxB⟩)
    · rintro ((⟨hxK, hxB⟩ | hx) | hx)
      · exact ⟨hxK, fun hxJ => hxB (hJB hxJ.1)⟩
      · obtain ⟨σ, ⟨hσ, hσJ⟩, hxσ⟩ := mem_iUnion₂.1 hx
        have hxKB : x ∈ K₀ ∩ B := hun ▸ mem_sUnion_of_mem hxσ hσ
        exact ⟨hxKB.1, fun hxJ => hxJ.2
          (h.eq_of_mem hxKB.2 (hdisj σ hσ J hJ𝒜 hσJ ⟨hxσ, hxJ.1⟩))⟩
      · rw [mem_singleton_iff] at hx
        rw [hx]
        exact ⟨hJK hpJ, fun hpJ' => hpJ'.2 rfl⟩
  have hK'cl : IsClosed (K₀ \ (J \ {p})) := by
    rw [hK']
    exact ((h.closed.sdiff h.isOpen).union ((hfin.subset sdiff_subset).isClosed_biUnion
      fun σ hσ => (hcomp σ hσ.1).isClosed)).union isClosed_singleton
  have hK'J : K₀ \ (J \ {p}) ∪ J = K₀ := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hJK hx
    · intro hx
      by_cases hxJ : x ∈ J
      · exact Or.inr hxJ
      · exact Or.inl ⟨hx, fun hx' => hxJ hx'.1⟩
  have hK'p : ∀ x ∈ K₀ \ (J \ {p}) ∩ J, x = p := fun x hx =>
    by_contra fun hne => hx.1.2 ⟨hx.2, hne⟩
  have h₁ : N K₀ = 0 := by
    have h1 := hMONO hE hEo hEM hpJ hK'cl (fun x hx hne => absurd (hK'p x hx) hne)
      (hK'J.symm ▸ h.diagram)
    rwa [hK'J] at h1
  have h₂ : N (K₀ ∪ C) = 0 := by
    have hu : K₀ \ (J \ {p}) ∪ C ∪ J = K₀ ∪ C := by rw [union_right_comm, hK'J]
    have h1 := hMONO hE hEo hEM hpJ (hK'cl.union h.disk.isCompact_circle.isClosed)
      (fun x hx hne => by
        rcases hx.1 with hxK | hxC
        · exact absurd (hK'p x ⟨hxK, hx.2⟩) hne
        · exact absurd hxC (hJB hx.2).2)
      (hu.symm ▸ h.diagram_union)
    rwa [hu] at h1
  rw [h₁, h₂, smul_zero]

/-- **An arc between two points of the loop.**  If `K₀`, without crossings and loops inside the
disc, has an arc off `p` that joins two points of `C`, the loop can be moved across an outermost
such arc: a smaller disc around `p` on whose boundary loop `K₀` has two points less, with the
same value. -/
theorem IsPunctureLoop.exists_lt_of_crosscut (hN : IsStateSum M N) (hM : M.Finite) {p : S}
    {B C K₀ σ : Set S}
    {u v : S} (h : IsPunctureLoop M p B C K₀) (hT : IsDiskTangle M B C K₀ ∅)
    (hc : tangleCrossings M B C K₀ = ∅) (hl : tangleLoops M B C K₀ = ∅)
    (hσ : Jordan.IsArc σ u v) (hσK : σ ⊆ K₀ ∩ B) (hσC : σ ∩ C = {u, v}) (hpσ : p ∉ σ) :
    ∃ B' C' : Set S, IsPunctureLoop M p B' C' K₀ ∧ B' \ C' ⊆ B \ C ∧
      (K₀ ∩ C').ncard < (K₀ ∩ C).ncard ∧ N (K₀ ∪ C) = N (K₀ ∪ C') := by
  obtain ⟨Γ₁, Γ₂, E₁, E₂, hΓ₁, hΓ₂, hΓ, -, hE₁, hE₂, hE, hEσ, -, -⟩ :=
    h.disk.exists_isDisk_of_crosscut h.isOpen hσ (hσK.trans inter_subset_right) hσC
  -- the side of the arc without the marked point
  obtain ⟨Γ₀, E₀, hΓ₀, hΓ₀C, hE₀, hE₀B, hpE₀⟩ : ∃ Γ₀ E₀ : Set S, Jordan.IsArc Γ₀ u v ∧
      Γ₀ ⊆ C ∧ IsDisk E₀ (σ ∪ Γ₀) ∧ E₀ ⊆ B ∧ p ∉ E₀ := by
    by_cases hp₁ : p ∈ E₁
    · exact ⟨Γ₂, E₂, hΓ₂, hΓ ▸ subset_union_right, hE₂, hE ▸ subset_union_right,
        fun hp₂ => hpσ (hEσ ▸ ⟨hp₁, hp₂⟩)⟩
    · exact ⟨Γ₁, E₁, hΓ₁, hΓ ▸ subset_union_left, hE₁, hE ▸ subset_union_left, hp₁⟩
  have hE₀M : E₀ ∩ M = ∅ := h.marked_of_notMem hE₀B hpE₀
  obtain ⟨σ', Γ', E, u', v', hσ', hσ'K, hσ'C, hΓ', hΓ'Γ₀, hE', hEE₀, hKE⟩ :=
    hT.exists_outermost_of (fun h hc hl hF hx hxF _ => h.exists_isArc_of_mem hc hl hF hx hxF)
      hc hl hσ hσK hσC hΓ₀ hΓ₀C hE₀ hE₀B (inter_empty _) hE₀M
  obtain ⟨D, C₁, hD⟩ := exists_isRoom_of_crosses_of_thickening h.disk h.closed (empty_subset _)
    h.circle_inter_marked (fun x hx _ => h.crosses x hx) h.diagram_union
    fun hflat hcorner => h.disk.exists_thickening hM h.isOpen finite_empty (empty_subset _)
      (fun x hx hxF => ⟨(hflat x hx hxF).1, (hflat x hx hxF).2.imp fun _ he => he.1⟩) hcorner
  obtain ⟨C', B', A', hT', -, hB'B, hsub, hmark, hA'C', hdiff, hKC', -, -, hd', hval⟩ :=
    hT.exists_bigon_move hN hM hD hc (Subset.refl C) h.diagram_union
      ⟨univ, isOpen_univ, subset_univ _, inter_subset_left⟩ hσ'
      (hσ'K.trans (inter_subset_inter_right _ hE₀B)) hσ'C hΓ'
      (by rw [sdiff_empty]; exact hΓ'Γ₀.trans hΓ₀C) hE' (hEE₀.trans hE₀B)
      (subset_empty_iff.1 (hE₀M ▸ inter_subset_inter_left _ hEE₀)) hKE
  have hA' : A' = C' :=
    Subset.antisymm hA'C' (by rw [sdiff_self] at hdiff; exact sdiff_eq_empty.1 hdiff)
  subst hA'
  have hpB' : p ∈ B' \ A' := hmark ⟨h.mem_diff, h.mem_marked⟩
  refine ⟨B', A', ⟨hT'.disk, hT'.isOpen, h.marked_of_subset hB'B hpB'.1, hpB'.2, h.closed,
    fun x hx => hT'.crosses x hx (notMem_empty x), h.diagram, hd'⟩, hsub, ?_, hval⟩
  have hu' : u' ∈ K₀ ∩ C :=
    ⟨(hσ'K hσ'.left_mem).1, (hσ'C.symm ▸ mem_insert u' {v'} : u' ∈ σ' ∩ C).2⟩
  rw [hKC']
  exact ncard_lt_ncard ⟨sdiff_subset, fun hsub' => (hsub' hu').2 (mem_insert u' {v'})⟩
    hT.finite_inter

include hP0 in
/-- **Rays from the marked point.**  If `K₀` meets the disc in finitely many arcs from `p` to the
loop, any two of which have only `p` in common, the loop is `2`: the disc has a parametrisation
in which the arcs are radii. -/
theorem IsPunctureLoop.eq_of_rays {p : S} {B C K₀ : Set S} (h : IsPunctureLoop M p B C K₀)
    {𝒜 : Set (Set S)} (hfin : 𝒜.Finite) (hun : ⋃₀ 𝒜 = K₀ ∩ B)
    (hdisj : ∀ σ ∈ 𝒜, ∀ σ' ∈ 𝒜, σ ≠ σ' → σ ∩ σ' ⊆ M)
    (hray : ∀ σ ∈ 𝒜, ∃ y, Jordan.IsArc σ p y ∧ σ ∩ C = {y}) :
    N (K₀ ∪ C) = (2 : ℤ) • N K₀ := by
  have := hfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥𝒜
  choose y hy hyC using fun i : Fin n => hray (e.symm i).1 (e.symm i).2
  have hB : ∀ i : Fin n, ((e.symm i : ↥𝒜) : Set S) ⊆ B := fun i x hx =>
    (hun ▸ mem_sUnion_of_mem hx (e.symm i).2 : x ∈ K₀ ∩ B).2
  have hdisj' : ∀ i j : Fin n, i ≠ j →
      ((e.symm i : ↥𝒜) : Set S) ∩ (e.symm j : ↥𝒜) = {p} := fun i j hij => by
    have hne : ((e.symm i : ↥𝒜) : Set S) ≠ (e.symm j : ↥𝒜) := fun heq =>
      hij (e.symm.injective (Subtype.ext heq))
    exact Subset.antisymm
      (fun x hx => h.eq_of_mem (hB i hx.1) (hdisj _ (e.symm i).2 _ (e.symm j).2 hne hx))
      (singleton_subset_iff.2 ⟨(hy i).left_mem, (hy j).left_mem⟩)
  have hcov : K₀ ∩ B = ⋃ i : Fin n, ((e.symm i : ↥𝒜) : Set S) := by
    rw [← hun]
    ext x
    simp only [mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨σ, hσ, hx⟩
      exact ⟨e ⟨σ, hσ⟩, by simpa using hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨_, (e.symm i).2, hx⟩
  obtain ⟨f, dirs, hf, hfB, hfC, hfp, hdirs, hfK⟩ := h.disk.exists_radial h.mem_diff n
    (fun i => ((e.symm i : ↥𝒜) : Set S)) y hy hyC hB hdisj' hcov
  exact hP0 f hf hfB hfC h.isOpen hfp h.marked dirs hdirs hfK h.closed h.crosses h.diagram
    h.diagram_union

include hMONO hP0 in
/-- The value of a loop around a marked point when the rest of the diagram has no crossings and
no loops inside the disc, by induction on the number of its points on the loop. -/
theorem IsStateSum.puncture_of_noLoop_of (hN : IsStateSum M N) (hM : M.Finite) {p : S}
    {B C K₀ : Set S}
    (h : IsPunctureLoop M p B C K₀) (hc : tangleCrossings M B C K₀ = ∅)
    (hl : tangleLoops M B C K₀ = ∅) : N (K₀ ∪ C) = (2 : ℤ) • N K₀ := by
  induction hn : (K₀ ∩ C).ncard using Nat.strong_induction_on generalizing B C with
  | _ n ih =>
    have hT : IsDiskTangle M B C K₀ ∅ := h.isDiskTangle
    obtain ⟨𝒜, hfin, hsub, hcov, hdisj, hmem⟩ :=
      hT.exists_finite_arcs hc hl fun a ha => absurd ha (notMem_empty a)
    have hun : ⋃₀ 𝒜 = K₀ ∩ B := Subset.antisymm hsub (by simpa using hcov)
    have hcomp : ∀ σ ∈ 𝒜, IsCompact σ := fun σ hσ => by
      rcases hmem σ hσ with ⟨u, v, hσ, -⟩ | ⟨⟨γ, hγ, -, rfl⟩, -⟩
      · exact hσ.isCompact
      · exact isCompact_range hγ
    by_cases hloop : ∃ J ∈ 𝒜, Jordan.IsJordanCurve J ∧ J ⊆ B \ C ∧ ∃ q, J ∩ M = {q}
    · obtain ⟨J, hJ𝒜, hJ, hJB, q, hq⟩ := hloop
      exact h.eq_of_loop hMONO hfin hun hdisj hcomp hJ𝒜 hJ hJB
        ⟨q, hq.symm ▸ mem_singleton q⟩
    by_cases hcut : ∃ σ ∈ 𝒜, ∃ u v, Jordan.IsArc σ u v ∧ σ ∩ (C ∪ M) = {u, v} ∧ u ∈ C ∧ v ∈ C
    · obtain ⟨σ, hσ𝒜, u, v, hσ, hσCM, hu, hv⟩ := hcut
      have hσK : σ ⊆ K₀ ∩ B := fun x hx => hun ▸ mem_sUnion_of_mem hx hσ𝒜
      have hσC : σ ∩ C = {u, v} := by
        refine Subset.antisymm (fun x hx => hσCM ▸ ⟨hx.1, Or.inl hx.2⟩) ?_
        rintro x (rfl | rfl)
        · exact ⟨hσ.left_mem, hu⟩
        · exact ⟨hσ.right_mem, hv⟩
      have hpσ : p ∉ σ := fun hp => by
        have h1 : p ∈ ({u, v} : Set S) := hσCM ▸ ⟨hp, Or.inr h.mem_marked⟩
        rcases h1 with rfl | rfl
        · exact h.notMem hu
        · exact h.notMem hv
      obtain ⟨B', C', h', hsub', hlt, hval⟩ :=
        h.exists_lt_of_crosscut hN hM hT hc hl hσ hσK hσC hpσ
      rw [hval]
      exact ih _ (hn ▸ hlt) h'
        (subset_empty_iff.1 (hc ▸ tangleCrossings_subset_of_inter_eq h.isOpen hsub' rfl))
        (subset_empty_iff.1 (hl ▸ tangleLoops_subset_of_inter_eq hsub' rfl)) rfl
    · refine h.eq_of_rays hP0 hfin hun hdisj fun σ hσ𝒜 => ?_
      have hσB : σ ⊆ B := fun x hx => (hun ▸ mem_sUnion_of_mem hx hσ𝒜 : x ∈ K₀ ∩ B).2
      rcases hmem σ hσ𝒜 with ⟨u, v, hσ, hσCM, -, -⟩ | hJ
      · have hu : u ∈ C ∪ M := (hσCM.symm ▸ mem_insert u {v} : u ∈ σ ∩ (C ∪ M)).2
        have hv : v ∈ C ∪ M :=
          (hσCM.symm ▸ mem_insert_of_mem u (mem_singleton v) : v ∈ σ ∩ (C ∪ M)).2
        have hσC : σ ∩ C ⊆ {u, v} := fun x hx => hσCM ▸ ⟨hx.1, Or.inl hx.2⟩
        by_cases huC : u ∈ C
        · have hvC : v ∉ C := fun hvC => hcut ⟨σ, hσ𝒜, u, v, hσ, hσCM, huC, hvC⟩
          have hvp : v = p := h.eq_of_mem (hσB hσ.right_mem) (hv.resolve_left hvC)
          refine ⟨u, hvp ▸ hσ.symm, Subset.antisymm (fun x hx => ?_)
            (singleton_subset_iff.2 ⟨hσ.left_mem, huC⟩)⟩
          rcases hσC hx with rfl | rfl
          · rfl
          · exact absurd hx.2 hvC
        · have hup : u = p := h.eq_of_mem (hσB hσ.left_mem) (hu.resolve_left huC)
          have hvC : v ∈ C := hv.resolve_right fun hvM =>
            hσ.ne (hup.trans (h.eq_of_mem (hσB hσ.right_mem) hvM).symm)
          refine ⟨v, hup ▸ hσ, Subset.antisymm (fun x hx => ?_)
            (singleton_subset_iff.2 ⟨hσ.right_mem, hvC⟩)⟩
          rcases hσC hx with rfl | rfl
          · exact absurd hx.2 huC
          · rfl
      · exact absurd ⟨σ, hσ𝒜, hJ⟩ hloop

/-- The value of a loop around a marked point when the rest of the diagram has no crossings
inside the disc, from the case without loops, by induction on the number of the loops. -/
theorem IsStateSum.puncture_of_noCrossing_of (hN : IsStateSum M N)
    (h0 : ∀ {p : S} {B C K₀ : Set S}, IsPunctureLoop M p B C K₀ →
      tangleCrossings M B C K₀ = ∅ → tangleLoops M B C K₀ = ∅ → N (K₀ ∪ C) = (2 : ℤ) • N K₀)
    {p : S} {B C K₀ : Set S} (h : IsPunctureLoop M p B C K₀)
    (hc : tangleCrossings M B C K₀ = ∅) : N (K₀ ∪ C) = (2 : ℤ) • N K₀ := by
  induction hl : (tangleLoops M B C K₀).ncard using Nat.strong_induction_on
    generalizing B C K₀ with
  | _ l ih =>
    have hT : IsDiskTangle M B C K₀ ∅ := h.isDiskTangle
    rcases (tangleLoops M B C K₀).eq_empty_or_nonempty with hl0 | hne
    · exact h0 h hc hl0
    obtain ⟨J, E, hJ, hE, hEB, hKE, hT', hc', hlt, hA⟩ := hT.exists_innermost_loop hc hne
    have hCB : C ∩ (B \ C) = ∅ := eq_empty_of_forall_notMem fun _ hx => hx.2.2 hx.1
    have hd' : IsCurveDiagram M (K₀ \ J) := by
      simpa using hA ∅ (empty_inter _) (by simpa using h.diagram)
    have hdC' : IsCurveDiagram M (K₀ \ J ∪ C) := hA C hCB h.diagram_union
    have h' : IsPunctureLoop M p B C (K₀ \ J) := ⟨h.disk, h.isOpen, h.marked, h.notMem,
      hT'.closed, fun x hx => hT'.crosses x hx (notMem_empty x), hd', hdC'⟩
    have hval' : N (K₀ \ J ∪ C) = (2 : ℤ) • N (K₀ \ J) := ih _ (hl ▸ hlt) h' hc' rfl
    have hKJ : K₀ \ J ∪ J = K₀ := sdiff_union_of_subset fun x hx => (hJ.2.1 hx).1
    have hKJC : K₀ \ J ∪ C ∪ J = K₀ ∪ C := by rw [union_right_comm, hKJ]
    have hEB' : E ⊆ B := hEB.trans sdiff_subset
    by_cases hpE : p ∈ E
    · -- the marked point is inside the innermost loop: the statement for the disc it bounds
      have hEo : IsOpen (E \ J) := h.disk.isOpen_diff_of_subset_diff h.isOpen hE hEB
      have hEM : E ∩ M = {p} := h.marked_of_subset hEB' hpE
      have hpJ : p ∉ J := fun hpJ =>
        (hJ.2.2 ▸ (⟨hpJ, h.mem_marked⟩ : p ∈ J ∩ M) : p ∈ (∅ : Set S))
      have hsub : E \ J ⊆ B \ C := sdiff_subset.trans hEB
      have h₁ : IsPunctureLoop M p E J (K₀ \ J) := ⟨hE, hEo, hEM, hpJ, hT'.closed,
        fun x hx => absurd hx.2 hx.1.2, hd', hKJ.symm ▸ h.diagram⟩
      have h₂ : IsPunctureLoop M p E J (K₀ \ J ∪ C) := ⟨hE, hEo, hEM, hpJ,
        hT'.closed.union h.disk.isCompact_circle.isClosed, fun x hx => by
          rcases hx.1 with hxK | hxC
          · exact absurd hx.2 hxK.2
          · exact absurd hxC (hJ.2.1 hx.2).2.2, hdC', hKJC.symm ▸ h.diagram_union⟩
      have hfin' : (tangleLoops M B C (K₀ \ J)).Finite := hT'.finite_tangleLoops hc'
      have hKC : (K₀ \ J ∪ C) ∩ (B \ C) = K₀ \ J ∩ (B \ C) := by
        rw [union_inter_distrib_right, hCB, union_empty]
      have e₁ : N (K₀ \ J ∪ J) = (2 : ℤ) • N (K₀ \ J) :=
        ih _ (lt_of_le_of_lt (ncard_le_ncard (tangleLoops_subset_of_inter_eq hsub rfl) hfin')
          (hl ▸ hlt)) h₁
          (subset_empty_iff.1 (hc' ▸ tangleCrossings_subset_of_inter_eq h.isOpen hsub rfl)) rfl
      have e₂ : N (K₀ \ J ∪ C ∪ J) = (2 : ℤ) • N (K₀ \ J ∪ C) :=
        ih _ (lt_of_le_of_lt (ncard_le_ncard (tangleLoops_subset_of_inter_eq hsub hKC) hfin')
          (hl ▸ hlt)) h₂
          (subset_empty_iff.1 (hc' ▸ tangleCrossings_subset_of_inter_eq h.isOpen hsub hKC)) rfl
      rw [hKJ] at e₁
      rw [hKJC] at e₂
      rw [e₂, e₁, hval']
    · -- no marked point inside the innermost loop: a loop around a disc without marked points
      have hEM : E ∩ M = ∅ := h.marked_of_notMem hEB' hpE
      have hKEJ : K₀ ∩ E = J := hKE (by rw [inter_assoc, hEM, inter_empty])
      have hEK' : E ∩ (K₀ \ J) = ∅ := by
        rw [← inter_sdiff_assoc, inter_comm, hKEJ, sdiff_self]
      have hEC : E ∩ C = ∅ := eq_empty_of_forall_notMem fun x hx => (hEB hx.1).2 hx.2
      have r₁ : IsLoopRemoval M K₀ (K₀ \ J) ∅ := ⟨E, J, hE, hKJ.symm, hEK', hEM, empty_inter _⟩
      have r₂ : IsLoopRemoval M (K₀ ∪ C) (K₀ \ J ∪ C) ∅ := ⟨E, J, hE, hKJC.symm,
        by rw [inter_union_distrib_left, hEK', hEC, union_empty], hEM, empty_inter _⟩
      rw [hN.loop _ _ h.diagram_union hdC' r₂, hN.loop _ _ h.diagram hd' r₁, hval']
      exact smul_comm _ _ _

include hMONO hP0 in
/-- **A loop around a marked point, crossed by the rest of the diagram**, from the local moves
of a tangle in a disc.  A loop `C` bounding a disc whose only marked point `p` is off `C` is
`2`, also when the rest `K₀` of the diagram crosses `C` and passes through the disc. -/
theorem IsStateSum.puncture_of_crosses_of (hN : IsStateSum M N) (hM : M.Finite)
    {B C K₀ : Set S} {p : S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : B ∩ M = {p})
    (hp : p ∉ C) (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x)
    (hd₀ : IsCurveDiagram M K₀) (hd : IsCurveDiagram M (K₀ ∪ C)) :
    N (K₀ ∪ C) = (2 : ℤ) • N K₀ := by
  have h : IsPunctureLoop M p B C K₀ := ⟨hB, hBo, hBM, hp, hK₀, hcross, hd₀, hd⟩
  clear hB hBo hBM hp hK₀ hcross hd₀ hd
  induction hc : (tangleCrossings M B C K₀).ncard using Nat.strong_induction_on
    generalizing K₀ with
  | _ c ih =>
    have hT : IsDiskTangle M B C K₀ ∅ := h.isDiskTangle
    rcases (tangleCrossings M B C K₀).eq_empty_or_nonempty with hc0 | ⟨x, hx⟩
    · exact IsStateSum.puncture_of_noCrossing_of hN
        (fun h hc hl => IsStateSum.puncture_of_noLoop_of hMONO hP0 hN hM h hc hl) h hc0
    obtain ⟨K₁, K₂, Q, -, -, -, -, hT₁, hT₂, hc₁, hc₂, hA⟩ := hT.exists_resolution hM.isClosed hx
    have hCB : C ∩ (B \ C) = ∅ := eq_empty_of_forall_notMem fun _ hx => hx.2.2 hx.1
    obtain ⟨hd₁, hd₂, hres⟩ := hA C hCB h.diagram_union
    obtain ⟨hd₁', hd₂', hres'⟩ := hA ∅ (empty_inter _) (by simpa using h.diagram)
    simp only [union_empty] at hd₁' hd₂' hres'
    have h₁ : IsPunctureLoop M p B C K₁ := ⟨h.disk, h.isOpen, h.marked, h.notMem, hT₁.closed,
      fun x hx => hT₁.crosses x hx (notMem_empty x), hd₁', hd₁⟩
    have h₂ : IsPunctureLoop M p B C K₂ := ⟨h.disk, h.isOpen, h.marked, h.notMem, hT₂.closed,
      fun x hx => hT₂.crosses x hx (notMem_empty x), hd₂', hd₂⟩
    rw [hN.resolution _ _ _ _ h.diagram_union hd₁ hd₂ hres,
      hN.resolution _ _ _ _ h.diagram hd₁' hd₂' hres', ih _ (hc ▸ hc₁) h₁ rfl,
      ih _ (hc ▸ hc₂) h₂ rfl, smul_add]

end Moves

end MarkedSurface
