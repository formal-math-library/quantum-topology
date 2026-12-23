/-
Discs on one side of a surface in a patterned complex as compressing discs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Push
import Canon.Lemmas.Links5.Proofs.FlagDisc
import Canon.Lemmas.Links5.Proofs.PatternSurgery
import Canon.Lemmas.MarkedSurface.WindingParity
import Canon.Published5.CompressingDisc

/-!
# Compressing discs in a patterned complex

The complex cut along a two-sided surface has two copies of the surface in its boundary. A disc in
the cut complex is a compressor on one side when it ends on the copy there. With the disc drawn in,
the surface parallel to this copy meets the disc in the boundary circle of the disc. So compressors
are the discs that are compressing discs unless their boundary bounds a disc in the surface.

## Main definitions

* `Links5.sideLakes`: the copy of the surface on one side.
* `Links5.parallelSurface`, `Links5.drawnDisc`: the surface parallel to it, and the part of the disc
  that ends there.

## Main results

* `Links5.isCompressingDisc_iff`.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}

open Classical in
/-- The darts of the copy of a surface on the side `b`, in the complex cut along the surface. -/
noncomputable def sideLakes (s : Point P.count → Bool) (b : Bool) : Finset (Fin (C.cut P).size) :=
  Finset.univ.filter fun d => OnSide s b ((cutEquiv P).symm d)

/-- Membership in the copy of a surface. -/
@[simp]
theorem mem_sideLakes {u : P.CutDart} : cutEquiv P u ∈ sideLakes s b ↔ OnSide s b u := by
  simp [sideLakes]

/-- The copy on one side can be pushed off. -/
theorem isPushable_sideLakes (hs : P.IsCoorientation s) : (C.cut P).IsPushable (sideLakes s b) := by
  refine ⟨fun d => ?_, fun d hd => ?_, fun d hd => ?_, fun d => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  · rw [cut_next, mem_sideLakes, mem_sideLakes]
    exact onSide_cutNext hs u
  · rw [mem_sideLakes] at hd
    rw [cut_kind]
    rcases u with x | p | p
    · exact hd.elim
    · exact hd.elim
    · simp [cutKind]
  · rw [cut_kind] at hd
    rw [cut_flip, mem_sideLakes]
    rcases u with x | p | p
    · exact id
    · exact absurd (P.count_eq_zero_of_cap p.1 hd) (Nat.ne_zero_of_lt p.2.2)
    · exact id
  · rw [cut_glue, cut_flip, cut_flip, mem_sideLakes, mem_sideLakes]
    exact onSide_cutFlip_cutGlue hs u

/-- No two regions of the copy have an edge in common. -/
theorem isApart_sideLakes : (C.cut P).IsApart (sideLakes s b) := fun d hd => by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_flip, mem_sideLakes]
  rw [mem_sideLakes] at hd
  rcases u with x | p | p
  exacts [hd.elim, hd.elim, id]

variable {D : (C.cut P).Pattern}

/-- A compressor is a pattern that ends on the copy of the surface. -/
theorem isCompressor_iff (hs : P.IsCoorientation s) : IsCompressor D s b ↔
    ∀ q : Point D.count, (C.cut P).kind q.1 ≠ .glued → q.1 ∈ sideLakes s b := by
  constructor
  · intro h q hq
    obtain ⟨p, hp⟩ := h.lake q hq
    rw [hp, mem_sideLakes]
    exact h.side q p hp
  · refine fun h => ⟨hs, fun q hq => ?_, fun q p hp => ?_⟩
    · have := h q hq
      obtain ⟨u, hu⟩ := (cutEquiv P).surjective q.1
      rw [← hu, mem_sideLakes] at this
      rcases u with x | p | p
      exacts [this.elim, this.elim, ⟨p, hu.symm⟩]
    · have := h q (by rw [hp, cut_kind]; simp [cutKind])
      rwa [hp, mem_sideLakes] at this

variable (D) in
/-- The surface parallel to the copy of a surface on the side `b`, with a disc drawn in. -/
def parallelSurface (hs : P.IsCoorientation s) (b : Bool) : Set (DrawnSpace D) :=
  {p | nearness (seesAlike_pieces (D := D) (isPushable_sideLakes (b := b) hs)).isLevel p = 1 / 2}

variable (D) in
/-- The part of a disc outside the parallel surface. -/
def drawnDisc (hs : P.IsCoorientation s) (b : Bool) : Set (DrawnSpace D) :=
  {p | nearness (seesAlike_compressedRegions (D := D) isPushable_empty).isLevel p = 1 ∧
    nearness (seesAlike_pieces (D := D) (isPushable_sideLakes (b := b) hs)).isLevel p ≤ 1 / 2}

/-- A compressor that is a disc ends on the parallel surface. -/
theorem exists_disc_of_isCompressor (hs : P.IsCoorientation s) (hD : D.IsDisc)
    (h : IsCompressor D s b) : ∃ d : Metric.closedBall (0 : ℂ) 1 → DrawnSpace D, IsEmbedding d ∧
      range d = drawnDisc D hs b ∧
        d ⁻¹' parallelSurface D hs b = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨e, ⟨he, heD, heF⟩, -⟩ := isDiscSurgery_compressedRegions (isPushable_sideLakes hs)
    isApart_sideLakes hD ((isCompressor_iff hs).1 h)
  refine ⟨fun z => e (z, 0), he.isEmbedding.comp ((isEmbedding_prodMkLeft 0).comp .subtypeVal),
    ?_, ?_⟩
  · refine Eq.trans ?_ heD
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨mem_closedBall_zero_iff.1 z.2, rfl⟩, rfl⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
  · ext z
    exact Set.ext_iff.1 heF (z, 0)

/-- The nearness to a disc is that of its product neighbourhood. -/
theorem nearness_disc_eq {σ : Point D.count → Bool} (hσ : D.IsCoorientation σ) :
    nearness (seesAlike_compressedRegions (D := D) isPushable_empty).isLevel =
      nearness (isCollar_collarFlag hσ).isLevel := by
  have hcongr : ∀ {l l' : Fin ((C.cut P).cut D).size × Bool → ℕ}
      {h : IsLevel (dartChanges ((C.cut P).cut D) (drawnGlue D)) l}
      {h' : IsLevel (dartChanges ((C.cut P).cut D) (drawnGlue D)) l'}, l = l' →
      nearness h = nearness h' := fun {l l' h h'} e => by
    subst e
    rfl
  have hpieces : ∀ x, regionLevel (pieces D ∅) x = 0 := fun x => by
    have : pieces D ∅ = ∅ := by
      ext d
      obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
      rw [mem_pieces]
      rcases u with x | q | q <;> simp [IsPieceDart]
    simp [this, regionLevel]
  exact hcongr (funext fun x => by rw [regionLevel_compressedRegions hσ x, hpieces, Nat.zero_max])

/-- A disc that ends on the parallel surface is a compressor. -/
theorem isCompressor_of_exists_disc (hs : P.IsCoorientation s) (hD : D.IsDisc)
    {d : Metric.closedBall (0 : ℂ) 1 → DrawnSpace D} (hd : IsEmbedding d)
    (hr : range d = drawnDisc D hs b)
    (hF : d ⁻¹' parallelSurface D hs b = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    IsCompressor D s b := by
  refine (isCompressor_iff hs).2 fun q₀ hq₀ => ?_
  by_contra hq
  obtain ⟨σ, hσ⟩ := hD.exists_isCoorientation
  have hcol := isCollar_collarFlag hσ
  obtain ⟨hconn, hχ, -⟩ := id hD
  have hfix := D.gluePoint_eq_self hq₀
  obtain ⟨e, he⟩ := exists_homeomorph_closedBall D.isBorderedSurface hconn.flags hχ hfix
  have h0 : (height 0 : ℝ) = 0 := by simp [height]
  -- the disc in the complex
  let o : PatternSurface D → DrawnSpace D := fun u => overSurface hcol (u, 0)
  have ho : IsEmbedding o := (isOpenEmbedding_overSurface hcol).isEmbedding.comp
    (isEmbedding_prodMkLeft 0)
  have hou : ∀ z, ∃ u, o u = d z := fun z => by
    have h1 := (hr.le (mem_range_self z)).1
    rw [nearness_disc_eq hσ] at h1
    have : d z ∈ range (overSurface hcol) := hcol.range_overSurface ▸ zero_lt_one.trans_eq h1.symm
    obtain ⟨⟨u, τ⟩, hu⟩ := this
    rw [← hu, nearness_overSurface] at h1
    have hτ : (height τ : ℝ) = 0 := by linarith
    obtain rfl : τ = 0 := by
      by_contra hne
      have := height_lt_height (τ := 0) (τ' := τ)
      rw [h0, hτ, abs_zero] at this
      exact lt_irrefl _ (this.2 (abs_pos.2 hne))
    exact ⟨u, hu⟩
  choose u hu using hou
  have huc : IsEmbedding u := .of_comp (ho.isInducing.continuous_iff.2 ((funext hu :
    o ∘ u = d) ▸ hd.continuous)) ho.continuous ((funext hu : o ∘ u = d) ▸ hd)
  -- a point in the middle of a side that does not end on the copy of the surface
  let u₀ : PatternSurface D := .point _ q₀ (stdSimplex.vertex 1)
  have hlevel : ∀ c, regionLevel (pieces D (sideLakes s b)) (collarFlag D 2 q₀ c) ≤ 1 := fun c => by
    refine not_lt.1 fun h => ?_
    have h := one_lt_regionLevel.1 h
    have harc : (D.arc q₀).1 ∉ sideLakes s b := by
      rwa [(isPushable_sideLakes hs).mem_iff_of_sameRegion (D.sameRegion_arc q₀)]
    cases c <;> simp [collarFlag, cut_flip, cutFlip, IsPieceDart, hq, harc] at h
  have hu₀ : nearness (seesAlike_pieces (D := D) (isPushable_sideLakes (b := b) hs)).isLevel
      (o u₀) ≤ 0 := by
    have h2 : (height 0 : ℝ) ≤ (stdSimplex.vertex 1 : stdSimplex ℝ (Fin 3)) 2 := by simp [h0]
    show nearness _ (overSurface hcol (.point _ q₀ (stdSimplex.vertex 1), 0)) ≤ 0
    rw [overSurface_point, nearness_point, show storey _ (height 0) = 2 from if_pos h2]
    refine (initialSum_mono _ (hlevel _)).trans_eq ?_
    have : initialSum 1 (raise (stdSimplex.vertex 1) (height 0)) =
        raise (stdSimplex.vertex 1) (height 0) 0 := by simp [initialSum, Finset.sum_filter]
    exact this.trans ((raise_two h2).1.trans (by simp))
  obtain ⟨z₀, hz₀⟩ : o u₀ ∈ range d := by
    rw [hr]
    exact ⟨by rw [nearness_disc_eq hσ, nearness_overSurface, h0, sub_zero], hu₀.trans (by norm_num)⟩
  have hz₀' : ‖(z₀ : ℂ)‖ ≠ 1 := fun h => by
    have : z₀ ∈ d ⁻¹' parallelSurface D hs b := hF.ge h
    rw [mem_preimage, hz₀] at this
    have : _ = (1 : ℝ) / 2 := this
    linarith
  -- it would be inside the disc
  have hG : IsEmbedding fun z => (e (u z) : ℂ) := .comp .subtypeVal (e.isEmbedding.comp huc)
  have hopen := MarkedSurface.IsDisk.isOpen_diff (B := range fun z => (e (u z) : ℂ))
    ⟨_, hG, rfl, rfl⟩
  have hsub := interior_maximal (sdiff_subset.trans (range_subset_iff.2 fun z => (e (u z)).2)) hopen
  rw [interior_closedBall (0 : ℂ) one_ne_zero] at hsub
  have h1 := hsub ⟨mem_range_self z₀, fun ⟨w, hw, e⟩ => hz₀' (hG.injective e ▸ hw)⟩
  have h2 : ‖(e u₀ : ℂ)‖ = 1 := (he u₀).2 ⟨q₀, _, hfix, by simp, rfl⟩
  rw [ho.injective ((hu z₀).trans hz₀), mem_ball_zero_iff, h2] at h1
  exact lt_irrefl _ h1

/-- **Compressors and compressing discs.** A disc in the complement of a two-sided surface is a
compressing disc of the surface parallel to the copy on the side `b` exactly when it is a compressor
on this side and its boundary does not bound a disc in the surface. -/
theorem isCompressingDisc_iff (hs : P.IsCoorientation s) (hD : D.IsDisc) :
    Published5.IsCompressingDisc (parallelSurface D hs b) (drawnDisc D hs b) ↔
      IsCompressor D s b ∧
        ¬ Surface.BoundsDisk (X := parallelSurface D hs b) (Subtype.val ⁻¹' drawnDisc D hs b) := by
  constructor
  · rintro ⟨d, hd, hr, hF, h⟩
    exact ⟨isCompressor_of_exists_disc hs hD hd hr hF, h⟩
  · rintro ⟨h, h'⟩
    obtain ⟨d, hd, hr, hF⟩ := exists_disc_of_isCompressor hs hD h
    exact ⟨d, hd, hr, hF, h'⟩

end Links5
