import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcsPlace
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.RingPictures
import Canon.Other.Proofs.Lemmas.Topology.ConnectedPartition

/-!
# The arcs of the blocks in their places

The arcs of the blocks, turned and moved to their places, continue the legs at both ends. With
the legs, the arches and the meridians, and in the directions of the word, they are what a link
that is the picture of the rings runs along.

## Main definitions

* `Canon.ChainMail.placedArc`: an arc of a block in its place;
* `Canon.ChainMail.pictureRings`: the picture of all rings;
* `Canon.ChainMail.arcForward`: the directions of the six arcs of a block;
* `Canon.ChainMail.IsPictureLink`: a link that is the picture of the rings, so directed.

## Main results

* `Canon.ChainMail.placedArc_left`, `Canon.ChainMail.placedArc_right`: the straight ends;
* `Canon.ChainMail.IsPictureLink.exists_comp`: its components are the pictures of the rings.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

/-- Whether an arc of a block runs from its left to its right end. -/
def arcForward (positive : Bool) (n : Fin 6) : Bool :=
  ![false, !positive, true, true, true, true] n

/-- An arc runs up the legs at its ends as the sides put out there say. -/
theorem arcForward_ends (b : Bool) (n : Fin 6) :
    strandForward (faceSide b (blockFace b (blockArcEnds n).1.1)) (blockArcEnds n).1.2 =
        (!arcForward b n) ∧
      strandForward (faceSide b (blockFace b (blockArcEnds n).2.1)) (blockArcEnds n).2.2 =
        arcForward b n := by
  revert n
  cases b <;> decide

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The `n`-th arc of the block of a tetrahedron, turned and moved to its place. -/
def placedArc (t : T.Simplex 3) (n : Fin 6) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn (coreArc (isPositive T t) n τ)

/-- The picture of all rings. -/
def pictureRings : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ c, pictureMap T '' {x | x.1 ∈ ring T c}

/-- A link that is the picture of the rings and runs in the directions of the word. -/
structure IsPictureLink (L : Link) : Prop where
  image_eq : L.image = pictureRings T
  runsAlong_leg : ∀ (x : T.Simplex 2 × Bool) (m : Fin 3),
    L.RunsAlong (legStrand strandDisc (blockRow T) (capRow T) x m)
        (legInterval (blockRow T) (capRow T) x m)
      (strandForward x.2 m)
  runsAlong_arch : ∀ (c : T.Simplex 2) (m : Fin 3),
    L.RunsAlong (archStrand strandDisc (capRow T) (c, true) m) (Ioo (-(3 / 2)) (3 / 2))
        (strandForward true m)
  runsAlong_meridian : ∀ c : T.Simplex 2,
    L.RunsAlong (pairMeridian (capRow T) ((capRow T).idxOf (c, true))) univ false
  runsAlong_placedArc : ∀ (t : T.Simplex 3) (n : Fin 6),
    L.RunsAlong (placedArc T t n) (Ioo (3 / 16) (13 / 16)) (arcForward (isPositive T t) n)

variable {T}

theorem contDiff_placedArc (t : T.Simplex 3) (n : Fin 6) : ContDiff ℝ ∞ (placedArc T t n) :=
  contDiff_const.add (contDiff_upturn.comp (contDiff_coreArc _ n))

theorem deriv_placedArc_ne_zero (t : T.Simplex 3) (n : Fin 6) (τ : ℝ) :
    deriv (placedArc T t n) τ ≠ 0 := by
  intro e
  have hd := ((contDiff_placedArc t n).differentiable (by simp) τ).hasDerivAt
  rw [e] at hd
  have h0 := hd.sub_const (!₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0])
  have h1 := ((contDiff_upturnSymm.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ h0
  rw [map_zero] at h1
  have h : deriv (coreArc (isPositive T t) n) τ = 0 := (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => by simp [placedArc, upturnSymm_upturn])).deriv
  rcases coreArc_shadow_ne_zero (isPositive T t) n τ with h' | h' <;> simp [h] at h'

/-- A point beyond one on the axis of a hole is moved to the leg of the side put out there. -/
theorem translate_upturn_leg (t : T.Simplex 3) (k : Fin 4) (m : Fin 3) {s : ℝ} (h₁ : 1 ≤ s)
    (h₂ : s ≤ 3) :
    !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] +
        upturn (axisPoint k s (strandDisc m).1 (strandDisc m).2) =
      legStrand strandDisc (blockRow T) (capRow T) (holeSide T t k) m
          (legHeight k s (strandDisc m).1) := by
  obtain ⟨em, eh⟩ := blockMiddle_leg (idxOf_holeSide (T := T)) t k
  have hu := (abs_strandDisc_le m).1
  have hl : legHeight k s (strandDisc m).1 ≤ 17 := by
    obtain ⟨u0, u1⟩ := abs_le.1 hu
    fin_cases k <;> simp [legHeight] <;> linarith
  have := translate_upturn_axisPoint (L' := capRow T) (holeSide T t k) (s := s)
    (u := (strandDisc m).1) (by linarith) (by rwa [eh]) (strandDisc m).2
  rwa [em, eh] at this

/-- Between one and two along the axis of a hole a point is moved into the interval of the leg. -/
theorem legHeight_mem_legInterval (t : T.Simplex 3) (k : Fin 4) (m : Fin 3) {s : ℝ}
    (h₁ : 1 < s) (h₂ : s ≤ 2) :
    legHeight k s (strandDisc m).1 ∈ legInterval (blockRow T) (capRow T) (holeSide T t k) m := by
  rw [legInterval, (blockMiddle_leg (idxOf_holeSide (T := T)) t k).2]
  have := abs_le.1 (abs_strandDisc_le m).1
  have hr := (archRadius_mem ((capRow T).idxOf (holeSide T t k)) (abs_strandDisc_fst_le m)).2
  generalize archRadius _ _ = r at hr ⊢
  have := twentyFive_le_stepStart (capRow T).length
  constructor <;> fin_cases k <;> simp [legHeight, archHeight] <;> linarith

/-- The start of an arc in its place is on the leg at its left end. -/
theorem placedArc_left (t : T.Simplex 3) (n : Fin 6) {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1 / 4) :
    placedArc T t n τ =
      legStrand strandDisc (blockRow T) (capRow T) (holeSide T t (blockArcEnds n).1.1)
          (blockArcEnds n).1.2
        (legHeight (blockArcEnds n).1.1 (2 - 4 * τ) (strandDisc (blockArcEnds n).1.2).1) := by
  rw [placedArc, coreArc_start _ _ h₁]
  exact translate_upturn_leg t _ _ (by linarith) (by linarith)

/-- The end of an arc in its place is on the leg at its right end. -/
theorem placedArc_right (t : T.Simplex 3) (n : Fin 6) {τ : ℝ} (h₀ : 3 / 4 ≤ τ) (h₁ : τ ≤ 1) :
    placedArc T t n τ =
      legStrand strandDisc (blockRow T) (capRow T) (holeSide T t (blockArcEnds n).2.1)
          (blockArcEnds n).2.2
        (legHeight (blockArcEnds n).2.1 (4 * τ - 2) (strandDisc (blockArcEnds n).2.2).1) := by
  rw [placedArc, coreArc_finish _ _ h₀]
  exact translate_upturn_leg t _ _ (by linarith) (by linarith)

theorem blockRing_subset_lowWeights [Nontrivial V] (t : T.Simplex 3) {i j : Fin 4} (h : i < j)
    {w : Fin 4 → ℝ} (hw : w ∈ blockRing i j) : w ∈ lowWeights (2 / 3) := by
  obtain ⟨x, ht, rfl⟩ := exists_tetWeights_eq t hw.1
  exact tetWeights_mem ht
    (lowSet_mono (by norm_num) (edgeRing_subset_levelSet _ ((mem_blockRing_iff ht h).1 hw)).1)

variable [Nontrivial V]

/-- **The components are the pictures of the rings.** -/
theorem IsPictureLink.exists_comp {L : Link} (hL : IsPictureLink T L) :
    ∃ comp : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin L.numComponents,
      ∀ c, range (L.curve (comp c)) = pictureMap T '' {x | x.1 ∈ ring T c} := by
  refine exists_equiv_of_iUnion_eq (fun c => (isConnected_pictureMap_ring c).1)
    (fun i => isConnected_range (L.smooth i).continuous)
    (fun c => (isConnected_pictureMap_ring c).2) (fun i => (L.isCompact_range_curve i).isClosed)
    (fun c c' hne => disjoint_image_of_injective pictureMap_injective
      (disjoint_left.2 fun x hx hx' => disjoint_left.1 (disjoint_ring hne) hx hx'))
    (fun i j hne => disjoint_left.2 fun p ⟨s, hs⟩ ⟨t, ht⟩ =>
      hne (L.eq_imp i j s t (hs.trans ht.symm)).1) hL.image_eq.symm

end Canon.ChainMail

end
