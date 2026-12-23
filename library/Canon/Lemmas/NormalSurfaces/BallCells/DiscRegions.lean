/-
The regions of a state in the round model of a face.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.BoundaryParts
import Mathlib.Analysis.Convex.Topology

/-!
# The regions of a state in the disc

In the round model of a face the regions of a state and of its other side are convex bodies which
tile the disc.  Regions of one side are disjoint, regions of the two sides meet in chords, and the
inside of a region meets no region of the other side.

* `NormalSurfaces.State.discRegion`: the region of a point in the disc.
* `NormalSurfaces.State.exists_chord_discRegion`: regions of the two sides meet in chords.
* `NormalSurfaces.State.disjoint_interior_discRegion`: an inside avoids the other side.
* `NormalSurfaces.State.exists_subset_discRegion`: a connected set in a side lies in one region.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric NormalSurface
open scoped Topology

namespace NormalSurfaces

namespace ChordHull

/-- A point with a positive side. -/
theorem exists_side_ne_zero {a b : E₂} (hab : a ≠ b) : ∃ v : E₂, 0 < side a b v := by
  refine ⟨a + !₂[-(b 1 - a 1), b 0 - a 0], ?_⟩
  have h : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hab (PiLp.ext fun i => ?_)
    fin_cases i
    · show a 0 = b 0; linarith [hc.1]
    · show a 1 = b 1; linarith [hc.2]
  have e : side a b (a + !₂[-(b 1 - a 1), b 0 - a 0]) = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    simp [side]
    ring
  rw [e]
  rcases h with h | h <;> positivity

/-- The inside of a part of a closed half plane is in the open half plane. -/
theorem side_pos_of_mem_interior {a b : E₂} (hab : a ≠ b) {C : Set E₂}
    (hC : ∀ x ∈ C, 0 ≤ side a b x) {x : E₂} (hx : x ∈ interior C) : 0 < side a b x := by
  refine (hC x (interior_subset hx)).lt_of_ne fun h0 => ?_
  obtain ⟨v, hv⟩ := exists_side_ne_zero hab
  have hc : Continuous fun r : ℝ => AffineMap.lineMap x v r := AffineMap.lineMap_continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hc.isOpen_preimage _ isOpen_interior) 0
    (by simpa using hx)
  have hmem := hC _ (interior_subset (hball (show -(ε / 2) ∈ ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]; linarith)))
  rw [side_lineMap, ← h0] at hmem
  nlinarith

end ChordHull

open ChordHull

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} (Q : State g N)

/-- The region of a point in the round model of a face. -/
noncomputable def discRegion (f : τ × Fin 4) (p : Point N) : Set E₂ :=
  faceCoord f.2 '' Q.faceRegion f p

variable {Q} {f : τ × Fin 4} {p q r : Point N}

/-- A region of the disc is convex. -/
theorem convex_discRegion (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    Convex ℝ (Q.discRegion f p) := by
  rw [discRegion, image_faceRegion]
  exact convex_convexHull ℝ _

/-- A region of the disc is compact. -/
theorem isCompact_discRegion (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    IsCompact (Q.discRegion f p) :=
  (Q.isClosed_faceRegion f p).isCompact.image_of_continuousOn
    ((continuous_faceCoord f.2).mono (Q.faceRegion_subset f p))

/-- A region is in the disc. -/
theorem discRegion_subset (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    Q.discRegion f p ⊆ closedBall 0 1 :=
  (image_mono (Q.faceRegion_subset f p)).trans (image_faceCoord f.2).subset

/-- A point with a region in the disc is a coloured point of the face. -/
theorem rel_self_of_mem_discRegion {z : E₂} (hz : z ∈ Q.discRegion f p) : Q.rel f p p := by
  obtain ⟨x, hx, -⟩ := hz
  exact rel_self_of_mem_faceRegion hx

/-- Points of one region have one region in the disc. -/
theorem discRegion_congr (h : Q.rel f p q) : Q.discRegion f p = Q.discRegion f q := by
  rw [discRegion, discRegion, faceRegion_congr h]

/-- A larger state has larger regions in the disc. -/
theorem discRegion_mono {Q' : State g N} (h : Q ≤ Q') (f : τ × Fin 4) (p : Point N) :
    Q.discRegion f p ⊆ Q'.discRegion f p :=
  image_mono (faceRegion_mono h f p)

/-- Different regions are disjoint in the disc. -/
theorem disjoint_discRegion (h : ¬ Q.rel f p q) :
    Disjoint (Q.discRegion f p) (Q.discRegion f q) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have := injOn_faceCoord f.2 (Q.faceRegion_subset f q hy) (Q.faceRegion_subset f p hx) e
  exact disjoint_left.1 (disjoint_faceRegion h) hx (this ▸ hy)

/-- Regions that meet are one. -/
theorem rel_of_mem_discRegion {z : E₂} (hp : z ∈ Q.discRegion f p) (hq : z ∈ Q.discRegion f q) :
    Q.rel f p q :=
  by_contra fun h => disjoint_left.1 (disjoint_discRegion h) hp hq

/-- The regions of both sides cover the disc. -/
theorem exists_mem_discRegion (Q : State g N) (f : τ × Fin 4) {z : E₂}
    (hz : z ∈ closedBall (0 : E₂) 1) :
    (∃ q, z ∈ Q.discRegion f q) ∨ ∃ r, z ∈ Q.dual.discRegion f r := by
  obtain ⟨x, hx, rfl⟩ := (image_faceCoord f.2).superset hz
  exact (Q.exists_mem_faceRegion f hx).imp (fun ⟨q, h⟩ => ⟨q, mem_image_of_mem _ h⟩)
    fun ⟨q, h⟩ => ⟨q, mem_image_of_mem _ h⟩

/-- A region of a coloured point has an inside. -/
theorem interior_discRegion_nonempty (hp : Q.rel f p p) :
    (interior (Q.discRegion f p)).Nonempty := by
  rw [discRegion, image_faceRegion]
  exact (isRimLoop_faceCoord N f.2).interior_hull_nonempty (by omega)
    ⟨_, mem_image_of_mem _ hp⟩

/-- A region is the closure of its inside. -/
theorem discRegion_subset_closure_interior (hp : Q.rel f p p) :
    Q.discRegion f p ⊆ closure (interior (Q.discRegion f p)) := by
  rw [(Q.convex_discRegion f p).closure_interior_eq_closure_of_nonempty_interior
    (interior_discRegion_nonempty hp)]
  exact subset_closure

/-- A region of a coloured point has points off each line. -/
theorem exists_side_pos_discRegion (hp : Q.rel f p p) {a b : E₂} (hab : a ≠ b)
    (h : ∀ x ∈ Q.discRegion f p, 0 ≤ side a b x) : ∃ x ∈ Q.discRegion f p, 0 < side a b x :=
  let ⟨x, hx⟩ := interior_discRegion_nonempty hp
  ⟨x, interior_subset hx, side_pos_of_mem_interior hab h hx⟩

/-- **Regions of the two sides meet in a chord**, which bounds both. -/
theorem exists_chord_discRegion
    (hne : (Q.discRegion f p ∩ Q.dual.discRegion f r).Nonempty) :
    ∃ a b, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a ≠ b ∧ (∀ x ∈ Q.discRegion f p, 0 ≤ side a b x) ∧
      (∀ x ∈ Q.dual.discRegion f r, side a b x ≤ 0) ∧
      Q.discRegion f p ∩ Q.dual.discRegion f r = segment ℝ a b := by
  obtain ⟨z, hzp, hzr⟩ := hne
  have hp := rel_self_of_mem_discRegion hzp
  obtain ⟨hr, -, hrX, -, -⟩ := rel_self_of_mem_discRegion hzr
  have hγ := isRimLoop_faceCoord N f.2
  rw [discRegion, discRegion, image_faceRegion, image_faceRegion,
    key_image_rel Q f p (Q.rel_mem' hp).1, key_image_dualRel Q f hr hrX] at *
  obtain ⟨a, b, hab, ha, hb, -, -, hpos, hneg, heq⟩ := hγ.hull_inter_dual
    (Q.isChordSystem f) (by omega) (x := p.key f.2) ⟨p, p, hp, rfl, rfl⟩ (Point.key_lt hr)
    (fun ⟨s, hs, e, hY⟩ => hrX (Point.key_injective hs hr e ▸ hY)) ⟨_, hzp, hzr⟩
  exact ⟨a, b, mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ ha),
    mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ hb), hab,
    fun x hx => convexHull_min hpos (convex_nonneg a b) hx,
    fun x hx => convexHull_min hneg (convex_nonpos a b) hx, heq⟩

/-- **The inside of a region meets no region of the other side.** -/
theorem disjoint_interior_discRegion (Q : State g N) (f : τ × Fin 4) (p r : Point N) :
    Disjoint (interior (Q.discRegion f p)) (Q.dual.discRegion f r) := by
  rw [disjoint_left]
  intro z hz hzr
  obtain ⟨a, b, -, -, hab, hpos, hneg, -⟩ :=
    exists_chord_discRegion ⟨z, interior_subset hz, hzr⟩
  exact (side_pos_of_mem_interior hab hpos hz).not_ge (hneg z hzr)

/-- The inside of a region of the other side meets no region. -/
theorem disjoint_interior_dual_discRegion (Q : State g N) (f : τ × Fin 4) (p r : Point N) :
    Disjoint (interior (Q.dual.discRegion f r)) (Q.discRegion f p) := by
  have := Q.dual.disjoint_interior_discRegion f r p
  rwa [Q.dual_dual] at this

/-- **A connected set covered by a side lies in one of its regions.** -/
theorem exists_subset_discRegion {S : Set E₂} (hS : IsPreconnected S) (hne : S.Nonempty)
    (h : ∀ z ∈ S, ∃ q, z ∈ Q.discRegion f q) : ∃ q, S ⊆ Q.discRegion f q := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨q₀, hq₀⟩ := h z₀ hz₀
  refine ⟨q₀, ?_⟩
  set v := ⋃ q ∈ {q | ¬ Q.rel f q₀ q}, Q.discRegion f q
  have hcov : S ⊆ Q.discRegion f q₀ ∪ v := fun z hz => by
    obtain ⟨q, hq⟩ := h z hz
    by_cases hr : Q.rel f q₀ q
    · exact .inl (discRegion_congr hr ▸ hq)
    · exact .inr (mem_biUnion hr hq)
  have hdis : S ∩ (Q.discRegion f q₀ ∩ v) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun z ⟨_, hz, hzv⟩ => by
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hzv
      exact hq (rel_of_mem_discRegion hz hzq)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS _ v
    (Q.isCompact_discRegion f q₀).isClosed
    ((toFinite _).isClosed_biUnion fun q _ => (Q.isCompact_discRegion f q).isClosed)
    hcov hdis).resolve_right fun h' => ?_
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (h' hz₀)
  exact hq (rel_of_mem_discRegion hq₀ hzq)

/-- A side in a face, seen in the disc, consists of its regions. -/
theorem image_faceCoord_faceSides (Q : State g N) (f : τ × Fin 4) (c : Bool) :
    faceCoord f.2 '' (Q.faceSides f.1 c ∩ faceSet f.2) =
      ⋃ q, (bif c then Q else Q.dual).discRegion f q := by
  rw [faceSides_inter_faceSet, image_iUnion]
  rfl

end State

end NormalSurfaces
