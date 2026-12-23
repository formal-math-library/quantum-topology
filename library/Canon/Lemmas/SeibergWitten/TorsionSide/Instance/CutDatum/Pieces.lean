/-
The pieces of a cut as the complement of the middle tori, and the collar of all seams.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Region
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Push

/-!
# The pieces of a cut, pushed

For matched data on the pieces of a cut every piece, pushed below its ends and included, is an
open piece of the manifold.  These pieces are apart and fill the complement of the middle tori of
the seams.  Near the middle tori they are read in the collar of the seams, in which the coordinate
across is the push of the coordinate along an end, negated on the second side.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.pushed`: a piece in the manifold.
* `SeibergWitten.TorsionSide.TorusCut.seamRegion`, `SeibergWitten.TorsionSide.TorusCut.seamHeight`:
  the collar of all seams and its coordinate across.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.IsMatched.iUnion_range_pushed`: the complement of the
  middle tori.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.pushed_mem_seamRegion_iff`: the preimage of the
  collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

namespace TorusCut

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} (C : TorusCut M P)
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} (d : ∀ a, (P a).Data (b a))

/-- A piece pushed below its ends, in the manifold. -/
def pushed (a : ι) : C((P a).carrier, M.carrier) :=
  (C.incl a).comp (d a).push

theorem isOpenEmbedding_pushed (a : ι) : Topology.IsOpenEmbedding (C.pushed d a) :=
  (C.isOpenEmbedding_incl a).comp (d a).isOpenEmbedding_push

theorem isLocalDiffeomorph_pushed (a : ι) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (C.pushed d a) :=
  fun x => IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier ((d a).isLocalDiffeomorph_push x)
    (C.isLocalDiffeomorph_incl a ((d a).push x))

/-- It preserves the orientation. -/
theorem preserves_pushed (a : ι) : (P a).orientation.Preserves M.orientation (C.pushed d a) :=
  (C.preserves_incl a).comp (fun x => (d a).preservesAt_push x)
    ((C.isLocalDiffeomorph_incl a).mdifferentiable (by simp))
    ((d a).isLocalDiffeomorph_push.mdifferentiable (by simp))

/-- On homology it is the inclusion of the piece. -/
theorem mapH_pushed (a : ι) :
    TorusManifold.mapH (C.pushed d a) = TorusManifold.mapH (C.incl a) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := (P a).surjective_classMap x
  rw [TorusManifold.mapH_classMap, TorusManifold.mapH_classMap, pushed,
    SingularHomology.integralH1.map_eq_of_homotopic
      (((ContinuousMap.Homotopic.refl (C.incl a)).comp (d a).homotopic_push).symm)]
  rfl

theorem range_pushed (a : ι) : range (C.pushed d a) = C.incl a '' (P a).inner := by
  rw [← (d a).range_push, ← range_comp]
  rfl

/-- **Different pieces are apart.** -/
theorem disjoint_range_pushed :
    Pairwise fun a a' => Disjoint (range (C.pushed d a)) (range (C.pushed d a')) :=
  fun a a' ha => disjoint_left.2 fun x hx hx' => by
    rw [range_pushed] at hx hx'
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', e⟩ := hx'
    exact ha (C.eq_of_incl_eq a a' z hz z' hz' e.symm)

/-- A side of a seam, pushed. -/
theorem pushed_endMap (s : Fin C.numSeams × Bool) (y : Fin 3 → ℝ) :
    C.pushed d (C.side s).1 ((P _).endMap (C.side s).2 ((d _).endCoord (C.side s).2) y) =
      C.sideMap d s (seamLift y) :=
  congrArg (C.incl _) ((d _).push_endMap _ y)

/-- The collar of all seams, of half-width `w`. -/
def seamRegion (w : ℝ) : Set M.carrier :=
  ⋃ k, C.seamCollar d k '' slab w

/-- The coordinate across the seams, zero off their collars of half-width one. -/
def seamHeight (x : M.carrier) : ℝ :=
  ∑ k, collarHeight (C.seamCollar d k) 1 x

/-- The middle tori. -/
def seamMiddle : Set M.carrier :=
  ⋃ k, C.seamCollar d k '' {y | y 2 = 0}

variable {C d} {r : ℝ}

theorem seamMiddle_subset_seamRegion {w : ℝ} (hw : 0 < w) :
    C.seamMiddle d ⊆ C.seamRegion d w :=
  iUnion_mono fun _ => image_mono fun y (hy : y 2 = 0) => by simp [mem_slab, hy, hw]

theorem exists_mem_seamMiddle_iff {x : M.carrier} :
    x ∈ C.seamMiddle d ↔ ∃ k p, p.2 = 0 ∧
      C.incl (C.side (k, false)).1 ((P _).torusEnd (C.side (k, false)).2 p) = x := by
  simp only [seamMiddle, mem_iUnion, mem_image]
  refine exists_congr fun k => ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, e⟩ := sideMap_eq_incl_torusEnd (C := C) (d := d) (k, false) y
    exact ⟨p, hp.trans hy, e.symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, rfl⟩ := TorusManifold.surjective_torusCover p
    refine ⟨((d _).endCoord (C.side (k, false)).2).symm v, ?_, ?_⟩
    · have h := (d _).endCoord_two (C.side (k, false)).2
        (((d _).endCoord (C.side (k, false)).2).symm v)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      show _ = (0 : ℝ)
      rw [← h]
      exact hp
    · simp [seamCollar, sideMap, TorusManifold.endMap, TorusManifold.endCollar]

namespace IsMatched

variable (h : C.IsMatched d r)
include h

omit h in
/-- **The pieces fill the complement of the middle tori.** -/
theorem iUnion_range_pushed : (⋃ a, range (C.pushed d a)) = (C.seamMiddle d)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, range_pushed]
  refine ⟨fun ⟨a, z, hz, hzx⟩ hm => ?_, fun hm => ?_⟩
  · obtain ⟨k, p, hp, hpx⟩ := exists_mem_seamMiddle_iff.1 hm
    exact C.incl_ne_middle a z hz k p hp (hzx.trans hpx.symm)
  · rcases C.cover x with ⟨a, z, hz, rfl⟩ | hk
    · exact ⟨a, z, hz, rfl⟩
    · exact absurd (exists_mem_seamMiddle_iff.2 hk) hm

/-- A point of a collar off the middle is a pushed point of an end. -/
theorem exists_pushed_eq_seamCollar (k : Fin C.numSeams) {y : Fin 3 → ℝ} (hy : y 2 ≠ 0) :
    ∃ (c : Bool) (u : Fin 3 → ℝ), seamPush (u 2) = -|y 2| ∧
      C.pushed d (C.side (k, c)).1
        ((P _).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2) u) =
        C.seamCollar d k y := by
  have key : ∀ (c : Bool) (w : Fin 3 → ℝ), w 2 < 0 → ∃ u : Fin 3 → ℝ, seamLift u = w ∧
      C.pushed d (C.side (k, c)).1
        ((P _).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2) u) =
        C.sideMap d (k, c) w := fun c w hw => by
    obtain ⟨s, hs⟩ := exists_seamPush_eq hw
    have hu : seamLift (Function.update w 2 s) = w := funext fun j => by
      by_cases hj : j = 2
      · subst hj
        simp [hs]
      · simp [seamLift_apply_of_ne _ hj, Function.update_of_ne hj]
    exact ⟨_, hu, (C.pushed_endMap d _ _).trans (by rw [hu])⟩
  rcases hy.lt_or_gt with hy' | hy'
  · obtain ⟨u, hu, e⟩ := key false y hy'
    refine ⟨false, u, ?_, e⟩
    rw [← seamLift_two, hu, abs_of_neg hy', neg_neg]
  · obtain ⟨u, hu, e⟩ := key true (seamFlip y) (by simpa [seamFlip] using hy')
    refine ⟨true, u, ?_, e.trans (h.seamCollar_eq_sideMap_true k y).symm⟩
    rw [← seamLift_two, hu, abs_of_pos hy']
    simp [seamFlip]

/-- A pushed point of an end near its top is in the collar of its seam. -/
theorem pushed_endMap_mem_seamRegion (a : ι) (i : Fin (P a).numEnds) {u : Fin 3 → ℝ} {w : ℝ}
    (hu : -w < seamPush (u 2)) :
    C.pushed d a ((P a).endMap i ((d a).endCoord i) u) ∈ C.seamRegion d w := by
  obtain ⟨⟨k, c⟩, hs⟩ := C.side.surjective ⟨a, i⟩
  have e := C.pushed_endMap d (k, c) u
  have key : ∀ σ : Σ a, Fin (P a).numEnds, C.side (k, c) = σ →
      C.pushed d σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) u) = C.sideMap d (k, c) (seamLift u) :=
    fun σ hσ => by
      subst hσ
      exact e
  rw [key ⟨a, i⟩ hs]
  refine mem_iUnion.2 ⟨k, ?_⟩
  have hlt := seamPush_neg (u 2)
  cases c
  · exact ⟨seamLift u, by rw [mem_slab, seamLift_two, abs_of_neg hlt]; linarith, rfl⟩
  · refine ⟨seamFlip (seamLift u), ?_, ?_⟩
    · rw [mem_slab]
      simp only [seamFlip, seamLift_two, Matrix.cons_val, abs_neg, abs_of_neg hlt]
      linarith
    · rw [h.seamCollar_eq_sideMap_true, seamFlip_seamFlip]

/-- **The preimage of the collar of the seams** in a piece. -/
theorem pushed_mem_seamRegion_iff (a : ι) (z : (P a).carrier) {w : ℝ} :
    C.pushed d a z ∈ C.seamRegion d w ↔
      ∃ i u, -w < seamPush (u 2) ∧ (P a).endMap i ((d a).endCoord i) u = z := by
  refine ⟨fun hz => ?_, ?_⟩
  · obtain ⟨k, y, hy, hyz⟩ := mem_iUnion.1 hz
    have hy0 : y 2 ≠ 0 := fun h0 => by
      have hmem : C.pushed d a z ∈ ⋃ a, range (C.pushed d a) :=
        mem_iUnion.2 ⟨a, mem_range_self z⟩
      rw [iUnion_range_pushed] at hmem
      exact hmem (mem_iUnion.2 ⟨k, y, h0, hyz⟩)
    obtain ⟨c, u, hu, e⟩ := h.exists_pushed_eq_seamCollar k hy0
    obtain rfl : (C.side (k, c)).1 = a := by
      by_contra hne
      exact disjoint_left.1 (C.disjoint_range_pushed d hne) (mem_range_self _)
        ⟨z, (e.trans hyz).symm⟩
    refine ⟨_, u, ?_, (C.isOpenEmbedding_pushed d _).injective (e.trans hyz)⟩
    rw [hu]
    exact neg_lt_neg hy
  · rintro ⟨i, u, hu, rfl⟩
    exact h.pushed_endMap_mem_seamRegion a i hu

omit h in
theorem isOpen_seamRegion (w : ℝ) : IsOpen (C.seamRegion d w) :=
  isOpen_iUnion fun k => (isTorusCollar_seamCollar k w).isOpen_image

/-- **The coordinate across on a collar.** -/
theorem seamHeight_seamCollar (k : Fin C.numSeams) {y : Fin 3 → ℝ} (hy : y ∈ slab 1) :
    C.seamHeight d (C.seamCollar d k y) = y 2 := by
  rw [seamHeight, Finset.sum_eq_single k]
  · exact (isTorusCollar_seamCollar k 1).collarHeight_apply hy
  · intro l _ hl
    exact collarExtend_of_notMem _ _ fun ⟨z, _, hz⟩ =>
      hl (h.eq_of_seamCollar_eq hz)
  · exact fun hk => absurd (Finset.mem_univ k) hk

/-- The coordinate across is smooth on the collar. -/
theorem contMDiffOn_seamHeight : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (C.seamHeight d) (C.seamRegion d 1) := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 :=
    isTorusCollar_seamCollar k 1
  refine ((hΦ.contMDiffOn_collarHeight.contMDiffAt
    (hΦ.isOpen_image.mem_nhds hk)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hΦ.isOpen_image.mem_nhds hk] with z hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [h.seamHeight_seamCollar k hy, hΦ.collarHeight_apply hy]

/-- The middle part of the collar is closed. -/
theorem isClosed_seamRegion_inter {c : ℝ} (hc : c < 1) :
    IsClosed (C.seamRegion d 1 ∩ C.seamHeight d ⁻¹' Icc (-c) c) := by
  have e : C.seamRegion d 1 ∩ C.seamHeight d ⁻¹' Icc (-c) c =
      ⋃ k, C.seamCollar d k '' {y | |y 2| ≤ c} := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
      rw [mem_preimage, h.seamHeight_seamCollar k hy] at hx'
      exact mem_iUnion.2 ⟨k, y, abs_le.2 hx', rfl⟩
    · intro hx
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
      have hy' : y ∈ slab 1 := (show |y 2| ≤ c from hy).trans_lt hc
      exact ⟨mem_iUnion.2 ⟨k, mem_image_of_mem _ hy'⟩, by
        rw [mem_preimage, h.seamHeight_seamCollar k hy']
        exact abs_le.1 hy⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun k => (isTorusCollar_seamCollar k 1).isClosed_core hc

/-- A point is a pushed point unless it is on a middle torus. -/
theorem mem_seamMiddle_iff {x : M.carrier} :
    x ∈ C.seamMiddle d ↔ x ∈ C.seamRegion d 1 ∧ C.seamHeight d x = 0 := by
  constructor
  · intro hx
    refine ⟨seamMiddle_subset_seamRegion one_pos hx, ?_⟩
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
    rw [h.seamHeight_seamCollar k (by simp [mem_slab, show y 2 = 0 from hy])]
    exact hy
  · rintro ⟨hx, h0⟩
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
    rw [h.seamHeight_seamCollar k hy] at h0
    exact mem_iUnion.2 ⟨k, y, h0, rfl⟩

end IsMatched

end TorusCut

end SeibergWitten.TorsionSide

end
