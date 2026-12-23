/-
The regions about a band in the round model of its face.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.BandQuad
import Canon.Lemmas.NormalSurfaces.BallCells.DiscRegions
import Canon.Lemmas.NormalSurfaces.Pattern.Band

/-!
# The chords of a band

When two regions of a face become one, exactly one region of the other side lies between them,
and it splits into the two pieces beyond the lines that join the ends of its chords with them.

* `NormalSurfaces.State.IsBandAt.exists_dual_meeting`: the region between.
* `NormalSurfaces.State.IsBandAt.exists_isBandQuad`: the chords of a band and the regions after it.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric NormalSurface
open scoped Topology

namespace NormalSurfaces

open ChordHull

namespace ChordHull

/-- A point beyond a chord is on the side of a second chord on which a point beyond the first
chord is, when the second chord touches the first in an end only. -/
theorem side_nonneg_of_beyond {u v a b c x : E₂} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hx : ‖x‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hxab : 0 ≤ side a b x) (hcab : 0 ≤ side a b c)
    (huab : side a b u ≤ 0) (hvab : side a b v ≤ 0) (hne : side a b u < 0 ∨ side a b v < 0)
    (hcp : 0 < side u v c) : 0 ≤ side u v x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz, hz0⟩ := (convex_segment x c).isPreconnected.intermediate_value
    (left_mem_segment ℝ x c) (right_mem_segment ℝ x c) (continuous_side u v).continuousOn
    (show (0 : ℝ) ∈ Icc (side u v x) (side u v c) from ⟨hlt.le, hcp.le⟩)
  have hzx : x ≠ z := fun e => by rw [e, hz0] at hlt; exact lt_irrefl _ hlt
  have hzc : c ≠ z := fun e => by rw [e, hz0] at hcp; exact lt_irrefl _ hcp
  have hxc : x ≠ c := fun e => by rw [← e] at hcp; linarith
  have hin : z ∈ ball (0 : E₂) 1 := openSegment_subset_ball_of_ne (z := (0 : E₂)) (r := 1)
    (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hc) hxc
    (mem_openSegment_of_ne_left_right hzx hzc hz)
  have hzab : 0 ≤ side a b z := (convex_nonneg a b).segment_subset hxab hcab hz
  rw [mem_ball_zero_iff] at hin
  have hzs := mem_segment_of_side_eq_zero hu hv huv hin.le hz0
  rw [segment_eq_image_lineMap] at hzs
  obtain ⟨r, hr, rfl⟩ := hzs
  rw [side_lineMap] at hzab
  rcases hne with h | h
  · obtain rfl : r = 1 := by nlinarith [hr.1, hr.2]
    rw [AffineMap.lineMap_apply_one, hv] at hin
    exact lt_irrefl _ hin
  · obtain rfl : r = 0 := by nlinarith [hr.1, hr.2]
    rw [AffineMap.lineMap_apply_zero, hu] at hin
    exact lt_irrefl _ hin

end ChordHull

namespace IsBandQuad

variable {A D B : Set E₂} {a₁ a₂ b₁ b₂ : E₂} (h : IsBandQuad A D B a₁ a₂ b₁ b₂)
include h

/-- The line between the inner ends has the outer regions on one side. -/
theorem outer_nonneg {x : E₂} (hx : x ∈ A ∪ B) : 0 ≤ side b₁ a₂ x := by
  obtain ⟨s1, -, -, s4⟩ := h.signs
  have hne : b₁ ≠ a₂ := fun e => by rw [e, side_right] at s1; exact lt_irrefl _ s1
  rcases hx with hx | hx
  · refine side_nonneg_of_beyond (a := a₁) (b := a₂) (c := a₁) h.norm_right.1 h.norm_left.2 hne
      (mem_closedBall_zero_iff.1 (h.subset (.inl (.inl hx)))) h.norm_left.1.le
      (h.beside_left x hx).1 (side_left _ _).ge s1.le (side_right _ _).le (.inl s1) ?_
    rw [side_rotate b₁ a₂ a₁, side_swap a₁ a₂ b₁]
    linarith
  · refine side_nonneg_of_beyond (a := b₁) (b := b₂) (c := b₂) h.norm_right.1 h.norm_left.2 hne
      (mem_closedBall_zero_iff.1 (h.subset (.inr hx))) h.norm_right.2.le
      (h.beside_right x hx).2 (side_right _ _).ge (side_left _ _).le s4.le (.inr s4) ?_
    rw [side_rotate b₁ a₂ b₂, side_rotate a₂ b₂ b₁, side_swap b₁ b₂ a₂]
    linarith

/-- What is between the two lines is the hull of the outer regions. -/
theorem convexHull_union_eq : convexHull ℝ (A ∪ B) =
    (A ∪ D ∪ B) ∩ {x | 0 ≤ side b₁ a₂ x ∧ 0 ≤ side a₁ b₂ x} := by
  refine Subset.antisymm (convexHull_min (fun x hx => ⟨?_, h.outer_nonneg hx,
    h.symm.outer_nonneg (union_comm A B ▸ hx)⟩)
    (h.convex_union.inter ((convex_nonneg _ _).inter (convex_nonneg _ _)))) ?_
  · exact hx.elim (fun h' => .inl (.inl h')) .inr
  rintro x ⟨(hA | hD) | hB, h1, h2⟩
  · exact subset_convexHull ℝ _ (.inl hA)
  · obtain ⟨s1, s2, s3, s4⟩ := h.signs
    obtain ⟨hx1, hx2⟩ := h.beside_mid x hD
    refine convexHull_mono ?_ (mem_convexHull_quad (a := a₂) (b := a₁) (c := b₂) (d := b₁)
      (by rw [side_swap]; linarith) (by rw [side_swap]; linarith)
      (by rw [side_swap]; linarith) h2 (by rw [side_swap]; linarith) h1)
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨.inl h.mem_left.2.1, .inl h.mem_left.1.1, .inr h.mem_right.2.2, .inr h.mem_right.1.2⟩
  · exact subset_convexHull ℝ _ (.inr hB)

/-- Beyond the line between the inner ends there is the middle region only. -/
theorem inter_first : (A ∪ D ∪ B) ∩ {x | side b₁ a₂ x ≤ 0} = D ∩ {x | side b₁ a₂ x ≤ 0} := by
  refine Subset.antisymm ?_ fun x hx => ⟨.inl (.inr hx.1), hx.2⟩
  rintro x ⟨hU, hle⟩
  refine ⟨?_, hle⟩
  obtain ⟨s1, -, -, -⟩ := h.signs
  have hne : b₁ ≠ a₂ := fun e => by rw [e, side_right] at s1; exact lt_irrefl _ s1
  rcases hU with (hA | hD) | hB
  · exact h.convex_mid.segment_subset h.mem_right.1.1 h.mem_left.2.2
      (mem_segment_of_side_eq_zero h.norm_right.1 h.norm_left.2 hne
        (mem_closedBall_zero_iff.1 (h.subset (.inl (.inl hA))))
        (le_antisymm hle (h.outer_nonneg (.inl hA))))
  · exact hD
  · exact h.convex_mid.segment_subset h.mem_right.1.1 h.mem_left.2.2
      (mem_segment_of_side_eq_zero h.norm_right.1 h.norm_left.2 hne
        (mem_closedBall_zero_iff.1 (h.subset (.inr hB)))
        (le_antisymm hle (h.outer_nonneg (.inr hB))))

end IsBandQuad

/-- The middle region reaches beyond the line between the inner ends, when its rim does not stop
at an end of a chord. -/
theorem exists_beyond_of_rim {D : Set E₂} {a₁ a₂ b₁ : E₂} (ha₁ : ‖a₁‖ = 1) (ha₂ : ‖a₂‖ = 1)
    (hb₁ : ‖b₁‖ = 1) (ha : a₁ ≠ a₂) (hD : ∀ x ∈ D, side a₁ a₂ x ≤ 0)
    (hb : side a₁ a₂ b₁ < 0) (hrim : a₂ ∈ closure ((D ∩ sphere 0 1) \ {a₂})) :
    ∃ x ∈ D, side b₁ a₂ x < 0 := by
  have hpos : 0 < side b₁ a₂ a₁ := by
    rw [side_rotate b₁ a₂ a₁, side_swap a₁ a₂ b₁]
    linarith
  obtain ⟨u, hu, ⟨huD, hus⟩, hua⟩ := mem_closure_iff.1 hrim {x | 0 < side a₁ b₁ x}
    (isOpen_lt continuous_const (continuous_side _ _)) (show 0 < side a₁ b₁ a₂ by
      rw [side_rotate a₁ b₁ a₂]; exact hpos)
  have hu1 := mem_sphere_zero_iff_norm.1 hus
  refine ⟨u, huD, ?_⟩
  by_contra hge
  push Not at hge
  have hlt : side a₁ a₂ u < 0 := (hD u huD).lt_of_ne fun h0 => by
    rcases eq_or_eq_of_mem_segment ha₁ ha₂ (mem_segment_of_side_eq_zero ha₁ ha₂ ha hu1.le h0) hu1
      with rfl | rfl
    · rw [mem_ofPred_eq, side_left] at hu; exact lt_irrefl _ hu
    · exact hua rfl
  have hmem := (convexHull_inter_sphere (U := ({b₁, a₂, a₁} : Set E₂))
    (by simp [insert_subset_iff, ha₁, ha₂, hb₁])).subset
    ⟨mem_convexHull_triangle hpos (by rw [side_swap]; linarith)
      (show 0 < side a₁ b₁ u from hu).le hge, hus⟩
  rcases hmem with rfl | rfl | rfl
  · rw [mem_ofPred_eq, side_right] at hu; exact lt_irrefl _ hu
  · exact hua rfl
  · rw [mem_ofPred_eq, side_left] at hu; exact lt_irrefl _ hu

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q Q' : State g N} {f : τ × Fin 4}
  {p r x₀ : Point N}

/-- The rim of a region does not stop. -/
theorem mem_closure_rim {q : Point N} {e : E₂} (he : e ∈ Q.discRegion f q)
    (he1 : ‖e‖ = 1) : e ∈ closure ((Q.discRegion f q ∩ sphere 0 1) \ {e}) := by
  have hγ := isRimLoop_faceCoord N f.2
  rw [discRegion, image_faceRegion] at *
  rw [hγ.hull_inter_sphere]
  obtain ⟨k, hk, hek⟩ := mem_iUnion₂.1
    ((hγ.hull_inter_sphere _).subset ⟨he, mem_sphere_zero_iff_norm.2 he1⟩)
  obtain ⟨s, hs, rfl⟩ := hek
  set I := Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  have hM : (2 : ℝ) ≤ ((3 * (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 3 * (N + 1) by omega)
  have hcl : s ∈ closure (I \ {s}) := by
    rcases hs.1.eq_or_lt with e | e
    · refine closure_mono (show Ioc s ((k : ℝ) + 1 / 2) ⊆ I \ {s} from
        fun t ht => ⟨⟨by linarith [ht.1], ht.2⟩, ht.1.ne'⟩) ?_
      rw [closure_Ioc (by linarith)]
      exact ⟨le_rfl, hs.2⟩
    · refine closure_mono (show Ico ((k : ℝ) - 1 / 2) s ⊆ I \ {s} from
        fun t ht => ⟨⟨ht.1, by linarith [hs.2, ht.2]⟩, ht.2.ne⟩) ?_
      rw [closure_Ico e.ne]
      exact ⟨hs.1, le_rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hγ.continuous
    (mem_image_of_mem _ hcl))
  rintro _ ⟨t, ⟨ht, hts⟩, rfl⟩
  refine ⟨mem_biUnion hk (mem_image_of_mem _ ht), fun e => hts ?_⟩
  exact hγ.eq_of_apply_eq e (abs_lt.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩)

namespace IsBandAt

variable (h : IsBandAt Q Q' f p r)
include h

/-- A region after the band is one of the first two or an old one. -/
theorem rel_iff_of_not {q s : Point N} (hp : ¬ Q.rel f q p) (hr : ¬ Q.rel f q r) :
    Q'.rel f q s ↔ Q.rel f q s := by
  rw [h.rel_iff]
  tauto

/-- The other regions are unchanged. -/
theorem discRegion_of_not {q : Point N} (hp : ¬ Q.rel f q p) (hr : ¬ Q.rel f q r) :
    Q'.discRegion f q = Q.discRegion f q := by
  rw [discRegion, discRegion, image_faceRegion, image_faceRegion,
    show {s | Q'.rel f q s} = {s | Q.rel f q s} from Set.ext fun s => h.rel_iff_of_not hp hr]

/-- The points of the two regions are one region. -/
theorem rel_join : Q'.rel f p r :=
  (h.rel_iff p r).2 (.inr (.inl ⟨h.rel_left, h.rel_right⟩))

/-- The new region is the hull of the two old ones. -/
theorem discRegion_join :
    Q'.discRegion f p = convexHull ℝ (Q.discRegion f p ∪ Q.discRegion f r) := by
  refine Subset.antisymm ?_ (convexHull_min (union_subset (discRegion_mono h.le f p) ?_)
    (Q'.convex_discRegion f p))
  · rw [discRegion, discRegion, discRegion, image_faceRegion, image_faceRegion, image_faceRegion]
    refine convexHull_min (iUnion₂_subset ?_) (convex_convexHull ℝ _)
    rintro _ ⟨s, hs, rfl⟩
    intro z hz
    refine subset_convexHull ℝ _ ?_
    rcases (h.rel_iff p s).1 hs with h' | ⟨-, h'⟩ | ⟨h', -⟩
    · exact .inl (subset_convexHull ℝ _ (mem_biUnion (mem_image_of_mem _ h') hz))
    · exact .inr (subset_convexHull ℝ _ (mem_biUnion (mem_image_of_mem _ h') hz))
    · exact absurd h' h.not_rel
  · rw [discRegion_congr h.rel_join]
    exact discRegion_mono h.le f r

/-- A region of the other classes avoids the new region. -/
theorem disjoint_join {q : Point N} (hp : ¬ Q.rel f q p) (hr : ¬ Q.rel f q r) :
    Disjoint (Q.discRegion f q) (Q'.discRegion f p) := by
  rw [← h.discRegion_of_not hp hr]
  refine disjoint_discRegion fun e => hp ?_
  exact (h.rel_iff_of_not hp hr).1 e

/-- The two regions are apart. -/
theorem disjoint_pair : Disjoint (Q.discRegion f p) (Q.discRegion f r) :=
  disjoint_discRegion h.not_rel

/-- **One region of the other side meets both regions.** -/
theorem exists_dual_meeting : ∃ x, (Q.discRegion f p ∩ Q.dual.discRegion f x).Nonempty ∧
    (Q.discRegion f r ∩ Q.dual.discRegion f x).Nonempty := by
  obtain ⟨a, ha⟩ := interior_discRegion_nonempty h.rel_left
  obtain ⟨b, hb⟩ := interior_discRegion_nonempty h.rel_right
  replace ha := interior_subset ha
  replace hb := interior_subset hb
  set φ := fun s : ℝ => AffineMap.lineMap a b s
  have hφ : Continuous φ := AffineMap.lineMap_continuous
  set A := Q.discRegion f p
  set B := Q.discRegion f r
  have hAc : _root_.IsClosed A := (Q.isCompact_discRegion f p).isClosed
  have hBc : _root_.IsClosed B := (Q.isCompact_discRegion f r).isClosed
  obtain ⟨s₀, ⟨hs₀, hs₀A⟩, hmax⟩ := (isCompact_Icc.inter_right
    (hAc.preimage hφ)).exists_isGreatest (s := Icc (0 : ℝ) 1 ∩ φ ⁻¹' A)
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [φ] using ha⟩
  obtain ⟨t₀, ⟨ht₀, ht₀B⟩, hmin⟩ := (isCompact_Icc.inter_right
    (hBc.preimage hφ)).exists_isLeast (s := Icc s₀ 1 ∩ φ ⁻¹' B)
    ⟨1, ⟨hs₀.2, le_rfl⟩, by simpa [φ] using hb⟩
  have hlt : s₀ < t₀ := ht₀.1.lt_of_ne fun e =>
    disjoint_left.1 h.disjoint_pair hs₀A (e ▸ ht₀B)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Q'.discRegion f p := fun s hs => by
    refine (Q'.convex_discRegion f p).lineMap_mem (discRegion_mono h.le f p ha) ?_ hs
    rw [discRegion_congr h.rel_join]
    exact discRegion_mono h.le f r hb
  obtain ⟨x, hx⟩ := exists_subset_discRegion (Q := Q.dual) (f := f)
    (isPreconnected_Ioo.image φ hφ.continuousOn)
    ((nonempty_Ioo.2 hlt).image φ) (by
      rintro _ ⟨s, hs, rfl⟩
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₀.1, hs.1], by linarith [ht₀.2, hs.2]⟩
      refine (Q.exists_mem_discRegion f (discRegion_subset Q' f p (hseg s hs'))).resolve_left ?_
      rintro ⟨q, hq⟩
      by_cases hqp : Q.rel f q p
      · exact hs.1.not_ge (hmax ⟨hs', show φ s ∈ Q.discRegion f p from discRegion_congr hqp ▸ hq⟩)
      by_cases hqr : Q.rel f q r
      · exact hs.2.not_ge (hmin ⟨⟨hs.1.le, hs'.2⟩,
          show φ s ∈ Q.discRegion f r from discRegion_congr hqr ▸ hq⟩)
      exact disjoint_left.1 (h.disjoint_join hqp hqr) hq (hseg s hs'))
  have hcl : φ '' Icc s₀ t₀ ⊆ Q.dual.discRegion f x := by
    rw [← closure_Ioo hlt.ne]
    exact (image_closure_subset_closure_image hφ).trans
      (closure_minimal hx (Q.dual.isCompact_discRegion f x).isClosed)
  exact ⟨x, ⟨φ s₀, hs₀A, hcl ⟨s₀, ⟨le_rfl, hlt.le⟩, rfl⟩⟩,
    ⟨φ t₀, ht₀B, hcl ⟨t₀, ⟨hlt.le, le_rfl⟩, rfl⟩⟩⟩

/-- The chords of the region between make a band quadrilateral. -/
theorem exists_isBandQuad_mid : ∃ x a₁ a₂ b₁ b₂,
    IsBandQuad (Q.discRegion f p) (Q.dual.discRegion f x) (Q.discRegion f r) a₁ a₂ b₁ b₂ := by
  obtain ⟨x, hA, hB⟩ := h.exists_dual_meeting
  obtain ⟨a₁, a₂, ha₁, ha₂, ha, hApos, hAneg, hAeq⟩ := exists_chord_discRegion hA
  obtain ⟨b₁, b₂, hb₁, hb₂, hb, hBpos, hBneg, hBeq⟩ := exists_chord_discRegion hB
  set A := Q.discRegion f p
  set B := Q.discRegion f r
  set D := Q.dual.discRegion f x
  have ma₁ : a₁ ∈ A ∩ D := hAeq.superset (left_mem_segment ℝ _ _)
  have ma₂ : a₂ ∈ A ∩ D := hAeq.superset (right_mem_segment ℝ _ _)
  have mb₁ : b₁ ∈ B ∩ D := hBeq.superset (left_mem_segment ℝ _ _)
  have mb₂ : b₂ ∈ B ∩ D := hBeq.superset (right_mem_segment ℝ _ _)
  have hball : A ∪ D ∪ B ⊆ closedBall 0 1 := union_subset
    (union_subset (Q.discRegion_subset f p) (Q.dual.discRegion_subset f x))
    (Q.discRegion_subset f r)
  have key : ∀ {C C' : Set E₂} {u v w : E₂}, Convex ℝ C → Disjoint C C' → C ⊆ closedBall 0 1 →
      ‖u‖ = 1 → ‖v‖ = 1 → u ≠ v → segment ℝ u v ⊆ C' → w ∈ C → side u v w ≤ 0 →
      ∀ z ∈ C, side u v z < 0 := by
    intro C C' u v w hC hd hCb hu hv huv hs hw hw0 z hz
    by_contra hge
    push Not at hge
    obtain ⟨y, hy, hy0⟩ := hC.isPreconnected.intermediate_value hw hz
      (continuous_side u v).continuousOn ⟨hw0, hge⟩
    exact disjoint_left.1 hd hy (hs (mem_segment_of_side_eq_zero hu hv huv
      (mem_closedBall_zero_iff.1 (hCb hy)) hy0))
  have hAB : ∀ z ∈ A, side b₁ b₂ z < 0 := key (Q.convex_discRegion f p) h.disjoint_pair
    (Q.discRegion_subset f p) hb₁ hb₂ hb (hBeq.superset.trans inter_subset_left) ma₁.1
    (hBneg a₁ ma₁.2)
  have hBA : ∀ z ∈ B, side a₁ a₂ z < 0 := key (Q.convex_discRegion f r) h.disjoint_pair.symm
    (Q.discRegion_subset f r) ha₁ ha₂ ha (hAeq.superset.trans inter_subset_left) mb₁.1
    (hAneg b₁ mb₁.2)
  have hmemA : ∀ {z}, z ∈ A ∪ D ∪ B → side a₁ a₂ z = 0 → z ∈ A ∩ D := fun hz h0 =>
    hAeq.superset (mem_segment_of_side_eq_zero ha₁ ha₂ ha (mem_closedBall_zero_iff.1 (hball hz)) h0)
  have hmemB : ∀ {z}, z ∈ A ∪ D ∪ B → side b₁ b₂ z = 0 → z ∈ B ∩ D := fun hz h0 =>
    hBeq.superset (mem_segment_of_side_eq_zero hb₁ hb₂ hb (mem_closedBall_zero_iff.1 (hball hz)) h0)
  have hconv : Convex ℝ (A ∪ D ∪ B) := by
    refine convexHull_eq_self.1 ?_
    refine Subset.antisymm ?_ (subset_convexHull ℝ _)
    rw [convexHull_eq_union_sides ha₁ ha₂ ha hball (.inl (.inl ma₁.1)) (.inl (.inl ma₂.1))]
    refine union_subset ((convexHull_min ?_ (Q.convex_discRegion f p)).trans
      (subset_union_left.trans subset_union_left)) ?_
    · rintro z ⟨(hz | hz) | hz, h0⟩
      · exact hz
      · exact (hmemA (.inl (.inr hz)) (le_antisymm (hAneg z hz) h0)).1
      · exact absurd h0 (hBA z hz).not_ge
    rw [convexHull_eq_union_sides hb₁ hb₂ hb ((sep_subset _ _).trans hball)
      ⟨.inr mb₁.1, hAneg b₁ mb₁.2⟩ ⟨.inr mb₂.1, hAneg b₂ mb₂.2⟩]
    refine union_subset ((convexHull_min ?_ (Q.convex_discRegion f r)).trans subset_union_right)
      ((convexHull_min ?_ (Q.dual.convex_discRegion f x)).trans
        (subset_union_right.trans subset_union_left))
    · rintro z ⟨⟨(hz | hz) | hz, -⟩, h0⟩
      · exact absurd h0 (hAB z hz).not_ge
      · exact (hmemB (.inl (.inr hz)) (le_antisymm (hBneg z hz) h0)).1
      · exact hz
    · rintro z ⟨⟨(hz | hz) | hz, hA0⟩, hB0⟩
      · exact (hmemA (.inl (.inl hz)) (le_antisymm hA0 (hApos z hz))).2
      · exact hz
      · exact (hmemB (.inr hz) (le_antisymm hB0 (hBpos z hz))).2
  exact ⟨x, a₁, a₂, b₁, b₂,
    { norm_left := ⟨ha₁, ha₂⟩
      norm_right := ⟨hb₁, hb₂⟩
      ne_left := ha
      ne_right := hb
      subset := hball
      convex_union := hconv
      convex_left := Q.convex_discRegion f p
      convex_mid := Q.dual.convex_discRegion f x
      convex_right := Q.convex_discRegion f r
      beside_left := fun z hz => ⟨hApos z hz, hAB z hz⟩
      beside_mid := fun z hz => ⟨hAneg z hz, hBneg z hz⟩
      beside_right := fun z hz => ⟨hBA z hz, hBpos z hz⟩
      mem_left := ⟨ma₁, ma₂⟩
      mem_right := ⟨⟨mb₁.2, mb₁.1⟩, mb₂.2, mb₂.1⟩
      exists_left := exists_side_pos_discRegion h.rel_left ha hApos
      exists_right := exists_side_pos_discRegion h.rel_right hb hBpos
      exists_first := exists_beyond_of_rim ha₁ ha₂ hb₁ ha hAneg (hBA b₁ mb₁.1)
        (mem_closure_rim ma₂.2 ha₂)
      exists_second := exists_beyond_of_rim hb₁ hb₂ ha₁ hb hBneg (hAB a₁ ma₁.1)
        (mem_closure_rim mb₂.2 hb₂) }⟩

/-- After the band the part beyond the first line is one region of the other side. -/
theorem exists_first_piece {a₁ a₂ b₁ b₂ : E₂}
    (hq : IsBandQuad (Q.discRegion f p) (Q.dual.discRegion f x₀) (Q.discRegion f r) a₁ a₂ b₁ b₂) :
    ∃ x, Q.dual.rel f x₀ x ∧ Q'.dual.discRegion f x =
      (Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r) ∩
        {z | side b₁ a₂ z ≤ 0} := by
  set D := Q.dual.discRegion f x₀
  obtain ⟨w, hwD, hw⟩ := hq.exists_first
  have hx₀ := rel_self_of_mem_discRegion hwD
  have hlt : _root_.IsOpen {z | side b₁ a₂ z < 0} :=
    isOpen_lt (continuous_side b₁ a₂) continuous_const
  obtain ⟨w₀, hw₀, hw₀D⟩ := mem_closure_iff.1
    (discRegion_subset_closure_interior (Q := Q.dual) hx₀ hwD) _ hlt hw
  set O := interior D ∩ {z | side b₁ a₂ z < 0}
  have hO : Convex ℝ O := (Q.dual.convex_discRegion f x₀).interior.inter (by
    rw [show {z | side b₁ a₂ z < 0} = {z | 0 < side a₂ b₁ z} by
      ext z; rw [mem_ofPred_eq, mem_ofPred_eq, side_swap b₁ a₂]; constructor <;> intro <;> linarith]
    exact convex_pos _ _)
  have hnew : ∀ z ∈ Q'.discRegion f p, 0 ≤ side b₁ a₂ z := fun z hz => by
    rw [h.discRegion_join, hq.convexHull_union_eq] at hz
    exact hz.2.1
  obtain ⟨x, hx⟩ := exists_subset_discRegion (Q := Q'.dual) (f := f) hO.isPreconnected
    ⟨w₀, hw₀D, hw₀⟩ (by
      rintro z ⟨hzD, hz⟩
      refine (Q'.exists_mem_discRegion f
        (Q.dual.discRegion_subset f x₀ (interior_subset hzD))).resolve_left ?_
      rintro ⟨q, hq'⟩
      by_cases hqp : Q.rel f q p
      · rw [discRegion_congr (h.le.2 f q p hqp)] at hq'
        exact (show side b₁ a₂ z < 0 from hz).not_ge (hnew z hq')
      by_cases hqr : Q.rel f q r
      · rw [discRegion_congr (h.le.2 f q r hqr), ← discRegion_congr h.rel_join] at hq'
        exact (show side b₁ a₂ z < 0 from hz).not_ge (hnew z hq')
      rw [h.discRegion_of_not hqp hqr] at hq'
      exact disjoint_left.1 (Q.disjoint_interior_dual_discRegion f q x₀) hzD hq')
  have hmono : Q'.dual.discRegion f x ⊆ Q.dual.discRegion f x :=
    discRegion_mono (dual_anti h.le) f x
  have hrel : Q.dual.rel f x₀ x :=
    rel_of_mem_discRegion (interior_subset hw₀D) (hmono (hx ⟨hw₀D, hw₀⟩))
  have hXD : Q'.dual.discRegion f x ⊆ D := hmono.trans (discRegion_congr hrel).superset
  have hDX : D ∩ {z | side b₁ a₂ z ≤ 0} ⊆ Q'.dual.discRegion f x := by
    rintro z ⟨hzD, hz⟩
    have hop : openSegment ℝ w₀ z ⊆ O := by
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      refine ⟨(Q.dual.convex_discRegion f x₀).combo_interior_self_mem_interior hw₀D hzD hs ht.le
        hst, ?_⟩
      rw [mem_ofPred_eq, side_combo hst]
      have h1 : side b₁ a₂ w₀ < 0 := hw₀
      have h2 : side b₁ a₂ z ≤ 0 := hz
      nlinarith
    refine closure_minimal (hop.trans hx) (Q'.dual.isCompact_discRegion f x).isClosed ?_
    rw [closure_openSegment]
    exact right_mem_segment ℝ _ _
  obtain ⟨s1, -, -, -⟩ := hq.signs
  have hne : b₁ ≠ a₂ := fun e => by rw [e, side_right] at s1; exact lt_irrefl _ s1
  have mem : ∀ e ∈ ({b₁, a₂} : Set E₂),
      e ∈ Q'.discRegion f p ∩ Q'.dual.discRegion f x := by
    rintro e he
    refine ⟨?_, hDX ?_⟩
    · rw [h.discRegion_join]
      refine subset_convexHull ℝ _ ?_
      rcases he with rfl | rfl
      exacts [.inr hq.mem_right.1.2, .inl hq.mem_left.2.1]
    · rcases he with rfl | rfl
      exacts [⟨hq.mem_right.1.1, (side_left _ _).le⟩, ⟨hq.mem_left.2.2, (side_right _ _).le⟩]
  have hb := mem b₁ (mem_insert _ _)
  have ha := mem a₂ (mem_insert_of_mem _ rfl)
  obtain ⟨c, d, hc, hd, hcd, hpos, hneg, heq⟩ := exists_chord_discRegion ⟨_, hb⟩
  have hends : c = b₁ ∧ d = a₂ := by
    have h1 := eq_or_eq_of_mem_segment hc hd (heq.subset hb) hq.norm_right.1
    have h2 := eq_or_eq_of_mem_segment hc hd (heq.subset ha) hq.norm_left.2
    rcases h1 with e | e <;> rcases h2 with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · exact ⟨e.symm, e'.symm⟩
    · exfalso
      subst e e'
      have := hpos a₁ (by
        rw [h.discRegion_join]; exact subset_convexHull ℝ _ (.inl hq.mem_left.1.1))
      simp only [side] at this s1
      linarith
    · exact absurd (e.trans e'.symm) hne
  refine ⟨x, hrel, ?_⟩
  rw [hq.inter_first]
  refine Subset.antisymm (fun z hz => ⟨hXD hz, ?_⟩) hDX
  have := hneg z hz
  rwa [hends.1, hends.2] at this

/-- **The chords of a band and the regions after it.** -/
theorem exists_isBandQuad : ∃ x₀ x y a₁ a₂ b₁ b₂,
    IsBandQuad (Q.discRegion f p) (Q.dual.discRegion f x₀) (Q.discRegion f r) a₁ a₂ b₁ b₂ ∧
      Q.dual.rel f x₀ x ∧ Q.dual.rel f x₀ y ∧ ¬ Q'.dual.rel f x y ∧
      Q'.discRegion f p = (Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r) ∩
        {z | 0 ≤ side b₁ a₂ z ∧ 0 ≤ side a₁ b₂ z} ∧
      Q'.dual.discRegion f x = (Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r) ∩
        {z | side b₁ a₂ z ≤ 0} ∧
      Q'.dual.discRegion f y = (Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r) ∩
        {z | side a₁ b₂ z ≤ 0} := by
  obtain ⟨x₀, a₁, a₂, b₁, b₂, hq⟩ := h.exists_isBandQuad_mid
  obtain ⟨x, hxr, hx⟩ := h.exists_first_piece hq
  have hswap : IsBandAt Q Q' f r p :=
    { rel_left := h.rel_right
      rel_right := h.rel_left
      not_rel := fun e => h.not_rel (Q.rel_symm f r p e)
      pts_eq := h.pts_eq
      rel_eq := h.rel_eq
      rel_iff := fun u v => (h.rel_iff u v).trans
        ⟨fun o => o.imp_right Or.symm, fun o => o.imp_right Or.symm⟩ }
  obtain ⟨y, hyr, hy⟩ := hswap.exists_first_piece hq.symm
  rw [show Q.discRegion f r ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f p =
    Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r by ext; simp; tauto] at hy
  refine ⟨x₀, x, y, a₁, a₂, b₁, b₂, hq, hxr, hyr, fun e => ?_, ?_, hx, hy⟩
  · have hm : a₁ ∈ Q'.dual.discRegion f y := by
      rw [hy]
      exact ⟨.inl (.inl hq.mem_left.1.1), (side_left _ _).le⟩
    rw [← discRegion_congr e, hx] at hm
    have h0 : side b₁ a₂ a₁ ≤ 0 := hm.2
    obtain ⟨s1, -, -, -⟩ := hq.signs
    rw [side_rotate b₁ a₂ a₁, side_swap a₁ a₂ b₁] at h0
    linarith
  · rw [h.discRegion_join, hq.convexHull_union_eq]

end IsBandAt

end State

end NormalSurfaces
