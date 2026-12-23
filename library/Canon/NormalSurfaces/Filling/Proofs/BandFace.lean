/-
The strip of a band in the round model of its face.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.BandChords
import Canon.NormalSurfaces.BallJoins.Proofs.Strip

/-!
# The strip of a band in the disc

In the round model of its face a band is a strip between two regions.  A homeomorphism of the
disc, fixed near the circle, carries the regions after the band onto the regions before it with
the strip changed.

* `NormalSurfaces.State.IsBandAt.exists_strip_disc`: the strip and the homeomorphism.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric NormalSurface BallCut

namespace NormalSurfaces

open ChordHull

/-- A segment from a point of a line to a point off it meets the line once. -/
theorem eq_left_of_side {u v a b x : E₂} (hu : side a b u = 0) (hv : side a b v ≠ 0)
    (hx : x ∈ segment ℝ u v) (h0 : side a b x = 0) : x = u := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨r, -, rfl⟩ := hx
  rw [side_lineMap, hu, mul_zero, zero_add, mul_eq_zero] at h0
  rw [h0.resolve_right hv, AffineMap.lineMap_apply_zero]

/-- A band read from its other end is the same. -/
theorem bandStrip_comm (a₁ a₂ b₁ b₂ : E₂) : bandStrip b₁ b₂ a₁ a₂ = bandStrip a₁ a₂ b₁ b₂ := by
  unfold bandStrip
  congr 1
  ext
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

namespace IsBandQuad

variable {A D B : Set E₂} {a₁ a₂ b₁ b₂ : E₂} (h : IsBandQuad A D B a₁ a₂ b₁ b₂)
include h

/-- The first end of the band meets the long sides in its ends. -/
theorem isBallPair_first_end :
    IsBallPair ℝ (segment ℝ (bandPoint a₁ a₂) (bandPoint a₂ a₁))
      (segment ℝ (bandPoint a₂ a₁) (bandPoint b₁ b₂) ∪
        segment ℝ (bandPoint a₁ a₂) (bandPoint b₂ b₁)) := by
  obtain ⟨t1, -, -, t4⟩ := h.band_turns
  obtain ⟨s1, s2, -, -⟩ := h.signs
  have e13 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  have z1 : ∀ {x}, x ∈ segment ℝ (bandPoint a₁ a₂) (bandPoint a₂ a₁) → side a₁ a₂ x = 0 := by
    intro x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨r, -, rfl⟩ := hx
    simp only [side_lineMap, bandPoint, side_combo e13, side_left, side_right]
    ring
  refine isBallPair_segment (fun e => ?_) fun x hx => ⟨fun hT => ?_, fun hT => ?_⟩
  · rw [e, side_same_ends] at t1
    exact lt_irrefl _ t1
  · rcases hT with hT | hT
    · exact .inr (eq_left_of_side (z1 (right_mem_segment ℝ _ _)) (by
        simp only [bandPoint, side_combo e13]; linarith) hT (z1 hx))
    · exact .inl (eq_left_of_side (z1 (left_mem_segment ℝ _ _)) (by
        simp only [bandPoint, side_combo e13]; linarith) hT (z1 hx))
  · rcases hT with rfl | rfl
    · exact .inr (left_mem_segment ℝ _ _)
    · exact .inl (left_mem_segment ℝ _ _)

/-- The first long side of the band meets the ends in its ends. -/
theorem isBallPair_first_side :
    IsBallPair ℝ (segment ℝ (bandPoint a₂ a₁) (bandPoint b₁ b₂))
      (segment ℝ (bandPoint a₁ a₂) (bandPoint a₂ a₁) ∪
        segment ℝ (bandPoint b₁ b₂) (bandPoint b₂ b₁)) := by
  obtain ⟨-, -, -, t4⟩ := h.band_turns
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  have e13 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  refine isBallPair_segment (fun e => ?_) fun x hx => ⟨fun hT => ?_, fun hT => ?_⟩
  · rw [e, side_same_ends] at t4
    exact lt_irrefl _ t4
  · rcases hT with hT | hT <;> rw [segment_eq_image_lineMap] at hT <;>
      obtain ⟨r, -, rfl⟩ := hT
    · refine .inl (eq_left_of_side (a := a₁) (b := a₂) ?_ ?_ hx ?_) <;>
        simp only [side_lineMap, bandPoint, side_combo e13, side_left, side_right]
      · ring
      · linarith
      · ring
    · refine .inr (eq_left_of_side (a := b₁) (b := b₂) ?_ ?_ (by rwa [segment_symm]) ?_) <;>
        simp only [side_lineMap, bandPoint, side_combo e13, side_left, side_right]
      · ring
      · linarith
      · ring
  · rcases hT with rfl | rfl
    · exact .inl (right_mem_segment ℝ _ _)
    · exact .inr (left_mem_segment ℝ _ _)

end IsBandQuad

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q Q' : State g N} {f : τ × Fin 4}
  {p r : Point N}

/-- A region of neither part of a band, and a dual region not of the part it crosses, stay out of
the inside of the three regions at the band. -/
private theorem disjoint_interior_of_not_rel (Q : State g N) (f : τ × Fin 4) (p r x₀ : Point N)
    (hAB : Disjoint (Q.discRegion f p) (Q.discRegion f r)) :
    (∀ q, ¬ Q.rel f q p → ¬ Q.rel f q r → Disjoint (Q.discRegion f q)
      (interior (Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r))) ∧
    ∀ q, ¬ Q.dual.rel f x₀ q → Disjoint (Q.dual.discRegion f q)
      (interior (Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r)) := by
  set A := Q.discRegion f p
  set D := Q.dual.discRegion f x₀
  set B := Q.discRegion f r
  have hAc : _root_.IsClosed A := (Q.isCompact_discRegion f p).isClosed
  have hBc : _root_.IsClosed B := (Q.isCompact_discRegion f r).isClosed
  have hDc : _root_.IsClosed D := (Q.dual.isCompact_discRegion f x₀).isClosed
  have hin : ∀ w ∈ interior (A ∪ D ∪ B), w ∉ D → w ∈ interior A ∨ w ∈ interior B := by
    intro w hw hwD
    by_cases hwA : w ∈ A
    · refine .inl (mem_interior.2 ⟨interior (A ∪ D ∪ B) ∩ Dᶜ ∩ Bᶜ, fun z hz => ?_,
        (isOpen_interior.inter hDc.isOpen_compl).inter hBc.isOpen_compl,
        ⟨hw, hwD⟩, disjoint_left.1 hAB hwA⟩)
      exact ((interior_subset hz.1.1).resolve_right hz.2).resolve_right hz.1.2
    · refine .inr (mem_interior.2 ⟨interior (A ∪ D ∪ B) ∩ Dᶜ ∩ Aᶜ, fun z hz => ?_,
        (isOpen_interior.inter hDc.isOpen_compl).inter hAc.isOpen_compl, ⟨hw, hwD⟩, hwA⟩)
      exact (interior_subset hz.1.1).resolve_left fun hz' => hz'.elim hz.2 hz.1.2
  refine ⟨fun q hp hr => ?_, fun q hq' => ?_⟩
  · refine disjoint_left.2 fun w hwC hw => ?_
    have hwA : w ∉ A := disjoint_left.1 (disjoint_discRegion hp) hwC
    have hwB : w ∉ B := disjoint_left.1 (disjoint_discRegion hr) hwC
    have hwD : w ∈ interior D := mem_interior.2 ⟨interior (A ∪ D ∪ B) ∩ Aᶜ ∩ Bᶜ,
      fun z hz => ((interior_subset hz.1.1).resolve_right hz.2).resolve_left hz.1.2,
      (isOpen_interior.inter hAc.isOpen_compl).inter hBc.isOpen_compl, ⟨hw, hwA⟩, hwB⟩
    exact disjoint_left.1 (Q.disjoint_interior_dual_discRegion f q x₀) hwD hwC
  · refine disjoint_left.2 fun w hwW hw => ?_
    rcases hin w hw (fun hwD => hq' (rel_of_mem_discRegion hwD hwW)) with hw' | hw' <;>
      exact disjoint_left.1 (Q.disjoint_interior_discRegion f _ q) hw' hwW

/-- A dual region untouched by a band is covered by the dual regions after it. -/
private theorem IsBandAt.dual_discRegion_subset (h : IsBandAt Q Q' f p r) {x₀ q : Point N}
    (hA' : Q'.discRegion f p ⊆ Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r)
    (hq : Q.dual.rel f q q) (hq0 : ¬ Q.dual.rel f x₀ q) :
    Q.dual.discRegion f q ⊆ ⋃ w, Q'.dual.discRegion f w := by
    refine (discRegion_subset_closure_interior hq).trans
      (closure_minimal (fun w hw => ?_)
        (isClosed_iUnion_of_finite fun w => (Q'.dual.isCompact_discRegion f w).isClosed))
    refine mem_iUnion.2 ((Q'.exists_mem_discRegion f
      (Q.dual.discRegion_subset f q (interior_subset hw))).resolve_left ?_)
    rintro ⟨s, hs⟩
    by_cases hsp : Q'.rel f p s
    · rcases hA' (discRegion_congr hsp ▸ hs) with (hw' | hw') | hw'
      · exact disjoint_left.1 (Q.disjoint_interior_dual_discRegion f p q) hw hw'
      · exact hq0 (rel_of_mem_discRegion hw' (interior_subset hw))
      · exact disjoint_left.1 (Q.disjoint_interior_dual_discRegion f r q) hw hw'
    have hp : ¬ Q.rel f s p := fun h' => hsp (Q'.rel_symm f s p (h.le.2 f s p h'))
    have hr : ¬ Q.rel f s r := fun h' => hsp (Q'.rel_symm f s p
      (Q'.rel_trans f s r p (h.le.2 f s r h') (Q'.rel_symm f p r h.rel_join)))
    rw [h.discRegion_of_not hp hr] at hs
    exact disjoint_left.1 (Q.disjoint_interior_dual_discRegion f s q) hw hs

/-- A dual region after a band of neither of the two pieces stays out of the inside of the three
regions at the band. -/
private theorem disjoint_interior_of_not_rel_pieces (Q' : State g N) {U : Set E₂} {x y : Point N}
    {a₁ a₂ b₁ b₂ : E₂}
    (hA' : Q'.discRegion f p = U ∩ {z | 0 ≤ side b₁ a₂ z ∧ 0 ≤ side a₁ b₂ z})
    (hX : Q'.dual.discRegion f x = U ∩ {z | side b₁ a₂ z ≤ 0})
    (hY : Q'.dual.discRegion f y = U ∩ {z | side a₁ b₂ z ≤ 0}) {q : Point N}
    (hqx : ¬ Q'.dual.rel f x q) (hqy : ¬ Q'.dual.rel f y q) :
    Disjoint (Q'.dual.discRegion f q) (interior U) := by
  refine disjoint_left.2 fun w hwZ hw => ?_
  have h1 : 0 < side b₁ a₂ w := lt_of_not_ge fun hle => hqx
    (rel_of_mem_discRegion (hX.superset ⟨interior_subset hw, hle⟩) hwZ)
  have h2 : 0 < side a₁ b₂ w := lt_of_not_ge fun hle => hqy
    (rel_of_mem_discRegion (hY.superset ⟨interior_subset hw, hle⟩) hwZ)
  refine disjoint_left.1 (Q'.disjoint_interior_discRegion f p q) (mem_interior.2
    ⟨interior U ∩ ({z | 0 < side b₁ a₂ z} ∩ {z | 0 < side a₁ b₂ z}), fun z hz => ?_,
      isOpen_interior.inter ((isOpen_lt continuous_const (continuous_side _ _)).inter
        (isOpen_lt continuous_const (continuous_side _ _))), hw, h1, h2⟩) hwZ
  exact hA'.superset ⟨interior_subset hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩

/-- The regions after a band, carried back, are those before it with the strip added. -/
private theorem IsBandAt.image_iUnion_discRegion (h : IsBandAt Q Q' f p r) {e : E₂ ≃ₜ E₂}
    {S : Set E₂} (he3 : e '' Q'.discRegion f p = Q.discRegion f p ∪ Q.discRegion f r ∪ S)
    (hfix : ∀ q, ¬ Q.rel f q p → ¬ Q.rel f q r → e '' Q.discRegion f q = Q.discRegion f q) :
    e '' (⋃ q, Q'.discRegion f q) = (⋃ q, Q.discRegion f q) ∪ S := by
  refine Subset.antisymm ?_ (union_subset (iUnion_subset fun q => ?_) fun z hz => ?_)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hwq⟩ := mem_iUnion.1 hw
    by_cases hqp : Q'.rel f p q
    · rcases he3.subset (mem_image_of_mem _ (discRegion_congr hqp ▸ hwq)) with (hz | hz) | hz
      exacts [.inl (mem_iUnion.2 ⟨p, hz⟩), .inl (mem_iUnion.2 ⟨r, hz⟩), .inr hz]
    have hp : ¬ Q.rel f q p := fun h' => hqp (Q'.rel_symm f q p (h.le.2 f q p h'))
    have hr : ¬ Q.rel f q r := fun h' => hqp (Q'.rel_symm f q p
      (Q'.rel_trans f q r p (h.le.2 f q r h') (Q'.rel_symm f p r h.rel_join)))
    rw [h.discRegion_of_not hp hr] at hwq
    exact .inl (mem_iUnion.2 ⟨q, (hfix q hp hr).subset (mem_image_of_mem _ hwq)⟩)
  · intro z hz
    by_cases hp : Q.rel f q p
    · exact image_mono (subset_iUnion_of_subset p subset_rfl)
        (he3.superset (.inl (.inl (show z ∈ Q.discRegion f p from discRegion_congr hp ▸ hz))))
    by_cases hr : Q.rel f q r
    · exact image_mono (subset_iUnion_of_subset p subset_rfl)
        (he3.superset (.inl (.inr (show z ∈ Q.discRegion f r from discRegion_congr hr ▸ hz))))
    refine image_mono (fun w hw => mem_iUnion.2 ⟨q, ?_⟩) ((hfix q hp hr).superset hz)
    exact (h.discRegion_of_not hp hr).superset hw
  · exact image_mono (subset_iUnion_of_subset p subset_rfl) (he3.superset (.inr hz))

/-- The dual regions after a band, carried back, are with the strip those before it. -/
private theorem IsBandAt.image_iUnion_dual_union (h : IsBandAt Q Q' f p r) {e : E₂ ≃ₜ E₂}
    {x₀ x y : Point N} {S : Set E₂} {s t : E₂ → ℝ}
    (hA' : Q'.discRegion f p ⊆ Q.discRegion f p ∪ Q.dual.discRegion f x₀ ∪ Q.discRegion f r)
    (he1 : e '' Q'.dual.discRegion f x = Q.dual.discRegion f x₀ ∩ {z | s z ≤ 0})
    (he2 : e '' Q'.dual.discRegion f y = Q.dual.discRegion f x₀ ∩ {z | t z ≤ 0})
    (hS : S = Q.dual.discRegion f x₀ ∩ {z | 0 ≤ s z ∧ 0 ≤ t z})
    (hfix : ∀ q, ¬ Q'.dual.rel f x q → ¬ Q'.dual.rel f y q →
      e '' Q'.dual.discRegion f q = Q'.dual.discRegion f q)
    (hfix₀ : ∀ q, ¬ Q.dual.rel f x₀ q → e '' Q.dual.discRegion f q = Q.dual.discRegion f q) :
    e '' (⋃ q, Q'.dual.discRegion f q) ∪ S = ⋃ q, Q.dual.discRegion f q := by
  refine Subset.antisymm
    (union_subset ?_ fun z hz => mem_iUnion.2 ⟨x₀, (hS.subset hz).1⟩)
    (iUnion_subset fun q z hz => ?_)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hwq⟩ := mem_iUnion.1 hw
    by_cases hqx : Q'.dual.rel f x q
    · exact mem_iUnion.2 ⟨x₀, (he1.subset (mem_image_of_mem _
        (discRegion_congr hqx ▸ hwq))).1⟩
    by_cases hqy : Q'.dual.rel f y q
    · exact mem_iUnion.2 ⟨x₀, (he2.subset (mem_image_of_mem _
        (discRegion_congr hqy ▸ hwq))).1⟩
    exact mem_iUnion.2 ⟨q, discRegion_mono (dual_anti h.le) f q
      ((hfix q hqx hqy).subset (mem_image_of_mem _ hwq))⟩
  by_cases hq0 : Q.dual.rel f x₀ q
  · have hzD : z ∈ Q.dual.discRegion f x₀ := discRegion_congr hq0 ▸ hz
    rcases le_total (s z) 0 with h1 | h1
    · exact .inl (image_mono (subset_iUnion_of_subset x subset_rfl) (he1.superset ⟨hzD, h1⟩))
    rcases le_total (t z) 0 with h2 | h2
    · exact .inl (image_mono (subset_iUnion_of_subset y subset_rfl) (he2.superset ⟨hzD, h2⟩))
    exact .inr (hS.superset ⟨hzD, h1, h2⟩)
  refine .inl ?_
  exact image_mono (h.dual_discRegion_subset hA' (rel_self_of_mem_discRegion hz) hq0)
    ((hfix₀ q hq0).superset hz)

/-- **The strip of a band in the disc.** -/
theorem IsBandAt.exists_strip_disc (h : IsBandAt Q Q' f p r) :
    ∃ (e : E₂ ≃ₜ E₂) (δ G G' H H' : Set E₂) (x y : Point N),
      (∀ z, e z ≠ z → z ∈ ball (0 : E₂) 1) ∧ δ ⊆ ball 0 1 ∧
      IsStrip (fun c => ⋃ q, (bif c then Q else Q.dual).discRegion f q)
        (fun c => e '' ⋃ q, (bif c then Q' else Q'.dual).discRegion f q) δ G G' H H' ∧
      G ⊆ Q.discRegion f p ∧ G' ⊆ Q.discRegion f r ∧ Q.dual.rel f x y ∧ ¬ Q'.dual.rel f x y ∧
      H ⊆ e '' Q'.dual.discRegion f x ∧ H' ⊆ e '' Q'.dual.discRegion f y := by
  obtain ⟨x₀, x, y, a₁, a₂, b₁, b₂, hq, hx, hy, hxy, hA', hX, hY⟩ := h.exists_isBandQuad
  obtain ⟨e, he, he1, he2, he3⟩ := hq.exists_homeomorph
  rw [← hX] at he1
  rw [← hY] at he2
  rw [← hA', ← hq.bandStrip_eq] at he3
  set A := Q.discRegion f p
  set D := Q.dual.discRegion f x₀
  set B := Q.discRegion f r
  set δ := bandStrip a₁ a₂ b₁ b₂
  have hball : interior (A ∪ D ∪ B) ⊆ ball (0 : E₂) 1 := by
    rw [← interior_closedBall (0 : E₂) one_ne_zero]
    exact interior_mono hq.subset
  have hδi : δ ⊆ interior (A ∪ D ∪ B) := hq.bandStrip_subset_interior
  have hAB : Disjoint A B := h.disjoint_pair
  have hfix : ∀ {S : Set E₂}, Disjoint S (interior (A ∪ D ∪ B)) → e '' S = S := fun {S} hS => by
    have : EqOn (e : E₂ → E₂) id S := fun z hz => by_contra fun hne =>
      disjoint_left.1 hS hz (he z hne)
    rw [this.image_eq, image_id]
  -- the regions away from the band are fixed
  obtain ⟨hC, hW⟩ := disjoint_interior_of_not_rel Q f p r x₀ hAB
  have hZ : ∀ q, ¬ Q'.dual.rel f x q → ¬ Q'.dual.rel f y q →
      Disjoint (Q'.dual.discRegion f q) (interior (A ∪ D ∪ B)) := fun q =>
    disjoint_interior_of_not_rel_pieces Q' hA' hX hY
  have hδD : δ ⊆ D := hq.bandStrip_eq.subset.trans inter_subset_left
  have hδsym : bandStrip b₁ b₂ a₁ a₂ = δ := bandStrip_comm a₁ a₂ b₁ b₂
  have hδA := hq.bandStrip_inter_left
  have hδB := hδsym ▸ hq.symm.bandStrip_inter_left
  have hδX : δ ∩ (D ∩ {z | side (bandPoint b₁ b₂) (bandPoint a₂ a₁) z ≤ 0}) =
      segment ℝ (bandPoint a₂ a₁) (bandPoint b₁ b₂) := by
    rw [← inter_assoc, inter_eq_self_of_subset_left hδD]
    exact hq.bandStrip_inter_first
  have hδY : δ ∩ (D ∩ {z | side (bandPoint a₁ a₂) (bandPoint b₂ b₁) z ≤ 0}) =
      segment ℝ (bandPoint a₁ a₂) (bandPoint b₂ b₁) := by
    rw [← inter_assoc, inter_eq_self_of_subset_left hδD, segment_symm ℝ (bandPoint a₁ a₂)]
    exact hδsym ▸ hq.symm.bandStrip_inter_first
  have hrim : segment ℝ (bandPoint a₁ a₂) (bandPoint a₂ a₁) ∪
      segment ℝ (bandPoint b₁ b₂) (bandPoint b₂ b₁) ∪
      segment ℝ (bandPoint a₂ a₁) (bandPoint b₁ b₂) ∪
      segment ℝ (bandPoint a₁ a₂) (bandPoint b₂ b₁) ⊆ δ :=
    union_subset (union_subset (union_subset
      (hδA.superset.trans inter_subset_left) (hδB.superset.trans inter_subset_left))
      (hδX.superset.trans inter_subset_left)) (hδY.superset.trans inter_subset_left)
  refine ⟨e, δ, _, _, _, _, x, y, fun z hz => hball (he z hz), hδi.trans hball,
    { isBallPair := hq.isBallPair_bandStrip
      rim_subset := hrim
      isBallPair_end := ?_
      isBallPair_side := ?_
      disjoint_ends := hAB.mono (hδA.superset.trans inter_subset_right)
        (hδB.superset.trans inter_subset_right)
      disjoint_sides := hq.disjoint_long_sides
      subset := fun z hz => mem_iUnion.2 ⟨x₀, hδD hz⟩
      inter_true := ?_
      inter_false := ?_
      true_eq := ?_
      false_eq := ?_ }, hδA.superset.trans inter_subset_right,
    hδB.superset.trans inter_subset_right, Q.dual.rel_trans f x x₀ y (Q.dual.rel_symm f x₀ x hx) hy,
    hxy, he1 ▸ hδX.superset.trans inter_subset_right, he2 ▸ hδY.superset.trans inter_subset_right⟩
  · rintro G (rfl | rfl)
    · exact hq.isBallPair_first_end
    · rw [union_comm, segment_symm ℝ (bandPoint a₂ a₁), segment_symm ℝ (bandPoint a₁ a₂)]
      exact hq.symm.isBallPair_first_end
  · rintro G (rfl | rfl)
    · exact hq.isBallPair_first_side
    · rw [union_comm, segment_symm ℝ (bandPoint a₁ a₂) (bandPoint b₂ b₁)]
      exact hq.symm.isBallPair_first_side
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro z ⟨hz, hzs⟩
      obtain ⟨q, hzq⟩ := mem_iUnion.1 hzs
      by_cases hp : Q.rel f q p
      · exact .inl (hδA.subset ⟨hz, show z ∈ Q.discRegion f p from discRegion_congr hp ▸ hzq⟩)
      by_cases hr : Q.rel f q r
      · exact .inr (hδB.subset ⟨hz, show z ∈ Q.discRegion f r from discRegion_congr hr ▸ hzq⟩)
      exact absurd (hδi hz) (disjoint_left.1 (hC q hp hr) hzq)
    · exact hδA.superset.trans (inter_subset_inter_right _ fun z hz => mem_iUnion.2 ⟨p, hz⟩)
    · exact hδB.superset.trans (inter_subset_inter_right _ fun z hz => mem_iUnion.2 ⟨r, hz⟩)
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro z ⟨hz, w, hw, rfl⟩
      obtain ⟨q, hwq⟩ := mem_iUnion.1 hw
      have hwq' : w ∈ Q'.dual.discRegion f q := hwq
      by_cases hqx : Q'.dual.rel f x q
      · exact .inl (hδX.subset ⟨hz, he1.subset
          (mem_image_of_mem _ (discRegion_congr hqx ▸ hwq'))⟩)
      by_cases hqy : Q'.dual.rel f y q
      · exact .inr (hδY.subset ⟨hz, he2.subset
          (mem_image_of_mem _ (discRegion_congr hqy ▸ hwq'))⟩)
      exact absurd (hδi hz) (disjoint_left.1 (hZ q hqx hqy)
        ((hfix (hZ q hqx hqy)).subset (mem_image_of_mem _ hwq')))
    · refine hδX.superset.trans (inter_subset_inter_right _ ?_)
      rw [← he1]
      exact image_mono fun z hz => mem_iUnion.2 ⟨x, hz⟩
    · refine hδY.superset.trans (inter_subset_inter_right _ ?_)
      rw [← he2]
      exact image_mono fun z hz => mem_iUnion.2 ⟨y, hz⟩
  · exact h.image_iUnion_discRegion he3 fun q hp hr => hfix (hC q hp hr)
  · exact h.image_iUnion_dual_union (hA'.subset.trans inter_subset_left) he1 he2 hq.bandStrip_eq
      (fun q hqx hqy => hfix (hZ q hqx hqy)) fun q hq' => hfix (hW q hq')

end State

end NormalSurfaces
