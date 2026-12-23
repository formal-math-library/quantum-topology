import Canon.Lemmas.Port.Knot.SkeinRealisation.SmoothedLink
import Canon.Lemmas.Port.Knot.Reidemeister.Reparam
import Canon.Lemmas.Port.Knot.SkeinRealisation.Pieces

/-!
# What a smoothing changes

The links that realise the two smoothings of a crossing consist of the points of the link over
the outside of a square of the chart at the crossing and of two corners over the square, and
their double points lie over the outside of the square.
-/

noncomputable section

open scoped Topology
open Set Function

namespace Port.Link.CornerData

variable {L : Link} {p : Bool → Fin L.numComponents × ℝ} (K : CornerData L p)

/-- The square of the plane that the chart at the crossing covers. -/
def square : Set (ℝ × ℝ) :=
  L.crossingChart (p true) (p false) ''
    Icc (-K.radius) K.radius ×ˢ Icc (-K.radius) K.radius

/-- A link that is the given one over the outside of the square and two corners over it, and
has no double point there. -/
structure IsSquareReplacement (L' : Link) (γ : Bool → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  mem_iff : ∀ x, (∃ i t, L'.curve i t = x) ↔
    ((∃ i t, L.curve i t = x) ∧ (x 0, x 1) ∉ K.square) ∨ ∃ b t, |t| ≤ K.radius ∧ γ b t = x
  notMem_of_meet : ∀ q q' : Fin L'.numComponents × ℝ, L'.shadow q.1 q.2 = L'.shadow q'.1 q'.2 →
    ¬SameParam q q' → L'.shadow q.1 q.2 ∉ K.square

/-- A branch near the crossing stays over the square. -/
lemma shadow_branch_mem_square (c : Bool) {y : ℝ} (hy : |y| ≤ K.radius) :
    L.shadow (p c).1 ((p c).2 + y) ∈ K.square := by
  have hr := K.radius_pos.le
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  cases c
  · exact ⟨(0, y), ⟨⟨by simpa using hr, hr⟩, h₁, h₂⟩, crossingChart_snd K.meet y⟩
  · exact ⟨(y, 0), ⟨⟨h₁, h₂⟩, by simpa using hr, hr⟩, crossingChart_fst L _ _ y⟩

/-- A point of a piece is outside the square exactly if it is in the middle. -/
lemma isMiddle_iff_notMem_square {β : L.Piece p} {a : ℝ} (ha : a ∈ Ico 0 (pieceLength β)) :
    K.IsMiddle β a ↔ L.shadow (piecePoint β a).1 (piecePoint β a).2 ∉ K.square := by
  refine ⟨fun hm ⟨u, hu, he⟩ => K.not_isMiddle_of_chart hu ha he.symm hm, fun h => ?_⟩
  by_contra hm
  obtain ⟨c, y, hy, hs⟩ := K.exists_window_of_not_isMiddle ha hm
  refine h ?_
  rw [← L.shadow_eq_of_sameParam hs]
  exact K.shadow_branch_mem_square c hy

/-- The smoothed pieces are the link outside the square and the two corners. -/
theorem isSquareReplacement_pieces {L' : Link} {place : L.Piece p → ℝ → Fin L'.numComponents × ℝ}
    (hcover : ∀ q, ∃ β, ∃ a ∈ Ico 0 (pieceLength β), SameParam (place β a) q)
    (hmeet : ∀ β β' a a', a ∈ Ico 0 (pieceLength β) → a' ∈ Ico 0 (pieceLength β') →
      L'.shadow (place β a).1 (place β a).2 = L'.shadow (place β' a').1 (place β' a').2 →
        β = β' ∧ a = a' ∨ K.IsMiddle β a ∧ K.IsMiddle β' a')
    (hcurve : ∀ β a, a ∈ Ico 0 (pieceLength β) →
      L'.curve (place β a).1 (place β a).2 = K.pieceCurve β a) :
    K.IsSquareReplacement L' K.corner := by
  have hr := K.radius_pos
  refine ⟨fun x => ⟨?_, ?_⟩, fun q q' h hne hq => ?_⟩
  · rintro ⟨i, t, rfl⟩
    obtain ⟨β, a, ha, hs⟩ := hcover (i, t)
    rw [L'.curve_eq_of_sameParam hs, hcurve β a ha]
    by_cases hm : K.IsMiddle β a
    · rw [(K.eventuallyEq_of_isMiddle hm).self_of_nhds]
      exact .inl ⟨⟨_, _, rfl⟩, (K.isMiddle_iff_notMem_square ha).1 hm⟩
    · obtain ⟨b, y, hy, hev, -⟩ := K.exists_corner ha hm
      exact .inr ⟨b, y, hy, by simpa using hev.self_of_nhds.symm⟩
  · rintro (⟨⟨i, t, rfl⟩, hx⟩ | ⟨b, y, hy, rfl⟩)
    · obtain ⟨β, a, ha, hs⟩ := exists_piecePoint (p := p) K.not_sameParam (i, t)
      have hm : K.IsMiddle β a := (K.isMiddle_iff_notMem_square ha).2 (by
        rw [← L.shadow_eq_of_sameParam hs]; exact hx)
      refine ⟨(place β a).1, (place β a).2, ?_⟩
      rw [hcurve β a ha, (K.eventuallyEq_of_isMiddle hm).self_of_nhds]
      exact (L.curve_eq_of_sameParam hs).symm
    · obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
      rcases le_or_gt 0 y with h0 | h0
      · have hl := K.radius_lt b
        refine ⟨(place (.inr b) y).1, (place (.inr b) y).2, ?_⟩
        rw [hcurve _ _ ⟨h0, by linarith⟩]
        exact if_pos (by linarith)
      · set b' := !L.endBranch p b
        have hl := K.radius_lt b'
        refine ⟨(place (.inr b') (pieceLength (.inr b' : L.Piece p) + y)).1,
          (place (.inr b') (pieceLength (.inr b' : L.Piece p) + y)).2, ?_⟩
        rw [hcurve _ _ ⟨by linarith, by linarith⟩]
        refine (if_neg (by linarith)).trans ?_
        rw [add_sub_cancel_left, show (!L.endBranch p b') = b by
          simp [b', endBranch_not_endBranch]]
  · obtain ⟨β, a, ha, hs⟩ := hcover q
    obtain ⟨β', a', ha', hs'⟩ := hcover q'
    rw [L'.shadow_eq_of_sameParam hs, L'.shadow_eq_of_sameParam hs'] at h
    rcases hmeet β β' a a' ha ha' h with ⟨rfl, rfl⟩ | ⟨hm, -⟩
    · exact hne (hs.symm.trans hs')
    rw [L'.shadow_eq_of_sameParam hs] at hq
    simp only [shadow, hcurve β a ha, (K.eventuallyEq_of_isMiddle hm).self_of_nhds] at hq
    exact (K.isMiddle_iff_notMem_square ha).1 hm hq

/-- A link placed on the smoothed pieces runs along them on a neighbourhood of each point and
consists of their points. -/
theorem image_eq_and_germ {L' : Link} {place : L.Piece p → ℝ → Fin L'.numComponents × ℝ}
    (haff : ∀ β, ∃ (i : Fin L'.numComponents) (o μ : ℝ), 0 < μ ∧ ∀ a, place β a = (i, o + μ * a))
    (hcover : ∀ q, ∃ β, ∃ a ∈ Ico 0 (pieceLength β), SameParam (place β a) q)
    (hcurve : ∀ β a, a ∈ Ioo (-K.radius) (pieceLength β) →
      L'.curve (place β a).1 (place β a).2 = K.pieceCurve β a) :
    L'.image = (⋃ β, K.pieceCurve β '' Ico 0 (pieceLength β)) ∧
      ∀ β, ∀ a ∈ Ico 0 (pieceLength β), ∃ (i : Fin L'.numComponents) (o μ : ℝ), 0 < μ ∧
        ∀ᶠ x in 𝓝 a, L'.curve i (o + μ * x) = K.pieceCurve β x := by
  have hr := K.radius_pos
  refine ⟨Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun β => ?_), fun β a ha => ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨β, a, ha, hs⟩ := hcover (i, t)
    refine mem_iUnion.2 ⟨β, a, ha, ?_⟩
    rw [← hcurve β a ⟨by linarith [ha.1], ha.2⟩]
    exact (L'.curve_eq_of_sameParam hs).symm
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_iUnion.2 ⟨_, _, hcurve β a ⟨by linarith [ha.1], ha.2⟩⟩
  · obtain ⟨i, o, μ, hμ, hpl⟩ := haff β
    refine ⟨i, o, μ, hμ, ?_⟩
    filter_upwards [Ioo_mem_nhds (show -K.radius < a by linarith [ha.1]) ha.2] with x hx
    simpa only [hpl] using hcurve β x hx

end Port.Link.CornerData
