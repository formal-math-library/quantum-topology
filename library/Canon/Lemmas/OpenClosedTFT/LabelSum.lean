/-
The labels at the two ends of the open string boundaries of a surface.
-/
import Canon.Lemmas.OpenClosedTFT.SegmentEnds
import Canon.Lemmas.OpenClosedTFT.SumSurface

/-!
# The labels along the boundary of an open-closed surface

Along a boundary circle that is cut into segments open string boundaries and boundary-sector curves
alternate.  So the differences of a function of the labels at the two ends of the open string
boundaries, all of them run along the boundary of the surface, add up to zero.

## Main results

* `OpenClosedTFT.sum_labelValue_eq_zero`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface

variable {L : Type*} {A : Type*} [AddCommGroup A]

/-- The value at a boundary point of a function of the labels: the value of the label of the
boundary-sector curve through the point. -/
def labelValue (S : OpenClosedBorderedSurface L) (q : L → A) (z : S.W) : A :=
  open Classical in
  if h : ∃ c j, S.label j = some c ∧ z ∈ (S.piece j).carrier then q h.choose else 0

/-- At a point of a boundary-sector curve the value is that of its label. -/
theorem labelValue_eq (S : OpenClosedBorderedSurface L) (q : L → A) {z : S.W} {c : L}
    {j : Fin S.n} (hj : S.label j = some c) (hz : z ∈ (S.piece j).carrier) :
    labelValue S q z = q c := by
  have h : ∃ c j, S.label j = some c ∧ z ∈ (S.piece j).carrier := ⟨c, j, hj, hz⟩
  obtain ⟨j', hj', hz'⟩ := h.choose_spec
  have hjj : j' = j := by
    by_contra hne
    have h1 := (S.meet j' j hne z ⟨hz', hz⟩).2
    rw [hj, hj'] at h1
    simp at h1
  rw [labelValue, dif_pos h]
  rw [hjj, hj] at hj'
  exact congrArg q (Option.some.inj hj').symm

/-- The difference of the values of the labels at the ends of the open string boundaries, each run
along the boundary of the surface, adds up to zero. -/
theorem sum_labelValue_eq_zero (S : OpenClosedBorderedSurface L) (q : L → A)
    {lo hi : Fin S.n → S.W}
    (he : ∀ k, (S.piece k).ends.Nonempty → (S.piece k).ends = {lo k, hi k})
    (hne : ∀ k j, (S.piece k).ends.Nonempty → (S.piece j).ends.Nonempty → k ≠ j →
      lo k ≠ lo j ∧ hi k ≠ hi j) :
    open Classical in ∑ k with S.label k = none ∧ (S.piece k).ends.Nonempty,
      (labelValue S q (lo k) - labelValue S q (hi k)) = 0 := by
  classical
  -- an end of a segment is the other end of another segment, of the other kind
  have next : ∀ k, (S.piece k).ends.Nonempty →
      (∃ j, (S.piece j).ends.Nonempty ∧ hi j = lo k ∧ (S.label j = none ↔ S.label k ≠ none)) ∧
        ∃ j, (S.piece j).ends.Nonempty ∧ lo j = hi k ∧ (S.label j = none ↔ S.label k ≠ none) := by
    intro k hk
    have h1 : ∀ z ∈ (S.piece k).ends, ∃ j, j ≠ k ∧ z ∈ (S.piece j).ends ∧
        (S.label j = none ↔ S.label k ≠ none) := fun z hz => by
      obtain ⟨j, hj, hz'⟩ := S.ends_subset k z hz
      exact ⟨j, hj, S.meet j k hj z ⟨hz', ends_subset_carrier' S k hz⟩⟩
    constructor
    · obtain ⟨j, hj, hz, hl⟩ := h1 (lo k) (by rw [he k hk]; exact Or.inl rfl)
      have hjn : (S.piece j).ends.Nonempty := ⟨_, hz⟩
      rw [he j hjn] at hz
      rcases hz with e | e
      · exact absurd e.symm (hne j k hjn hk hj).1
      · exact ⟨j, hjn, e.symm, hl⟩
    · obtain ⟨j, hj, hz, hl⟩ := h1 (hi k) (by rw [he k hk]; exact Or.inr rfl)
      have hjn : (S.piece j).ends.Nonempty := ⟨_, hz⟩
      rw [he j hjn] at hz
      rcases hz with e | e
      · exact ⟨j, hjn, e.symm, hl⟩
      · exact absurd (show hi j = hi k from (mem_singleton_iff.1 e).symm) (hne j k hjn hk hj).2
  set K := Finset.univ.filter fun k => S.label k = none ∧ (S.piece k).ends.Nonempty with hK
  set J := Finset.univ.filter fun k => S.label k ≠ none ∧ (S.piece k).ends.Nonempty with hJ
  have hmemK : ∀ k, k ∈ K ↔ S.label k = none ∧ (S.piece k).ends.Nonempty := fun k => by simp [hK]
  have hmemJ : ∀ k, k ∈ J ↔ S.label k ≠ none ∧ (S.piece k).ends.Nonempty := fun k => by simp [hJ]
  have hlo : ∀ F : Finset (Fin S.n), (∀ k ∈ F, (S.piece k).ends.Nonempty) →
      Set.InjOn lo F ∧ Set.InjOn hi F := fun F hF =>
    ⟨fun k hk j hj e => by_contra fun h => (hne k j (hF k hk) (hF j hj) h).1 e,
      fun k hk j hj e => by_contra fun h => (hne k j (hF k hk) (hF j hj) h).2 e⟩
  have hKn := hlo K fun k hk => ((hmemK k).1 hk).2
  have hJn := hlo J fun k hk => ((hmemJ k).1 hk).2
  have h1 : K.image lo = J.image hi := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, e, hl⟩ := (next k ((hmemK k).1 hk).2).1
      refine ⟨j, (hmemJ j).2 ⟨fun h => (hl.1 h) ((hmemK k).1 hk).1, hj⟩, e⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, e, hl⟩ := (next k ((hmemJ k).1 hk).2).2
      exact ⟨j, (hmemK j).2 ⟨hl.2 ((hmemJ k).1 hk).1, hj⟩, e⟩
  have h2 : K.image hi = J.image lo := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, e, hl⟩ := (next k ((hmemK k).1 hk).2).2
      refine ⟨j, (hmemJ j).2 ⟨fun h => (hl.1 h) ((hmemK k).1 hk).1, hj⟩, e⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, e, hl⟩ := (next k ((hmemJ k).1 hk).2).1
      exact ⟨j, (hmemK j).2 ⟨hl.2 ((hmemJ k).1 hk).1, hj⟩, e⟩
  have h3 : ∀ j ∈ J, labelValue S q (hi j) = labelValue S q (lo j) := fun j hj => by
    obtain ⟨hl, hn⟩ := (hmemJ j).1 hj
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hl
    have h4 : ∀ z ∈ ({lo j, hi j} : Set S.W), labelValue S q z = q c := fun z hz =>
      labelValue_eq S q hc (ends_subset_carrier' S j (by rw [he j hn]; exact hz))
    rw [h4 _ (Or.inl rfl), h4 _ (Or.inr rfl)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_image (f := labelValue S q) hKn.1,
    ← Finset.sum_image (f := labelValue S q) hKn.2, h1, h2, Finset.sum_image hJn.2,
    Finset.sum_image hJn.1, Finset.sum_congr rfl h3, sub_self]

end OpenClosedTFT
