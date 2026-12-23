/-
Pushing the part of the bands about the flat discs beyond one quarter onto the whole bands.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatSetCompact
import Canon.Lemmas.Links5.Proofs.CutAlongDiscs.Offset

/-!
# Closing the gap left by the bands

The open bands of half width one quarter about the flat discs leave a gap.  Pushing the points near
a disc along the segments across it closes the gap: the points at the distance one quarter reach the
disc and those beyond three eighths stay.  This maps what the bands leave onto the whole space,
two-to-one over the discs and one-to-one elsewhere.

## Main definitions and results

* `Links5.pinch`: the movement of the offsets.
* `Links5.collapse`: the map of the space.
* `Links5.collapse_eq_iff`, `Links5.collapse_eq_iff_of_not`: the points pushed to a given one.
* `Links5.continuous_collapse`: the map is continuous.
-/

open Set Function Topology Filter NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy Manifold3 AbstractSimplicialComplex

noncomputable section

namespace Links5

/-- The movement of the offsets: it takes one quarter to zero and stays beyond three eighths. -/
def pinch (r : ℝ) : ℝ := max 0 (min r (3 * r - 3 / 4)) + min 0 (max r (3 * r + 3 / 4))

/-- The movement is continuous. -/
theorem continuous_pinch : Continuous pinch := by
  unfold pinch
  fun_prop

/-- The movement of an offset that is not negative. -/
theorem pinch_of_nonneg {r : ℝ} (hr : 0 ≤ r) : pinch r = max 0 (min r (3 * r - 3 / 4)) := by
  rw [pinch, min_eq_left (le_max_of_le_left hr), add_zero]

/-- The movement is odd. -/
theorem pinch_neg (r : ℝ) : pinch (-r) = -pinch r := by
  rw [pinch, pinch, neg_add, ← min_neg_neg, ← max_neg_neg, ← max_neg_neg, ← min_neg_neg,
    add_comm]
  ring_nf

/-- An offset beyond three eighths stays. -/
theorem pinch_eq_self {r : ℝ} (hr : 3 / 8 ≤ |r|) : pinch r = r := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h] at hr
    rw [pinch_of_nonneg h, min_eq_left (by linarith), max_eq_right h]
  · rw [abs_of_nonpos h] at hr
    rw [← neg_neg r, pinch_neg, pinch_of_nonneg (neg_nonneg.2 h), min_eq_left (by linarith),
      max_eq_right (neg_nonneg.2 h)]

/-- The movement does not increase the distance from the disc. -/
theorem abs_pinch_le (r : ℝ) : |pinch r| ≤ |r| := by
  rcases le_total 0 r with h | h
  · rw [pinch_of_nonneg h, abs_of_nonneg (le_max_left _ _), abs_of_nonneg h]
    exact max_le h (min_le_left _ _)
  · rw [← neg_neg r, pinch_neg, pinch_of_nonneg (neg_nonneg.2 h), abs_neg,
      abs_of_nonneg (le_max_left _ _), neg_neg, abs_of_nonpos h]
    exact max_le (neg_nonneg.2 h) (min_le_left _ _)

/-- Beyond one quarter on the positive side the movement is increasing. -/
theorem pinch_of_le {r : ℝ} (hr : 1 / 4 ≤ r) : pinch r = min r (3 * r - 3 / 4) := by
  rw [pinch_of_nonneg (by linarith), max_eq_right (le_min (by linarith) (by linarith))]

/-- Beyond one quarter the movement only takes the offset one quarter to zero. -/
theorem pinch_eq_zero_iff {r : ℝ} (hr : 1 / 4 ≤ |r|) : pinch r = 0 ↔ |r| = 1 / 4 := by
  have key : ∀ {r : ℝ}, 1 / 4 ≤ r → (pinch r = 0 ↔ r = 1 / 4) := fun {r} hr => by
    rw [pinch_of_le hr, min_def]
    split_ifs <;> constructor <;> intro h <;> linarith
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h] at hr ⊢
    exact key hr
  · rw [abs_of_nonpos h] at hr ⊢
    rw [← key hr, pinch_neg, neg_eq_zero]

/-- Beyond one quarter the movement is one-to-one except at the two offsets that go to zero. -/
theorem eq_of_pinch_eq {r r' : ℝ} (hr : 1 / 4 ≤ |r|) (hr' : 1 / 4 ≤ |r'|)
    (h : pinch r = pinch r') (h0 : pinch r ≠ 0) : r = r' := by
  have hpos : ∀ {r : ℝ}, 1 / 4 ≤ r → 0 ≤ pinch r := fun {r} hr => by
    rw [pinch_of_le hr]
    exact le_min (by linarith) (by linarith)
  have key : ∀ {r r' : ℝ}, 1 / 4 ≤ r → 1 / 4 ≤ r' → pinch r = pinch r' → r = r' :=
    fun {r r'} hr hr' h => by
      rw [pinch_of_le hr, pinch_of_le hr', min_def, min_def] at h
      split_ifs at h <;> linarith
  rcases le_abs'.1 hr with h1 | h1 <;> rcases le_abs'.1 hr' with h2 | h2
  · refine neg_injective (key (by linarith) (by linarith) ?_)
    rw [pinch_neg, pinch_neg, h]
  · have h3 := hpos (r := -r) (by linarith)
    rw [pinch_neg] at h3
    exact absurd (le_antisymm (by linarith) (h ▸ hpos h2)) h0
  · have h3 := hpos (r := -r') (by linarith)
    rw [pinch_neg] at h3
    exact absurd (le_antisymm (by linarith) (hpos h1)) h0
  · exact key h1 h2 h

/-- Every small offset is reached from beyond one quarter. -/
theorem exists_pinch_eq {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ r, 1 / 4 ≤ |r| ∧ |r| < 1 / 2 ∧ pinch r = c := by
  have key : ∀ {c : ℝ}, 0 ≤ c → c < 1 / 2 → ∃ r, 1 / 4 ≤ r ∧ r < 1 / 2 ∧ pinch r = c :=
    fun {c} h0 h => by
      rcases le_total c (3 / 8) with h1 | h1
      · refine ⟨(c + 3 / 4) / 3, by linarith, by linarith, ?_⟩
        rw [pinch_of_le (by linarith), min_eq_right (by linarith)]
        ring
      · exact ⟨c, by linarith, h, pinch_eq_self (by rwa [abs_of_nonneg h0])⟩
  rcases le_total 0 c with h | h
  · obtain ⟨r, h1, h2, h3⟩ := key h (by rwa [abs_of_nonneg h] at hc)
    exact ⟨r, by rwa [abs_of_nonneg (by linarith)], by rwa [abs_of_nonneg (by linarith)], h3⟩
  · obtain ⟨r, h1, h2, h3⟩ := key (neg_nonneg.2 h) (by rwa [abs_of_nonpos h] at hc)
    exact ⟨-r, by rwa [abs_neg, abs_of_nonneg (by linarith)],
      by rwa [abs_neg, abs_of_nonneg (by linarith)], by rw [pinch_neg, h3, neg_neg]⟩

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ} {w p q : Fin (d.1 + 1) → ℝ}

open Classical in
/-- The points near the flat discs pushed towards them along the segments across them. -/
def collapse (V : Fin m → Fin 4 → Fin (d.1 + 1)) (x : Fin m × Fin 10 → ℕ)
    (p : Fin (d.1 + 1) → ℝ) : Fin (d.1 + 1) → ℝ :=
  if h : ∃ w, IsOffset V x w p then slide h.choose p (pinch (∑ i, p i * h.choose i)) else p

/-- The map near the discs. -/
theorem IsOffset.collapse_eq (hx : IsLabelledNumbers V x) (h : IsOffset V x w p) {t : Fin m}
    {v : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = p) :
    collapse V x p = slide w p (pinch (∑ i, p i * w i)) := by
  have he : ∃ w, IsOffset V x w p := ⟨w, h⟩
  obtain ⟨s, hs, h1, h2⟩ := h.exists_sign hx he.choose_spec hv
  rw [collapse, dif_pos he, h2, h1]
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, pinch_neg, neg_neg]

/-- The map far from the discs. -/
theorem collapse_of_not (h : ¬∃ w, IsOffset V x w p) : collapse V x p = p := dif_neg h

/-- A pushed point near the discs has a pushed offset. -/
theorem IsOffset.collapse (hx : IsLabelledNumbers V x) (h : IsOffset V x w p) {t : Fin m}
    {v : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = p) :
    IsOffset V x w (collapse V x p) ∧
      (∃ u : stdSimplex ℝ (Fin 4), placeMap V t u = Links5.collapse V x p) ∧
      ∑ i, Links5.collapse V x p i * w i = pinch (∑ i, p i * w i) := by
  obtain ⟨hb, hlt⟩ := h.isBetween hx hv
  have hs := (abs_pinch_le _).trans_lt hlt
  rw [h.collapse_eq hx hv]
  obtain ⟨h1, h2⟩ := h.isOffset_slide hx hv hs
  exact ⟨h1, h2, hb.level_slide⟩

section Space

variable (hx : IsLabelledNumbers V x)
  (hspace : tetrahedraSpace d = ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
include hx hspace

/-- The map keeps the space. -/
theorem collapse_mem (hp : p ∈ tetrahedraSpace d) : collapse V x p ∈ tetrahedraSpace d := by
  by_cases h : ∃ w, IsOffset V x w p
  · obtain ⟨w, hw⟩ := h
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using hp
    obtain ⟨-, ⟨u, hu⟩, -⟩ := hw.collapse hx hv
    exact hspace.superset (mem_iUnion.2 ⟨t, u, mem_univ _, hu⟩)
  · rwa [collapse_of_not h]

/-- Near the discs the bands leave the points whose offset is at least one quarter. -/
theorem IsOffset.mem_cutComplement_iff (hp : p ∈ tetrahedraSpace d) (hw : IsOffset V x w p) :
    p ∈ cutComplement V x ↔ 1 / 4 ≤ |∑ i, p i * w i| := by
  constructor
  · intro h
    obtain ⟨t, v, hv, hvp⟩ := mem_iUnion.1 h
    obtain ⟨k, j, σ, hj, -, hσ, hL⟩ := hw t v hvp
    by_contra! hlt
    refine hv ⟨k, j, hj, ?_⟩
    have hvp' : placeMap V t v = p := hvp
    rwa [← hvp', hL, abs_mul, hσ, one_mul] at hlt
  · intro h
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using hp
    obtain ⟨k, j, σ, hj, hlt, hσ, hL⟩ := hw t v hv
    refine mem_iUnion.2 ⟨t, v, fun ⟨k', j', hj', h'⟩ => ?_, hv⟩
    have h' : |discLevel x t k' v - (j' + 1)| < 1 / 4 := h'
    obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj' hj (h'.trans (by norm_num)) hlt
    rw [← hv, hL, abs_mul, hσ, one_mul] at h
    linarith

/-- Far from the discs the bands leave all points. -/
theorem mem_cutComplement_of_not (hp : p ∈ tetrahedraSpace d) (h : ¬∃ w, IsOffset V x w p) :
    p ∈ cutComplement V x := by
  obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using hp
  refine mem_iUnion.2 ⟨t, v, fun hband => h ?_, hv⟩
  obtain ⟨w, hw⟩ := exists_isOffset hx hspace (v := v) (t := t)
    (hband.imp fun k h => h.imp fun j h => ⟨h.1, lt_trans (show _ < (1 / 4 : ℝ) from h.2)
      (by norm_num)⟩)
  exact ⟨w, hv ▸ hw⟩

/-- **The points pushed to a point near the discs** lie on its segment. -/
theorem collapse_eq_iff (hp : p ∈ tetrahedraSpace d) (hq : q ∈ tetrahedraSpace d)
    (h : IsOffset V x w q) : p ∈ cutComplement V x ∧ collapse V x p = q ↔
      ∃ r, 1 / 4 ≤ |r| ∧ |r| < 1 / 2 ∧ pinch r = ∑ i, q i * w i ∧ slide w q r = p := by
  obtain ⟨u, b, -, hb⟩ := by simpa only [hspace, mem_iUnion, mem_image] using hq
  constructor
  · rintro ⟨hpc, rfl⟩
    have hoff : ∃ w, IsOffset V x w p := by
      by_contra hno
      rw [collapse_of_not hno] at h
      exact hno ⟨w, h⟩
    obtain ⟨w', hw'⟩ := hoff
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using hp
    obtain ⟨hw1, -, hw3⟩ := hw'.collapse hx hv
    obtain ⟨hbet, hlt⟩ := hw'.isBetween hx hv
    have h4 := (hw'.mem_cutComplement_iff hx hspace hp).1 hpc
    obtain ⟨s, hs, h1, h2⟩ := h.exists_sign hx hw1 hb
    have hs2 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    refine ⟨s * ∑ i, p i * w' i, ?_, ?_, ?_, ?_⟩
    · rwa [abs_mul, hs2, one_mul]
    · rwa [abs_mul, hs2, one_mul]
    · rw [hw3] at h1
      rcases hs with rfl | rfl
      · rw [one_mul, h1, one_mul]
      · rw [neg_one_mul, pinch_neg, h1, neg_one_mul, neg_neg]
    · rw [← h2, hw'.collapse_eq hx hv,
        hbet.slide_slide ((abs_pinch_le _).trans_lt (hlt.trans (by norm_num))), hbet.slide_self]
  · rintro ⟨r, h1, h2, h3, rfl⟩
    obtain ⟨hbet, hlt⟩ := h.isBetween hx hb
    obtain ⟨hw, a, ha⟩ := h.isOffset_slide hx hb h2
    refine ⟨(hw.mem_cutComplement_iff hx hspace hp).2 (by rwa [hbet.level_slide]), ?_⟩
    rw [hw.collapse_eq hx ha, hbet.level_slide, h3, hbet.slide_slide (h2.trans (by norm_num)),
      hbet.slide_self]

/-- The points pushed to a point far from the discs. -/
theorem collapse_eq_iff_of_not (hp : p ∈ tetrahedraSpace d) (hq : ¬∃ w, IsOffset V x w q) :
    collapse V x p = q ↔ p = q := by
  constructor
  · rintro rfl
    by_cases h : ∃ w, IsOffset V x w p
    · obtain ⟨w, hw⟩ := h
      obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using hp
      exact absurd ⟨w, (hw.collapse hx hv).1⟩ hq
    · exact (collapse_of_not h).symm
  · rintro rfl
    exact collapse_of_not hq

/-- The map is continuous. -/
theorem continuous_collapse :
    Continuous fun p : tetrahedraSpace d => collapse V x (p : Fin (d.1 + 1) → ℝ) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have htet : ∀ q : tetrahedraSpace d, ∃ t, ∃ v : stdSimplex ℝ (Fin 4),
      placeMap V t v = (q : Fin (d.1 + 1) → ℝ) := fun q => by
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using q.2
    exact ⟨t, v, hv⟩
  by_cases h : ∃ w, IsOffset V x w (p : Fin (d.1 + 1) → ℝ)
  · obtain ⟨w, hw⟩ := h
    obtain ⟨t, v, hv⟩ := htet p
    have hc : ContinuousAt (fun q : tetrahedraSpace d => slide w (q : Fin (d.1 + 1) → ℝ)
        (pinch (∑ i, (q : Fin (d.1 + 1) → ℝ) i * w i))) p :=
      ((hw.isBetween hx hv).1.continuousAt_slide _).comp
        (f := fun q : tetrahedraSpace d => ((q : Fin (d.1 + 1) → ℝ),
          pinch (∑ i, (q : Fin (d.1 + 1) → ℝ) i * w i)))
        (continuous_subtype_val.prodMk
          (continuous_pinch.comp (continuous_level w))).continuousAt
    refine hc.congr ?_
    filter_upwards [hw.eventually hx hspace] with q hq
    obtain ⟨t, v, hv⟩ := htet q
    exact (hq.collapse_eq hx hv).symm
  · have hband : ∀ t, IsClosed (flatBand x t {r | |r| ≤ 3 / 8}) := fun t => by
      rw [show flatBand x t {r | |r| ≤ 3 / 8} =
          ⋃ (k : Fin 7) (j : Fin (x (t, k.castLE (by norm_num)))),
            {y : stdSimplex ℝ (Fin 4) | |discLevel x t k y - ((j : ℕ) + 1)| ≤ 3 / 8} by
        ext y
        simp [flatBand, Fin.exists_iff]]
      exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun j =>
        isClosed_le ((continuous_discLevel x t k).sub continuous_const).abs continuous_const
    have hT : IsClosed (Subtype.val ⁻¹' (⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) ''
        flatBand x t {r | |r| ≤ 3 / 8}) : Set (tetrahedraSpace d)) :=
      (isClosed_iUnion_of_finite fun t => ((hband t).isCompact.image
        ((placeMap V t).continuous_of_finiteDimensional.comp
          continuous_subtype_val)).isClosed).preimage continuous_subtype_val
    have hpT : p ∉ (Subtype.val ⁻¹' (⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) ''
        flatBand x t {r | |r| ≤ 3 / 8}) : Set (tetrahedraSpace d)) := fun hp => by
      obtain ⟨t, v, hv, hvp⟩ := mem_iUnion.1 hp
      obtain ⟨w, hw⟩ := exists_isOffset hx hspace (t := t) (v := v)
        (hv.imp fun k h => h.imp fun j h => ⟨h.1, lt_of_le_of_lt (show _ ≤ (3 / 8 : ℝ) from h.2)
          (by norm_num)⟩)
      exact h ⟨w, hvp ▸ hw⟩
    refine continuous_subtype_val.continuousAt.congr ?_
    filter_upwards [hT.isOpen_compl.mem_nhds hpT] with q hq
    by_cases hoff : ∃ w, IsOffset V x w (q : Fin (d.1 + 1) → ℝ)
    · obtain ⟨w, hw⟩ := hoff
      obtain ⟨t, v, hv⟩ := htet q
      obtain ⟨k, j, σ, hj, -, hσ, hL⟩ := hw t v hv
      have hlt : 3 / 8 ≤ |∑ i, (q : Fin (d.1 + 1) → ℝ) i * w i| := by
        by_contra! hlt
        rw [← hv, hL, abs_mul, hσ, one_mul] at hlt
        exact hq (mem_iUnion.2 ⟨t, v, ⟨k, j, hj, hlt.le⟩, hv⟩)
      rw [hw.collapse_eq hx hv, pinch_eq_self hlt, (hw.isBetween hx hv).1.slide_self]
    · exact (collapse_of_not hoff).symm

end Space

end Links5
