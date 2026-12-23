/-
The boundary of the closed annulus with closed arcs of one boundary circle removed: its
components, and which of them are circles.
-/
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Skein.BoundaryEdgeSurface

/-!
# The boundary of the annulus with arcs of one circle removed

The boundary of the closed annulus `circle × [0, 1]` is the union of the circles `circle × {0}`
and `circle × {1}`.  This file removes from it closed arcs `annulusEdge t₀ t₁` of the circle
`circle × {0}` and works out the components of what is left: the circle `circle × {1}`, and the
open arcs `annulusPt '' Ioo a b` of the circle `circle × {0}` between consecutive removed arcs.
It names no notion built on marked surfaces other than `Skein.BoundaryEdgeSurface`.

## Main statements

* `Surface.CutExamples.eq_of_annulusPt_eq`: two angles that differ by less than `2 π` and give
  the same point of the circle `circle × {0}` are equal.
* `Surface.CutExamples.connectedComponentIn_boundary_diff_annulusPt`,
  `Surface.CutExamples.connectedComponentIn_boundary_diff_annulusTopPt`: the component of a point
  in the boundary with a set of the circle `circle × {0}` removed.
* `Surface.CutExamples.setOf_connectedComponentIn_boundary_diff_pair`,
  `Surface.CutExamples.setOf_connectedComponentIn_boundary_diff_single`,
  `Surface.CutExamples.setOf_connectedComponentIn_boundary_annulus`: the components of the
  boundary with two arcs, one arc and no arc removed.
* `Surface.CutExamples.nonempty_homeomorph_image_annulusPt_Ioo`: an open arc is homeomorphic to
  the open unit interval; `Surface.CutExamples.nonempty_homeomorph_range_annulusTopPt`,
  `Surface.CutExamples.nonempty_homeomorph_range_annulusPt`: the two circles are homeomorphic to
  the circle; neither kind is homeomorphic to the other.
* `Surface.CutExamples.nonempty_boundaryEdgeSurface_annulus`: a finite set of pairwise disjoint
  short arcs of the circle `circle × {0}` is the set of boundary edges of a marked surface on
  the annulus.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Surface.CutExamples

open Skein

/-! ### Angles -/

/-- The parametrisation of the circle `circle × {0}` by the angle has period `2 π`. -/
theorem periodic_annulusPt : Function.Periodic annulusPt (2 * π) := fun t => by
  unfold annulusPt
  rw [Circle.periodic_exp t]

/-- The angles `2 π` and `0` give the same point of the circle `circle × {0}`. -/
theorem annulusPt_two_pi : annulusPt (2 * π) = annulusPt 0 := by
  simpa using periodic_annulusPt 0

/-- Two angles that differ by less than `2 π` and give the same point of the circle
`circle × {0}` are equal. -/
theorem eq_of_annulusPt_eq {s t : ℝ} (h : annulusPt s = annulusPt t) (hst : |s - t| < 2 * π) :
    s = t := by
  have h1 : Circle.exp s = Circle.exp t :=
    congrArg Prod.fst ((Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [(abs_lt.1 hst).1, (abs_lt.1 hst).2]
    · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith [(abs_lt.1 hst).1, (abs_lt.1 hst).2]
  rw [hm0] at hm
  simpa using hm

/-- A point of the circle `circle × {0}` whose angle is not in `[t₀, t₁]`, but is within `2 π`
of all of its points, is not on the arc `annulusEdge t₀ t₁`. -/
theorem annulusPt_notMem_annulusEdge {t₀ t₁ t : ℝ} (h : t ∉ Icc t₀ t₁) (h₁ : t₁ - 2 * π < t)
    (h₂ : t < t₀ + 2 * π) : annulusPt t ∉ annulusEdge t₀ t₁ := by
  rintro ⟨u, hu, hut⟩
  have := eq_of_annulusPt_eq hut (abs_lt.2 ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩)
  exact h (this ▸ hu)

/-- The circle `circle × {0}` is the set of the points of height `0`. -/
theorem range_annulusPt : range annulusPt = annulusHeight ⁻¹' {0} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact annulusHeight_annulusPt t
  · intro hz
    obtain ⟨t, rfl⟩ := exists_eq_annulusPt hz
    exact mem_range_self t

/-- The circle `circle × {1}` is the set of the points of height `1`. -/
theorem range_annulusTopPt : range annulusTopPt = annulusHeight ⁻¹' {1} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact annulusHeight_annulusTopPt t
  · intro hz
    obtain ⟨t, rfl⟩ := exists_eq_annulusTopPt hz
    exact mem_range_self t

/-- The circle `circle × {1}` is closed. -/
theorem isClosed_range_annulusTopPt : IsClosed (range annulusTopPt) := by
  rw [range_annulusTopPt]
  exact isClosed_singleton.preimage continuous_annulusHeight

/-- The circle `circle × {0}` is closed. -/
theorem isClosed_range_annulusPt : IsClosed (range annulusPt) := by
  rw [range_annulusPt]
  exact isClosed_singleton.preimage continuous_annulusHeight

/-- The two boundary circles are disjoint. -/
theorem disjoint_range_annulusPt_range_annulusTopPt :
    Disjoint (range annulusPt) (range annulusTopPt) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
  exact annulusTopPt_ne_annulusPt u t hu

/-- The two boundary circles are different sets. -/
theorem range_annulusTopPt_ne_range_annulusPt : range annulusTopPt ≠ range annulusPt := by
  intro h
  have h0 : annulusTopPt 0 ∈ range annulusPt := h ▸ mem_range_self 0
  obtain ⟨t, ht⟩ := h0
  exact annulusTopPt_ne_annulusPt 0 t ht.symm

/-! ### Open arcs of the circle `circle × {0}` -/

/-- The closure of the open arc with the angles in `(a, b)` is the closed arc with the angles
in `[a, b]`. -/
theorem closure_image_annulusPt_Ioo {a b : ℝ} (hab : a < b) :
    closure (annulusPt '' Ioo a b) = annulusPt '' Icc a b := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image continuous_annulusPt).isClosed
  · rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image continuous_annulusPt

/-- The closed arc with the angles in `[a, b]`, shorter than the whole circle, is the open arc
together with its two end points. -/
theorem image_annulusPt_Icc_diff {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    annulusPt '' Icc a b \ annulusPt '' Ioo a b = {annulusPt a, annulusPt b} := by
  ext z
  simp only [mem_sdiff, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl (by rw [h])
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inr (by rw [h'])
    · exact (hn ⟨t, ⟨h, h'⟩, rfl⟩).elim
  · rintro (rfl | rfl)
    · refine ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, ?_⟩
      rintro ⟨t, ht, h⟩
      have := eq_of_annulusPt_eq h
        (abs_lt.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
      linarith [ht.1]
    · refine ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ?_⟩
      rintro ⟨t, ht, h⟩
      have := eq_of_annulusPt_eq h
        (abs_lt.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
      linarith [ht.2]

/-- The two end points of an arc shorter than the whole circle are different. -/
theorem annulusPt_ne_of_lt {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    annulusPt a ≠ annulusPt b := fun h =>
  hab.ne (eq_of_annulusPt_eq h (abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩))

/-- The closure of an open arc shorter than the whole circle has exactly two points outside the
arc. -/
theorem ncard_closure_image_annulusPt_Ioo_diff {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    (closure (annulusPt '' Ioo a b) \ annulusPt '' Ioo a b).ncard = 2 := by
  rw [closure_image_annulusPt_Ioo hab, image_annulusPt_Icc_diff hab hb]
  exact ncard_pair (annulusPt_ne_of_lt hab hb)

/-- An open arc of the circle `circle × {0}` with the angles in an interval shorter than `2 π`
is homeomorphic to the open unit interval. -/
theorem nonempty_homeomorph_image_annulusPt_Ioo {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    Nonempty (↥(annulusPt '' Ioo a b) ≃ₜ Ioo (0 : ℝ) 1) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hg : Topology.IsClosedEmbedding
      (fun u : Icc (0 : ℝ) 1 => annulusPt (a + u * (b - a))) := by
    refine Continuous.isClosedEmbedding (continuous_annulusPt.comp (by fun_prop)) ?_
    intro u v h
    have hu := u.2
    have hv := v.2
    have h1 : ((u : ℝ) - v) * (b - a) ≤ b - a := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - (u - v) by linarith [hu.2, hv.1]) hba.le]
    have h2 : -(b - a) ≤ ((u : ℝ) - v) * (b - a) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + (u - v) by linarith [hu.1, hv.2]) hba.le]
    have h3 := eq_of_annulusPt_eq h (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact Subtype.ext (mul_right_cancel₀ hba.ne' (add_left_cancel h3))
  have hf : Topology.IsEmbedding (fun u : Ioo (0 : ℝ) 1 => annulusPt (a + u * (b - a))) :=
    hg.isEmbedding.comp (Topology.IsEmbedding.inclusion Ioo_subset_Icc_self)
  have hr : range (fun u : Ioo (0 : ℝ) 1 => annulusPt (a + u * (b - a))) =
      annulusPt '' Ioo a b := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨(t - a) / (b - a), div_pos (sub_pos.2 ht.1) hba,
        (div_lt_one hba).2 (by linarith [ht.2])⟩, ?_⟩
      have : a + (t - a) / (b - a) * (b - a) = t := by
        rw [div_mul_cancel₀ _ hba.ne']
        ring
      simp only [this]
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- No compact set is homeomorphic to the open unit interval. -/
theorem not_nonempty_homeomorph_Ioo_of_isCompact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) : ¬ Nonempty (↥s ≃ₜ Ioo (0 : ℝ) 1) := by
  rintro ⟨e⟩
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  have : CompactSpace (Ioo (0 : ℝ) 1) := e.compactSpace
  have h := isCompact_Ioo_iff.1 (isCompact_iff_compactSpace.2 ‹CompactSpace (Ioo (0 : ℝ) 1)›)
  exact not_le.2 zero_lt_one h

/-- An open arc of the circle `circle × {0}` with the angles in an interval shorter than `2 π`
is not homeomorphic to the circle. -/
theorem not_nonempty_homeomorph_circle_image_annulusPt_Ioo {a b : ℝ} (hab : a < b)
    (hb : b < a + 2 * π) : ¬ Nonempty (↥(annulusPt '' Ioo a b) ≃ₜ Circle) := by
  rintro ⟨e⟩
  have : CompactSpace ↥(annulusPt '' Ioo a b) := e.symm.compactSpace
  exact not_nonempty_homeomorph_Ioo_of_isCompact
    (isCompact_iff_compactSpace.2 ‹CompactSpace ↥(annulusPt '' Ioo a b)›)
    (nonempty_homeomorph_image_annulusPt_Ioo hab hb)

/-- An open arc of the circle `circle × {0}` with the angles in an interval shorter than `2 π`
is not compact. -/
theorem not_isCompact_image_annulusPt_Ioo {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    ¬ IsCompact (annulusPt '' Ioo a b) := fun h =>
  not_nonempty_homeomorph_Ioo_of_isCompact h (nonempty_homeomorph_image_annulusPt_Ioo hab hb)

/-- An open arc of the circle `circle × {0}` with the angles in an interval shorter than `2 π`
is not the whole circle. -/
theorem image_annulusPt_Ioo_ne_range_annulusPt {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    annulusPt '' Ioo a b ≠ range annulusPt := by
  intro h
  have h0 : annulusPt a ∈ annulusPt '' Ioo a b := h ▸ mem_range_self a
  have h1 : annulusPt a ∈ annulusPt '' Icc a b \ annulusPt '' Ioo a b := by
    rw [image_annulusPt_Icc_diff hab hb]
    exact mem_insert _ _
  exact h1.2 h0

/-! ### The two circles -/

/-- The circle `circle × {1}` is homeomorphic to the circle. -/
theorem nonempty_homeomorph_range_annulusTopPt : Nonempty (↥(range annulusTopPt) ≃ₜ Circle) := by
  let e : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Annulus := Manifold.ModelChange.homeomorph _ _ _
  have hf : Topology.IsEmbedding (fun c : Circle => e (c, (⊤ : Set.Icc (0 : ℝ) 1))) :=
    e.isEmbedding.comp (isEmbedding_prodMkLeft (⊤ : Set.Icc (0 : ℝ) 1))
  have hr : range (fun c : Circle => e (c, (⊤ : Set.Icc (0 : ℝ) 1))) = range annulusTopPt := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective c
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, rfl⟩
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- The circle `circle × {0}` is homeomorphic to the circle. -/
theorem nonempty_homeomorph_range_annulusPt : Nonempty (↥(range annulusPt) ≃ₜ Circle) := by
  let e : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Annulus := Manifold.ModelChange.homeomorph _ _ _
  have hf : Topology.IsEmbedding (fun c : Circle => e (c, (⊥ : Set.Icc (0 : ℝ) 1))) :=
    e.isEmbedding.comp (isEmbedding_prodMkLeft (⊥ : Set.Icc (0 : ℝ) 1))
  have hr : range (fun c : Circle => e (c, (⊥ : Set.Icc (0 : ℝ) 1))) = range annulusPt := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective c
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, rfl⟩
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- The circle `circle × {1}` is not homeomorphic to the open unit interval. -/
theorem not_nonempty_homeomorph_Ioo_range_annulusTopPt :
    ¬ Nonempty (↥(range annulusTopPt) ≃ₜ Ioo (0 : ℝ) 1) :=
  not_nonempty_homeomorph_Ioo_of_isCompact isClosed_range_annulusTopPt.isCompact

/-- The circle `circle × {0}` is not homeomorphic to the open unit interval. -/
theorem not_nonempty_homeomorph_Ioo_range_annulusPt :
    ¬ Nonempty (↥(range annulusPt) ≃ₜ Ioo (0 : ℝ) 1) :=
  not_nonempty_homeomorph_Ioo_of_isCompact isClosed_range_annulusPt.isCompact

/-! ### Components of a closed set -/

/-- The components of a closed set are closed. -/
theorem _root_.IsClosed.isClosed_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset F x) hF))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-! ### Components of the boundary with a part of the circle `circle × {0}` removed -/

/-- If the set `E` does not meet the circle `circle × {1}`, this circle is the component of each
of its points in the boundary of the annulus with `E` removed. -/
theorem connectedComponentIn_boundary_diff_annulusTopPt {E : Set Annulus}
    (hE : Disjoint E (range annulusTopPt)) (t : ℝ) :
    connectedComponentIn ((𝓡∂ 2).boundary Annulus \ E) (annulusTopPt t) =
      range annulusTopPt := by
  refine Subset.antisymm ?_ ?_
  · rw [← connectedComponentIn_boundary_annulusTopPt t]
    exact connectedComponentIn_mono _ sdiff_subset
  · refine (isPreconnected_range continuous_annulusTopPt).subset_connectedComponentIn
      (mem_range_self t) ?_
    intro z hz
    exact ⟨boundary_annulus_eq ▸ Or.inr hz, fun hzE => Set.disjoint_left.1 hE hzE hz⟩

/-- Let the open arc with the angles in `(a, b)`, `b ≤ a + 2 π`, of the circle `circle × {0}`
not meet the set `E`, while its two end points lie in `E`.  Then this arc is the component of
each of its points in the boundary of the annulus with `E` removed. -/
theorem connectedComponentIn_boundary_diff_annulusPt {E : Set Annulus} {a b s : ℝ}
    (hb : b ≤ a + 2 * π) (ha : annulusPt a ∈ E) (hbE : annulusPt b ∈ E)
    (hE : Disjoint E (annulusPt '' Ioo a b)) (hs : s ∈ Ioo a b) :
    connectedComponentIn ((𝓡∂ 2).boundary Annulus \ E) (annulusPt s) = annulusPt '' Ioo a b := by
  have hsub : annulusPt '' Ioo a b ⊆ (𝓡∂ 2).boundary Annulus \ E := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨annulusPt_mem_boundary t, fun h => Set.disjoint_left.1 hE h ⟨t, ht, rfl⟩⟩
  refine Subset.antisymm ?_ ((isPreconnected_Ioo.image _
    continuous_annulusPt.continuousOn).subset_connectedComponentIn ⟨s, hs, rfl⟩ hsub)
  intro z hz
  have hKc : IsClosed (annulusPt '' Icc a b) := (isCompact_Icc.image continuous_annulusPt).isClosed
  have hFc : IsClosed (range annulusTopPt ∪ annulusPt '' Icc b (a + 2 * π)) :=
    isClosed_range_annulusTopPt.union (isCompact_Icc.image continuous_annulusPt).isClosed
  have hC := isPreconnected_connectedComponentIn
    (F := (𝓡∂ 2).boundary Annulus \ E) (x := annulusPt s)
  have hCU := connectedComponentIn_subset ((𝓡∂ 2).boundary Annulus \ E) (annulusPt s)
  have hcover : connectedComponentIn ((𝓡∂ 2).boundary Annulus \ E) (annulusPt s) ⊆
      annulusPt '' Icc a b ∪ (range annulusTopPt ∪ annulusPt '' Icc b (a + 2 * π)) := by
    intro w hw
    have hwb := (hCU hw).1
    rw [boundary_annulus_eq] at hwb
    rcases hwb with ⟨u, rfl⟩ | hw'
    · obtain ⟨t, ht, h⟩ := periodic_annulusPt.exists_mem_Ico (by positivity) u a
      rw [h]
      rcases le_or_gt t b with h1 | h1
      · exact Or.inl ⟨t, ⟨ht.1, h1⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨t, ⟨h1.le, ht.2.le⟩, rfl⟩)
    · exact Or.inr (Or.inl hw')
  have hKU : ∀ w ∈ (𝓡∂ 2).boundary Annulus \ E, w ∈ annulusPt '' Icc a b →
      w ∈ annulusPt '' Ioo a b := by
    rintro w hw ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact (hw.2 (h ▸ ha)).elim
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact (hw.2 (h' ▸ hbE)).elim
    · exact ⟨t, ⟨h, h'⟩, rfl⟩
  have hdisj : ∀ w ∈ annulusPt '' Ioo a b,
      w ∉ range annulusTopPt ∪ annulusPt '' Icc b (a + 2 * π) := by
    rintro _ ⟨t, ht, rfl⟩ (⟨u, hu⟩ | ⟨u, hu, h⟩)
    · exact annulusTopPt_ne_annulusPt u t hu
    · have := eq_of_annulusPt_eq h
        (abs_lt.2 ⟨by linarith [ht.1, ht.2, hu.1, hu.2], by linarith [ht.1, ht.2, hu.1, hu.2]⟩)
      linarith [ht.2, hu.1]
  by_contra hzn
  have hzF : z ∈ range annulusTopPt ∪ annulusPt '' Icc b (a + 2 * π) := by
    rcases hcover hz with h | h
    · exact (hzn (hKU z (hCU hz) h)).elim
    · exact h
  obtain ⟨w, hw, hwK, hwF⟩ := isPreconnected_closed_iff.1 hC _ _ hKc hFc hcover
    ⟨annulusPt s, mem_connectedComponentIn (hsub ⟨s, hs, rfl⟩), ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩
    ⟨z, hz, hzF⟩
  exact hdisj w (hKU w (hCU hw) hwK) hwF

/-! ### Two arcs removed -/

/-- The boundary of the annulus with the arcs `annulusEdge 0 1` and `annulusEdge 2 3` removed
is the union of the circle `circle × {1}` and of the two open arcs of the circle `circle × {0}`
with the angles in `(1, 2)` and in `(3, 2 π)`. -/
theorem mem_boundary_diff_pair_iff (z : Annulus) :
    z ∈ (𝓡∂ 2).boundary Annulus \ (annulusEdge 0 1 ∪ annulusEdge 2 3) ↔
      z ∈ range annulusTopPt ∨ z ∈ annulusPt '' Ioo 1 2 ∨ z ∈ annulusPt '' Ioo 3 (2 * π) := by
  have hpi := Real.pi_gt_three
  constructor
  · rintro ⟨hz, hzE⟩
    rw [boundary_annulus_eq] at hz
    rcases hz with ⟨u, rfl⟩ | hz
    · obtain ⟨t, ht, h⟩ := periodic_annulusPt.exists_mem_Ico (by positivity) u 0
      rw [h] at hzE ⊢
      have h1 : ¬ t ≤ 1 := fun h1 => hzE (Or.inl ⟨t, ⟨ht.1, h1⟩, rfl⟩)
      have h2 : ¬ (2 ≤ t ∧ t ≤ 3) := fun h2 => hzE (Or.inr ⟨t, h2, rfl⟩)
      rcases lt_or_ge t 2 with h3 | h3
      · exact Or.inr (Or.inl ⟨t, ⟨not_le.1 h1, h3⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ⟨not_le.1 fun h4 => h2 ⟨h3, h4⟩, by linarith [ht.2]⟩, rfl⟩)
    · exact Or.inl hz
  · rintro (⟨t, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨annulusTopPt_mem_boundary t, ?_⟩
      rintro (⟨u, -, h⟩ | ⟨u, -, h⟩) <;> exact annulusTopPt_ne_annulusPt t u h.symm
    · refine ⟨annulusPt_mem_boundary t, ?_⟩
      rintro (h | h)
      · exact annulusPt_notMem_annulusEdge (fun h' => by linarith [ht.1, h'.2])
          (by linarith [ht.1]) (by linarith [ht.2]) h
      · exact annulusPt_notMem_annulusEdge (fun h' => by linarith [ht.2, h'.1])
          (by linarith [ht.1]) (by linarith [ht.2]) h
    · refine ⟨annulusPt_mem_boundary t, ?_⟩
      rintro (h | h)
      · exact annulusPt_notMem_annulusEdge (fun h' => by linarith [ht.1, h'.2])
          (by linarith [ht.1]) (by linarith [ht.2]) h
      · exact annulusPt_notMem_annulusEdge (fun h' => by linarith [ht.1, h'.2])
          (by linarith [ht.1]) (by linarith [ht.2]) h

/-- The components of the boundary of the annulus with the arcs `annulusEdge 0 1` and
`annulusEdge 2 3` removed: the circle `circle × {1}` and the two open arcs of the circle
`circle × {0}` with the angles in `(1, 2)` and in `(3, 2 π)`. -/
theorem setOf_connectedComponentIn_boundary_diff_pair :
    {P | ∃ x ∈ (𝓡∂ 2).boundary Annulus \ (annulusEdge 0 1 ∪ annulusEdge 2 3),
      P = connectedComponentIn
        ((𝓡∂ 2).boundary Annulus \ (annulusEdge 0 1 ∪ annulusEdge 2 3)) x} =
      {range annulusTopPt, annulusPt '' Ioo 1 2, annulusPt '' Ioo 3 (2 * π)} := by
  have hpi := Real.pi_gt_three
  have hT : Disjoint (annulusEdge 0 1 ∪ annulusEdge 2 3) (range annulusTopPt) := by
    rw [Set.disjoint_left]
    rintro _ (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) ⟨t, ht⟩ <;> exact annulusTopPt_ne_annulusPt t u ht
  have h1 : annulusPt 1 ∈ annulusEdge 0 1 ∪ annulusEdge 2 3 :=
    Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h2 : annulusPt 2 ∈ annulusEdge 0 1 ∪ annulusEdge 2 3 :=
    Or.inr ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have h3 : annulusPt 3 ∈ annulusEdge 0 1 ∪ annulusEdge 2 3 :=
    Or.inr ⟨3, ⟨by norm_num, le_rfl⟩, rfl⟩
  have h4 : annulusPt (2 * π) ∈ annulusEdge 0 1 ∪ annulusEdge 2 3 :=
    Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, annulusPt_two_pi.symm⟩
  have hA : Disjoint (annulusEdge 0 1 ∪ annulusEdge 2 3) (annulusPt '' Ioo 1 2) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact ((mem_boundary_diff_pair_iff z).2 (Or.inr (Or.inl hz'))).2 hz
  have hB : Disjoint (annulusEdge 0 1 ∪ annulusEdge 2 3) (annulusPt '' Ioo 3 (2 * π)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact ((mem_boundary_diff_pair_iff z).2 (Or.inr (Or.inr hz'))).2 hz
  ext P
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_boundary_diff_pair_iff x).1 hx with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl (connectedComponentIn_boundary_diff_annulusTopPt hT t)
    · exact Or.inr (Or.inl (connectedComponentIn_boundary_diff_annulusPt
        (by linarith) h1 h2 hA ht))
    · exact Or.inr (Or.inr (connectedComponentIn_boundary_diff_annulusPt
        (by linarith) h3 h4 hB ht))
  · rintro (rfl | rfl | rfl)
    · exact ⟨annulusTopPt 0, (mem_boundary_diff_pair_iff _).2 (Or.inl (mem_range_self 0)),
        (connectedComponentIn_boundary_diff_annulusTopPt hT 0).symm⟩
    · have ht : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
      exact ⟨annulusPt (3 / 2), (mem_boundary_diff_pair_iff _).2 (Or.inr (Or.inl ⟨_, ht, rfl⟩)),
        (connectedComponentIn_boundary_diff_annulusPt (by linarith) h1 h2 hA ht).symm⟩
    · have ht : (4 : ℝ) ∈ Ioo (3 : ℝ) (2 * π) := ⟨by norm_num, by linarith⟩
      exact ⟨annulusPt 4, (mem_boundary_diff_pair_iff _).2 (Or.inr (Or.inr ⟨_, ht, rfl⟩)),
        (connectedComponentIn_boundary_diff_annulusPt (by linarith) h3 h4 hB ht).symm⟩

/-- The two open arcs with the angles in `(1, 2)` and in `(3, 2 π)` are different, and neither
is the circle `circle × {1}`. -/
theorem image_annulusPt_Ioo_ne :
    range annulusTopPt ≠ annulusPt '' Ioo 1 2 ∧ range annulusTopPt ≠ annulusPt '' Ioo 3 (2 * π) ∧
      annulusPt '' Ioo 1 2 ≠ annulusPt '' Ioo 3 (2 * π) := by
  have hpi := Real.pi_gt_three
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, -, ht⟩ := h ▸ mem_range_self (f := annulusTopPt) 0
    exact annulusTopPt_ne_annulusPt 0 t ht.symm
  · obtain ⟨t, -, ht⟩ := h ▸ mem_range_self (f := annulusTopPt) 0
    exact annulusTopPt_ne_annulusPt 0 t ht.symm
  · have h0 : annulusPt (3 / 2) ∈ annulusPt '' Ioo 3 (2 * π) :=
      h ▸ ⟨3 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    obtain ⟨t, ht, h1⟩ := h0
    have := eq_of_annulusPt_eq h1 (abs_lt.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
    linarith [ht.1]

/-! ### One arc removed -/

/-- The boundary of the annulus with the arc `annulusEdge 0 1` removed is the union of the
circle `circle × {1}` and of the open arc of the circle `circle × {0}` with the angles in
`(1, 2 π)`. -/
theorem mem_boundary_diff_single_iff (z : Annulus) :
    z ∈ (𝓡∂ 2).boundary Annulus \ annulusEdge 0 1 ↔
      z ∈ range annulusTopPt ∨ z ∈ annulusPt '' Ioo 1 (2 * π) := by
  have hpi := Real.pi_gt_three
  constructor
  · rintro ⟨hz, hzE⟩
    rw [boundary_annulus_eq] at hz
    rcases hz with ⟨u, rfl⟩ | hz
    · obtain ⟨t, ht, h⟩ := periodic_annulusPt.exists_mem_Ico (by positivity) u 0
      rw [h] at hzE ⊢
      have h1 : ¬ t ≤ 1 := fun h1 => hzE ⟨t, ⟨ht.1, h1⟩, rfl⟩
      exact Or.inr ⟨t, ⟨not_le.1 h1, by linarith [ht.2]⟩, rfl⟩
    · exact Or.inl hz
  · rintro (⟨t, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨annulusTopPt_mem_boundary t, ?_⟩
      rintro ⟨u, -, h⟩
      exact annulusTopPt_ne_annulusPt t u h.symm
    · exact ⟨annulusPt_mem_boundary t, annulusPt_notMem_annulusEdge
        (fun h' => by linarith [ht.1, h'.2]) (by linarith [ht.1]) (by linarith [ht.2])⟩

/-- The components of the boundary of the annulus with the arc `annulusEdge 0 1` removed: the
circle `circle × {1}` and the open arc of the circle `circle × {0}` with the angles in
`(1, 2 π)`. -/
theorem setOf_connectedComponentIn_boundary_diff_single :
    {P | ∃ x ∈ (𝓡∂ 2).boundary Annulus \ annulusEdge 0 1,
      P = connectedComponentIn ((𝓡∂ 2).boundary Annulus \ annulusEdge 0 1) x} =
      {range annulusTopPt, annulusPt '' Ioo 1 (2 * π)} := by
  have hpi := Real.pi_gt_three
  have hT : Disjoint (annulusEdge 0 1) (range annulusTopPt) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨t, ht⟩
    exact annulusTopPt_ne_annulusPt t u ht
  have h1 : annulusPt 1 ∈ annulusEdge 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h4 : annulusPt (2 * π) ∈ annulusEdge 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, annulusPt_two_pi.symm⟩
  have hA : Disjoint (annulusEdge 0 1) (annulusPt '' Ioo 1 (2 * π)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact ((mem_boundary_diff_single_iff z).2 (Or.inr hz')).2 hz
  ext P
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_boundary_diff_single_iff x).1 hx with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl (connectedComponentIn_boundary_diff_annulusTopPt hT t)
    · exact Or.inr (connectedComponentIn_boundary_diff_annulusPt (by linarith) h1 h4 hA ht)
  · rintro (rfl | rfl)
    · exact ⟨annulusTopPt 0, (mem_boundary_diff_single_iff _).2 (Or.inl (mem_range_self 0)),
        (connectedComponentIn_boundary_diff_annulusTopPt hT 0).symm⟩
    · have ht : (4 : ℝ) ∈ Ioo (1 : ℝ) (2 * π) := ⟨by norm_num, by linarith⟩
      exact ⟨annulusPt 4, (mem_boundary_diff_single_iff _).2 (Or.inr ⟨_, ht, rfl⟩),
        (connectedComponentIn_boundary_diff_annulusPt (by linarith) h1 h4 hA ht).symm⟩

/-- The circle `circle × {1}` is not the open arc with the angles in `(1, 2 π)`. -/
theorem range_annulusTopPt_ne_image_annulusPt_Ioo (a b : ℝ) :
    range annulusTopPt ≠ annulusPt '' Ioo a b := by
  intro h
  obtain ⟨t, -, ht⟩ := h ▸ mem_range_self (f := annulusTopPt) 0
  exact annulusTopPt_ne_annulusPt 0 t ht.symm

/-! ### No arc removed -/

/-- The components of the boundary of the annulus are its two boundary circles. -/
theorem setOf_connectedComponentIn_boundary_annulus :
    {P | ∃ x ∈ (𝓡∂ 2).boundary Annulus,
      P = connectedComponentIn ((𝓡∂ 2).boundary Annulus) x} =
      {range annulusTopPt, range annulusPt} := by
  ext P
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [boundary_annulus_eq] at hx
    rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inr (connectedComponentIn_boundary_annulusPt t)
    · exact Or.inl (connectedComponentIn_boundary_annulusTopPt t)
  · rintro (rfl | rfl)
    · exact ⟨annulusTopPt 0, annulusTopPt_mem_boundary 0,
        (connectedComponentIn_boundary_annulusTopPt 0).symm⟩
    · exact ⟨annulusPt 0, annulusPt_mem_boundary 0,
        (connectedComponentIn_boundary_annulusPt 0).symm⟩

/-! ### Marked surfaces on the annulus -/

/-- The union of the images of the parametrisations of the boundary edges of a marked surface
is the union of its boundary edges. -/
theorem _root_.Skein.BoundaryEdgeSurface.iUnion_range_param {S : Type*} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)} (M : BoundaryEdgeSurface S A) :
    ⋃ a : A, range (M.param a) = ⋃₀ A := by
  rw [sUnion_eq_iUnion]
  exact iUnion_congr fun a => M.range_param a

/-- A finite set of pairwise disjoint arcs `annulusEdge t₀ t₁`, `t₀ < t₁ ≤ t₀ + 1`, of the circle
`circle × {0}` is the set of boundary edges of a marked surface on the annulus. -/
theorem nonempty_boundaryEdgeSurface_annulus {A : Set (Set Annulus)} (hfin : A.Finite)
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 1 ∧ a = annulusEdge t₀ t₁)
    (hd : A.PairwiseDisjoint id) : Nonempty (BoundaryEdgeSurface Annulus A) := by
  choose! t₀ t₁ hlt hle he using hA
  exact ⟨⟨annulusOrientation, hfin, fun a => annulusEdgeParam (t₀ a.1) (t₁ a.1),
    fun a => (range_annulusEdgeParam (hlt a.1 a.2)).trans (he a.1 a.2).symm,
    fun a => exists_isOrientedHalfDisc_annulusEdgeParam (hlt a.1 a.2) (hle a.1 a.2), hd⟩⟩

/-- The annulus with the two boundary edges `annulusEdge 0 1` and `annulusEdge 2 3` is a marked
surface. -/
theorem nonempty_boundaryEdgeSurface_annulus_pair :
    Nonempty (BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) := by
  refine nonempty_boundaryEdgeSurface_annulus ((finite_singleton _).insert _) ?_ ?_
  · rintro a (rfl | rfl)
    · exact ⟨0, 1, by norm_num, by norm_num, rfl⟩
    · exact ⟨2, 3, by norm_num, by norm_num, rfl⟩
  · have h : Disjoint (annulusEdge 0 1) (annulusEdge 2 3) :=
      disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact h
    · exact h.symm
    · exact absurd rfl hab

/-- The annulus with the single boundary edge `annulusEdge 0 1` is a marked surface. -/
theorem nonempty_boundaryEdgeSurface_annulus_single :
    Nonempty (BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :=
  nonempty_boundaryEdgeSurface_annulus (finite_singleton _)
    (by rintro a rfl; exact ⟨0, 1, by norm_num, by norm_num, rfl⟩)
    (pairwiseDisjoint_singleton _ _)

/-- The annulus without boundary edges is a marked surface. -/
theorem nonempty_boundaryEdgeSurface_annulus_empty :
    Nonempty (BoundaryEdgeSurface Annulus ∅) :=
  nonempty_boundaryEdgeSurface_annulus finite_empty (fun a ha => absurd ha (notMem_empty a))
    pairwiseDisjoint_empty

end Surface.CutExamples
