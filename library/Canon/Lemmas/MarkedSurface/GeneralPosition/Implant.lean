/-
Implanting a homeomorphism of the unit square of a planar chart as an ambient isotopy.
-/
import Canon.Lemmas.MarkedSurface.SquareIsotopy
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.GeneralPosition.PointPush

/-!
# Moving a subset by a homeomorphism of a chart square

A homeomorphism `g` of the plane which is the identity off the open square
`|re z| + |im z| < 1` is isotopic to the identity by the Alexander trick.  Carried to a Hausdorff
space by a planar chart whose image contains the closed square, it moves every subset `L` by an
ambient isotopy which fixes the marked points, provided that none of them lies over the square:
the new subset agrees with `L` off the open square of the chart, and its picture in the chart is
the preimage under `g` of the picture of `L`.

* `MarkedSurface.ambientIsotopic_implant`: the move.
* `MarkedSurface.exists_ambientIsotopic_notMem_of_interior_eq_empty`: a subset with empty
  interior is pushed off the centre of the chart square.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The closed square `|re z| + |im z| ≤ 1` is compact. -/
private theorem isCompact_diamond_one : IsCompact (diamond 1) := by
  have hcl : IsClosed (diamond 1) :=
    isClosed_le ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_)
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans hz

/-- A homeomorphism of the plane which is the identity off the open unit square, carried to the
surface by a planar chart whose image contains the closed square, no marked point lying over
the square, moves every subset by an ambient isotopy of the marked surface: the new subset
agrees with the old one off the open square of the chart, and its picture in the chart is the
preimage of the old picture under the homeomorphism. -/
theorem ambientIsotopic_implant [T2Space S] (e : OpenPartialHomeomorph S ℂ)
    (he : diamond 1 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1) (g : ℂ ≃ₜ ℂ)
    (hg : ∀ z : ℂ, 1 ≤ |z.re| + |z.im| → g z = z) (L : Set S) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      L' \ e.symm '' {z | |z.re| + |z.im| < 1} = L \ e.symm '' {z | |z.re| + |z.im| < 1} ∧
      e '' (L' ∩ e.source) = g ⁻¹' (e '' (L ∩ e.source)) ∩ e.target := by
  -- the inverse of `g` is the identity off the open square and preserves the closed square
  have hgs : ∀ z : ℂ, 1 ≤ |z.re| + |z.im| → g.symm z = z := fun z hz => by
    rw [g.symm_apply_eq, hg z hz]
  have hnot : ∀ z : ℂ, z ∉ diamond 1 → 1 ≤ |z.re| + |z.im| := fun z hz => (not_le.1 hz).le
  have hmem : ∀ z ∈ diamond 1, g.symm z ∈ diamond 1 := fun z hz => by
    by_contra h
    have h2 := hg _ (hnot _ h)
    rw [g.apply_symm_apply] at h2
    exact h (h2 ▸ hz)
  have hmem' : ∀ z ∈ diamond 1, g z ∈ diamond 1 := fun z hz => by
    by_contra h
    have h2 := hgs _ (hnot _ h)
    rw [g.symm_apply_apply] at h2
    exact h (h2 ▸ hz)
  have himg : g.symm '' diamond 1 = diamond 1 :=
    Subset.antisymm (image_subset_iff.2 hmem) fun z hz => ⟨g z, hmem' z hz, g.symm_apply_apply z⟩
  -- the Alexander trick
  obtain ⟨G, G', hG, hG', hl, hr, hsupp, h0, h1⟩ :=
    exists_isotopy_diamond (H := g.symm) g.symm.continuous.continuousOn g.symm.injective.injOn
      himg fun z hz => hgs z hz.ge
  have hG1 : ∀ z, G 1 z = g.symm z := fun z => by
    by_cases hz : z ∈ diamond 1
    · exact h1 z hz
    · rw [hsupp 1 z hz, hgs z (hnot z hz)]
  have htar : ∀ z ∈ e.target, g.symm z ∈ e.target := fun z hz => by
    by_cases h : z ∈ diamond 1
    · exact he (hmem z h)
    · rw [hgs z (hnot z h)]
      exact hz
  -- the new subset
  have hPt : e '' (L ∩ e.source) ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source hx.2
  have hQt : g.symm '' (e '' (L ∩ e.source)) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact htar z (hPt hz)
  have hsub : e.symm '' (g.symm '' (e '' (L ∩ e.source))) ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hQt hw)
  have hout : (L \ e.source ∪ e.symm '' (g.symm '' (e '' (L ∩ e.source)))) \ e.source =
      L \ e.source := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxs⟩
      · exact hx
      · exact absurd (hsub hx) hxs
    · exact fun hx => ⟨Or.inl hx, hx.2⟩
  have hin : e '' ((L \ e.source ∪ e.symm '' (g.symm '' (e '' (L ∩ e.source)))) ∩ e.source) =
      g.symm '' (e '' (L ∩ e.source)) := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx | hx, hxs⟩, rfl⟩
      · exact absurd hxs hx.2
      · obtain ⟨w, hw, rfl⟩ := hx
        rw [e.right_inv (hQt hw)]
        exact hw
    · exact fun hw => ⟨e.symm w, ⟨Or.inr ⟨w, hw, rfl⟩, e.map_target (hQt hw)⟩,
        e.right_inv (hQt hw)⟩
  refine ⟨L \ e.source ∪ e.symm '' (g.symm '' (e '' (L ∩ e.source))),
    ambientIsotopic_of_chart e isCompact_diamond_one he G G' hG hG' hl hr hsupp h0 hM hout ?_,
    ?_, ?_⟩
  · rw [hin]
    exact image_congr fun z _ => (hG1 z).symm
  · ext x
    constructor
    · rintro ⟨hx | hx, hxΩ⟩
      · exact ⟨hx.1, hxΩ⟩
      · obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ := hx
        have hw : 1 ≤ |(g.symm (e y)).re| + |(g.symm (e y)).im| := by
          by_contra h
          exact hxΩ ⟨g.symm (e y), not_le.1 h, rfl⟩
        have h2 := hg _ hw
        rw [g.apply_symm_apply] at h2
        rw [← h2, e.left_inv hy.2]
        exact ⟨hy.1, by rwa [← h2, e.left_inv hy.2] at hxΩ⟩
    · rintro ⟨hxL, hxΩ⟩
      refine ⟨?_, hxΩ⟩
      by_cases hxs : x ∈ e.source
      · have hw : 1 ≤ |(e x).re| + |(e x).im| := by
          by_contra h
          exact hxΩ ⟨e x, not_le.1 h, e.left_inv hxs⟩
        refine Or.inr ⟨e x, ⟨e x, ⟨x, ⟨hxL, hxs⟩, rfl⟩, hgs _ hw⟩, e.left_inv hxs⟩
      · exact Or.inl ⟨hxL, hxs⟩
  · rw [hin]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, htar z (hPt hz)⟩
      show g (g.symm z) ∈ e '' (L ∩ e.source)
      rw [g.apply_symm_apply]
      exact hz
    · exact fun hw => ⟨g w, hw.1, g.symm_apply_apply w⟩

/-- A subset with empty interior can be pushed off the centre of the square of a planar chart,
inside the open square, when no marked point lies over the square. -/
theorem exists_ambientIsotopic_notMem_of_interior_eq_empty [T2Space S] {L : Set S}
    (hL : interior L = ∅) (e : OpenPartialHomeomorph S ℂ) (he : diamond 1 ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ e.symm 0 ∉ L' ∧
      L' \ e.symm '' {z | |z.re| + |z.im| < 1} = L \ e.symm '' {z | |z.re| + |z.im| < 1} := by
  have hO : IsOpen {z : ℂ | |z.re| + |z.im| < 1} :=
    isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  have hOt : {z : ℂ | |z.re| + |z.im| < 1} ⊆ e.target := fun z hz =>
    he (show |z.re| + |z.im| ≤ 1 from le_of_lt hz)
  have h0O : (0 : ℂ) ∈ {z : ℂ | |z.re| + |z.im| < 1} := by
    simp
  -- a point of the open square off the picture of `L`
  obtain ⟨c, hc, hcL⟩ : ∃ c : ℂ, |c.re| + |c.im| < 1 ∧ c ∉ e '' (L ∩ e.source) := by
    by_contra hcon
    push Not at hcon
    have hsub : e.symm '' {z : ℂ | |z.re| + |z.im| < 1} ⊆ L := by
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hcon c hc
      rw [e.left_inv hy.2]
      exact hy.1
    have hopen : IsOpen (e.symm '' {z : ℂ | |z.re| + |z.im| < 1}) :=
      e.symm.isOpen_image_of_subset_source hO hOt
    have hmem : e.symm 0 ∈ interior L :=
      interior_maximal hsub hopen ⟨0, h0O, rfl⟩
    rw [hL] at hmem
    exact hmem
  obtain ⟨g, hg, hg0⟩ := exists_homeomorph_diamond_apply_zero hc
  obtain ⟨L', hiso, hoff, hpic⟩ := ambientIsotopic_implant e he hM g hg L
  refine ⟨L', hiso, fun h => hcL ?_, hoff⟩
  have h0t : (0 : ℂ) ∈ e.target := hOt h0O
  have h1 : (0 : ℂ) ∈ e '' (L' ∩ e.source) := ⟨e.symm 0, ⟨h, e.map_target h0t⟩, e.right_inv h0t⟩
  rw [hpic] at h1
  have h2 : g 0 ∈ e '' (L ∩ e.source) := h1.1
  rwa [hg0] at h2

end MarkedSurface
