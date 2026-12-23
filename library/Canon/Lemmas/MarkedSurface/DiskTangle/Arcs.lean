/-
The strands of a tangle without crossings in a disc.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# The strands of a tangle without crossings

Let `K₀` be a tangle in a closed disc `B` of a Hausdorff space, with boundary circle `Γ`, marked
points `M` and corners `F` (`MarkedSurface.IsDiskTangle`), without crossings.  This file
decomposes `K₀ ∩ B`, off the corners, into its strands.

Where `K₀` crosses `Γ`, the circle is an axis of a chart in which `K₀` is the other axis, and the
disc is one of the two closed half-planes of the chart near the point
(`MarkedSurface.IsDisk.exists_side`): the punctured half-discs on the two sides of the axis are
connected and miss the circle, so each lies in the interior of the disc or in its complement, and
since the point is a limit of interior points and the interior is open, exactly one of them lies
in the interior.  Hence `K₀ ∩ B` is a ray in a chart at such a point
(`MarkedSurface.CrossesAt.planarAt_inter_disk`), and `K₀ ∩ B` without the corners is a curve
diagram whose marked points are those of `M` and the points of `K₀ ∩ Γ`, without crossings
(`MarkedSurface.IsDiskTangle.isCurveDiagram_inter`).  The decomposition of a curve diagram
without crossings into simple closed curves and simple arcs
(`MarkedSurface.IsCurveDiagram.exists_finite_simple_curves`) then gives the strands.  A strand
cannot return to its first point on `Γ`, and two strands cannot share an end on `Γ` off the
marked points, because only one ray of `K₀ ∩ B` leaves such a point.

## Main results

* `MarkedSurface.IsDisk.exists_side`: near a point of its boundary circle where the circle is
  an axis of a chart, a disc with open interior is a closed half-plane of the chart.
* `MarkedSurface.CrossesAt.planarAt_inter_disk`: where a set crosses the boundary circle of a
  disc, its part in the disc is a ray.
* `MarkedSurface.IsDiskTangle.isCurveDiagram_inter`: the part in the disc of a tangle without
  crossings is a curve diagram off the corners.
* `MarkedSurface.IsDiskTangle.exists_finite_arcs`: the part in the disc of a tangle without
  crossings and without loops off the marked points is a finite union of arcs, which meet the
  boundary circle and the marked points exactly in their ends, and of closed curves inside the
  disc through exactly one marked point; two of them meet in marked points only.
* `MarkedSurface.IsDiskTangle.exists_isArc_of_mem`: the strand through a given point.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The points of the boundary circle of a disc are limits of points of the disc off the
circle. -/
theorem IsDisk.circle_subset_closure_diff {B Γ : Set S} (hB : IsDisk B Γ) :
    Γ ⊆ closure (B \ Γ) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  rintro _ ⟨u, -, rfl⟩
  have hsub : f '' {z | ‖(z : ℂ)‖ < 1} ⊆ range f \ f '' {z | ‖(z : ℂ)‖ = 1} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_range_self x, ?_⟩
    rintro ⟨x', hx', h⟩
    rw [hf.injective h] at hx'
    exact (ne_of_lt hx) hx'
  refine closure_mono hsub (image_closure_subset_closure_image hf.continuous
    (mem_image_of_mem f ?_))
  rw [closure_subtype]
  have himage : ((↑) : closedBall (0 : ℂ) 1 → ℂ) '' {z | ‖(z : ℂ)‖ < 1} = ball 0 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 hx
    · intro hz
      exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
  rw [himage, closure_ball (0 : ℂ) one_ne_zero]
  exact u.2

/-- The part of the closed unit disc inside the unit circle and near a point is preconnected. -/
private theorem isPreconnected_lune (u : ℂ) (δ : ℝ) :
    IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 ∧ ‖(z : ℂ) - u‖ < δ} := by
  have h1 : IsPreconnected (ball (0 : ℂ) 1 ∩ ball u δ) :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball u δ)).isPreconnected
  have himg : ((↑) : closedBall (0 : ℂ) 1 → ℂ) '' {z | ‖(z : ℂ)‖ < 1 ∧ ‖(z : ℂ) - u‖ < δ} =
      ball (0 : ℂ) 1 ∩ ball u δ := by
    ext z
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_ball_zero_iff.2 h1, mem_ball_iff_norm.2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z, ball_subset_closedBall h1⟩, ⟨mem_ball_zero_iff.1 h1, mem_ball_iff_norm.1 h2⟩, rfl⟩
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image).1 (himg ▸ h1)

/-- The open half-disc of radius `r` on the side `s` of the imaginary axis is preconnected. -/
private theorem isPreconnected_halfDisc (r s : ℝ) :
    IsPreconnected {z : ℂ | z ∈ ball (0 : ℂ) r ∧ 0 < s * z.re} := by
  have h1 : Convex ℝ {z : ℂ | 0 < s * z.re} := by
    have h2 : {z : ℂ | 0 < s * z.re} = (s • Complex.reLm) ⁻¹' Ioi (0 : ℝ) := by
      ext z
      simp
    rw [h2]
    exact (convex_Ioi (0 : ℝ)).linear_preimage _
  exact ((convex_ball (0 : ℂ) r).inter h1).isPreconnected

/-- **One side.**  In a chart at a point `p` of the boundary circle `Γ` of a disc `B` with open
interior in which `Γ` is the imaginary axis, the disc is near `p` one of the two closed
half-planes. -/
theorem IsDisk.exists_side [T2Space S] {B Γ : Set S} (hB : IsDisk B Γ) (hBo : IsOpen (B \ Γ))
    (e : OpenPartialHomeomorph S ℂ) {p : S} (hp : p ∈ e.source) (hp0 : e p = 0)
    (hΓ : e '' (Γ ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    ∃ r > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ball (0 : ℂ) r ⊆ e.target ∧
      ∀ x ∈ e.source, e x ∈ ball (0 : ℂ) r → (x ∈ B ↔ 0 ≤ s * (e x).re) := by
  have hΓ' : ∀ x ∈ e.source, (x ∈ Γ ↔ (e x).re = 0) := (image_inter_source_eq_iff e).1 hΓ
  have hpΓ : p ∈ Γ := (hΓ' p hp).2 (by rw [hp0]; simp)
  have hBcl : IsClosed B := by
    obtain ⟨f, hf, rfl, -⟩ := hB
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hf.continuous).isClosed
  have hΓB : Γ ⊆ B := by
    obtain ⟨f, hf, rfl, rfl⟩ := hB
    exact image_subset_range _ _
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target 0 (hp0 ▸ e.map_source hp)
  -- the two open half-discs of the chart
  set W : ℝ → Set ℂ := fun s => {z : ℂ | z ∈ ball (0 : ℂ) r ∧ 0 < s * z.re} with hW
  set U : ℝ → Set S := fun s => e.source ∩ e ⁻¹' W s with hU
  have hWo : ∀ s, IsOpen (W s) := fun s =>
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
  have hUo : ∀ s, IsOpen (U s) := fun s => e.isOpen_inter_preimage (hWo s)
  have hWt : ∀ s, W s ⊆ e.target := fun s z hz => hrt hz.1
  have hUimg : ∀ s, U s = e.symm '' W s := by
    intro s
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      exact ⟨e x, hxW, e.left_inv hx⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e.map_target (hWt s hw), ?_⟩
      rw [mem_preimage, e.right_inv (hWt s hw)]
      exact hw
  have hUpre : ∀ s, IsPreconnected (U s) := by
    intro s
    rw [hUimg s]
    exact (isPreconnected_halfDisc r s).image _ (e.continuousOn_symm.mono (hWt s))
  have hUΓ : ∀ s, ∀ x ∈ U s, x ∉ Γ := by
    rintro s x ⟨hx, hxW⟩ hxΓ
    have h0 : (e x).re = 0 := (hΓ' x hx).1 hxΓ
    have h1 : 0 < s * (e x).re := hxW.2
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  have hside : ∀ s, U s ⊆ B \ Γ ∨ U s ⊆ Bᶜ := by
    intro s
    refine (hUpre s).subset_or_subset hBo hBcl.isOpen_compl ?_ ?_
    · exact disjoint_left.2 fun x hx hx' => hx' hx.1
    · intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, hUΓ s x hx⟩
      · exact Or.inr hxB
  have hdisj : ∀ x, x ∈ U 1 → x ∈ U (-1) → False := by
    rintro x ⟨-, -, h1⟩ ⟨-, -, h2⟩
    simp only [one_mul, neg_mul] at h1 h2
    linarith
  have hcover : ∀ x ∈ e.source, e x ∈ ball (0 : ℂ) r → x ∉ Γ → x ∈ U 1 ∨ x ∈ U (-1) := by
    intro x hx hxr hxΓ
    have h0 : (e x).re ≠ 0 := fun h => hxΓ ((hΓ' x hx).2 h)
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact Or.inr ⟨hx, hxr, by simpa using h1⟩
    · exact Or.inl ⟨hx, hxr, by simpa using h1⟩
  -- the open neighbourhood of `p` cut out by the ball of the chart
  set O : Set S := e.source ∩ e ⁻¹' ball (0 : ℂ) r with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage isOpen_ball
  have hpO : p ∈ O := ⟨hp, by rw [mem_preimage, hp0]; exact mem_ball_self hr⟩
  -- `p` is a limit of points of each half-disc
  have hclU : ∀ s : ℝ, s = 1 ∨ s = -1 → p ∈ closure (U s) := by
    intro s hs
    rw [_root_.mem_closure_iff]
    intro O' hO' hpO'
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' O') := e.isOpen_inter_preimage_symm hO'
    have h0 : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' O' := by
      rw [← hp0]
      exact ⟨e.map_source hp, by rwa [mem_preimage, e.left_inv hp]⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
    set t : ℝ := min ε r / 2 with ht
    have ht0 : 0 < t := by positivity
    have htε : t < ε := by
      have := min_le_left ε r
      rw [ht]
      linarith
    have htr : t < r := by
      have := min_le_right ε r
      rw [ht]
      linarith
    set w : ℂ := ((t * s : ℝ) : ℂ) with hw
    have hwn : ‖w‖ = t := by
      rw [hw, Complex.norm_real, Real.norm_eq_abs]
      rcases hs with rfl | rfl
      · rw [mul_one, abs_of_pos ht0]
      · rw [mul_neg, mul_one, abs_neg, abs_of_pos ht0]
    have hwW : w ∈ W s := by
      refine ⟨mem_ball_zero_iff.2 (hwn ▸ htr), ?_⟩
      rw [hw, Complex.ofReal_re]
      rcases hs with rfl | rfl
      · simpa using ht0
      · simpa using ht0
    have hwball : w ∈ ball (0 : ℂ) ε := mem_ball_zero_iff.2 (hwn ▸ htε)
    refine ⟨e.symm w, (hball hwball).2, ?_⟩
    rw [hUimg s]
    exact mem_image_of_mem _ hwW
  -- not both half-discs lie outside the disc
  have hnot_out : ¬ (U 1 ⊆ Bᶜ ∧ U (-1) ⊆ Bᶜ) := by
    rintro ⟨h1, h2⟩
    have hcl : p ∈ closure (B \ Γ) := hB.circle_subset_closure_diff hpΓ
    obtain ⟨y, hyO, hyB, hyΓ⟩ := _root_.mem_closure_iff.1 hcl O hOo hpO
    rcases hcover y hyO.1 hyO.2 hyΓ with h | h
    · exact h1 h hyB
    · exact h2 h hyB
  -- not both half-discs lie in the disc
  have hnot_in : ¬ (U 1 ⊆ B \ Γ ∧ U (-1) ⊆ B \ Γ) := by
    rintro ⟨h1, h2⟩
    obtain ⟨f, hf, rfl, rfl⟩ := hB
    obtain ⟨u, hu, rfl⟩ := hpΓ
    have hN : IsOpen (f ⁻¹' O) := hOo.preimage hf.continuous
    obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 hN u hpO
    set L : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ < 1 ∧ ‖(z : ℂ) - u‖ < δ} with hL
    have hLpre : IsPreconnected (f '' L) :=
      (isPreconnected_lune (u : ℂ) δ).image f hf.continuous.continuousOn
    have hLN : ∀ z ∈ L, z ∈ f ⁻¹' O := by
      intro z hz
      refine hδN ?_
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      exact hz.2
    have hLΓ : ∀ z ∈ L, f z ∉ f '' {z | ‖(z : ℂ)‖ = 1} := by
      rintro z hz ⟨z', hz', h⟩
      rw [hf.injective h] at hz'
      exact (ne_of_lt hz.1) hz'
    have hLsub : f '' L ⊆ U 1 ∪ U (-1) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hcover (f z) (hLN z hz).1 (hLN z hz).2 (hLΓ z hz)
    -- an open set of `S` that cuts out the `δ`-ball around `u`
    have hball : IsOpen (ball u δ) := isOpen_ball
    obtain ⟨O₁, hO₁, hO₁b⟩ := hf.isInducing.isOpen_iff.1 hball
    have hpO₁ : f u ∈ O₁ := by
      have : u ∈ f ⁻¹' O₁ := by rw [hO₁b]; exact mem_ball_self hδ
      exact this
    have key : ∀ s s' : ℝ, (s' = 1 ∨ s' = -1) → f '' L ⊆ U s →
        U s' ⊆ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → ∃ y, y ∈ U s ∧ y ∈ U s' := by
      intro s s' hs' hLs hs'B
      obtain ⟨y, hyO₁, hyU⟩ := _root_.mem_closure_iff.1 (hclU s' hs') O₁ hO₁ hpO₁
      obtain ⟨⟨z, rfl⟩, hyΓ⟩ := hs'B hyU
      have hzδ : z ∈ ball u δ := by rw [← hO₁b]; exact hyO₁
      have hz1 : ‖(z : ℂ)‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => hyΓ ⟨z, h, rfl⟩
      have hzL : z ∈ L := by
        refine ⟨hz1, ?_⟩
        rw [mem_ball, Subtype.dist_eq, dist_eq_norm] at hzδ
        exact hzδ
      exact ⟨f z, hLs (mem_image_of_mem f hzL), hyU⟩
    have hLor : f '' L ⊆ U 1 ∨ f '' L ⊆ U (-1) := by
      refine hLpre.subset_or_subset (hUo 1) (hUo (-1)) ?_ hLsub
      exact disjoint_left.2 fun x hx hx' => hdisj x hx hx'
    rcases hLor with hL1 | hL1
    · obtain ⟨y, hy1, hy2⟩ := key 1 (-1) (Or.inr rfl) hL1 h2
      exact hdisj y hy1 hy2
    · obtain ⟨y, hy1, hy2⟩ := key (-1) 1 (Or.inl rfl) hL1 h1
      exact hdisj y hy2 hy1
  -- so exactly one half-disc lies in the disc
  have hmain : ∀ s : ℝ, (s = 1 ∨ s = -1) → U s ⊆ B \ Γ → U (-s) ⊆ Bᶜ →
      ∀ x ∈ e.source, e x ∈ ball (0 : ℂ) r → (x ∈ B ↔ 0 ≤ s * (e x).re) := by
    intro s hs hin hout x hx hxr
    constructor
    · intro hxB
      by_contra hneg
      have h1 : x ∈ U (-s) := ⟨hx, hxr, by
        have : s * (e x).re < 0 := not_le.1 hneg
        show 0 < -s * (e x).re
        linarith⟩
      exact hout h1 hxB
    · intro h0
      rcases h0.eq_or_lt with h0 | h0
      · have hre : (e x).re = 0 := by
          rcases hs with rfl | rfl
          · simpa using h0.symm
          · simpa using h0.symm
        exact hΓB ((hΓ' x hx).2 hre)
      · exact (hin ⟨hx, hxr, h0⟩).1
  rcases hside 1 with h1 | h1
  · rcases hside (-1) with h2 | h2
    · exact absurd ⟨h1, h2⟩ hnot_in
    · exact ⟨r, hr, 1, Or.inl rfl, hrt, hmain 1 (Or.inl rfl) h1 h2⟩
  · rcases hside (-1) with h2 | h2
    · exact ⟨r, hr, -1, Or.inr rfl, hrt, hmain (-1) (Or.inr rfl) h2 (by simpa using h1)⟩
    · exact absurd ⟨h1, h2⟩ hnot_out

/-- At a point where a set `K₀` crosses the boundary circle of a disc with open interior, the
part of `K₀` in the disc is a ray in a planar chart. -/
theorem CrossesAt.planarAt_inter_disk [T2Space S] {B Γ K₀ : Set S} {p : S}
    (hp : CrossesAt K₀ Γ p) (hB : IsDisk B Γ) (hBo : IsOpen (B \ Γ)) :
    PlanarAt (K₀ ∩ B) p (star {1}) := by
  obtain ⟨e, hpe, hp0, hK, hΓ⟩ := hp
  have hK' : ∀ x ∈ e.source, (x ∈ K₀ ↔ (e x).im = 0) := (image_inter_source_eq_iff e).1 hK
  obtain ⟨r, hr, s, hs, -, hside⟩ := hB.exists_side hBo e hpe hp0 hΓ
  have hs0 : (s : ℂ) ≠ 0 := by
    rcases hs with rfl | rfl <;> simp
  obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hpe (V := ball (0 : ℂ) r) isOpen_ball
    (by rw [hp0]; exact mem_ball_self hr) (Homeomorph.mulLeft₀ (s : ℂ) hs0)
    (K := K₀ ∩ B) (A := star {1}) fun x hx hxV => by
      rw [mem_inter_iff, hK' x hx, hside x hx hxV, mem_star_one_iff]
      change _ ↔ ((s : ℂ) * e x).im = 0 ∧ 0 ≤ ((s : ℂ) * e x).re
      have e1 : ((s : ℂ) * e x).im = s * (e x).im := by simp
      have e2 : ((s : ℂ) * e x).re = s * (e x).re := by simp
      rw [e1, e2]
      rcases hs with rfl | rfl <;> simp
  refine ⟨e', h1, ?_, h3⟩
  rw [h2, hp0]
  simp

/-- Off its isolated corners, a tangle without crossings in a disc is a curve diagram, for the
marked points together with the points on the boundary circle: at such a point one strand
ends. -/
theorem IsDiskTangle.isCurveDiagram_inter [T2Space S] {M B Γ K₀ F : Set S}
    (h : IsDiskTangle M B Γ K₀ F) (hc : tangleCrossings M B Γ K₀ = ∅)
    (hF : ∀ a ∈ F, ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) :
    IsCurveDiagram (M ∪ K₀ ∩ Γ) ((K₀ ∩ B) \ F) := by
  obtain ⟨K, hK, hKeq⟩ := h.diagram
  have hBc : IsCompact B := by
    obtain ⟨f, hf, rfl, -⟩ := h.disk
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact isCompact_range hf.continuous
  have hFo : IsOpen Fᶜ := h.finite_corners.isClosed.isOpen_compl
  have hVo : IsOpen ((B \ Γ) ∩ Fᶜ) := h.isOpen.inter hFo
  -- inside the disc and off the corners the three sets agree
  have heq : K ∩ ((B \ Γ) ∩ Fᶜ) = ((K₀ ∩ B) \ F) ∩ ((B \ Γ) ∩ Fᶜ) := by
    ext x
    constructor
    · rintro ⟨hxK, hxB, hxF⟩
      have : x ∈ K₀ ∩ (B \ Γ) := hKeq ▸ (⟨hxK, hxB⟩ : x ∈ K ∩ (B \ Γ))
      exact ⟨⟨⟨this.1, hxB.1⟩, hxF⟩, hxB, hxF⟩
    · rintro ⟨⟨⟨hxK, -⟩, -⟩, hxB, hxF⟩
      have : x ∈ K ∩ (B \ Γ) := hKeq ▸ (⟨hxK, hxB⟩ : x ∈ K₀ ∩ (B \ Γ))
      exact ⟨this.1, hxB, hxF⟩
  have hmemK : ∀ x, x ∈ K₀ → x ∈ B \ Γ → x ∈ K := fun x hx hxB =>
    (hKeq ▸ (⟨hx, hxB⟩ : x ∈ K₀ ∩ (B \ Γ)) : x ∈ K ∩ (B \ Γ)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- compactness
    refine hBc.of_isClosed_subset ?_ fun x hx => hx.1.2
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxKB : x ∈ K₀ ∩ B :=
      closure_minimal (fun y hy => hy.1) (h.closed.inter hBc.isClosed) hx
    refine ⟨hxKB, fun hxF => ?_⟩
    obtain ⟨U, hU, hUsub⟩ := hF x hxF
    obtain ⟨y, hyU, hy⟩ := _root_.mem_closure_iff_nhds.1 hx U hU
    have : y = x := hUsub ⟨hy.1, hyU⟩
    exact hy.2 (this ▸ hxF)
  · -- points that are not marked and not on the boundary circle
    rintro p ⟨⟨hpK, hpB⟩, hpF⟩ hpM
    have hpM' : p ∉ M := fun hm => hpM (Or.inl hm)
    have hpΓ : p ∉ Γ := fun hg => hpM (Or.inr ⟨hpK, hg⟩)
    have hpV : p ∈ (B \ Γ) ∩ Fᶜ := ⟨⟨hpB, hpΓ⟩, hpF⟩
    rcases hK.unmarked p (hmemK p hpK ⟨hpB, hpΓ⟩) hpM' with hl | hcr
    · exact Or.inl (PlanarAt.of_inter_eq hl hVo hpV heq)
    · exfalso
      have hcr' : PlanarAt K₀ p cross := PlanarAt.of_inter_eq hcr h.isOpen ⟨hpB, hpΓ⟩ hKeq
      have : p ∈ tangleCrossings M B Γ K₀ := ⟨⟨hpB, hpΓ⟩, hpM', hcr'⟩
      rw [hc] at this
      exact this
  · -- marked points and points on the boundary circle
    rintro p ⟨⟨hpK, hpB⟩, hpF⟩ hpM
    by_cases hpΓ : p ∈ Γ
    · refine ⟨{1}, Finset.singleton_nonempty 1, fun u hu => ?_, Or.inl ?_⟩
      · rw [Finset.mem_singleton] at hu
        rw [hu, norm_one]
      · have h1 : PlanarAt (K₀ ∩ B) p (star {1}) :=
          (h.crosses p ⟨hpK, hpΓ⟩ hpF).planarAt_inter_disk h.disk h.isOpen
        refine PlanarAt.of_inter_eq h1 hFo hpF ?_
        ext x
        constructor
        · rintro ⟨hx, hxF⟩
          exact ⟨⟨hx, hxF⟩, hxF⟩
        · rintro ⟨⟨hx, -⟩, hxF⟩
          exact ⟨hx, hxF⟩
    · have hpM' : p ∈ M := by
        rcases hpM with hm | hm
        · exact hm
        · exact absurd hm.2 hpΓ
      have hpV : p ∈ (B \ Γ) ∩ Fᶜ := ⟨⟨hpB, hpΓ⟩, hpF⟩
      obtain ⟨dirs, hne, hnorm, hpl | ⟨him, hhalf⟩⟩ :=
        hK.marked p (hmemK p hpK ⟨hpB, hpΓ⟩) hpM'
      · exact ⟨dirs, hne, hnorm, Or.inl (PlanarAt.of_inter_eq hpl hVo hpV heq)⟩
      · exact ⟨dirs, hne, hnorm, Or.inr ⟨him, HalfPlanarAt.of_inter_eq hhalf hVo hpV heq⟩⟩
  · -- finitely many marked points
    refine (hK.finite_marked.union h.finite_inter).subset ?_
    rintro x ⟨⟨⟨hxK, hxB⟩, -⟩, hxM | hxM⟩
    · by_cases hxΓ : x ∈ Γ
      · exact Or.inr ⟨hxK, hxΓ⟩
      · exact Or.inl ⟨hmemK x hxK ⟨hxB, hxΓ⟩, hxM⟩
    · exact Or.inr hxM

/-- A tangle without crossings in a disc has no crossing as a curve diagram. -/
theorem IsDiskTangle.not_isCrossing_inter {M B Γ K₀ F : Set S}
    (h : IsDiskTangle M B Γ K₀ F) (hFo : IsOpen Fᶜ) (hc : tangleCrossings M B Γ K₀ = ∅) (p : S) :
    ¬ IsCrossing (M ∪ K₀ ∩ Γ) ((K₀ ∩ B) \ F) p := by
  rintro ⟨⟨⟨hpK, hpB⟩, hpF⟩, hpM, hcr⟩
  have hpM' : p ∉ M := fun hm => hpM (Or.inl hm)
  have hpΓ : p ∉ Γ := fun hg => hpM (Or.inr ⟨hpK, hg⟩)
  have hcr' : PlanarAt K₀ p cross := by
    refine PlanarAt.of_inter_eq hcr (h.isOpen.inter hFo) ⟨⟨hpB, hpΓ⟩, hpF⟩ ?_
    ext x
    constructor
    · rintro ⟨⟨⟨hx, -⟩, -⟩, hxV⟩
      exact ⟨hx, hxV⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨⟨⟨hx, hxV.1.1⟩, hxV.2⟩, hxV⟩
  have : p ∈ tangleCrossings M B Γ K₀ := ⟨⟨hpB, hpΓ⟩, hpM', hcr'⟩
  rw [hc] at this
  exact this

/-- A path that leaves a point `q` inside a set that is a single ray in a chart at `q`, and
does not come back to `q` before its end, runs through every point of the ray near `q`, early. -/
private theorem exists_eq_ofReal_of_ray {X : Set S} {q : S} (e : OpenPartialHomeomorph S ℂ)
    (hqe : q ∈ e.source) (hq0 : e q = 0) (hXe : ∀ x ∈ e.source, (x ∈ X ↔ e x ∈ star {1}))
    {γ : unitInterval → S} (hγ : Continuous γ) (hγX : ∀ t, γ t ∈ X) (h0 : γ 0 = q)
    (hne : ∀ t, t ≠ 0 → t ≠ 1 → γ t ≠ q) :
    ∃ ρ > 0, ∀ r ∈ Ioc (0 : ℝ) ρ, ∃ t : unitInterval, t ≠ 0 ∧ (t : ℝ) < 1 / 2 ∧
      γ t ∈ e.source ∧ e (γ t) = (r : ℂ) := by
  have hopen : IsOpen (γ ⁻¹' e.source) := e.open_source.preimage hγ
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen 0 (by rw [mem_preimage, h0]; exact hqe)
  set δ : ℝ := min ε (1 / 2) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by
    have := min_le_left ε (1 / 2)
    rw [hδ]
    linarith
  have hδh : δ < 1 / 2 := by
    have := min_le_right ε (1 / 2)
    rw [hδ]
    linarith
  set π : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one with hπ
  have hπc : Continuous π := continuous_projIcc
  have hπval : ∀ t ∈ Icc (0 : ℝ) δ, (π t : ℝ) = t := fun t ht => by
    rw [hπ, Set.projIcc_of_mem _ ⟨ht.1, by linarith [ht.2]⟩]
  have hπ0 : π 0 = 0 := Subtype.ext (hπval 0 ⟨le_rfl, hδ0.le⟩)
  have hsrc : ∀ t ∈ Icc (0 : ℝ) δ, γ (π t) ∈ e.source := by
    intro t ht
    refine hb ?_
    rw [mem_ball, Subtype.dist_eq, hπval t ht, Real.dist_eq]
    simp only [Set.Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  set g : ℝ → ℝ := fun t => (e (γ (π t))).re with hg
  have hgc : ContinuousOn g (Icc 0 δ) :=
    Complex.continuous_re.comp_continuousOn
      (e.continuousOn.comp (hγ.comp hπc).continuousOn hsrc)
  have hg0 : g 0 = 0 := by
    simp only [hg]
    rw [hπ0, h0, hq0, Complex.zero_re]
  have hray : ∀ t, γ t ∈ e.source → (e (γ t)).im = 0 ∧ 0 ≤ (e (γ t)).re := fun t ht =>
    mem_star_one_iff.1 ((hXe _ ht).1 (hγX t))
  have hδmem : δ ∈ Icc (0 : ℝ) δ := ⟨hδ0.le, le_rfl⟩
  have hgδ : 0 < g δ := by
    refine lt_of_le_of_ne (hray _ (hsrc δ hδmem)).2 fun h => ?_
    have h2 : e (γ (π δ)) = e q := by
      rw [hq0]
      exact Complex.ext h.symm (hray _ (hsrc δ hδmem)).1
    refine hne (π δ) (fun h3 => ?_) (fun h3 => ?_) (e.injOn (hsrc δ hδmem) hqe h2)
    · have h4 := congrArg Subtype.val h3
      rw [hπval δ hδmem, Set.Icc.coe_zero] at h4
      linarith
    · have h4 := congrArg Subtype.val h3
      rw [hπval δ hδmem, Set.Icc.coe_one] at h4
      linarith
  refine ⟨g δ, hgδ, fun r hr => ?_⟩
  obtain ⟨t, ht, hgt⟩ : r ∈ g '' Icc 0 δ :=
    intermediate_value_Icc hδ0.le hgc ⟨by rw [hg0]; exact hr.1.le, hr.2⟩
  refine ⟨π t, fun h => ?_, ?_, hsrc t ht, ?_⟩
  · have h4 := congrArg Subtype.val h
    rw [hπval t ht, Set.Icc.coe_zero] at h4
    rw [h4, hg0] at hgt
    exact hr.1.ne hgt
  · rw [hπval t ht]
    linarith [ht.2]
  · exact Complex.ext (by rw [Complex.ofReal_re]; exact hgt)
      (by rw [Complex.ofReal_im]; exact (hray _ (hsrc t ht)).1)

/-- Two paths that leave a point `q` inside a set that is a single ray in a chart at `q`, and
do not come back to `q` before their ends, meet again early: they run along the same ray. -/
private theorem exists_eq_of_planarAt_ray {X : Set S} {q : S} (hX : PlanarAt X q (star {1}))
    {γ₁ γ₂ : unitInterval → S} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hX₁ : ∀ t, γ₁ t ∈ X) (hX₂ : ∀ t, γ₂ t ∈ X) (h₁ : γ₁ 0 = q) (h₂ : γ₂ 0 = q)
    (hne₁ : ∀ t, t ≠ 0 → t ≠ 1 → γ₁ t ≠ q) (hne₂ : ∀ t, t ≠ 0 → t ≠ 1 → γ₂ t ≠ q) :
    ∃ t₁ t₂ : unitInterval, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ (t₁ : ℝ) < 1 / 2 ∧ (t₂ : ℝ) < 1 / 2 ∧
      γ₁ t₁ = γ₂ t₂ := by
  obtain ⟨e, hqe, hq0, hXe⟩ := hX
  rw [image_inter_source_eq_iff] at hXe
  obtain ⟨ρ₁, hρ₁, hr₁⟩ := exists_eq_ofReal_of_ray e hqe hq0 hXe hγ₁ hX₁ h₁ hne₁
  obtain ⟨ρ₂, hρ₂, hr₂⟩ := exists_eq_ofReal_of_ray e hqe hq0 hXe hγ₂ hX₂ h₂ hne₂
  obtain ⟨t₁, ht₁, ht₁', hs₁, he₁⟩ := hr₁ (min ρ₁ ρ₂) ⟨lt_min hρ₁ hρ₂, min_le_left _ _⟩
  obtain ⟨t₂, ht₂, ht₂', hs₂, he₂⟩ := hr₂ (min ρ₁ ρ₂) ⟨lt_min hρ₁ hρ₂, min_le_right _ _⟩
  exact ⟨t₁, t₂, ht₁, ht₂, ht₁', ht₂', e.injOn hs₁ hs₂ (he₁.trans he₂.symm)⟩

/-- A closed path in a set that is a single ray in a chart at its base point `q` cannot be
injective away from its end points: its two ends would run along the same ray. -/
private theorem false_of_loop_of_planarAt_ray {X : Set S} {q : S} (hX : PlanarAt X q (star {1}))
    {γ : unitInterval → S} (hγ : Continuous γ) (hγX : ∀ t, γ t ∈ X) (h0 : γ 0 = q)
    (h1 : γ 1 = q)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) : False := by
  have hne : ∀ t, t ≠ 0 → t ≠ 1 → γ t ≠ q := by
    intro t ht0 ht1 h
    rcases hinj t 0 (h.trans h0.symm) with h | h | h
    · exact ht0 h
    · exact ht0 h.1
    · exact ht1 h.1
  obtain ⟨t₁, t₂, ht₁, -, ht₁', ht₂', heq⟩ := exists_eq_of_planarAt_ray hX hγ
    (hγ.comp unitInterval.continuous_symm) hγX (fun t => hγX _) h0
    (by rw [Function.comp_apply, unitInterval.symm_zero, h1]) hne
    (fun t ht0 ht1 => hne _ (fun h => ht1 (unitInterval.symm_eq_zero.1 h))
      (fun h => ht0 (unitInterval.symm_eq_one.1 h)))
  rcases hinj _ _ heq with h | h | h
  · have h2 := congrArg Subtype.val h
    rw [unitInterval.coe_symm_eq] at h2
    linarith
  · exact ht₁ h.1
  · have h2 := congrArg Subtype.val h.1
    rw [Set.Icc.coe_one] at h2
    linarith

/-- The range of a closed path that is injective apart from its end points is a Jordan
curve. -/
theorem isJordanCurve_range_of_loop [T2Space S] {γ : unitInterval → S}
    (hγ : Continuous γ) (h01 : γ 0 = γ 1)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    Jordan.IsJordanCurve (range γ) := by
  set π : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one with hπ
  set g : ℝ → S := fun t => γ (π t) with hg
  have hgc : Continuous g := hγ.comp continuous_projIcc
  have hπval : ∀ t ∈ Icc (0 : ℝ) 1, (π t : ℝ) = t := fun t ht => by
    rw [hπ, Set.projIcc_of_mem _ ht]
  have hginj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s = g t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s hs t ht h
    have e1 : ∀ a b : unitInterval, a = b → (a : ℝ) = b := fun a b hab => congrArg Subtype.val hab
    rcases hinj _ _ h with h | h | h
    · exact Or.inl (by simpa only [hπval s hs, hπval t ht] using e1 _ _ h)
    · exact Or.inr (Or.inl ⟨by simpa only [hπval s hs, Set.Icc.coe_zero] using e1 _ _ h.1,
        by simpa only [hπval t ht, Set.Icc.coe_one] using e1 _ _ h.2⟩)
    · exact Or.inr (Or.inr ⟨by simpa only [hπval s hs, Set.Icc.coe_one] using e1 _ _ h.1,
        by simpa only [hπval t ht, Set.Icc.coe_zero] using e1 _ _ h.2⟩)
  have hg0 : g 0 = γ 0 := by
    simp only [hg, hπ]
    rw [Set.projIcc_left]
    rfl
  have hg1 : g 1 = γ 1 := by
    simp only [hg, hπ]
    rw [Set.projIcc_right]
    rfl
  have hg01 : g 1 = g 0 := by rw [hg0, hg1, h01]
  have h₁ : Jordan.IsArc (g '' Icc 0 (1 / 2)) (g 0) (g (1 / 2)) :=
    Jordan.IsArc.of_Icc (by norm_num) hgc.continuousOn fun s hs t ht h => by
      rcases hginj s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩ h with h | h | h
      · exact h
      · linarith [ht.2, h.2]
      · linarith [hs.2, h.1]
  have h₂ : Jordan.IsArc (g '' Icc (1 / 2) 1) (g (1 / 2)) (g 0) := by
    rw [← hg01]
    exact Jordan.IsArc.of_Icc (by norm_num) hgc.continuousOn fun s hs t ht h => by
      rcases hginj s ⟨by linarith [hs.1], hs.2⟩ t ⟨by linarith [ht.1], ht.2⟩ h with h | h | h
      · exact h
      · linarith [hs.1, h.1]
      · linarith [ht.1, h.2]
  have hint : g '' Icc 0 (1 / 2) ∩ g '' Icc (1 / 2) 1 = {g 0, g (1 / 2)} := by
    ext y
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, h⟩
      rcases hginj t ⟨by linarith [ht.1], ht.2⟩ s ⟨hs.1, by linarith [hs.2]⟩ h with h' | h' | h'
      · have hs' : s = 1 / 2 := le_antisymm hs.2 (h' ▸ ht.1)
        rw [hs']
        exact Or.inr rfl
      · linarith [ht.1, h'.1]
      · rw [h'.2]
        exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, 1, ⟨by norm_num, le_rfl⟩, hg01⟩
      · exact ⟨⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hunion : g '' Icc 0 (1 / 2) ∪ g '' Icc (1 / 2) 1 = range γ := by
    rw [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    ext y
    constructor
    · rintro ⟨t, -, rfl⟩
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      refine ⟨t, t.2, ?_⟩
      show γ (Set.projIcc 0 1 zero_le_one (t : ℝ)) = γ t
      rw [Set.projIcc_val]
  rw [← hunion]
  exact h₁.isJordanCurve_union h₂ hint

/-- **The strands of a tangle without crossings and loops.**  Off its isolated corners, the part
in a disc of a tangle with no crossing and no loop off the marked points is a finite union of
arcs and closed curves, any two of which meet in marked points only.  An arc meets the boundary
circle and the marked points exactly in its two ends; a closed curve lies inside the disc and
runs through exactly one marked point. -/
theorem IsDiskTangle.exists_finite_arcs [T2Space S] {M B Γ K₀ F : Set S}
    (h : IsDiskTangle M B Γ K₀ F) (hc : tangleCrossings M B Γ K₀ = ∅)
    (hl : tangleLoops M B Γ K₀ = ∅) (hF : ∀ a ∈ F, ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) :
    ∃ 𝒜 : Set (Set S), 𝒜.Finite ∧ ⋃₀ 𝒜 ⊆ K₀ ∩ B ∧ K₀ ∩ B ⊆ ⋃₀ 𝒜 ∪ F ∧
      (∀ σ ∈ 𝒜, ∀ σ' ∈ 𝒜, σ ≠ σ' → σ ∩ σ' ⊆ M) ∧
      ∀ σ ∈ 𝒜, (∃ u v : S, Jordan.IsArc σ u v ∧ σ ∩ (Γ ∪ M) = {u, v} ∧ u ∉ F ∧ v ∉ F) ∨
        (Jordan.IsJordanCurve σ ∧ σ ⊆ B \ Γ ∧ ∃ q, σ ∩ M = {q}) := by
  have hFo : IsOpen Fᶜ := h.finite_corners.isClosed.isOpen_compl
  obtain ⟨𝒞, hfin, h𝒞, hpair, hshape⟩ :=
    (h.isCurveDiagram_inter hc hF).exists_finite_simple_curves (h.not_isCrossing_inter hFo hc)
  have hsub : ∀ C ∈ 𝒞, C ⊆ (K₀ ∩ B) \ F := fun C hC => h𝒞 ▸ subset_sUnion_of_mem hC
  have hray : ∀ p, p ∈ K₀ ∩ Γ → p ∉ F → PlanarAt (K₀ ∩ B) p (star {1}) := fun p hp hpF =>
    (h.crosses p hp hpF).planarAt_inter_disk h.disk h.isOpen
  refine ⟨𝒞, hfin, ?_, ?_, ?_, ?_⟩
  · rw [h𝒞]
    exact sdiff_subset
  · rw [h𝒞]
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · exact Or.inl ⟨hx, hxF⟩
  · -- two strands do not share an end on the boundary circle: they would run along one ray
    intro C hC C' hC' hne x hx
    rcases hpair C hC C' hC' hne hx with hxM | hxΓ
    · exact hxM
    · have key : ∀ C ∈ 𝒞, x ∈ C → ∃ γ : unitInterval → S, Continuous γ ∧ range γ = C ∧
          γ 0 = x ∧ ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∪ K₀ ∩ Γ := by
        intro C hC hxC
        rcases hshape C hC with ⟨hCM, -⟩ | ⟨γ, hγ, hrange, -, -, hint, -⟩
        · have : x ∈ C ∩ (M ∪ K₀ ∩ Γ) := ⟨hxC, Or.inr hxΓ⟩
          rw [hCM] at this
          exact absurd this (notMem_empty x)
        · obtain ⟨t, rfl⟩ : x ∈ range γ := hrange ▸ hxC
          by_cases ht0 : t = 0
          · exact ⟨γ, hγ, hrange, by rw [ht0], hint⟩
          · have ht1 : t = 1 := by
              by_contra ht1
              exact hint t ht0 ht1 (Or.inr hxΓ)
            refine ⟨γ ∘ unitInterval.symm, hγ.comp unitInterval.continuous_symm, ?_, ?_, ?_⟩
            · rw [← hrange]
              exact unitInterval.symmHomeomorph.surjective.range_comp γ
            · rw [Function.comp_apply, unitInterval.symm_zero, ht1]
            · intro s hs0 hs1
              exact hint _ (fun h => hs1 (unitInterval.symm_eq_zero.1 h))
                (fun h => hs0 (unitInterval.symm_eq_one.1 h))
      obtain ⟨γ₁, hγ₁, hr₁, h0₁, hint₁⟩ := key C hC hx.1
      obtain ⟨γ₂, hγ₂, hr₂, h0₂, hint₂⟩ := key C' hC' hx.2
      have hX₁ : ∀ t, γ₁ t ∈ K₀ ∩ B := fun t => (hsub C hC (hr₁ ▸ mem_range_self t)).1
      have hX₂ : ∀ t, γ₂ t ∈ K₀ ∩ B := fun t => (hsub C' hC' (hr₂ ▸ mem_range_self t)).1
      obtain ⟨t₁, t₂, ht₁, -, ht₁', -, heq⟩ := exists_eq_of_planarAt_ray
        (hray x hxΓ (hsub C hC hx.1).2) hγ₁ hγ₂ hX₁ hX₂ h0₁ h0₂
        (fun t ht0 ht1 h => hint₁ t ht0 ht1 (h ▸ Or.inr hxΓ))
        (fun t ht0 ht1 h => hint₂ t ht0 ht1 (h ▸ Or.inr hxΓ))
      have ht₁1 : t₁ ≠ 1 := fun h => by
        rw [h, Set.Icc.coe_one] at ht₁'
        linarith
      refine absurd (hpair C hC C' hC' hne ⟨hr₁ ▸ mem_range_self t₁, ?_⟩) (hint₁ t₁ ht₁ ht₁1)
      rw [heq]
      exact hr₂ ▸ mem_range_self t₂
  · intro C hC
    rcases hshape C hC with ⟨hCM, γ, hγ, hrange⟩ | ⟨γ, hγ, hrange, h0, h1, hint, hinj⟩
    · -- a closed curve off the marked points and the boundary circle is a loop of the tangle
      exfalso
      have hCM' : ∀ y ∈ C, y ∉ M ∪ K₀ ∩ Γ := fun y hy hyM => by
        have : y ∈ C ∩ (M ∪ K₀ ∩ Γ) := ⟨hy, hyM⟩
        rw [hCM] at this
        exact this
      have : C ∈ tangleLoops M B Γ K₀ := by
        refine ⟨⟨γ, hγ.continuous, hγ.injective, hrange⟩, fun y hy => ?_, ?_⟩
        · exact ⟨(hsub C hC hy).1.1, (hsub C hC hy).1.2,
            fun hyΓ => hCM' y hy (Or.inr ⟨(hsub C hC hy).1.1, hyΓ⟩)⟩
        · ext y
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun hy hyM => hCM' y hy (Or.inl hyM)
      rw [hl] at this
      exact this
    · have hmem : ∀ t, γ t ∈ (K₀ ∩ B) \ F := fun t => hsub C hC (hrange ▸ mem_range_self t)
      by_cases h01 : γ 0 = γ 1
      · -- a closed strand: its base point is a marked point inside the disc
        right
        have hq : γ 0 ∉ Γ := fun hqΓ =>
          false_of_loop_of_planarAt_ray (hray (γ 0) ⟨(hmem 0).1.1, hqΓ⟩ (hmem 0).2) hγ
            (fun t => (hmem t).1) rfl h01.symm hinj
        have hqM : γ 0 ∈ M := by
          rcases h0 with hm | hm
          · exact hm
          · exact absurd hm.2 hq
        refine ⟨hrange ▸ isJordanCurve_range_of_loop hγ h01 hinj, ?_, γ 0, ?_⟩
        · rw [← hrange]
          rintro _ ⟨t, rfl⟩
          refine ⟨(hmem t).1.2, fun hyΓ => ?_⟩
          by_cases ht0 : t = 0
          · exact hq (ht0 ▸ hyΓ)
          · by_cases ht1 : t = 1
            · rw [ht1, ← h01] at hyΓ
              exact hq hyΓ
            · exact hint t ht0 ht1 (Or.inr ⟨(hmem t).1.1, hyΓ⟩)
        · rw [← hrange]
          ext y
          constructor
          · rintro ⟨⟨t, rfl⟩, hyM⟩
            by_cases ht0 : t = 0
            · rw [ht0]
              rfl
            · by_cases ht1 : t = 1
              · rw [ht1, ← h01]
                rfl
              · exact absurd (Or.inl hyM) (hint t ht0 ht1)
          · intro hy
            rw [mem_singleton_iff] at hy
            rw [hy]
            exact ⟨mem_range_self 0, hqM⟩
      · -- an arc between two points that are marked or on the boundary circle
        left
        have hinj' : Function.Injective γ := by
          intro s t hst
          rcases hinj s t hst with h | h | h
          · exact h
          · rw [h.1, h.2] at hst
            exact absurd hst h01
          · rw [h.1, h.2] at hst
            exact absurd hst.symm h01
        have hend : ∀ t, γ t ∈ M ∪ K₀ ∩ Γ → γ t ∈ Γ ∪ M := fun t ht => by
          rcases ht with hm | hm
          · exact Or.inr hm
          · exact Or.inl hm.2
        refine ⟨γ 0, γ 1, ?_, ?_, (hmem 0).2, (hmem 1).2⟩
        · rw [← hrange]
          exact Jordan.IsArc.of_path ⟨⟨γ, hγ⟩, rfl, rfl⟩ hinj'
        · rw [← hrange]
          ext y
          constructor
          · rintro ⟨⟨t, rfl⟩, hyΓM⟩
            by_cases ht0 : t = 0
            · rw [ht0]
              exact Or.inl rfl
            · by_cases ht1 : t = 1
              · rw [ht1]
                exact Or.inr rfl
              · refine absurd ?_ (hint t ht0 ht1)
                rcases hyΓM with hg | hm
                · exact Or.inr ⟨(hmem t).1.1, hg⟩
                · exact Or.inl hm
          · rintro (rfl | rfl)
            · exact ⟨mem_range_self 0, hend 0 h0⟩
            · exact ⟨mem_range_self 1, hend 1 h1⟩

/-- In a tangle without crossings and loops in a disc, a point of the tangle that is not a
corner lies on an arc of the tangle whose ends are its only points on the boundary circle or
marked, or on a closed curve of the tangle inside the disc through exactly one marked point. -/
theorem IsDiskTangle.exists_isArc_of_mem [T2Space S] {M B Γ K₀ F : Set S} {x : S}
    (h : IsDiskTangle M B Γ K₀ F) (hc : tangleCrossings M B Γ K₀ = ∅)
    (hl : tangleLoops M B Γ K₀ = ∅) (hF : ∀ a ∈ F, ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a})
    (hx : x ∈ K₀ ∩ B) (hxF : x ∉ F) :
    (∃ (σ : Set S) (u v : S), Jordan.IsArc σ u v ∧ x ∈ σ ∧ σ ⊆ K₀ ∩ B ∧
        σ ∩ (Γ ∪ M) = {u, v} ∧ u ∉ F ∧ v ∉ F) ∨
      ∃ (J : Set S) (q : S), Jordan.IsJordanCurve J ∧ x ∈ J ∧ J ⊆ K₀ ∩ (B \ Γ) ∧
        J ∩ M = {q} := by
  obtain ⟨𝒜, -, hsub, hcov, -, hshape⟩ := h.exists_finite_arcs hc hl hF
  obtain ⟨σ, hσ, hxσ⟩ : x ∈ ⋃₀ 𝒜 := (hcov hx).resolve_right hxF
  have hσsub : σ ⊆ K₀ ∩ B := (subset_sUnion_of_mem hσ).trans hsub
  rcases hshape σ hσ with ⟨u, v, harc, hint, hu, hv⟩ | ⟨hJ, hJB, q, hq⟩
  · exact Or.inl ⟨σ, u, v, harc, hxσ, hσsub, hint, hu, hv⟩
  · exact Or.inr ⟨σ, q, hJ, hxσ, fun y hy => ⟨(hσsub hy).1, hJB hy⟩, hq⟩

end MarkedSurface
