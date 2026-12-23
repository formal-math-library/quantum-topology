/-
Charts of a compact piece of a space on a plane disc, and the push across a chord.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Canon.Lemmas.MarkedSurface.DiskTangle.PushLens
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Disc charts and the push across a chord

A *disc chart* of a space `S` is a homeomorphism `φ` from a compact subset `G` of `S` onto a
subset `Q` of the plane under which the open subsets of the interior of `Q` correspond to open
subsets of `S` (`MarkedSurface.IsDiscChart`).  Closed round discs in the target of a planar chart
of `S`, and closed half-discs in the target of a half-planar chart, give disc charts.

If `Q` is convex and an arc of `S` is, in the chart, a crosscut of `Q` whose end points see each
other inside `Q`, the chart can be changed, by the Schoenflies theorem with a crosscut, to one in
which the arc is the straight chord between its end points
(`MarkedSurface.IsDiscChart.exists_straight`).

If the boundary circle `C` of a closed disc `B` of `S` with open interior is, in a disc chart, a
piece of a straight chord inside `Q`, and the rest of `C` lies in a closed set `T` which does not
meet that piece, then some homeomorphism `h` of `S` fixes the points of `T`, satisfies
`B ⊆ h '' B`, and moves the points of the piece out of `B`
(`MarkedSurface.IsDiscChart.exists_push`): the push in a lens around the chord which is thin
enough to avoid `T`.

## Main definitions and statements

* `MarkedSurface.IsDiscChart G φ Q`: a disc chart.
* `MarkedSurface.isDiscChart_of_chart`, `MarkedSurface.isDiscChart_of_halfChart`: disc charts
  from planar and half-planar charts.
* `MarkedSurface.IsDiscChart.exists_straight`: straightening a crosscut.
* `MarkedSurface.IsDiscChart.exists_push`: the push across a chord.
-/

open Set Topology

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The map `φ` is a *disc chart* of the compact subset `G` of `S` onto the subset `Q` of the
plane: it is continuous and injective on `G` with image `Q`, and the points of `G` which it
maps into an open subset of the interior of `Q` form an open subset of `S`. -/
structure IsDiscChart (G : Set S) (φ : S → ℂ) (Q : Set ℂ) : Prop where
  /-- The domain is compact. -/
  isCompact : IsCompact G
  /-- The chart is continuous. -/
  continuousOn : ContinuousOn φ G
  /-- The chart is injective. -/
  injOn : InjOn φ G
  /-- The image of the chart. -/
  image_eq : φ '' G = Q
  /-- Open subsets of the interior of the image correspond to open subsets of the space. -/
  isOpen_preimage : ∀ O : Set ℂ, IsOpen O → O ⊆ interior Q → IsOpen (G ∩ φ ⁻¹' O)

/-- A compact subset of the target of a planar chart gives a disc chart. -/
theorem isDiscChart_of_chart (e : OpenPartialHomeomorph S ℂ) {Q : Set ℂ} (hQ : IsCompact Q)
    (hQt : Q ⊆ e.target) : IsDiscChart (e.symm '' Q) e Q := by
  have hsub : e.symm '' Q ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hQt hz)
  refine ⟨hQ.image_of_continuousOn (e.continuousOn_symm.mono hQt), e.continuousOn.mono hsub,
    e.injOn.mono hsub, ?_, fun O hO hOQ => ?_⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨z', hz', rfl⟩, rfl⟩
      rwa [e.right_inv (hQt hz')]
    · intro hz
      exact ⟨e.symm z, mem_image_of_mem _ hz, e.right_inv (hQt hz)⟩
  · have hOt : O ⊆ e.target := (hOQ.trans interior_subset).trans hQt
    have e1 : e.symm '' Q ∩ e ⁻¹' O = e.symm '' O := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩
        rw [mem_preimage, e.right_inv (hQt hz)] at hx
        exact mem_image_of_mem _ hx
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (interior_subset (hOQ hz)), ?_⟩
        rw [mem_preimage, e.right_inv (hOt hz)]
        exact hz
    rw [e1]
    exact e.isOpen_image_symm_of_subset_target hO hOt

/-- A compact subset of the closed upper half-plane whose preimage lies in the target of a
half-planar chart gives a disc chart. -/
theorem isDiscChart_of_halfChart (e : OpenPartialHomeomorph S halfPlane) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQh : Q ⊆ halfPlane)
    (hQt : (Subtype.val : halfPlane → ℂ) ⁻¹' Q ⊆ e.target) :
    IsDiscChart (e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹' Q)) (fun x => (e x : ℂ)) Q := by
  have hcl : IsClosed halfPlane := isClosed_le continuous_const Complex.continuous_im
  have hQ' : IsCompact ((Subtype.val : halfPlane → ℂ) ⁻¹' Q) :=
    hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hQ
  have hsub : e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹' Q) ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hQt hz)
  refine ⟨hQ'.image_of_continuousOn (e.continuousOn_symm.mono hQt),
    continuous_subtype_val.comp_continuousOn (e.continuousOn.mono hsub), ?_, ?_,
    fun O hO hOQ => ?_⟩
  · intro x hx y hy hxy
    exact e.injOn (hsub hx) (hsub hy) (Subtype.ext hxy)
  · ext z
    constructor
    · rintro ⟨_, ⟨z', hz', rfl⟩, rfl⟩
      have e1 : e (e.symm z') = z' := e.right_inv (hQt hz')
      change ((e (e.symm z') : halfPlane) : ℂ) ∈ Q
      rw [e1]
      exact hz'
    · intro hz
      have hz' : (⟨z, hQh hz⟩ : halfPlane) ∈ (Subtype.val : halfPlane → ℂ) ⁻¹' Q := hz
      refine ⟨e.symm ⟨z, hQh hz⟩, mem_image_of_mem _ hz', ?_⟩
      change ((e (e.symm ⟨z, hQh hz⟩) : halfPlane) : ℂ) = z
      rw [e.right_inv (hQt hz')]
  · have hOt : (Subtype.val : halfPlane → ℂ) ⁻¹' O ⊆ e.target := fun z hz =>
      hQt (show (z : ℂ) ∈ Q from interior_subset (hOQ hz))
    have e1 : e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹' Q) ∩ (fun x => (e x : ℂ)) ⁻¹' O =
        e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩
        rw [mem_preimage, e.right_inv (hQt hz)] at hx
        exact mem_image_of_mem _ hx
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (show (z : ℂ) ∈ Q from interior_subset (hOQ hz)), ?_⟩
        rw [mem_preimage, e.right_inv (hOt hz)]
        exact hz
    rw [e1]
    exact e.isOpen_image_symm_of_subset_target (hO.preimage continuous_subtype_val) hOt

/-- A disc chart followed by a homeomorphism of its image which fixes the frontier of the image
is a disc chart. -/
theorem IsDiscChart.comp {G : Set S} {φ : S → ℂ} {Q : Set ℂ} (h : IsDiscChart G φ Q)
    {H : ℂ → ℂ} (hc : ContinuousOn H Q) (hinj : InjOn H Q) (himg : H '' Q = Q)
    (hfr : EqOn H id (frontier Q)) : IsDiscChart G (H ∘ φ) Q := by
  have hmaps : MapsTo φ G Q := fun x hx => h.image_eq ▸ mem_image_of_mem φ hx
  have hQcl : IsClosed Q := h.image_eq ▸ (h.isCompact.image_of_continuousOn h.continuousOn).isClosed
  refine ⟨h.isCompact, hc.comp h.continuousOn hmaps, hinj.comp h.injOn hmaps, ?_,
    fun O hO hOQ => ?_⟩
  · rw [image_comp, h.image_eq, himg]
  · have e1 : G ∩ (H ∘ φ) ⁻¹' O = G ∩ φ ⁻¹' (interior Q ∩ H ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨hx, hxO⟩
        refine ⟨hx, ?_, hxO⟩
        by_contra hint
        have hxf : φ x ∈ frontier Q := ⟨subset_closure (hmaps hx), hint⟩
        have hxO' : H (φ x) ∈ O := hxO
        rw [hfr hxf] at hxO'
        exact hint (hOQ hxO')
      · rintro ⟨hx, -, hxO⟩
        exact ⟨hx, hxO⟩
    rw [e1]
    exact h.isOpen_preimage _ ((hc.mono interior_subset).isOpen_inter_preimage isOpen_interior hO)
      inter_subset_left

/-! ### Straightening a crosscut -/

/-- The frontier of a compact convex subset of the plane with nonempty interior is a Jordan
curve. -/
theorem isJordanCurve_frontier_of_convex {Q : Set ℂ} (hQc : Convex ℝ Q) (hQ : IsCompact Q)
    (hQi : (interior Q).Nonempty) : Jordan.IsJordanCurve (frontier Q) := by
  obtain ⟨h, -, -, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hQc hQi hQ.isBounded
  refine ⟨fun ζ : Circle => h.symm (ζ : ℂ), h.symm.continuous.comp continuous_subtype_val,
    h.symm.injective.comp Circle.coe_injective, ?_⟩
  have hr : range (fun ζ : Circle => (ζ : ℂ)) = Metric.sphere 0 1 := Subtype.range_coe
  rw [range_comp' h.symm (fun ζ : Circle => (ζ : ℂ)), hr, ← h3, ← image_comp]
  simp

/-- **Straightening a crosscut of a convex disc.**  Let `Q` be a compact convex subset of the
plane with nonempty interior and `L` an arc between two points `p`, `q` of the frontier of `Q`
which otherwise runs in the interior of `Q`, as the open segment between `p` and `q` does.  Then
some homeomorphism of `Q` fixes the points of the frontier and maps `L` onto the segment. -/
theorem exists_straightening {Q : Set ℂ} (hQc : Convex ℝ Q) (hQ : IsCompact Q)
    (hQi : (interior Q).Nonempty) {L : Set ℂ} {p q : ℂ} (hp : p ∈ frontier Q)
    (hq : q ∈ frontier Q) (hL : Jordan.IsArc L p q) (hLQ : L ⊆ interior Q ∪ {p, q})
    (hpq : openSegment ℝ p q ⊆ interior Q) :
    ∃ H : ℂ → ℂ, ContinuousOn H Q ∧ InjOn H Q ∧ H '' Q = Q ∧ EqOn H id (frontier Q) ∧
      H '' L = segment ℝ p q := by
  have hJ := isJordanCurve_frontier_of_convex hQc hQ hQi
  have hins : Jordan.inside (frontier Q) = interior Q :=
    hJ.inside_eq_of_frontier_subset isOpen_interior ⟨hQi, hQc.interior.isPreconnected⟩
      (hQ.isBounded.subset interior_subset) frontier_interior_subset disjoint_interior_frontier
  have hcell : Jordan.cell (frontier Q) = Q := by
    rw [Jordan.cell, hins, ← closure_eq_interior_union_frontier, hQ.isClosed.closure_eq]
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs hp hq hL.ne
  have cut₁ : Jordan.IsCut (frontier Q) J₁ J₂ L p q :=
    ⟨hJ, h₁, h₂, hun, hint, hL, by rw [hins]; exact hLQ⟩
  have cut₂ : Jordan.IsCut (frontier Q) J₁ J₂ (segment ℝ p q) p q := by
    refine ⟨hJ, h₁, h₂, hun, hint, Jordan.isArc_segment hL.ne, ?_⟩
    rw [hins, ← insert_endpoints_openSegment]
    rintro x (rfl | rfl | hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hpq hx)
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHL⟩ := cut₁.exists_homeomorph_cell cut₂ (h₀ := id)
    continuousOn_id (injOn_id _) (image_id _) (image_id _) rfl rfl
  rw [hcell] at hHc hHinj hHimg
  exact ⟨H, hHc, hHinj, hHimg, hHeq, hHL⟩

/-- **Straightening a crosscut in a disc chart.**  If the image `Q` of a disc chart is convex
with nonempty interior and a subset `L₀` of the domain is, in the chart, an arc between two
points `p`, `q` of the frontier of `Q` which otherwise runs in the interior of `Q`, as the open
segment between `p` and `q` does, then there is a disc chart with the same domain and image in
which `L₀` is the segment between `p` and `q`, and which agrees with the given one at the points
mapped to the frontier of `Q`. -/
theorem IsDiscChart.exists_straight {G : Set S} {φ : S → ℂ} {Q : Set ℂ} (h : IsDiscChart G φ Q)
    (hQc : Convex ℝ Q) (hQi : (interior Q).Nonempty) {L₀ : Set S} {p q : ℂ}
    (hp : p ∈ frontier Q) (hq : q ∈ frontier Q) (hL : Jordan.IsArc (φ '' L₀) p q)
    (hLQ : φ '' L₀ ⊆ interior Q ∪ {p, q}) (hpq : openSegment ℝ p q ⊆ interior Q) :
    ∃ φ' : S → ℂ, IsDiscChart G φ' Q ∧ φ' '' L₀ = segment ℝ p q ∧
      ∀ x, φ x ∈ frontier Q → φ' x = φ x := by
  have hQ : IsCompact Q := h.image_eq ▸ h.isCompact.image_of_continuousOn h.continuousOn
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHL⟩ := exists_straightening hQc hQ hQi hp hq hL hLQ hpq
  exact ⟨H ∘ φ, h.comp hHc hHinj hHimg hHeq, by rw [image_comp, hHL], fun x hx => hHeq hx⟩

/-! ### The push across a chord -/

/-- **The push across a chord.**  Let `B` be a closed disc with boundary circle `C` and open
interior in a Hausdorff space, and `φ` a disc chart.  Let the points `p + s (q - p)`,
`s₁ < s < s₂`, of the line through `p` and `q` lie in the interior of the image of the chart,
the points of the domain which the chart maps to them lie on `C`, and all other points of `C`
lie in a closed set `T` none of whose points is mapped to them.  Then some homeomorphism `h` of
the space fixes the points of `T`, satisfies `B ⊆ h '' B`, and moves those points of `C` out of
`B`. -/
theorem IsDiscChart.exists_push [T2Space S] {G : Set S} {φ : S → ℂ} {Q : Set ℂ}
    (hφ : IsDiscChart G φ Q) {B C : Set S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) {p q : ℂ}
    (hpq : p ≠ q) {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hch : ∀ s ∈ Ioo s₁ s₂, p + s • (q - p) ∈ interior Q) {T : Set S} (hT : IsClosed T)
    (hTA : ∀ x ∈ T ∩ G, ∀ s ∈ Ioo s₁ s₂, φ x ≠ p + s • (q - p))
    (hCT : ∀ x ∈ C, x ∈ T ∨ x ∈ G ∧ ∃ s ∈ Ioo s₁ s₂, φ x = p + s • (q - p))
    (hAC : ∀ x ∈ G, ∀ s ∈ Ioo s₁ s₂, φ x = p + s • (q - p) → x ∈ C) :
    ∃ h : S ≃ₜ S, (∀ x ∈ T, h x = x) ∧ B ⊆ h '' B ∧
      ∀ x ∈ G, ∀ s ∈ Ioo s₁ s₂, φ x = p + s • (q - p) → h x ∉ B := by
  have hne : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hnorm : 0 < ‖q - p‖ := norm_pos_iff.2 hne
  have hS : Nonempty S := by
    obtain ⟨f, -⟩ := hB
    exact ⟨f ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hQ : IsCompact Q := hφ.image_eq ▸ hφ.isCompact.image_of_continuousOn hφ.continuousOn
  -- the affine map which carries the real axis to the line through `p` and `q`
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulRight₀ (q - p) hne).trans (Homeomorph.addLeft p)
  have hA : ∀ ζ : ℂ, A ζ = p + ζ * (q - p) := fun ζ => rfl
  have hAr : ∀ s : ℝ, A s = p + s • (q - p) := fun s => by rw [hA, Complex.real_smul]
  have hAd : ∀ ζ ζ' : ℂ, ‖A ζ - A ζ'‖ = ‖ζ - ζ'‖ * ‖q - p‖ := fun ζ ζ' => by
    rw [hA, hA, add_sub_add_left_eq_sub, ← sub_mul, norm_mul]
  -- the region in which the lens has to stay
  have hTG : IsCompact (φ '' (T ∩ G)) :=
    (hφ.isCompact.inter_left hT).image_of_continuousOn (hφ.continuousOn.mono inter_subset_right)
  have hWo : IsOpen (interior Q \ φ '' (T ∩ G)) := isOpen_interior.sdiff hTG.isClosed
  have hWc : IsClosed (interior Q \ φ '' (T ∩ G))ᶜ := hWo.isClosed_compl
  have hWne : (interior Q \ φ '' (T ∩ G))ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem Q).1 hQ.ne_univ
    exact ⟨z, fun h => hz (interior_subset h.1)⟩
  have hAW : ∀ s ∈ Ioo s₁ s₂, A s ∈ interior Q \ φ '' (T ∩ G) := by
    intro s hs
    refine ⟨hAr s ▸ hch s hs, ?_⟩
    rintro ⟨x, hx, hxs⟩
    exact hTA x hx s hs (hxs.trans (hAr s))
  -- the width of the lens
  let w : ℝ → ℝ := fun s =>
    min (Metric.infDist (A s) (interior Q \ φ '' (T ∩ G))ᶜ / (2 * ‖q - p‖))
      (max 0 (min (s - s₁) (s₂ - s)))
  have hw : Continuous w := by
    have h1 : Continuous fun s : ℝ => Metric.infDist (A s) (interior Q \ φ '' (T ∩ G))ᶜ :=
      (Metric.continuous_infDist_pt _).comp (A.continuous.comp Complex.continuous_ofReal)
    exact (h1.div_const _).min (continuous_const.max
      ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)))
  have hw0 : ∀ s, s ∉ Ioo s₁ s₂ → w s = 0 := by
    intro s hs
    have h1 : max 0 (min (s - s₁) (s₂ - s)) = 0 := by
      apply max_eq_left
      by_contra hh
      rw [not_le, lt_min_iff] at hh
      exact hs ⟨by linarith [hh.1], by linarith [hh.2]⟩
    change min _ (max 0 (min (s - s₁) (s₂ - s))) = 0
    rw [h1]
    exact min_eq_right (div_nonneg Metric.infDist_nonneg (by positivity))
  have hwpos : ∀ s ∈ Ioo s₁ s₂, 0 < w s := by
    intro s hs
    have h1 : 0 < Metric.infDist (A s) (interior Q \ φ '' (T ∩ G))ᶜ :=
      (hWc.notMem_iff_infDist_pos hWne).1 fun h => h (hAW s hs)
    exact lt_min (div_pos h1 (by positivity))
      (lt_max_of_lt_right (lt_min (by linarith [hs.1]) (by linarith [hs.2])))
  have hwle : ∀ s, w s * ‖q - p‖ ≤
      Metric.infDist (A s) (interior Q \ φ '' (T ∩ G))ᶜ / 2 := by
    intro s
    have h1 : w s ≤ Metric.infDist (A s) (interior Q \ φ '' (T ∩ G))ᶜ / (2 * ‖q - p‖) :=
      min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hnorm.le
    have h3 : Metric.infDist (A s) (interior Q \ φ '' (T ∩ G))ᶜ / (2 * ‖q - p‖) * ‖q - p‖ =
        Metric.infDist (A s) (interior Q \ φ '' (T ∩ G))ᶜ / 2 := by
      field_simp
    linarith
  have hwIoo : ∀ s, 0 < w s → s ∈ Ioo s₁ s₂ := fun s h => by
    by_contra hh
    rw [hw0 s hh] at h
    exact lt_irrefl 0 h
  -- the lens is mapped into the image of the chart
  have hlensW : ∀ z : ℂ, |z.im| ≤ w z.re → 0 < w z.re →
      A z ∈ interior Q \ φ '' (T ∩ G) := by
    intro z hz hpos
    have hs := hwIoo _ hpos
    have h1 : 0 < Metric.infDist (A (z.re : ℂ)) (interior Q \ φ '' (T ∩ G))ᶜ :=
      (hWc.notMem_iff_infDist_pos hWne).1 fun h => h (hAW _ hs)
    have h2 : ‖A z - A (z.re : ℂ)‖ = |z.im| * ‖q - p‖ := by
      rw [hAd]
      congr 1
      have e : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    apply Metric.ball_infDist_compl_subset (x := A (z.re : ℂ))
    rw [Metric.mem_ball, dist_eq_norm, h2]
    have h3 := mul_le_mul_of_nonneg_right hz hnorm.le
    linarith [hwle z.re]
  have hIcc : ∀ s ∈ Icc s₁ s₂, A s ∈ Q := by
    intro s hs'
    have h1 : (fun s : ℝ => A s) '' closure (Ioo s₁ s₂) ⊆ closure (interior Q) := by
      refine (image_closure_subset_closure_image
        (A.continuous.comp Complex.continuous_ofReal)).trans (closure_mono ?_)
      rintro _ ⟨s, hs, rfl⟩
      exact (hAW s hs).1
    rw [closure_Ioo hs.ne] at h1
    exact hQ.isClosed.closure_subset_iff.2 interior_subset (h1 ⟨s, hs', rfl⟩)
  have hw₀ : ∀ s, 0 ≤ w s := fun s =>
    le_min (div_nonneg Metric.infDist_nonneg (by positivity)) (le_max_left _ _)
  have hlensQ : ∀ z ∈ closedLens s₁ s₂ w, A z ∈ Q := by
    intro z hz
    rcases (hw₀ z.re).eq_or_lt with h0 | hpos
    · have him : z.im = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ hz.2) (abs_nonneg _))
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [e]
      exact hIcc _ hz.1
    · exact interior_subset (hlensW z hz.2 hpos).1
  have hOW : ∀ z ∈ openLens w, A z ∈ interior Q \ φ '' (T ∩ G) := fun z hz =>
    hlensW z (le_of_lt hz) (lt_of_le_of_lt (abs_nonneg _) hz)
  have hOopen : IsOpen (openLens w) :=
    isOpen_lt (f := fun z : ℂ => |z.im|) (g := fun z : ℂ => w z.re) (by fun_prop) (by fun_prop)
  -- the inverse of the chart
  have hθ : ContinuousOn (Function.invFunOn φ G) Q :=
    hφ.image_eq ▸ Jordan.continuousOn_invFunOn hφ.isCompact hφ.continuousOn hφ.injOn
  have hθG : ∀ z ∈ Q, Function.invFunOn φ G z ∈ G ∧ φ (Function.invFunOn φ G z) = z :=
    fun z hz => Function.invFunOn_pos (show z ∈ φ '' G from hφ.image_eq ▸ hz)
  have hθφ : ∀ x ∈ G, Function.invFunOn φ G (φ x) = x := fun x hx =>
    hφ.injOn.leftInvOn_invFunOn hx
  -- the lens in the space
  have hψc : ContinuousOn (fun z => Function.invFunOn φ G (A z)) (closedLens s₁ s₂ w) :=
    hθ.comp A.continuous.continuousOn hlensQ
  have hψinj : InjOn (fun z => Function.invFunOn φ G (A z)) (closedLens s₁ s₂ w) := by
    intro z hz z' hz' e
    have h1 : φ (Function.invFunOn φ G (A z)) = φ (Function.invFunOn φ G (A z')) :=
      congrArg φ e
    rw [(hθG _ (hlensQ z hz)).2, (hθG _ (hlensQ z' hz')).2] at h1
    exact A.injective h1
  have hψO : IsOpen ((fun z => Function.invFunOn φ G (A z)) '' openLens w) := by
    have e : (fun z => Function.invFunOn φ G (A z)) '' openLens w =
        G ∩ φ ⁻¹' (A '' openLens w) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 := hθG _ (interior_subset (hOW z hz).1)
        exact ⟨h1.1, z, hz, h1.2.symm⟩
      · rintro ⟨hx, z, hz, hzx⟩
        refine ⟨z, hz, ?_⟩
        change Function.invFunOn φ G (A z) = x
        rw [hzx, hθφ x hx]
    rw [e]
    refine hφ.isOpen_preimage _ (A.isOpenMap _ hOopen) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hOW z hz).1
  have hψC : ∀ z ∈ openLens w, Function.invFunOn φ G (A z) ∈ C ↔ z.im = 0 := by
    intro z hz
    have h1 := hθG _ (interior_subset (hOW z hz).1)
    constructor
    · intro hC
      rcases hCT _ hC with hT' | ⟨-, s, hs', hs''⟩
      · exact absurd ⟨_, ⟨hT', h1.1⟩, h1.2⟩ (hOW z hz).2
      · rw [h1.2, ← hAr] at hs''
        rw [A.injective hs'']
        simp
    · intro him
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      refine hAC _ h1.1 z.re (hwIoo _ (lt_of_le_of_lt (abs_nonneg _) hz)) ?_
      rw [h1.2, ← hAr, ← e]
  obtain ⟨h, h1, h2, h3⟩ := hB.exists_push_of_lens hBo hw hs hw0 hwpos hψc hψinj hψO hψC
  refine ⟨h, fun x hx => h1 x ?_, h2, fun x hx s hs' hxs => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have h4 := hθG _ (interior_subset (hOW z hz).1)
    exact (hOW z hz).2 ⟨_, ⟨hx, h4.1⟩, h4.2⟩
  · have e : x = Function.invFunOn φ G (A (s : ℂ)) := by rw [hAr, ← hxs, hθφ x hx]
    rw [e]
    exact h3 s hs'

end MarkedSurface
