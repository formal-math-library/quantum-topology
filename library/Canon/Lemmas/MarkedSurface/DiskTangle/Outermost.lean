/-
Outermost arcs of a tangle in a disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.DiskTangle.Room
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.WindingParity

/-!
# Outermost arcs

Let `K₀` be a tangle without crossings and loops in a disc `B` with boundary circle `Γ`, and let
an arc `σ₀` of `K₀` cut off from `B`, together with an arc `Γ₀` of `Γ`, a disc `E₀` without
corners and marked points.  Then some arc `σ` of `K₀` in `E₀` is *outermost*: with the part of
`Γ₀` between its end points it bounds a disc that contains nothing else of `K₀`.

The part of `K₀` in `E₀` off `σ₀` is again a tangle, in the disc `E₀`, into which nothing enters
at the two corners, the end points of `σ₀` (`MarkedSurface.IsDiskTangle.of_crosscut`); so each
of its points lies on an arc with both ends on `Γ₀`, which cuts off a smaller disc, and the
number of points of `K₀` on the boundary arc decreases.

## Main results

* `MarkedSurface.exists_isOpen_inter_subset_of_isArc`: an arc on a set that is a line in a planar
  chart at a point of the arc, not an end point, contains a neighbourhood of the point in the set.
* `MarkedSurface.IsDisk.notMem_interior_of_mem_circle`: a point of the boundary circle of a disc
  that has a planar chart is not an interior point of the disc.
* `MarkedSurface.IsDisk.exists_isOpen_inter_subset_arc`: where an arc in a disc ends at a crossing
  of the boundary circle, the arc is all of the set near its end point inside the disc.
* `MarkedSurface.IsDisk.isOpen_diff_of_subset`: the interior of a disc inside a disc with open
  interior is open.
* `MarkedSurface.IsDiskTangle.of_crosscut`: the tangle cut off by an arc.
* `MarkedSurface.IsDiskTangle.exists_outermost_of`: an outermost arc, given the arcs through
  the points of tangles without crossings and loops.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- An arc on a set `K` contains a neighbourhood in `K` of each of its points, other than its
end points, at which `K` is a line in a planar chart. -/
theorem exists_isOpen_inter_subset_of_isArc {K σ : Set S} {u v z : S}
    (hσ : Jordan.IsArc σ u v) (hσK : σ ⊆ K) (hz : z ∈ σ) (hzu : z ≠ u) (hzv : z ≠ v)
    (h : PlanarAt K z {w | w.im = 0}) : ∃ U : Set S, IsOpen U ∧ z ∈ U ∧ K ∩ U ⊆ σ := by
  obtain ⟨γ, hγc, hγi, rfl, rfl, rfl⟩ := hσ
  obtain ⟨t₀, ht₀, rfl⟩ := hz
  obtain ⟨e, hze, hz0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  have ht0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h => hzu (by rw [← h])
  have ht1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h => hzv (by rw [h])
  -- a short piece of the arc stays in the chart
  have hnhds : γ ⁻¹' e.source ∈ 𝓝[Icc 0 1] t₀ :=
    (hγc t₀ ht₀).preimage_mem_nhdsWithin (e.open_source.mem_nhds hze)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  obtain ⟨δ, hδ, hδr, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ δ ≤ t₀ ∧ δ ≤ 1 - t₀ :=
    ⟨min (r / 2) (min t₀ (1 - t₀)), lt_min (by linarith) (lt_min ht0 (by linarith)),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hI : ∀ s ∈ Icc (-δ) δ, t₀ + s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsrc : ∀ s ∈ Icc (-δ) δ, γ (t₀ + s) ∈ e.source := fun s hs => hrsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
    constructor <;> linarith [hs.1, hs.2], hI s hs⟩
  have hreal : ∀ s ∈ Icc (-δ) δ, (e (γ (t₀ + s))).im = 0 := fun s hs =>
    (hKe _ (hsrc s hs)).1 (hσK (mem_image_of_mem γ (hI s hs)))
  have hcont : ContinuousOn (fun s => (e (γ (t₀ + s))).re) (Icc (-δ) δ) :=
    Complex.continuous_re.comp_continuousOn
      (e.continuousOn.comp (hγc.comp (by fun_prop) hI) hsrc)
  -- in the chart it is an injective path on the real line through `0`
  obtain ⟨ε, hε, hεim⟩ := exists_pos_forall_abs_lt_mem_image
    (h := fun s => (e (γ (t₀ + s))).re) hδ hcont
    (fun s hs s' hs' hss' => by
      have h1 := hγi (hI s hs) (hI s' hs') (e.injOn (hsrc s hs) (hsrc s' hs')
        (Complex.ext hss' (by rw [hreal s hs, hreal s' hs'])))
      linarith)
    (by simp [hz0])
  refine ⟨e.source ∩ e ⁻¹' ball 0 ε, e.isOpen_inter_preimage isOpen_ball,
    ⟨hze, by simp [hz0, hε]⟩, ?_⟩
  rintro x ⟨hxK, hxs, hxε⟩
  have hxim : (e x).im = 0 := (hKe x hxs).1 hxK
  have hxre : |(e x).re| < ε := (Complex.abs_re_le_norm _).trans_lt (by simpa using hxε)
  obtain ⟨s, hs, hse⟩ := hεim _ hxre
  have hxs' : e (γ (t₀ + s)) = e x := Complex.ext hse (by rw [hreal s hs, hxim])
  rw [← e.injOn (hsrc s hs) hxs hxs']
  exact mem_image_of_mem γ (hI s hs)

/-- A point of the boundary circle of a closed disc that has a planar chart is not an interior
point of the disc. -/
theorem IsDisk.notMem_interior_of_mem_circle {B Γ : Set S} (hB : IsDisk B Γ) {x : S}
    (hx : x ∈ Γ) (e : OpenPartialHomeomorph S ℂ) (hxe : x ∈ e.source) : x ∉ interior B := by
  intro hxB
  obtain ⟨φ, ψ, -, hψc, hψφ, hφψ, hψmem, -, hφΓ, -⟩ := hB.exists_param
  have hψi : InjOn ψ B := LeftInvOn.injOn hφψ
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' interior B) :=
    e.isOpen_inter_preimage_symm isOpen_interior
  have hmaps : MapsTo e.symm (e.target ∩ e.symm ⁻¹' interior B) B := fun z hz =>
    interior_subset hz.2
  have hc : ContinuousOn (ψ ∘ e.symm) (e.target ∩ e.symm ⁻¹' interior B) :=
    hψc.comp (e.continuousOn_symm.mono inter_subset_left) hmaps
  have hi : InjOn (ψ ∘ e.symm) (e.target ∩ e.symm ⁻¹' interior B) := fun z hz w hw hzw => by
    rw [← e.right_inv hz.1, ← e.right_inv hw.1, hψi (hmaps hz) (hmaps hw) hzw]
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn hV hc hi
  have hsub : (ψ ∘ e.symm) '' (e.target ∩ e.symm ⁻¹' interior B) ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal ?_ hopen
    rintro _ ⟨z, hz, rfl⟩
    exact hψmem _ (hmaps hz)
  have hmem : ψ x ∈ (ψ ∘ e.symm) '' (e.target ∩ e.symm ⁻¹' interior B) :=
    ⟨e x, ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hxB⟩,
      by simp [e.left_inv hxe]⟩
  have h1 := hsub hmem
  rw [← hφΓ] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [hψφ w (sphere_subset_closedBall hw), mem_ball_zero_iff] at h1
  exact h1.ne (mem_sphere_zero_iff_norm.1 hw)

/-- A closed disc `E` inside a closed disc `B` with open interior: the interior of `E` lies in
the interior of `B`, and is open. -/
theorem IsDisk.isOpen_diff_of_subset {B Γ E C : Set S} (hB : IsDisk B Γ) (hBo : IsOpen (B \ Γ))
    (hE : IsDisk E C) (hEB : E ⊆ B) : E \ C ⊆ B \ Γ ∧ IsOpen (E \ C) := by
  obtain ⟨φ, ψ, -, hψc, hψφ, hφψ, hψmem, -, hφΓ, hopen⟩ := hB.exists_param
  have hψi : InjOn ψ B := LeftInvOn.injOn hφψ
  have hCE : C ⊆ E := hE.circle_subset_disc
  have hD : IsDisk (ψ '' E) (ψ '' C) := hE.image_of_injOn (hψc.mono hEB) (hψi.mono hEB)
  have hO : IsOpen (ψ '' E \ ψ '' C) := hD.isOpen_diff
  have hsub : ψ '' E \ ψ '' C ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal ?_ hO
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    exact hψmem x (hEB hx)
  have hmem : ∀ x ∈ E \ C, ψ x ∈ ψ '' E \ ψ '' C := fun x hx =>
    ⟨mem_image_of_mem ψ hx.1, fun ⟨y, hy, hyx⟩ =>
      hx.2 (hψi (hEB (hCE hy)) (hEB hx.1) hyx ▸ hy)⟩
  have heq : φ '' (ψ '' E \ ψ '' C) = E \ C := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hyC⟩, rfl⟩
      rw [hφψ y (hEB hy)]
      exact ⟨hy, fun h => hyC (mem_image_of_mem ψ h)⟩
    · intro hx
      exact ⟨ψ x, hmem x hx, hφψ x (hEB hx.1)⟩
  refine ⟨fun x hx => ⟨hEB hx.1, fun hxΓ => ?_⟩, heq ▸ hopen hBo _ hO hsub⟩
  have h1 := hsub (hmem x hx)
  rw [← hφΓ] at hxΓ
  obtain ⟨w, hw, rfl⟩ := hxΓ
  rw [hψφ w (sphere_subset_closedBall hw), mem_ball_zero_iff] at h1
  exact h1.ne (mem_sphere_zero_iff_norm.1 hw)

variable [T2Space S]

/-- Where an arc `σ` of `K₀` in a disc `B` with open interior ends at a point `u` at which `K₀`
crosses the boundary circle, the arc contains a neighbourhood of `u` in `K₀ ∩ B`: near `u` the
disc lies on one side of its boundary circle. -/
theorem IsDisk.exists_isOpen_inter_subset_arc {B Γ K₀ σ : Set S} {u v : S} (hB : IsDisk B Γ)
    (hBo : IsOpen (B \ Γ)) (hσ : Jordan.IsArc σ u v) (hσK : σ ⊆ K₀ ∩ B)
    (hσΓ : σ ∩ Γ = {u, v}) (hcross : CrossesAt K₀ Γ u) :
    ∃ U : Set S, IsOpen U ∧ u ∈ U ∧ K₀ ∩ B ∩ U ⊆ σ := by
  obtain ⟨e, hue, hu0, hKe, hΓe⟩ := hcross
  rw [image_inter_source_eq_iff] at hKe hΓe
  obtain ⟨γ, hγc, hγi, rfl, rfl, rfl⟩ := hσ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have huΓ : γ 0 ∈ Γ := (hσΓ ▸ mem_insert _ _ : γ 0 ∈ γ '' Icc 0 1 ∩ Γ).2
  -- a ball in the chart
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target 0 (hu0 ▸ e.map_source hue)
  have hN : IsOpen (e.source ∩ e ⁻¹' ball 0 r) := e.isOpen_inter_preimage isOpen_ball
  have h0N : γ 0 ∈ e.source ∩ e ⁻¹' ball 0 r := ⟨hue, by simp [hu0, hr]⟩
  -- a short piece of the arc stays in the ball
  have hnhds : γ ⁻¹' (e.source ∩ e ⁻¹' ball 0 r) ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (hγc 0 h0).preimage_mem_nhdsWithin (hN.mem_nhds h0N)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  obtain ⟨δ, hδ, hδρ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ δ < 1 :=
    ⟨min (ρ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hI : ∀ t ∈ Icc (0 : ℝ) δ, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hδ1.le⟩
  have hsrc : ∀ t ∈ Icc (0 : ℝ) δ, γ t ∈ e.source ∧ e (γ t) ∈ ball (0 : ℂ) r := fun t ht =>
    hρsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2], hI t ht⟩
  have hreal : ∀ t ∈ Icc (0 : ℝ) δ, (e (γ t)).im = 0 := fun t ht =>
    (hKe _ (hsrc t ht).1).1 (hσK (mem_image_of_mem γ (hI t ht))).1
  have hδmem : δ ∈ Icc (0 : ℝ) δ := right_mem_Icc.2 hδ.le
  -- the side of the boundary circle on which the arc starts
  have ha0 : (e (γ δ)).re ≠ 0 := by
    intro h
    have hΓδ : γ δ ∈ Γ := (hΓe _ (hsrc δ hδmem).1).2 h
    have h2 : γ δ ∈ ({γ 0, γ 1} : Set S) := hσΓ ▸ ⟨mem_image_of_mem γ (hI δ hδmem), hΓδ⟩
    rcases h2 with h2 | h2
    · exact hδ.ne' (hγi (hI δ hδmem) h0 h2)
    · exact hδ1.ne (hγi (hI δ hδmem) h1 h2)
  set a : ℝ := (e (γ δ)).re with ha
  -- the two open half-discs of the chart
  have hside : ∀ c : ℝ,
      IsPreconnected (e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < c * z.re}) ∧
        Disjoint (e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < c * z.re}) Γ := by
    intro c
    constructor
    · refine IsPreconnected.image ?_ _ (e.continuousOn_symm.mono fun z hz => hrt hz.1)
      have hlin : IsLinearMap ℝ (fun z : ℂ => c * z.re) :=
        ⟨fun x y => by simp [mul_add], fun t x => by simp; ring⟩
      exact ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_gt hlin 0)).isPreconnected
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzΓ
      have h2 : (e (e.symm z)).re = 0 := (hΓe _ (e.map_target (hrt hz.1))).1 hzΓ
      rw [e.right_inv (hrt hz.1)] at h2
      have h3 : 0 < c * z.re := hz.2
      rw [h2, mul_zero] at h3
      exact lt_irrefl _ h3
  -- a connected set off the boundary circle that meets the disc lies in its interior
  have hclopen : ∀ Q : Set S, IsPreconnected Q → Disjoint Q Γ → (Q ∩ B).Nonempty →
      Q ⊆ B \ Γ := by
    intro Q hQ hQΓ hQB
    refine hQ.subset_left_of_subset_union hBo hB.isClosed_disc.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' hx.1) (fun x hx => ?_) ?_
    · by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, fun h => disjoint_left.1 hQΓ hx h⟩
      · exact Or.inr hxB
    · obtain ⟨x, hxQ, hxB⟩ := hQB
      exact ⟨x, hxQ, hxB, fun h => disjoint_left.1 hQΓ hxQ h⟩
  -- the side of the arc lies in the disc
  have hpos : e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < a * z.re} ⊆ B \ Γ :=
    hclopen _ (hside a).1 (hside a).2 ⟨γ δ, ⟨e (γ δ), ⟨(hsrc δ hδmem).2, mul_self_pos.2 ha0⟩,
      e.left_inv (hsrc δ hδmem).1⟩, (hσK (mem_image_of_mem γ (hI δ hδmem))).2⟩
  -- the other side does not meet the disc
  have hneg : Disjoint (e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < -a * z.re}) B := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have hneg' := hclopen _ (hside (-a)).1 (hside (-a)).2 (nonempty_iff_ne_empty.2 hne)
    have hball : e.source ∩ e ⁻¹' ball 0 r ⊆ B := by
      rintro x ⟨hxs, hxr⟩
      rcases lt_trichotomy (a * (e x).re) 0 with h | h | h
      · exact (hneg' ⟨e x, ⟨hxr, by linarith [neg_mul a (e x).re]⟩, e.left_inv hxs⟩).1
      · have h2 : (e x).re = 0 := (mul_eq_zero.1 h).resolve_left ha0
        exact hB.circle_subset_disc ((hΓe x hxs).2 h2)
      · exact (hpos ⟨e x, ⟨hxr, h⟩, e.left_inv hxs⟩).1
    exact hB.notMem_interior_of_mem_circle huΓ e hue (interior_maximal hball hN h0N)
  -- the arc covers an interval of the real axis of the chart
  have hcont : ContinuousOn (fun t => a * (e (γ t)).re) (Icc 0 δ) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (e.continuousOn.comp (hγc.mono hI) fun t ht => (hsrc t ht).1))
  have hivt := intermediate_value_Icc hδ.le hcont
  refine ⟨e.source ∩ e ⁻¹' ball 0 (min r |a|), e.isOpen_inter_preimage isOpen_ball,
    ⟨hue, by simp [hu0, hr, ha0]⟩, ?_⟩
  rintro x ⟨⟨hxK, hxB⟩, hxs, hxε⟩
  have hxim : (e x).im = 0 := (hKe x hxs).1 hxK
  have hxn : ‖e x‖ < min r |a| := by simpa using hxε
  have hxr : e x ∈ ball (0 : ℂ) r := by simpa using hxn.trans_le (min_le_left _ _)
  have hxa : |(e x).re| < |a| :=
    (Complex.abs_re_le_norm _).trans_lt (hxn.trans_le (min_le_right _ _))
  have hge : 0 ≤ a * (e x).re := by
    by_contra hlt
    have hlt' : a * (e x).re < 0 := not_le.1 hlt
    exact disjoint_left.1 hneg
      ⟨e x, ⟨hxr, by linarith [neg_mul a (e x).re]⟩, e.left_inv hxs⟩ hxB
  have hle : a * (e x).re ≤ a * a :=
    calc a * (e x).re ≤ |a * (e x).re| := le_abs_self _
      _ = |a| * |(e x).re| := abs_mul _ _
      _ ≤ |a| * |a| := mul_le_mul_of_nonneg_left hxa.le (abs_nonneg a)
      _ = a * a := abs_mul_abs_self a
  obtain ⟨t, ht, hte⟩ := hivt (show a * (e x).re ∈ Icc (a * (e (γ 0)).re) (a * a) from
    ⟨by rw [hu0]; simpa using hge, hle⟩)
  have hre : (e (γ t)).re = (e x).re := mul_left_cancel₀ ha0 hte
  have hxt : e (γ t) = e x := Complex.ext hre (by rw [hreal t ht, hxim])
  rw [← e.injOn (hsrc t ht).1 hxs hxt]
  exact mem_image_of_mem γ (hI t ht)

variable {M : Set S}

/-- **The tangle cut off by an arc.**  Let `K₀` be a tangle without crossings in the disc `B`,
and let an arc `σ₀` of `K₀` cut off from `B`, with the arc `Γ₀` of the boundary circle, a disc
`E₀` without corners and marked points.  Then `K₀` without the interior of `σ₀` is a tangle in
`E₀`, whose corners are the end points of `σ₀`, and nothing of it enters `E₀` at the corners. -/
theorem IsDiskTangle.of_crosscut {B Γ K₀ F σ₀ Γ₀ E₀ : Set S} {u₀ v₀ : S}
    (h : IsDiskTangle M B Γ K₀ F) (hc : tangleCrossings M B Γ K₀ = ∅)
    (hσ₀ : Jordan.IsArc σ₀ u₀ v₀) (hσ₀K : σ₀ ⊆ K₀ ∩ B) (hσ₀Γ : σ₀ ∩ Γ = {u₀, v₀})
    (hΓ₀ : Jordan.IsArc Γ₀ u₀ v₀) (hΓ₀Γ : Γ₀ ⊆ Γ) (hE₀ : IsDisk E₀ (σ₀ ∪ Γ₀)) (hE₀B : E₀ ⊆ B)
    (hE₀F : E₀ ∩ F = ∅) (hE₀M : E₀ ∩ M = ∅) :
    IsDiskTangle M E₀ (σ₀ ∪ Γ₀) (K₀ \ σ₀ ∪ {u₀, v₀}) {u₀, v₀} ∧
      ∀ a ∈ ({u₀, v₀} : Set S), ∃ U ∈ 𝓝 a, (K₀ \ σ₀ ∪ {u₀, v₀}) ∩ E₀ ∩ U ⊆ {a} := by
  have hu₀σ : u₀ ∈ σ₀ := hσ₀.left_mem
  have hv₀σ : v₀ ∈ σ₀ := hσ₀.right_mem
  have hCE : σ₀ ∪ Γ₀ ⊆ E₀ := hE₀.circle_subset_disc
  have hσ₀E : σ₀ ⊆ E₀ := subset_union_left.trans hCE
  have hu₀Γ : u₀ ∈ Γ := (hσ₀Γ ▸ mem_insert u₀ {v₀} : u₀ ∈ σ₀ ∩ Γ).2
  have hv₀Γ : v₀ ∈ Γ := (hσ₀Γ ▸ mem_insert_of_mem u₀ (mem_singleton v₀) : v₀ ∈ σ₀ ∩ Γ).2
  have hσ₀cl : IsClosed σ₀ := hσ₀.isClosed
  obtain ⟨hint, hopen⟩ := h.disk.isOpen_diff_of_subset h.isOpen hE₀ hE₀B
  have hnotF : ∀ x ∈ E₀, x ∉ F := fun x hx hxF =>
    Set.eq_empty_iff_forall_notMem.1 hE₀F x ⟨hx, hxF⟩
  have hnotM : ∀ x ∈ E₀, x ∉ M := fun x hx hxM =>
    Set.eq_empty_iff_forall_notMem.1 hE₀M x ⟨hx, hxM⟩
  -- `K₀` is a line at the points inside the disc that are not marked
  have hline : ∀ z ∈ K₀, z ∈ B \ Γ → z ∉ M → PlanarAt K₀ z {w | w.im = 0} := by
    intro z hzK hzB hzM
    obtain ⟨K, hK, hKeq⟩ := h.diagram
    have hzK' : z ∈ K := (hKeq.symm ▸ (⟨hzK, hzB⟩ : z ∈ K₀ ∩ (B \ Γ)) : z ∈ K ∩ (B \ Γ)).1
    rcases hK.unmarked z hzK' hzM with h1 | h1
    · exact h1.of_inter_eq h.isOpen hzB hKeq
    · have h2 : z ∈ tangleCrossings M B Γ K₀ := ⟨hzB, hzM, h1.of_inter_eq h.isOpen hzB hKeq⟩
      rw [hc] at h2
      exact h2.elim
  -- the arc is open in `K₀` at the points other than its end points
  have hrel : ∀ z ∈ σ₀, z ≠ u₀ → z ≠ v₀ → ∃ U : Set S, IsOpen U ∧ z ∈ U ∧ K₀ ∩ U ⊆ σ₀ := by
    intro z hz hzu hzv
    have hzΓ : z ∉ Γ := fun hzΓ => by
      have h1 : z ∈ ({u₀, v₀} : Set S) := hσ₀Γ ▸ ⟨hz, hzΓ⟩
      rcases h1 with h1 | h1
      exacts [hzu h1, hzv h1]
    exact exists_isOpen_inter_subset_of_isArc hσ₀ (fun y hy => (hσ₀K hy).1) hz hzu hzv
      (hline z (hσ₀K hz).1 ⟨(hσ₀K hz).2, hzΓ⟩ (hnotM z (hσ₀E hz)))
  have hK'K : K₀ \ σ₀ ∪ {u₀, v₀} ⊆ K₀ := by
    rintro x (hx | hx | hx)
    · exact hx.1
    · exact hx ▸ (hσ₀K hu₀σ).1
    · exact hx ▸ (hσ₀K hv₀σ).1
  have hK'σ : ∀ x ∈ K₀ \ σ₀ ∪ {u₀, v₀}, x ∈ σ₀ → x ∈ ({u₀, v₀} : Set S) := by
    rintro x (hx | hx) hxσ
    · exact (hx.2 hxσ).elim
    · exact hx
  have hclosed : IsClosed (K₀ \ σ₀ ∪ {u₀, v₀}) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxK : x ∈ K₀
    · have hxσ : x ∈ σ₀ := by
        by_contra hxσ
        exact hx (Or.inl ⟨hxK, hxσ⟩)
      have hxu : x ≠ u₀ := fun h1 => hx (Or.inr (Or.inl h1))
      have hxv : x ≠ v₀ := fun h1 => hx (Or.inr (Or.inr h1))
      obtain ⟨U, hU, hxU, hKU⟩ := hrel x hxσ hxu hxv
      refine ⟨U ∩ ({u₀, v₀} : Set S)ᶜ, ?_,
        hU.inter (Set.toFinite ({u₀, v₀} : Set S)).isClosed.isOpen_compl, ⟨hxU, ?_⟩⟩
      · rintro y ⟨hyU, hyuv⟩ hy
        exact hyuv (hK'σ y hy (hKU ⟨hK'K hy, hyU⟩))
      · rintro (h1 | h1)
        exacts [hxu h1, hxv h1]
    · exact ⟨K₀ᶜ, fun y hy hy' => hy (hK'K hy'), h.closed.isOpen_compl, hxK⟩
  refine ⟨⟨hE₀, hopen, hclosed, Set.toFinite _, ?_, ?_, ?_⟩, ?_⟩
  · -- finitely many points on the boundary
    refine ((Set.toFinite ({u₀, v₀} : Set S)).union h.finite_inter).subset ?_
    rintro x ⟨hxK, hxC⟩
    by_cases hxσ : x ∈ σ₀
    · exact Or.inl (hK'σ x hxK hxσ)
    · exact Or.inr ⟨hK'K hxK, hΓ₀Γ (hxC.resolve_left hxσ)⟩
  · -- crossings with the boundary
    rintro x ⟨hxK, hxC⟩ hxuv
    have hxσ : x ∉ σ₀ := fun hxσ => hxuv (hK'σ x hxK hxσ)
    have hxΓ₀ : x ∈ Γ₀ := hxC.resolve_left hxσ
    have hcr : CrossesAt K₀ Γ x := h.crosses x ⟨hK'K hxK, hΓ₀Γ hxΓ₀⟩ (hnotF x (hCE hxC))
    have hxu : x ≠ u₀ := fun h1 => hxσ (h1 ▸ hu₀σ)
    have hxv : x ≠ v₀ := fun h1 => hxσ (h1 ▸ hv₀σ)
    obtain ⟨U, hU, hxU, hΓU⟩ :=
      exists_isOpen_inter_subset_of_isArc hΓ₀ hΓ₀Γ hxΓ₀ hxu hxv hcr.planarAt_right
    refine hcr.of_inter_eq (hU.inter hσ₀cl.isOpen_compl) ⟨hxU, hxσ⟩ ?_ ?_
    · ext y
      constructor
      · rintro ⟨hyK, hyU, hyσ⟩
        exact ⟨Or.inl ⟨hyK, hyσ⟩, hyU, hyσ⟩
      · rintro ⟨hyK, hyU, hyσ⟩
        exact ⟨hK'K hyK, hyU, hyσ⟩
    · ext y
      constructor
      · rintro ⟨hyΓ, hyU, hyσ⟩
        exact ⟨Or.inr (hΓU ⟨hyΓ, hyU⟩), hyU, hyσ⟩
      · rintro ⟨hyC, hyU, hyσ⟩
        exact ⟨hΓ₀Γ (hyC.resolve_left hyσ), hyU, hyσ⟩
  · -- inside the disc it is the same curve diagram
    obtain ⟨K, hK, hKeq⟩ := h.diagram
    refine ⟨K, hK, ?_⟩
    ext y
    constructor
    · rintro ⟨hyK, hyE⟩
      have hyK₀ : y ∈ K₀ := (hKeq ▸ (⟨hyK, hint hyE⟩ : y ∈ K ∩ (B \ Γ)) : y ∈ K₀ ∩ (B \ Γ)).1
      exact ⟨Or.inl ⟨hyK₀, fun hyσ => hyE.2 (Or.inl hyσ)⟩, hyE⟩
    · rintro ⟨hyK, hyE⟩
      exact ⟨(hKeq.symm ▸ (⟨hK'K hyK, hint hyE⟩ : y ∈ K₀ ∩ (B \ Γ)) : y ∈ K ∩ (B \ Γ)).1, hyE⟩
  · -- nothing enters at the corners
    have key : ∀ p q : S, Jordan.IsArc σ₀ p q → ({p, q} : Set S) = {u₀, v₀} →
        ∃ U ∈ 𝓝 p, (K₀ \ σ₀ ∪ {u₀, v₀}) ∩ E₀ ∩ U ⊆ {p} := by
      intro p q hpq huv
      have hpσ : p ∈ σ₀ := hpq.left_mem
      have hpΓ : p ∈ Γ := by
        have h1 : p ∈ ({u₀, v₀} : Set S) := huv ▸ mem_insert p {q}
        rcases h1 with rfl | rfl
        exacts [hu₀Γ, hv₀Γ]
      have hcr : CrossesAt K₀ Γ p := h.crosses p ⟨(hσ₀K hpσ).1, hpΓ⟩ (hnotF p (hσ₀E hpσ))
      obtain ⟨U, hU, hpU, hKU⟩ :=
        h.disk.exists_isOpen_inter_subset_arc h.isOpen hpq hσ₀K (hσ₀Γ.trans huv.symm) hcr
      refine ⟨U ∩ {q}ᶜ, (hU.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hpU, hpq.ne⟩, ?_⟩
      rintro y ⟨⟨hyK, hyE⟩, hyU, hyq⟩
      have hyσ : y ∈ σ₀ := hKU ⟨⟨hK'K hyK, hE₀B hyE⟩, hyU⟩
      have h1 : y ∈ ({p, q} : Set S) := huv ▸ hK'σ y hyK hyσ
      exact h1.resolve_right hyq
    rintro a (rfl | rfl)
    · exact key a v₀ hσ₀ rfl
    · exact key a u₀ hσ₀.symm (pair_comm a u₀)

/-- **An outermost arc**, given the arcs of tangles without crossings and loops.  In a tangle
without crossings and loops let the arc `σ₀` of `K₀` cut off, with the arc `Γ₀` of the boundary
circle, a disc `E₀` without corners and marked points.  Then some arc `σ` of `K₀` in `E₀` is
outermost: with the part `Γ₁` of `Γ₀` between its end points it bounds a disc `E` that contains
nothing else of `K₀`.  The hypothesis `harcs` is the structure of tangles without crossings and
loops into which nothing enters at the corners: every point lies on an arc between points of
the boundary circle or marked points, or on a loop through one marked point. -/
theorem IsDiskTangle.exists_outermost_of {B Γ K₀ F σ₀ Γ₀ E₀ : Set S} {u₀ v₀ : S}
    (harcs : ∀ {B' Γ' K' F' : Set S} {x : S}, IsDiskTangle M B' Γ' K' F' →
      tangleCrossings M B' Γ' K' = ∅ → tangleLoops M B' Γ' K' = ∅ →
      (∀ a ∈ F', ∃ U ∈ 𝓝 a, K' ∩ B' ∩ U ⊆ {a}) → x ∈ K' ∩ B' → x ∉ F' → x ∉ M →
      (∃ (σ : Set S) (u v : S), Jordan.IsArc σ u v ∧ x ∈ σ ∧ σ ⊆ K' ∩ B' ∧
          σ ∩ (Γ' ∪ M) = {u, v} ∧ u ∉ F' ∧ v ∉ F') ∨
        ∃ (J : Set S) (q : S), Jordan.IsJordanCurve J ∧ x ∈ J ∧ J ⊆ K' ∩ (B' \ Γ') ∧
          J ∩ M = {q})
    (h : IsDiskTangle M B Γ K₀ F) (hc : tangleCrossings M B Γ K₀ = ∅)
    (hl : tangleLoops M B Γ K₀ = ∅) (hσ₀ : Jordan.IsArc σ₀ u₀ v₀) (hσ₀K : σ₀ ⊆ K₀ ∩ B)
    (hσ₀Γ : σ₀ ∩ Γ = {u₀, v₀}) (hΓ₀ : Jordan.IsArc Γ₀ u₀ v₀) (hΓ₀Γ : Γ₀ ⊆ Γ)
    (hE₀ : IsDisk E₀ (σ₀ ∪ Γ₀)) (hE₀B : E₀ ⊆ B) (hE₀F : E₀ ∩ F = ∅) (hE₀M : E₀ ∩ M = ∅) :
    ∃ (σ Γ₁ E : Set S) (u v : S), Jordan.IsArc σ u v ∧ σ ⊆ K₀ ∩ E₀ ∧ σ ∩ Γ = {u, v} ∧
      Jordan.IsArc Γ₁ u v ∧ Γ₁ ⊆ Γ₀ ∧ IsDisk E (σ ∪ Γ₁) ∧ E ⊆ E₀ ∧ K₀ ∩ E = σ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (K₀ ∩ Γ₀).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing σ₀ Γ₀ E₀ u₀ v₀ with
  | _ n ih =>
  have hCE : σ₀ ∪ Γ₀ ⊆ E₀ := hE₀.circle_subset_disc
  have hσ₀E : σ₀ ⊆ E₀ := subset_union_left.trans hCE
  by_cases hK : K₀ ∩ E₀ = σ₀
  · exact ⟨σ₀, Γ₀, E₀, u₀, v₀, hσ₀, fun y hy => ⟨(hσ₀K hy).1, hσ₀E hy⟩, hσ₀Γ, hΓ₀,
      Subset.rfl, hE₀, Subset.rfl, hK⟩
  -- a point of `K₀` in the disc off the arc
  obtain ⟨x, hxKE, hxσ⟩ : ∃ x ∈ K₀ ∩ E₀, x ∉ σ₀ := by
    by_contra hne
    exact hK (Subset.antisymm (fun y hy => by_contra fun hyσ => hne ⟨y, hy, hyσ⟩)
      fun y hy => ⟨(hσ₀K hy).1, hσ₀E hy⟩)
  obtain ⟨hT, hcorner⟩ := h.of_crosscut hc hσ₀ hσ₀K hσ₀Γ hΓ₀ hΓ₀Γ hE₀ hE₀B hE₀F hE₀M
  obtain ⟨hint, hopen⟩ := h.disk.isOpen_diff_of_subset h.isOpen hE₀ hE₀B
  have hnotM : ∀ y ∈ E₀, y ∉ M := fun y hy hyM =>
    Set.eq_empty_iff_forall_notMem.1 hE₀M y ⟨hy, hyM⟩
  have hK'K : K₀ \ σ₀ ∪ {u₀, v₀} ⊆ K₀ := by
    rintro y (hy | hy | hy)
    · exact hy.1
    · exact hy ▸ (hσ₀K hσ₀.left_mem).1
    · exact hy ▸ (hσ₀K hσ₀.right_mem).1
  have hc' : tangleCrossings M E₀ (σ₀ ∪ Γ₀) (K₀ \ σ₀ ∪ {u₀, v₀}) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyE, hyM, hy⟩
    have hyσ : y ∉ σ₀ := fun hyσ => hyE.2 (Or.inl hyσ)
    have h1 : y ∈ tangleCrossings M B Γ K₀ := by
      refine ⟨hint hyE, hyM, hy.of_inter_eq hσ₀.isClosed.isOpen_compl hyσ ?_⟩
      ext w
      constructor
      · rintro ⟨hw, hwσ⟩
        exact ⟨hK'K hw, hwσ⟩
      · rintro ⟨hw, hwσ⟩
        exact ⟨Or.inl ⟨hw, hwσ⟩, hwσ⟩
    rw [hc] at h1
    exact h1
  have hl' : tangleLoops M E₀ (σ₀ ∪ Γ₀) (K₀ \ σ₀ ∪ {u₀, v₀}) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro J ⟨hJ, hJK, hJM⟩
    have h1 : J ∈ tangleLoops M B Γ K₀ :=
      ⟨hJ, fun y hy => ⟨hK'K (hJK hy).1, hint (hJK hy).2⟩, hJM⟩
    rw [hl] at h1
    exact h1
  have hxuv : x ∉ ({u₀, v₀} : Set S) := by
    rintro (rfl | rfl)
    exacts [hxσ hσ₀.left_mem, hxσ hσ₀.right_mem]
  rcases harcs hT hc' hl' hcorner (x := x) ⟨Or.inl ⟨hxKE.1, hxσ⟩, hxKE.2⟩ hxuv
    (hnotM x hxKE.2) with ⟨σ', u', v', hσ', -, hσ'K, hσ'C, hu', hv'⟩ | ⟨J, q, -, -, hJK, hJM⟩
  swap
  · -- a loop through a marked point: there is none in the disc
    have hq : q ∈ J ∩ M := hJM ▸ mem_singleton q
    exact (hnotM q (hJK hq.1).2.1 hq.2).elim
  -- the arc through the point
  have hσ'E : σ' ⊆ E₀ := fun y hy => (hσ'K hy).2
  have hσ'σ : ∀ y ∈ σ', y ∉ σ₀ := by
    intro y hy hyσ
    have h1 : y ∈ ({u₀, v₀} : Set S) := by
      rcases (hσ'K hy).1 with h2 | h2
      · exact (h2.2 hyσ).elim
      · exact h2
    have h2 : y ∈ ({u', v'} : Set S) := hσ'C ▸ ⟨hy, Or.inl (Or.inl hyσ)⟩
    rcases h2 with rfl | rfl
    · exact hu' h1
    · exact hv' h1
  have hσ'C' : σ' ∩ (σ₀ ∪ Γ₀) = {u', v'} := by
    refine Subset.antisymm (fun y hy => hσ'C ▸ ⟨hy.1, Or.inl hy.2⟩) ?_
    have key : ∀ y ∈ σ' ∩ (σ₀ ∪ Γ₀ ∪ M), y ∈ σ' ∩ (σ₀ ∪ Γ₀) := fun y hy =>
      ⟨hy.1, hy.2.resolve_right (hnotM y (hσ'E hy.1))⟩
    rintro y (rfl | rfl)
    · exact key _ (hσ'C ▸ mem_insert _ _)
    · exact key _ (hσ'C ▸ mem_insert_of_mem _ rfl)
  have hu'Γ₀ : u' ∈ Γ₀ :=
    (hσ'C' ▸ mem_insert u' {v'} : u' ∈ σ' ∩ (σ₀ ∪ Γ₀)).2.resolve_left
      (hσ'σ u' hσ'.left_mem)
  have hv'Γ₀ : v' ∈ Γ₀ :=
    (hσ'C' ▸ mem_insert_of_mem u' (mem_singleton v') : v' ∈ σ' ∩ (σ₀ ∪ Γ₀)).2.resolve_left
      (hσ'σ v' hσ'.right_mem)
  obtain ⟨Γ₁', Γ₂', E₁', E₂', hΓ₁', hΓ₂', hun, hinter, hE₁', hE₂', hEun, -, -, -⟩ :=
    hE₀.exists_isDisk_of_crosscut hopen hσ' hσ'E hσ'C'
  -- the disc cut off on the side away from the old arc
  obtain ⟨Γ₁, E₁, hΓ₁, hΓ₁Γ₀, hu₀Γ₁, hE₁, hE₁E⟩ : ∃ Γ₁ E₁ : Set S, Jordan.IsArc Γ₁ u' v' ∧
      Γ₁ ⊆ Γ₀ ∧ u₀ ∉ Γ₁ ∧ IsDisk E₁ (σ' ∪ Γ₁) ∧ E₁ ⊆ E₀ := by
    have key : ∀ Γa Γb : Set S, Γa ∪ Γb = σ₀ ∪ Γ₀ → Γa ∩ Γb = {u', v'} → σ₀ ⊆ Γb →
        Γa ⊆ Γ₀ ∧ u₀ ∉ Γa := by
      intro Γa Γb hab hab' hσb
      have hdis : ∀ y ∈ Γa, y ∉ σ₀ := fun y hya hyσ => by
        have h1 : y ∈ ({u', v'} : Set S) := hab' ▸ ⟨hya, hσb hyσ⟩
        rcases h1 with rfl | rfl
        · exact hσ'σ _ hσ'.left_mem hyσ
        · exact hσ'σ _ hσ'.right_mem hyσ
      exact ⟨fun y hy => (hab ▸ (Or.inl hy : y ∈ Γa ∪ Γb) : y ∈ σ₀ ∪ Γ₀).resolve_left
        (hdis y hy), fun hu => hdis u₀ hu hσ₀.left_mem⟩
    have hσ₀disj : σ₀ ∩ (Γ₁' ∩ Γ₂') = ∅ := by
      rw [hinter, Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hyσ, rfl | rfl⟩
      · exact hσ'σ _ hσ'.left_mem hyσ
      · exact hσ'σ _ hσ'.right_mem hyσ
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hσ₀.isPreconnected Γ₁' Γ₂'
      hΓ₁'.isClosed hΓ₂'.isClosed (hun ▸ subset_union_left) hσ₀disj with h1 | h1
    · obtain ⟨h2, h3⟩ := key Γ₂' Γ₁' (by rw [union_comm, hun]) (by rw [inter_comm, hinter]) h1
      exact ⟨Γ₂', E₂', hΓ₂', h2, h3, hE₂', hEun ▸ subset_union_right⟩
    · obtain ⟨h2, h3⟩ := key Γ₁' Γ₂' hun hinter h1
      exact ⟨Γ₁', E₁', hΓ₁', h2, h3, hE₁', hEun ▸ subset_union_left⟩
  -- the induction hypothesis for the new arc
  have hσ'K₀ : σ' ⊆ K₀ ∩ B := fun y hy => ⟨hK'K (hσ'K hy).1, hE₀B (hσ'E hy)⟩
  have hσ'Γ : σ' ∩ Γ = {u', v'} := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyΓ⟩
      have hyC : y ∈ σ₀ ∪ Γ₀ := by
        by_contra hyC
        exact (hint ⟨hσ'E hy, hyC⟩).2 hyΓ
      exact hσ'C' ▸ ⟨hy, hyC⟩
    · rintro y (rfl | rfl)
      · exact ⟨hσ'.left_mem, hΓ₀Γ hu'Γ₀⟩
      · exact ⟨hσ'.right_mem, hΓ₀Γ hv'Γ₀⟩
  have hlt : (K₀ ∩ Γ₁).ncard < n := by
    rw [← hn]
    exact Set.ncard_lt_ncard ⟨inter_subset_inter_right _ hΓ₁Γ₀, fun hsub =>
      hu₀Γ₁ (hsub ⟨(hσ₀K hσ₀.left_mem).1, hΓ₀.left_mem⟩).2⟩
      (h.finite_inter.subset (inter_subset_inter_right _ hΓ₀Γ))
  obtain ⟨σ, Γ₂, E, u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    ih _ hlt hσ' hσ'K₀ hσ'Γ hΓ₁ (hΓ₁Γ₀.trans hΓ₀Γ) hE₁ (hE₁E.trans hE₀B)
      (by rw [← subset_empty_iff, ← hE₀F]; exact inter_subset_inter_left _ hE₁E)
      (by rw [← subset_empty_iff, ← hE₀M]; exact inter_subset_inter_left _ hE₁E) rfl
  exact ⟨σ, Γ₂, E, u, v, h1, fun y hy => ⟨(h2 hy).1, hE₁E (h2 hy).2⟩, h3, h4,
    h5.trans hΓ₁Γ₀, h6, h7.trans hE₁E, h8⟩

end MarkedSurface
