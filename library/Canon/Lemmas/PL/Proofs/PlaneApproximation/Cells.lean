/-
Embeddings of the plane made piecewise affine in convex cells.
-/
import Canon.Lemmas.Jordan.CellChange
import Canon.Lemmas.Jordan.DiscMove
import Canon.Lemmas.Jordan.StraightCorner
import Canon.Lemmas.PL.Proofs.SurfaceApproximation.Gluing
import Canon.Lemmas.TopManifold.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-!
# Piecewise affine changes in convex cells

An embedding of the plane is changed in a convex cell: near the centre of a disc the images of radii
become straight, on a chord with straight ends the map becomes piecewise affine, and in a polygon on
whose sides it is piecewise affine it becomes so everywhere.

## Main results

* `PL.exists_cellChange_corner`, `PL.exists_cellChange_chord`, `PL.exists_cellChange_fill`
-/

open Set Metric Topology Geometry Canon Jordan
open NormalSurfaces.Conjugacy

namespace PL

/-- A convex body of the plane is the image of the closed round disc. -/
theorem exists_homeomorph_convex {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hne : (interior A).Nonempty) : ∃ e : ℂ ≃ₜ ℂ, e '' closedBall 0 1 = A ∧
      e '' ball 0 1 = interior A ∧ e '' sphere 0 1 = frontier A := by
  obtain ⟨h, hi, hcl, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hA hne
    hAc.isBounded
  rw [hAc.isClosed.closure_eq] at hcl
  exact ⟨h.symm, by rw [← hcl]; exact h.toEquiv.symm_image_image _,
    by rw [← hi]; exact h.toEquiv.symm_image_image _,
    by rw [← hf]; exact h.toEquiv.symm_image_image _⟩

/-- A convex body of the plane is a surface. -/
theorem isTopologicalManifold_convex {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hne : (interior A).Nonempty) : TopManifold.IsTopologicalManifold 2 A := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_convex hA hAc hne
  exact TopManifold.isTopologicalManifold_complexClosedBall.of_homeomorph
    ((e.image _).trans (Homeomorph.setCongr he))

/-- A bounded part of the plane lies in a convex triangulated disc. -/
theorem exists_complex_superset {S : Set ℂ} (hS : Bornology.IsBounded S) :
    ∃ K : SimplicialComplex ℝ ℂ, K.faces.Finite ∧ S ⊆ K.space ∧ Convex ℝ K.space ∧
      TopManifold.IsTopologicalManifold 2 K.space := by
  classical
  obtain ⟨B, hB, hSB⟩ := hS.subset_closedBall_lt 0 0
  let a : ℂ := ⟨-B, -B⟩
  let p : Fin 3 → ℂ := ![a, a + (4 * B : ℝ), a + (4 * B : ℝ) * Complex.I]
  have hp : AffineIndependent ℝ p := by
    refine affineIndependent_of_ne_of_mem_of_mem_of_notMem
      (s := AffineSubspace.mk' a (LinearMap.ker Complex.imLm)) ?_ (AffineSubspace.self_mem_mk' _ _)
      ?_ ?_
    · simp [hB.ne']
    · simp [AffineSubspace.mem_mk']
    · simp [AffineSubspace.mem_mk', hB.ne']
  let K : SimplicialComplex ℝ ℂ := SimplicialComplex.ofAffineIndependent
    { faces := {t | t.Nonempty ∧ t ⊆ Finset.univ.image p}
      isRelLowerSet_faces := fun _ ht => ⟨ht.1, fun _ hu hne => ⟨hne, hu.trans ht.2⟩⟩ }
    (hp.range.mono (iUnion₂_subset fun _ ht v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (ht.2 hv)
      exact mem_range_self i))
  have hK : K.space = convexHull ℝ (range p) := by
    ext x
    rw [SimplicialComplex.mem_space_iff]
    refine ⟨fun ⟨t, ht, hx⟩ => convexHull_mono (fun v hv => ?_) hx, fun hx => ⟨Finset.univ.image p,
      ⟨by simp, subset_rfl⟩, by simpa using hx⟩⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (ht.2 hv)
    exact mem_range_self i
  have hsub : closedBall (0 : ℂ) B ⊆ K.space := fun z hz => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    obtain ⟨s, hs⟩ : ∃ s, z.re = 4 * B * s - B := ⟨(z.re + B) / (4 * B), by field_simp; ring⟩
    obtain ⟨t, ht⟩ : ∃ t, z.im = 4 * B * t - B := ⟨(z.im + B) / (4 * B), by field_simp; ring⟩
    have hs0 : 0 ≤ s := by nlinarith
    have ht0 : 0 ≤ t := by nlinarith
    have hst : 0 ≤ 1 - s - t := by nlinarith
    have hz' : z = ∑ i, ![1 - s - t, s, t] i • p i := by
      simp only [Fin.sum_univ_three, p, a]
      apply Complex.ext <;> simp [hs, ht] <;> ring
    rw [hK, hz']
    refine (convex_convexHull ℝ (range p)).sum_mem (fun i _ => ?_)
      (by rw [Fin.sum_univ_three]; simp; ring) fun i _ => subset_convexHull ℝ _ (mem_range_self i)
    fin_cases i
    exacts [hst, hs0, ht0]
  have hc : Convex ℝ K.space := hK ▸ convex_convexHull ℝ _
  refine ⟨K, (Finset.finite_toSet (Finset.univ.image p).powerset).subset fun t ht =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2), hSB.trans hsub, hc,
    isTopologicalManifold_convex hc (hK ▸ (finite_range p).isCompact_convexHull (𝕜 := ℝ))
      ⟨0, mem_interior.2 ⟨_, ball_subset_closedBall.trans hsub, isOpen_ball, by simpa using hB⟩⟩⟩

/-- The image of the frontier of a convex body is a Jordan curve around that of its interior. -/
theorem inside_image_frontier {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hne : (interior A).Nonempty) {h : ℂ → ℂ} (hh : ContinuousOn h A) (hi : InjOn h A) :
    IsJordanCurve (h '' frontier A) ∧ inside (h '' frontier A) = h '' interior A ∧
      cell (h '' frontier A) = h '' A := by
  obtain ⟨e, h1, h2, h3⟩ := exists_homeomorph_convex hA hAc hne
  have hc : ContinuousOn (h ∘ e) (closedBall 0 1) :=
    hh.comp e.continuous.continuousOn fun z hz => h1 ▸ mem_image_of_mem e hz
  have hinj : InjOn (h ∘ e) (closedBall 0 1) :=
    hi.comp e.injective.injOn fun z hz => h1 ▸ mem_image_of_mem e hz
  have h4 := isJordanCurve_image_sphere hc hinj
  have h5 := inside_image_sphere hc hinj
  rw [image_comp, image_comp, h3, h1] at h4
  rw [image_comp, image_comp, h3, h2] at h5
  exact ⟨h4.1, h5, h4.2⟩

/-- A segment has short parts at its ends. -/
theorem exists_short_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a u : E}
    (h : u ≠ a) {r : ℝ} (hr : 0 < r) :
    ∃ w ≠ a, segment ℝ a w ⊆ segment ℝ a u ∩ ball a r := by
  have hd : 0 < dist u a := dist_pos.2 h
  set t := min 1 (r / 2 / dist u a)
  have ht : 0 < t := lt_min one_pos (div_pos (half_pos hr) hd)
  have hw : AffineMap.lineMap a u t ∈ segment ℝ a u ∩ ball a r := by
    refine ⟨segment_eq_image_lineMap ℝ a u ▸ mem_image_of_mem _ ⟨ht.le, min_le_left _ _⟩, ?_⟩
    rw [mem_ball, dist_lineMap_left, Real.norm_of_nonneg ht.le, dist_comm]
    calc t * dist u a ≤ r / 2 / dist u a * dist u a :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
      _ = r / 2 := div_mul_cancel₀ _ hd.ne'
      _ < r := half_lt_self hr
  exact ⟨_, fun h' => ht.ne' ((AffineMap.lineMap_eq_left_iff.1 h').resolve_left h.symm),
    ((convex_segment a u).inter (convex_ball a r)).segment_subset
      ⟨left_mem_segment ℝ a u, mem_ball_self hr⟩ hw⟩

/-- **Corners.** An embedding is changed in a round disc so that the images of given radii begin
with segments. -/
theorem exists_cellChange_corner {v : ℂ} {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : ContinuousOn h (closedBall v r)) (hi : InjOn h (closedBall v r)) {ι : Type*} [Finite ι]
    {p : ι → ℂ} (hp : ∀ j, dist (p j) v = r) (hinj : Function.Injective p) :
    ∃ k, IsCellChange h k (closedBall v r) ∧ k v = h v ∧
      ∀ j, ∃ q ≠ h v, segment ℝ (h v) q ⊆ k '' segment ℝ v (p j) := by
  have hvb : v ∈ ball v r := mem_ball_self hr
  have hsub : ∀ j, segment ℝ v (p j) ⊆ closedBall v r := fun j =>
    (radius_subset hr (hp j)).trans (union_subset ball_subset_closedBall
      (singleton_subset_iff.2 (mem_closedBall.2 (hp j).le)))
  have hopen : IsOpen (h '' ball v r) := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball
    (hh.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem h hvb)
  have hne : ∀ j, p j ≠ v := fun j hj => hr.ne (by rw [← hp j, hj, dist_self])
  have hpb : ∀ j, p j ∈ closedBall v r := fun j => mem_closedBall.2 (hp j).le
  have hfar : ∀ j, ρ ≤ dist (h (p j)) (h v) := fun j => not_lt.1 fun hlt => by
    obtain ⟨z, hz, hzp⟩ := hρb (mem_ball.2 hlt)
    exact (hp j).not_lt (hi (ball_subset_closedBall hz) (hpb j) hzp ▸ mem_ball.1 hz)
  obtain ⟨H, hH, hHy, u, -, hu⟩ := exists_homeomorph_legs (ι := ι) (y := h v) (half_pos hρ)
    (A := fun j => h '' segment ℝ v (p j)) (x := fun j => h (p j))
    (fun j => (isArc_segment (hne j).symm).image (hh.mono (hsub j)) (hi.mono (hsub j)))
    (fun j => (half_lt_self hρ).trans_le (hfar j)) (by
      rintro i j hij _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩ -
      rw [hi (hsub j hb) (hsub i ha) hab] at hb
      rw [show a = v from (inter_radius hr (hp i) (hp j) (hinj.ne hij)).subset ⟨ha, hb⟩])
  have hHb : ∀ w, w ∉ h '' ball v r → H w = w := fun w hw =>
    hH w fun h => hw (hρb (ball_subset_ball (half_le_self hρ.le) h))
  have hmaps : ∀ (G : ℂ ≃ₜ ℂ), (∀ w, w ∉ h '' ball v r → G w = w) → ∀ w ∈ h '' closedBall v r,
      G w ∈ h '' closedBall v r := fun G hG w hw => by
    by_contra hc
    have h1 := G.injective (hG (G w) fun h => hc (image_mono ball_subset_closedBall h))
    rw [h1] at hc
    exact hc hw
  refine ⟨H ∘ h, ⟨H.continuous.comp_continuousOn hh, H.injective.comp_injOn hi, ?_,
    fun z hz => hHb _ ?_⟩, hHy, fun j => ?_⟩
  · rw [image_comp]
    refine subset_antisymm (image_subset_iff.2 (hmaps H hHb)) fun w hw => ⟨H.symm w,
      hmaps H.symm (fun w hw => H.symm_apply_eq.2 (hHb w hw).symm) w hw, H.apply_symm_apply w⟩
  · rw [frontier_closedBall _ hr.ne'] at hz
    rintro ⟨w, hw, hwz⟩
    rw [hi (ball_subset_closedBall hw) (sphere_subset_closedBall hz) hwz] at hw
    exact (mem_sphere.1 hz).not_lt (mem_ball.1 hw)
  · obtain ⟨hju, hev⟩ := hu j
    have hcont : Filter.Tendsto H.symm (𝓝 (h v)) (𝓝 (h v)) := by
      have := H.symm.continuous.tendsto (h v)
      rwa [H.symm_apply_eq.2 hHy.symm] at this
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually hev)
    obtain ⟨w, hw, hws⟩ := exists_short_segment (fun e : u j = h v => by
      rw [e, dist_self] at hju
      linarith) hε
    refine ⟨w, hw, fun z hz => ?_⟩
    have := hball (mem_ball.1 (hws hz).2)
    rw [H.apply_symm_apply] at this
    obtain ⟨y, hy, hyz⟩ := this.2 (hws hz).1
    exact ⟨y, hy, (congrArg H hyz).trans (H.apply_symm_apply z)⟩

/-- **Chords.** An embedding is changed in a convex body so that it is piecewise affine on a chord,
if the image of the chord is straight near its ends. -/
theorem exists_cellChange_chord {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A) {p q : ℂ}
    (hpq : p ≠ q) (hp : p ∈ frontier A) (hq : q ∈ frontier A) (hin : openSegment ℝ p q ⊆ interior A)
    {h : ℂ → ℂ} (hh : ContinuousOn h A) (hi : InjOn h A)
    (hp' : ∃ w ≠ h p, segment ℝ (h p) w ⊆ h '' segment ℝ p q)
    (hq' : ∃ w ≠ h q, segment ℝ (h q) w ⊆ h '' segment ℝ p q) :
    ∃ k, IsCellChange h k A ∧ IsPiecewiseAffineOn k (segment ℝ p q) := by
  have hne : (interior A).Nonempty := ⟨_, hin (midpoint_mem_openSegment p q)⟩
  have hpA : p ∈ A := hAc.isClosed.frontier_subset hp
  have hqA : q ∈ A := hAc.isClosed.frontier_subset hq
  have hSA : segment ℝ p q ⊆ A := hA.segment_subset hpA hqA
  have hne' : h p ≠ h q := hi.ne hpA hqA hpq
  obtain ⟨hJ, hJi, hJc⟩ := inside_image_frontier hA hAc hne continuousOn_id (injOn_id A)
  rw [image_id, image_id] at hJi hJc
  rw [image_id] at hJ
  obtain ⟨hJ', hJi', hJc'⟩ := inside_image_frontier hA hAc hne hh hi
  have hSΩ : h '' segment ℝ p q ⊆ h '' interior A ∪ {h p, h q} := by
    rw [← insert_endpoints_openSegment, image_insert_eq, image_insert_eq]
    rintro _ (rfl | rfl | hx)
    exacts [.inr (.inl rfl), .inr (.inr rfl), .inl (image_mono hin hx)]
  have hr : 0 < dist (h p) (h q) / 2 := half_pos (dist_pos.2 hne')
  obtain ⟨w, hw, hwS⟩ := hp'
  obtain ⟨a, ha, haS⟩ := exists_short_segment hw hr
  obtain ⟨w', hw', hwS'⟩ := hq'
  obtain ⟨b, hb, hbS⟩ := exists_short_segment hw' hr
  have hab : ∀ z ∈ ball (h p) (dist (h p) (h q) / 2), z ∉ ball (h q) (dist (h p) (h q) / 2) :=
    fun z hz hz' => by
      rw [mem_ball, dist_comm] at hz
      linarith [mem_ball.1 hz', dist_triangle (h p) z (h q)]
  have haΩ : segment ℝ (h p) a ⊆ h '' interior A ∪ {h p} := fun z hz => by
    rcases hSΩ (hwS (haS hz).1) with h | h | h
    exacts [.inl h, .inr h, (hab z (haS hz).2 (by rw [h]; exact mem_ball_self hr)).elim]
  have hbΩ : segment ℝ (h q) b ⊆ h '' interior A ∪ {h q} := fun z hz => by
    rcases hSΩ (hwS' (hbS hz).1) with h | h | h
    exacts [.inl h, (hab z (by rw [h]; exact mem_ball_self hr) (hbS hz).2).elim, .inr h]
  have haΩ' := (haΩ (right_mem_segment ℝ _ _)).resolve_right ha
  have hbΩ' := (hbΩ (right_mem_segment ℝ _ _)).resolve_right hb
  -- a polygonal arc
  obtain ⟨K, hK, hAK, -, -⟩ := exists_complex_superset (hAc.image_of_continuousOn hh).isBounded
  have hpΩ : ∀ x ∈ frontier A, h x ∉ h '' interior A := by
    rintro x hx ⟨y, hy, hyx⟩
    exact hx.2 (hi (interior_subset hy) (hAc.isClosed.frontier_subset hx) hyx ▸ hy)
  obtain ⟨B₀, hB₀, hB₀a, hB₀s⟩ := exists_polygonal_arc_of_isPreconnected hK
    (hJi' ▸ hJ'.isOpen_inside) (T := h '' interior A)
    (subset_inter ((image_mono interior_subset).trans hAK) subset_rfl)
    (hA.interior.isPreconnected.image h (hh.mono interior_subset)) haΩ' hbΩ'
    fun h => hab a (haS (right_mem_segment ℝ _ _)).2 (h ▸ (hbS (right_mem_segment ℝ _ _)).2)
  obtain ⟨B₁, hB₁, hB₁a⟩ := (isArc_segment ha.symm).exists_subset_union hB₀a
    fun h => hpΩ p hp (h ▸ hbΩ')
  obtain ⟨B, hB, hBa⟩ := hB₁a.exists_subset_union (isArc_segment hb.symm).symm hne'
  replace hB := hB.trans (union_subset_union_left _ hB₁)
  have hsK : ∀ {x y}, x ∈ A → segment ℝ (h x) y ⊆ h '' interior A ∪ {h x} →
      segment ℝ (h x) y ⊆ K.space := fun hx h => h.trans (union_subset
    ((image_mono interior_subset).trans hAK) (singleton_subset_iff.2 (hAK (mem_image_of_mem _ hx))))
  obtain ⟨φ, hφ, hφp, hφq⟩ := exists_bijOn_segment hK hpq hBa
    ((((inSegments_segment (hsK hpA haΩ)).union hB₀s).union
      (inSegments_segment (hsK hqA hbΩ))).mono hB)
  -- the two cells
  obtain ⟨J₁, J₂, h₁, h₂, hu, hint⟩ := hJ.exists_arcs hp hq hpq
  have hcut : IsCut (frontier A) J₁ J₂ (segment ℝ p q) p q :=
    ⟨hJ, h₁, h₂, hu, hint, isArc_segment hpq, by
      rw [hJi, ← insert_endpoints_openSegment]
      rintro _ (rfl | rfl | hx)
      exacts [.inr (.inl rfl), .inr (.inr rfl), .inl (hin hx)]⟩
  have hfA := hAc.isClosed.frontier_subset
  have hsub₁ := hcut.left_subset.trans hfA
  have hsub₂ := hcut.right_subset.trans hfA
  have hcut' : IsCut (h '' frontier A) (h '' J₁) (h '' J₂) B (h p) (h q) :=
    ⟨hJ', h₁.image (hh.mono hsub₁) (hi.mono hsub₁), h₂.image (hh.mono hsub₂) (hi.mono hsub₂),
      by rw [← image_union, hu], by rw [← hi.image_inter hsub₁ hsub₂, hint, image_pair], hBa, by
      rw [hJi']
      intro z hz
      rcases hB hz with (h | h) | h
      exacts [(haΩ h).imp_right .inl, .inl (hB₀ h).2, (hbΩ h).imp_right .inr]⟩
  have hhf := hh.mono hfA
  have hif := hi.mono hfA
  have hφc := hφ.isPiecewiseAffineOn.1
  have hφi := hφ.bijOn.injOn
  obtain ⟨H₁, hc₁, hi₁, him₁, he₁, hs₁⟩ := hcut.exists_homeomorph_cell_left hcut' hhf hif rfl rfl
    rfl hφc hφi hφ.bijOn.image_eq hφp hφq
  obtain ⟨H₂, hc₂, hi₂, him₂, he₂, hs₂⟩ := hcut.symm.exists_homeomorph_cell_left hcut'.symm hhf hif
    rfl rfl rfl hφc hφi hφ.bijOn.image_eq hφp hφq
  obtain ⟨H, hHc, hHi, hHim, hH₁, hH₂⟩ := hcut.exists_glue hcut' hc₁ hi₁ him₁ hc₂ hi₂ him₂
    (hs₁.trans hs₂.symm) (hs₁.image_eq.trans hφ.bijOn.image_eq)
  rw [hJc] at hHc hHi hHim
  refine ⟨H, ⟨hHc, hHi, hHim.trans hJc', fun z hz => ?_⟩, hφ.isPiecewiseAffineOn.congr fun z hz =>
    (hH₁ (.inr (.inr hz))).trans (hs₁ hz)⟩
  rcases hu.superset hz with hz | hz
  exacts [(hH₁ (.inr (.inl hz))).trans (he₁ hz), (hH₂ (.inr (.inl hz))).trans (he₂ hz)]

/-- A disc of the plane with polygonal rim is a piecewise affine image of the standard disc. -/
theorem exists_bijOn_plBall_plane {δ : C(closedBall (0 : ℂ) 1, ℂ)} (hδ : Function.Injective δ)
    {S : Finset (ℂ × ℂ)} (hS : δ '' {z | ‖(z : ℂ)‖ = 1} ⊆ ⋃ p ∈ S, segment ℝ p.1 p.2) :
    ∃ j, IsPiecewiseAffineBijOn j (plBall 2) (range δ) ∧
      j '' plSphere 1 = δ '' {z | ‖(z : ℂ)‖ = 1} := by
  have hb : Bornology.IsBounded (range δ ∪ ⋃ p ∈ S, segment ℝ p.1 p.2) :=
    (isCompact_range δ.continuous).isBounded.union ((Bornology.isBounded_biUnion_finset S).2
      fun p _ => by
        rw [← convexHull_pair]
        exact isBounded_convexHull.2 (toFinite _).isBounded)
  obtain ⟨K, hK, hsub, -, hM⟩ := exists_complex_superset hb
  have hSK : ∀ p ∈ S, segment ℝ p.1 p.2 ⊆ K.space := fun p hp =>
    (subset_biUnion_of_mem (u := fun p : ℂ × ℂ => segment ℝ p.1 p.2) (Finset.mem_coe.2 hp)).trans
      (subset_union_right.trans hsub)
  obtain ⟨K', hK', hs, hseg⟩ := exists_subdivision_edges hK S hSK
  exact exists_bijOn_plBall_of_space_eq (δ := ⟨fun z => ⟨δ z, hsub (.inl ⟨z, rfl⟩)⟩, by fun_prop⟩)
    hM hK' hs.space_eq (fun a b h => hδ (congrArg Subtype.val h))
    fun z hz => iUnion₂_subset hseg (hS ⟨z, hz, rfl⟩)

/-- **Fillings.** An embedding that is piecewise affine on the sides of a convex polygon is changed
in the polygon so that it is piecewise affine. -/
theorem exists_cellChange_fill {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hne : (interior A).Nonempty) {S : Finset (ℂ × ℂ)}
    (hS : frontier A = ⋃ p ∈ S, segment ℝ p.1 p.2) {h : ℂ → ℂ} (hh : ContinuousOn h A)
    (hi : InjOn h A) (hf : IsPiecewiseAffineOn h (frontier A)) :
    ∃ k, IsCellChange h k A ∧ IsPiecewiseAffineOn k A := by
  classical
  obtain ⟨e, he, -, hef⟩ := exists_homeomorph_convex hA hAc hne
  let δ : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => e z, by fun_prop⟩
  have hδA : range δ = A := by
    rw [← he]
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, z.2, hz⟩, fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩⟩
  have hδf : δ '' {z | ‖(z : ℂ)‖ = 1} = frontier A := by
    rw [← hef]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  let ε : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => h (δ z), hh.comp_continuous δ.continuous
    fun z => hδA.subset ⟨z, rfl⟩⟩
  have hεA : range ε = h '' A := by
    rw [← hδA, ← range_comp]
    rfl
  have hεf : ε '' {z | ‖(z : ℂ)‖ = 1} = h '' frontier A := by
    rw [← hδf, image_image]
    rfl
  have hfA := hAc.isClosed.frontier_subset
  obtain ⟨G, hG, hGf⟩ := hf.exists_finite_selection (hAc.of_isClosed_subset isClosed_frontier hfA)
  obtain ⟨j, hj, hjf⟩ := exists_bijOn_plBall_plane (δ := δ)
    (fun a b h => Subtype.ext (e.injective h)) (S := S) (hδf.trans hS).le
  obtain ⟨j', hj', hjf'⟩ := exists_bijOn_plBall_plane (δ := ε)
    (fun a b h => Subtype.ext (e.injective (hi (hδA.subset ⟨a, rfl⟩) (hδA.subset ⟨b, rfl⟩) h)))
    (S := (hG.toFinset ×ˢ S).image fun p => (p.1 p.2.1, p.1 p.2.2)) (by
      rw [hεf]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨g, hg, hgx⟩ := hGf x hx
      rw [hS] at hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      refine mem_iUnion₂.2 ⟨(g p.1, g p.2), Finset.mem_image.2 ⟨(g, p),
        Finset.mem_product.2 ⟨hG.mem_toFinset.2 hg, hp⟩, rfl⟩, ?_⟩
      rw [hgx]
      exact (image_segment ℝ (g : ℂ →ᵃ[ℝ] ℂ) p.1 p.2).subset (mem_image_of_mem g hxp))
  rw [hδA] at hj
  rw [hδf] at hjf
  rw [hεA] at hj'
  rw [hεf] at hjf'
  obtain ⟨k, hk, hkf⟩ := exists_bijOn_fill hj hj' (φ := h)
    (hjf.symm ▸ hjf'.symm ▸ ⟨hf, (hi.mono hfA).bijOn_image⟩)
  exact ⟨k, ⟨hk.isPiecewiseAffineOn.1, hk.bijOn.injOn, hk.bijOn.image_eq, hjf ▸ hkf⟩,
    hk.isPiecewiseAffineOn⟩

end PL
