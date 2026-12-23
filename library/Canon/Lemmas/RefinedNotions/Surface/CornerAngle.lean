/-
The angles of the arcs of a triangulation at a marked point.
-/
import Canon.Lemmas.RefinedNotions.Surface.ClockwiseChart
import Canon.Lemmas.RefinedNotions.Surface.SideEnd
import Canon.Lemmas.Skein.EdgeClass.CornerOrder

/-!
# The angle increases along the corners at a marked point

Let `T` be a smooth, positively oriented triangulation of the complement of the marked points of an
oriented surface.  The corners of the triangles at a marked point follow each other
counterclockwise: an arc along the side that starts at a corner has a smaller angle than the arcs
along the other side at this corner and at the corners that follow.

## Main results

* `RefinedNotions.eventually_lt_of_corner`: the two arcs at a corner;
* `RefinedNotions.eventually_lt_of_transGen`: an arc at a corner and an arc at a corner that follows.
-/

open Set Filter Topology Relation
open scoped Manifold ContDiff

namespace RefinedNotions

open Surface Skein

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S} {T : IdealTriangulation U F E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) U}
  {ψ : EuclideanHalfSpace 2 → S} {z : S → EuclideanSpace ℝ (Fin 2)} {p : S}

/-- Only one barycentric coordinate is larger than `1 / 2`. -/
theorem eq_of_half_lt {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {i j : Fin 3} (hi : 1 / 2 < x i)
    (hj : 1 / 2 < x j) : i = j := by
  have h := idealTriangle_sum_three hx
  have h0 := (mem_idealTriangle_iff.1 hx).1
  have := h0 0
  have := h0 1
  have := h0 2
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> linarith

section Angle

variable (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = p)
  (hW : IsOpen (ψ '' {x | ∀ k, |x.val k| < 2}))
  (hz : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ z (ψ '' {x | ∀ k, |x.val k| < 2}))
  (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
  (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧
    ψ (HalfPlaneBand.pt (z y 0) (z y 1)) = y ∧ (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))

include hψ h0 hW hz hzψ hzW in
/-- **The angle increases along the corners at a marked point.**  An arc which starts at a corner
`c` along the side that starts there has a smaller angle than an arc which starts in a corner that
follows. -/
theorem eventually_lt_of_transGen (hp : p ∉ U) {c d : F × Fin 3}
    (hc : T.IsBoundaryVertex (T.vertex c.1 c.2))
    (hlim : ∀ e : F × Fin 3, T.vertex e.1 e.2 = T.vertex c.1 c.2 →
      Tendsto (fun x : idealTriangle => (T.faceMap e.1 x : S))
        (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 p))
    (hs : T.IsSmooth (𝓡∂ 2) o') (hpos : ∀ q ∈ T.faceSet c.1, o'.PreservesAt o Subtype.val q)
    (hcd : TransGen (fun p q => CornerGlued T.side q p) c d) {α β : ℝ → S} {G G' : ℝ → ℝ}
    {w w' : ℝ} (hα : HasAngle ψ z α G w) (hβ : HasAngle ψ z β G' w')
    (hαc : RunsAlong T c.1 c.2 false α)
    (hβd : ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) d.2 ∧
      (T.faceMap d.1 x : S) = β s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), G r < G' r := by
  obtain ⟨w₁, hw₁, hside⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hαc.eventually_exists (show (0 : ℝ) < 1 / 2 by norm_num))
  have hw₂ : min w w₁ ∈ Ioc 0 w := ⟨lt_min hα.pos hw₁, min_le_left _ _⟩
  have hρ : 0 < ‖z (α (min w w₁))‖ := hα.norm_pos hw₂
  have hρw : ‖z (α (min w w₁))‖ ≤ ‖z (α w)‖ :=
    hα.mono.monotoneOn (Ioc_subset_Icc_self hw₂) (right_mem_Icc.2 hα.pos.le) hw₂.2
  have hpar : ∀ r ∈ Ioc 0 ‖z (α (min w w₁))‖, ∃ s ∈ Ioc 0 w, s ≤ w₁ ∧ ‖z (α s)‖ = r := by
    intro r hr
    obtain ⟨s, hs, e⟩ := hα.surj r ⟨hr.1, hr.2.trans hρw⟩
    refine ⟨s, hs, ?_, e⟩
    by_contra hlt
    exact hr.2.not_gt (e ▸ hα.mono (Ioc_subset_Icc_self hw₂) (Ioc_subset_Icc_self hs)
      ((min_le_right _ _).trans_lt (not_le.1 hlt)))
  have hG1 : ∀ r ∈ Ioc 0 ‖z (α (min w w₁))‖, G r ≤ 1 := fun r hr => by
    obtain ⟨s, hs, -, rfl⟩ := hpar r hr
    rw [← hα.slope_eq s hs]
    exact (abs_le.1 (HalfPolar.abs_slope_le (hzW _ (hα.mem s (Ioc_subset_Icc_self hs))).1)).2
  have hmiss : ∀ e, TransGen (fun p q => CornerGlued T.side q p) c e → ∀ x : idealTriangle,
      1 / 2 < (x : Fin 3 → ℝ) e.2 → (T.faceMap e.1 x : S) ∈ ψ '' {x | ∀ k, |x.val k| < 2} →
        ∀ r ∈ Ioc 0 ‖z (α (min w w₁))‖,
          z (T.faceMap e.1 x : S) ≠ HalfPolar.point r (G r) := by
    intro e he x hx hxW r hr hxr
    obtain ⟨s, hs, hs₁, rfl⟩ := hpar r hr
    have hαW := hα.mem s (Ioc_subset_Icc_self hs)
    rw [← hα.slope_eq s hs, HalfPolar.point_norm_slope (HalfPolar.mem_domain (hzW _ hαW).1
      (norm_pos_iff.1 (hα.norm_pos hs)))] at hxr
    obtain ⟨x', hx', hx1', e'⟩ := hside ⟨hs.1, hs₁⟩
    have hface : T.faceMap e.1 x = T.faceMap c.1 x' := Subtype.ext <| by
      rw [e', ← (hzW _ hxW).2.1, ← (hzW _ hαW).2.1, hxr]
    have hxc : 1 / 2 < (x' : Fin 3 → ℝ) c.2 := by
      simp only [Bool.false_eq_true, if_false] at hx1'
      linarith
    rcases T.faceMap_eq_faceMap_iff.1 hface with ⟨h1, rfl⟩ | ⟨k, l, hne, hkl, h1, h2, h3, h4⟩
    · obtain rfl : e = c := Prod.ext h1 (eq_of_half_lt x.2 hx hxc)
      exact T.not_transGen_cornerGlued_self hc he
    · obtain rfl : l = c.2 := side_unique x'.2 h2 hx'
      obtain rfl : k = e.2 + 2 := by
        rw [eq_of_half_lt x.2 hx (h3 ▸ hxc), add_assoc]
        exact (add_zero k).symm
      exact T.not_transGen_cornerGlued_self hc (he.tail ⟨hne.symm, hkl.symm⟩)
  obtain ⟨η, hη, h⟩ := T.exists_slope_gt_of_forall_ne hψ h0 hW hz hzψ hzW hp hc hlim hs hpos hρ
    (hα.continuousOn.mono (Ioc_subset_Ioc_right hρw)) hG1 hmiss
  obtain ⟨w₂, hw₂, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hβd η hη)
  filter_upwards [hβ.eventually_exists hw₂]
  rintro _ ⟨s, hs, hs', rfl⟩
  obtain ⟨x, hx, e⟩ := h2 hs
  have h3 := (h d hcd x hx).2.2
  rwa [e, hβ.slope_eq s hs'] at h3

include hψ h0 hW hz hzψ hzW in
/-- **The two arcs at a corner.**  At a corner the arc along the side that starts there has a
smaller angle than the arc along the side that ends there. -/
theorem eventually_lt_of_corner (hp : p ∉ U) {c : F × Fin 3}
    (hc : T.IsBoundaryVertex (T.vertex c.1 c.2))
    (hlim : ∀ e : F × Fin 3, T.vertex e.1 e.2 = T.vertex c.1 c.2 →
      Tendsto (fun x : idealTriangle => (T.faceMap e.1 x : S))
        (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 p))
    (hs : T.IsSmooth (𝓡∂ 2) o') (hpos : ∀ q ∈ T.faceSet c.1, o'.PreservesAt o Subtype.val q)
    {α β : ℝ → S} {G G' : ℝ → ℝ} {w w' : ℝ} (hα : HasAngle ψ z α G w) (hβ : HasAngle ψ z β G' w')
    (hαc : RunsAlong T c.1 c.2 false α) (hβc : RunsAlong T c.1 (c.2 + 2) true β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), G r < G' r := by
  by_cases hb : T.IsBoundaryEdge (T.side c.1 (c.2 + 2))
  · have hw₁ : min w' (1 / 2) ∈ Ioc 0 w' := ⟨lt_min hβ.pos (by norm_num), min_le_left _ _⟩
    set r₁ := ‖z (β (min w' (1 / 2)))‖
    have hr₁ : 0 < r₁ := hβ.norm_pos hw₁
    have hr₁w : r₁ ≤ ‖z (β w')‖ :=
      hβ.mono.monotoneOn (Ioc_subset_Icc_self hw₁) (right_mem_Icc.2 hβ.pos.le) hw₁.2
    have hbd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ y ∈ T.edgeSet (T.side c.1 (c.2 + 2)), (y : S) = β s := by
      obtain ⟨τ, -, -, h⟩ := hβc
      intro s hs
      obtain ⟨y, e, hy⟩ := h s hs
      exact ⟨y, IdealTriangulation.mem_edgeSet_iff_isSidePoint.2 ⟨_, _, _, rfl, hy⟩, e⟩
    have hz0 : ∀ s ∈ Ioc 0 (min w' (1 / 2)), z (β s) 0 = 0 := by
      intro s hs
      obtain ⟨y, hy, e⟩ := hbd s ⟨hs.1, hs.2.trans_lt ((min_le_right _ _).trans_lt (by norm_num))⟩
      exact (hzW _ (hβ.mem s ⟨hs.1.le, hs.2.trans (min_le_left _ _)⟩)).2.2.1
        (e ▸ (T.forall_coe_mem_boundary_iff _).2 hb y hy)
    have hcoord : ∀ s ∈ Ioc 0 (min w' (1 / 2)), G' ‖z (β s)‖ = z (β s) 1 / ‖z (β s)‖ ∧
        ‖z (β s)‖ = |z (β s) 1| := by
      intro s hs
      rw [← hβ.slope_eq s ⟨hs.1, hs.2.trans hw₁.2⟩, HalfPolar.slope, hz0 s hs, zero_add]
      refine ⟨rfl, ?_⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), HalfPolar.norm_sq, hz0 s hs, sq_abs]
      ring
    have habs : ∀ r ∈ Ioc 0 r₁, |G' r| = 1 := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := hβ.surj r ⟨hr.1, hr.2.trans hr₁w⟩
      have hs₁ : s ≤ min w' (1 / 2) :=
        (hβ.mono.le_iff_le (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self hw₁)).1 hr.2
      obtain ⟨h1, h2⟩ := hcoord s ⟨hs.1, hs₁⟩
      rw [h1, abs_div, abs_norm, ← h2, div_self hr.1.ne']
    have hone : ∀ r ∈ Ioc 0 r₁, G' r = 1 := by
      obtain ⟨η, hη, hη'⟩ := hβc.exists_eq hw₁.1
      obtain ⟨x, hx, hx0, -, hx1⟩ := T.exists_coord_pos_of_lastCorner hψ h0 hW hz hzψ hzW hb hp
        (hlim c rfl) hs hpos hη
      have e1 : c.2 + 2 + 1 = c.2 := by
        rw [add_assoc]
        exact add_zero _
      have e2 : c.2 + 2 + 2 = c.2 + 1 := by
        rw [add_assoc]
        rfl
      obtain ⟨s, hs, e⟩ := hη' x (by rwa [e2]) (by simpa [e1] using hx)
      rw [e] at hx1
      have hs' := Ioo_subset_Ioc_self hs
      have hr₀ : ‖z (β s)‖ ∈ Ioc 0 r₁ := ⟨hβ.norm_pos ⟨hs.1, hs'.2.trans hw₁.2⟩,
        hβ.mono.monotoneOn ⟨hs.1.le, hs'.2.trans hw₁.2⟩ (Ioc_subset_Icc_self hw₁) hs'.2⟩
      have h1 : G' ‖z (β s)‖ = 1 := by
        rw [(hcoord s hs').1, (hcoord s hs').2, abs_of_pos hx1, div_self hx1.ne']
      intro r hr
      rcases eq_or_eq_neg_of_abs_eq (habs r hr) with h | h
      · exact h
      · obtain ⟨t, ht, h2⟩ := isPreconnected_Ioc.intermediate_value hr hr₀
          (hβ.continuousOn.mono (Ioc_subset_Ioc_right hr₁w))
          (show (0 : ℝ) ∈ Icc (G' r) (G' ‖z (β s)‖) by rw [h, h1]; norm_num)
        have h3 := habs t ht
        rw [h2, abs_zero] at h3
        exact absurd h3 zero_ne_one
    filter_upwards [Ioc_mem_nhdsGT hr₁, hα.eventually_exists zero_lt_one,
      hβ.eventually_exists zero_lt_one]
    rintro r hr ⟨s, hs, hsw, hsr⟩ ⟨s', hs', hsw', rfl⟩
    have hαW := hα.mem s (Ioc_subset_Icc_self hsw)
    have hβW := hβ.mem s' (Ioc_subset_Icc_self hsw')
    have h1 := hα.slope_eq s hsw
    have h2 := hβ.slope_eq s' hsw'
    rw [hsr] at h1
    rw [hone _ hr] at h2 ⊢
    rw [← h1]
    refine lt_of_le_of_ne (abs_le.1 (HalfPolar.abs_slope_le (hzW _ hαW).1)).2 fun h3 => ?_
    have hzz : z (α s) = z (β s') := by
      rw [← HalfPolar.point_norm_slope (HalfPolar.mem_domain (hzW _ hαW).1
        (norm_pos_iff.1 (hα.norm_pos hsw))), ← HalfPolar.point_norm_slope (HalfPolar.mem_domain
          (hzW _ hβW).1 (norm_pos_iff.1 (hβ.norm_pos hsw'))), hsr, h3, h2]
    have hαβ : α s = β s' := by rw [← (hzW _ hαW).2.1, ← (hzW _ hβW).2.1, hzz]
    obtain ⟨y, hy, ey⟩ := hbd s' hs'
    obtain ⟨τ, -, -, h⟩ := hαc
    obtain ⟨y', ey', hy'⟩ := h s hs
    obtain rfl : y' = y := Subtype.ext (by rw [ey, ey', hαβ])
    have hside : T.side c.1 c.2 = T.side c.1 (c.2 + 2) := by
      by_contra hne
      exact Set.disjoint_left.1 (T.edgeSet_disjoint hne)
        (IdealTriangulation.mem_edgeSet_iff_isSidePoint.2 ⟨_, _, _, rfl, hy'⟩) hy
    have h4 := congrArg Prod.snd (hb.unique (y₁ := (c.1, c.2)) (y₂ := (c.1, c.2 + 2)) hside rfl)
    exact absurd h4 ((by decide : ∀ i : Fin 3, i ≠ i + 2) c.2)
  · obtain ⟨q, hq, hne⟩ : ∃ q : F × Fin 3, T.side q.1 q.2 = T.side c.1 (c.2 + 2) ∧
        q ≠ (c.1, c.2 + 2) := by
      by_contra! h
      exact hb ⟨(c.1, c.2 + 2), rfl, h⟩
    refine eventually_lt_of_transGen hψ h0 hW hz hzψ hzW hp hc hlim hs hpos
      (TransGen.single (b := q) ⟨hne, hq⟩) hα hβ hαc fun η hη => ?_
    have h := hβc.opposite (f' := q.1) (l := q.2) hne.symm hq.symm
    exact (h.eventually_exists hη).mono fun s ⟨x, _, hx, e⟩ => ⟨x, by simpa using hx, e⟩

end Angle

end RefinedNotions
