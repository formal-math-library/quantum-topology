import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Canon.Other.Proofs.Lemmas.Knot.Polygon.SpanningDisc
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Exists
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.GeneralPosition
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.MeridianCrossing
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.NearSteps
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.PatternUnknot
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Compress

/-!
# An unknotted lattice polygon has a spanning pattern on its exterior

An unknotted lattice polygon spans a disc of triangles inside the box. For a place of the middle
planes off the vertices of its rim, for thin cells and after a small move of the vertices off the
rim into general position, this disc gives an acyclic pattern on the exterior with one point on
each meridian.

## Main results

* `Canon.IsLatticePolygon.exists_isSpanning`
-/

noncomputable section

open Finset Filter Topology

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon

open GridExterior GridPoint LatticePolygon TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : List (ℤ × ℤ × ℤ)} {T : Finset (Finset E)} {n : ℕ} {q : ℕ → E}

/-- The vertices of the polygon in space. -/
private abbrev vertex (L : List (ℤ × ℤ × ℤ)) (k : ℕ) : E := latticePoint (coord (point L k))

/-- A norm bound from bounds on the coordinates. -/
private theorem norm_le_two_mul {v : E} {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ i, |v i| ≤ ε) :
    ‖v‖ ≤ 2 * ε := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  nlinarith [sq_le_sq' (abs_le.1 (h 0)).1 (abs_le.1 (h 0)).2,
    sq_le_sq' (abs_le.1 (h 1)).1 (abs_le.1 (h 1)).2,
    sq_le_sq' (abs_le.1 (h 2)).1 (abs_le.1 (h 2)).2]

namespace IsLatticePolygon

variable (h : IsLatticePolygon L)
include h

omit h in
/-- The polygon is in the cube of its bound. -/
private theorem abs_apply_le_of_mem_pointSet {z : E}
    (hz : z ∈ Polygon.pointSet L.length (vertex L)) (i : Fin 3) : |z i| ≤ radius L := by
  obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.1 hz
  rw [segment_latticePoint] at hk
  obtain ⟨s, hs, rfl⟩ := hk
  rw [stepPoint_apply]
  have a := abs_le.1 (abs_coord_le_radius L (k := k) i)
  have b := abs_le.1 (abs_coord_le_radius L (k := k + 1) i)
  have a₁ : (-(radius L : ℝ)) ≤ coord (point L k) i := by exact_mod_cast a.1
  have a₂ : (coord (point L k) i : ℝ) ≤ radius L := by exact_mod_cast a.2
  have b₁ : (-(radius L : ℝ)) ≤ coord (point L (k + 1)) i := by exact_mod_cast b.1
  have b₂ : (coord (point L (k + 1)) i : ℝ) ≤ radius L := by exact_mod_cast b.2
  simp only [direction]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [hs.1, hs.2]

/-- The rim of a disc spanning a refinement of the polygon misses the exterior. -/
private theorem disjoint_boundary {θ ε : ℝ} (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε)
    (hT : PLDisc.IsSpanningDisc T id n q)
    (hr : Polygon.IsRefinement L.length (vertex L) n q) :
    ∀ s ∈ (exterior L).tets, ∀ d ∈ boundary T, Disjoint
      (convexHull ℝ (GridPoint.place θ ε '' (s : Set GridPoint))) (convexHull ℝ (d : Set E)) := by
  refine fun s hs d hd => Set.disjoint_left.2 fun z hzs hzd => ?_
  have hz : z ∈ Polygon.pointSet L.length (vertex L) := by
    rw [← hr.pointSet_eq, ← DiscPattern.rimSet_eq_pointSet hT]
    exact DiscPattern.mem_rimSet.2 ⟨d, hd, hzd⟩
  obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.1 hz
  rw [segment_latticePoint] at hk
  obtain ⟨r, hr', rfl⟩ := hk
  exact h.stepPoint_notMem_body h0 h1 h2 hr' (DiscPattern.mem_body.2 ⟨s, hs, hzs⟩)

/-- When every triangle that misses a step is far from it, a moved disc leaves the exterior only
in parts that reach the rim. -/
private theorem reachesRim {θ ε ρ : ℝ} (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) (hερ : ε < ρ)
    (hρ : ρ ≤ 1 / 4) (hT : PLDisc.IsSpanningDisc T id n q)
    (hr : Polygon.IsRefinement L.length (vertex L) n q)
    (hbox : ∀ v ∈ vertices T, ∀ i, |v i| < radius L + 1 / 4)
    (hfar : ∀ t ∈ T, ∀ k < L.length,
      Disjoint (convexHull ℝ (t : Set E)) (segment ℝ (vertex L k) (vertex L (k + 1))) →
      ∀ z ∈ convexHull ℝ (t : Set E), ∀ r ∈ segment ℝ (vertex L k) (vertex L (k + 1)),
        3 * ρ ≤ ‖z - r‖)
    {y : E → E} (hfix : ∀ v ∈ vertices (boundary T), y v = v)
    (hy : ∀ v ∈ vertices T, ‖y v - v‖ < ρ)
    (hT' : PLDisc.IsSpanningDisc (T.image (·.image y)) id n q) :
    DiscPattern.ReachesRim (exterior L) (GridPoint.place θ ε) (T.image (·.image y)) := by
  classical
  intro z hz hzb
  obtain ⟨t', ht', hzt⟩ := DiscPattern.mem_support.1 hz
  obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
  have htV : ∀ v ∈ t, v ∈ vertices T := fun v hv => subset_vertices ht hv
  obtain ⟨W, hW, hWz⟩ := PLDisc.exists_weight_of_mem_convexHull (t := t) (x := y)
    (by simpa using hzt)
  set z₀ := ∑ v ∈ t, W v • v
  have hz₀ : z₀ ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun v _ => hW.nonneg v) hW.sum_eq fun v hv =>
      subset_convexHull ℝ _ hv
  have hmove : ‖z - z₀‖ ≤ ρ := by
    rw [← hWz, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v ∈ t, ‖W v • y v - W v • v‖ ≤ ∑ v ∈ t, W v * ρ := sum_le_sum fun v hv => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW.nonneg v)]
          exact mul_le_mul_of_nonneg_left (hy v (htV v hv)).le (hW.nonneg v)
      _ = ρ := by rw [← sum_mul, hW.sum_eq, one_mul]
  have hzbox : ∀ i, |z i| ≤ radius L + 1 / 2 := fun i => by
    have hc : Convex ℝ {p : E | |p i| ≤ radius L + 1 / 4} := by
      intro p hp p' hp' a b ha hb hab
      have := abs_le.1 (show |p i| ≤ radius L + 1 / 4 from hp)
      have := abs_le.1 (show |p' i| ≤ radius L + 1 / 4 from hp')
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
      constructor <;> nlinarith
    have h₁ : |z₀ i| ≤ radius L + 1 / 4 :=
      convexHull_min (fun v hv => (hbox v (htV v hv) i).le) hc hz₀
    have h₂ : |z i - z₀ i| ≤ ρ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - z₀) i).trans hmove
    have := abs_sub_abs_le_abs_sub (z i) (z₀ i)
    linarith
  obtain ⟨k, hk, ⟨s, hs, hnear⟩, hdis⟩ := h.exists_rim_segment h0 h1 h2 hzbox hzb
  set p := stepPoint s (coord (point L k)) (coord (point L (k + 1)) - coord (point L k))
  have hp : p ∈ segment ℝ (vertex L k) (vertex L (k + 1)) := by
    rw [segment_latticePoint]; exact ⟨s, hs, rfl⟩
  have hmeet : ¬Disjoint (convexHull ℝ (t : Set E)) (segment ℝ (vertex L k) (vertex L (k + 1))) :=
    fun hd => by
      have h₁ := hfar t ht k hk hd z₀ hz₀ p hp
      have h₂ : ‖z - p‖ ≤ 2 * ε := norm_le_two_mul h0.le fun i => by simpa using hnear i
      have h₃ := norm_sub_le_norm_sub_add_norm_sub z₀ z p
      rw [norm_sub_rev z₀ z] at h₃
      linarith
  obtain ⟨r, hrt, hrk⟩ := Set.not_disjoint_iff.1 hmeet
  have hrim : r ∈ DiscPattern.rimSet T := by
    rw [DiscPattern.rimSet_eq_pointSet hT, hr.pointSet_eq]
    exact Set.mem_biUnion (Set.mem_Iio.2 hk) hrk
  -- the rim point is a mean of fixed vertices
  have hrt' : r ∈ convexHull ℝ ((t.image y : Finset E) : Set E) := by
    obtain ⟨d, hd, hrd⟩ := DiscPattern.mem_rimSet.1 hrim
    obtain ⟨-, t₁, ht₁, hdt⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges hd)
    have hmem := hT.toIsEmbedded.convexHull_inter_subset ht ht₁ subset_rfl hdt
      ⟨by simpa using hrt, by simpa using hrd⟩
    refine convexHull_mono ?_ hmem
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hvt, hvd⟩ := mem_inter.1 (mem_coe.1 hv)
    exact mem_coe.2 (mem_image.2 ⟨v, hvt, hfix v (mem_vertices.2 ⟨d, hd, hvd⟩)⟩)
  obtain ⟨u, hu, rfl⟩ : r ∈ _ '' Set.Icc (0 : ℝ) 1 := segment_latticePoint (L := L) k ▸ hrk
  refine ⟨_, fun w hw => ⟨?_, Set.disjoint_left.1 (hdis u hu) hw⟩,
    (convex_segment _ _).isPreconnected,
    left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _, ?_⟩
  · exact DiscPattern.mem_support.2
      ⟨_, mem_image_of_mem _ ht, (convex_convexHull ℝ _).segment_subset hzt hrt' hw⟩
  · rwa [DiscPattern.rimSet_eq_pointSet hT', ← DiscPattern.rimSet_eq_pointSet hT]

/-- The middle planes may be put off finitely many points. -/
private theorem exists_cut_ne (s : Finset E) : ∃ θ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), ∀ v ∈ s, ∀ k,
    v ≠ stepPoint (cut L θ k) (coord (point L k))
      (coord (point L (k + 1)) - coord (point L k)) := by
  obtain ⟨θ, hθ, hθF⟩ :=
    (Set.Ioo_infinite (show (1 / 4 : ℝ) < 3 / 4 by norm_num)).exists_notMem_finset
    (s.biUnion fun v => univ.image fun i => Int.fract (v i))
  refine ⟨θ, hθ, fun v hv k e => hθF ?_⟩
  obtain ⟨a, d, hd1, hd⟩ := h.exists_direction k
  refine mem_biUnion.2 ⟨v, hv, mem_image.2 ⟨a, mem_univ _, ?_⟩⟩
  have hθ' : 0 ≤ θ ∧ θ < 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [e, stepPoint_apply, hd, if_pos rfl, LatticePolygon.cut, Int.fract_eq_iff]
  refine ⟨hθ'.1, hθ'.2, ?_⟩
  rcases (abs_eq zero_le_one).1 hd1 with rfl | rfl
  · rw [if_pos ⟨a, by rw [hd, if_pos rfl]⟩]
    exact ⟨coord (point L k) a, by push_cast; ring⟩
  · rw [if_neg fun ⟨i, hi⟩ => by rw [hd] at hi; split_ifs at hi; omega]
    exact ⟨coord (point L k) a - 1, by push_cast; ring⟩

/-- An unknotted lattice polygon has a spanning pattern on its exterior. -/
theorem exists_isSpanning {K : Knot} (hK : K.type = Polygon.type _ h.isEmbedded_polygon)
    (hu : K.1.IsUnknot) : ∃ P : (exterior L).Pattern, P.IsSpanning (meridians L) := by
  classical
  obtain ⟨T₁, n₁, q₁, hr₁, hT₁, -, -⟩ := h.isEmbedded_polygon.exists_spanningDisc hK hu
  obtain ⟨T, n, q, hr₂, hT, hchord, hoff, hbox⟩ := hT₁.exists_inBox hr₁.isEmbedded
    (R := radius L) (r := radius L + 1 / 4) (Nat.cast_nonneg _) (by linarith) fun k hk i =>
      abs_apply_le_of_mem_pointSet
        (hr₁.pointSet_eq ▸ Set.mem_biUnion (Set.mem_Iio.2 hk) (left_mem_segment ℝ _ _)) i
  have hr := hr₁.trans hr₂
  obtain ⟨θ, hθ, hcut⟩ := h.exists_cut_ne ((Finset.range n).image q)
  have hθ01 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcross : ∀ k, ∃ ρ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ρ, ∀ y : E → E,
      (∀ v ∈ vertices (boundary T), y v = v) → (∀ v ∈ vertices T, ‖y v - v‖ < ρ) →
      (DiscPattern.support (T.image (·.image y)) ∩
        ⋃ e ∈ meridian L k, convexHull ℝ (GridPoint.place θ ε '' (e : Set GridPoint))).ncard = 1 :=
    fun k => h.exists_ncard_meridian_eq_one hT hr hoff k hθ01
      fun i hi => hcut _ (mem_image_of_mem _ (Finset.mem_range.2 hi)) k
  choose ρc hρc hcount using hcross
  obtain ⟨ρ, hρ, hρk, hρfar, hρ4⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (∀ k ∈ Set.Iio L.length, ρ ≤ ρc k) ∧
      (∀ t ∈ (T : Set (Finset E)), ∀ k ∈ Set.Iio L.length,
        Disjoint (convexHull ℝ (t : Set E)) (segment ℝ (vertex L k) (vertex L (k + 1))) →
        ∀ z ∈ convexHull ℝ (t : Set E), ∀ r ∈ segment ℝ (vertex L k) (vertex L (k + 1)),
          3 * ρ ≤ ‖z - r‖) ∧ ρ ≤ 1 / 4 := by
    have small : ∀ {c : ℝ}, 0 < c → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ c := fun hc =>
      (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds
    refine (eventually_mem_nhdsWithin.and (((Set.finite_Iio _).eventually_all.2 fun k _ =>
      small (hρc k)).and ((T.finite_toSet.eventually_all.2 fun t _ =>
        (Set.finite_Iio _).eventually_all.2 fun k _ => ?_).and (small (by norm_num))))).exists
    by_cases hd : Disjoint (convexHull ℝ (t : Set E)) (segment ℝ (vertex L k) (vertex L (k + 1)))
    · have hKt := t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
      have hKs : IsCompact (segment ℝ (vertex L k) (vertex L (k + 1))) := by
        rw [← convexHull_pair]
        exact ((Set.finite_singleton _).insert _).isCompact_convexHull (𝕜 := ℝ)
      obtain ⟨c, hc, hcle⟩ := (hKt.prod hKs).exists_forall_le' (a := (0 : ℝ))
        (f := fun z : E × E => ‖z.1 - z.2‖) (by fun_prop)
        fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e => hd.le_bot ⟨hz.1, e ▸ hz.2⟩)
      exact (small (show 0 < c / 3 by positivity)).mono fun ρ hρ _ z hz r hr =>
        le_trans (by linarith) (hcle (z, r) ⟨hz, hr⟩)
    · exact Eventually.of_forall fun _ h' => absurd h' hd
  set ε := ρ / 2 with hε
  have h0 : 0 < ε := half_pos hρ
  have h1 : ε < θ := by linarith [hθ.1]
  have h2 : θ < 1 - ε := by linarith [hθ.2]
  have hK' : (exterior L).IsEmbeddedAt (GridPoint.place θ ε) :=
    isEmbeddedAt_kuhnComplex (plane_strictMono h0 h1 h2) _
  obtain ⟨y, hfix, hy, hT', hgen⟩ := DiscPattern.exists_isGeneric hT hr.isEmbedded.pos hchord hoff
    (h.disjoint_boundary h0 h1 h2 hT hr) hρ
  obtain ⟨P, hP, hcnt⟩ := DiscPattern.exists_pattern hK' hT' hr.isEmbedded hgen
    (h.reachesRim h0 h1 h2 (half_lt_self hρ) hρ4 hT hr hbox
      (fun t ht k hk => hρfar t ht k hk) hfix hy hT')
  refine ⟨P, hP, fun μ hμ => ?_⟩
  rw [hcnt μ (h.hasEqualParity_meridians.mem_edges μ hμ)]
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hμ
  have hk' := hρk k (Finset.mem_range.1 hk)
  exact hcount k ε ⟨h0, by linarith [half_lt_self hρ]⟩ y hfix fun v hv => (hy v hv).trans_le hk'

end IsLatticePolygon

end Canon
