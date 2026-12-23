/-
The flat discs of numbers are a proper surface, and the space can be cut along it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatSetCompact
import Canon.Lemmas.Links5.Proofs.CutAlongDiscs.Offset
import Canon.Models.FurtherTheory.CutAlongSurface.PathClosureCut

/-!
# Cutting along the flat discs

The flat discs of numbers that agree on common edges are a properly embedded surface of every
listed 3-manifold, one-sided or two-sided.  Near a point of it the two sides are joined off the
surface by short segments, so the path-metric closure of the complement is the manifold cut along
the surface.

## Main results

* `Links5.isProperSubmanifold_flatSet`: the flat discs are a proper surface.
* `Links5.isCutAlongSurface_pathClosure`: the manifold cut along it is a path-metric closure.
-/

open Set Function Topology Filter NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy Manifold3 AbstractSimplicialComplex

noncomputable section

namespace Links5

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ}
  (hspace : tetrahedraSpace d = ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
  (hx : IsLabelledNumbers V x)

include hspace hx

/-- At a point where the offsets are read by a linear function, the discs are its zeros. -/
theorem mem_flatSet_iff {w : Fin (d.1 + 1) → ℝ} {p : tetrahedraSpace d} (h : IsOffset V x w p) :
    p ∈ flatSet V x ↔ ∑ i, (p : Fin (d.1 + 1) → ℝ) i * w i = 0 := by
  constructor
  · rintro ⟨t, v, ⟨k', j', hj', h'⟩, hv⟩
    obtain ⟨k, j, σ, hj, hlt, -, hL⟩ := h t v hv
    obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj' hj (by rw [h']; norm_num) hlt
    rw [← hv, hL, h', mul_zero]
  · intro h0
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
    obtain ⟨k, j, σ, hj, -, hσ, hL⟩ := h t v hv
    refine ⟨t, v, ⟨k, j, hj, ?_⟩, hv⟩
    rw [← hv, hL, mul_eq_zero, or_iff_right (by rintro rfl; simp at hσ)] at h0
    exact h0

/-- **The flat discs are a properly embedded surface.** -/
theorem isProperSubmanifold_flatSet
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) :
    TopManifold.IsProperSubmanifold 3 2 (flatSet V x) := by
  classical
  have hV := hx.label_injective
  have := hM.t2Space
  have hX : (tetraSpan V).space = tetrahedraSpace d := by
    rw [hspace, space_tetraSetComplex]
    exact iUnion_congr fun t => (image_placeMap_eq_closedFace hV t).symm
  have hK := finite_faces_spanComplex (F := Set.range (tetraSet V))
  have hPL := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK
    (hM.toOther.of_homeomorph (Homeomorph.setCongr hX.symm))
  refine ⟨by norm_num, (LowDimensionalTopology.Tower.isCompact_flatSet V x).isClosed, fun p hp => ?_⟩
  obtain ⟨t, v, hband, hv⟩ := id hp
  obtain ⟨w, hw⟩ := exists_isOffset hx hspace
    (show v ∈ flatBand x t {r | |r| < 1 / 2} from hband.imp fun k h => h.imp fun j h =>
      ⟨h.1, by rw [mem_singleton_iff.1 h.2]; norm_num⟩)
  rw [hv] at hw
  let L : (Fin (d.1 + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ i, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 1) => ℝ) i
  have hL : ∀ q, L q = ∑ i, q i * w i := fun q => by simp [L, mul_comm]
  have hmap : ∀ u ∈ (tetraSpan V).space, Canon.vertexMap (tetraSpan V) L u = L u := fun u hu => by
    obtain ⟨f, hf, huf⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hu
    exact Canon.vertexMap_eq_affine hf huf (g := L.toContinuousAffineMap) fun v _ => rfl
  refine hasFlatChartAt_or_hasBoundaryChartAt_level hX hK hPL (P := L) (x := p) ?_ ?_ ?_
  · rw [hmap _ (hX.symm.subset p.2), hL]
    exact (mem_flatSet_iff hspace hx hw).1 hp
  · -- the corners of the face of the point are in the tetrahedra there
    rintro _ ⟨s, -, rfl⟩ ⟨μ, hμ, -, hsum⟩ _ hi
    obtain ⟨i, his, rfl⟩ := Finset.mem_map.1 hi
    have hpi : (p : Fin (d.1 + 1) → ℝ) i = μ (Canon.unitVertex i) := by
      rw [← hsum, Finset.sum_map, Finset.sum_apply, Finset.sum_eq_single_of_mem i his]
      · show μ _ * (Pi.single i 1 : Fin (d.1 + 1) → ℝ) i = μ _
        simp
      · intro l _ hl
        show μ _ * (Pi.single l 1 : Fin (d.1 + 1) → ℝ) i = 0
        simp [hl.symm]
    have h1 := (hw.isBetween hx hv).1.one_le i (hpi ▸ (hμ _ (Finset.mem_map_of_mem _ his)).ne')
    have h2 : L (Canon.unitVertex i) = w i := by
      rw [hL]
      show ∑ l, (Pi.single i 1 : Fin (d.1 + 1) → ℝ) l * w l = w i
      simp [Pi.single_apply]
    rw [h2]
    intro h0
    norm_num [h0] at h1
  · filter_upwards [hw.eventually hx hspace] with q hq
    rw [hmap _ (hX.symm.subset q.2), hL, mem_flatSet_iff hspace hx hq]

omit hx in
/-- Two points of a convex part of a tetrahedron that misses the discs are joined off them by a
segment. -/
theorem pathEDist_le {t : Fin m} {D : Set (Fin (d.1 + 1) → ℝ)} (hD : Convex ℝ D)
    (hDt : D ⊆ (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
    (hS : ∀ q : tetrahedraSpace d, (q : Fin (d.1 + 1) → ℝ) ∈ D → q ∉ flatSet V x)
    {p q : ↥(flatSet V x)ᶜ} (hp : (p.1 : Fin (d.1 + 1) → ℝ) ∈ D)
    (hq : (q.1 : Fin (d.1 + 1) → ℝ) ∈ D) :
    FurtherTheory.pathEDist (flatSet V x) p q ≤ edist p.1 q.1 := by
  let f : D → tetrahedraSpace d := fun a =>
    ⟨a, hspace ▸ mem_iUnion.2 ⟨t, hDt a.2⟩⟩
  have hf : LipschitzWith 1 f := fun a b => by
    rw [ENNReal.coe_one, one_mul]
    exact le_rfl
  have := FurtherTheory.pathEDist_le_of_convex hD hf (fun a => hS (f a) a.2) ⟨_, hp⟩ ⟨_, hq⟩
  rwa [ENNReal.coe_one, one_mul] at this

/-- Points on one side of the discs near a point are joined off the discs by short paths. -/
theorem hasShortPaths_flatSet : FurtherTheory.HasShortPaths (flatSet V x) := by
  intro y ε hε
  have hcl : IsClosed (flatSet V x) := (LowDimensionalTopology.Tower.isCompact_flatSet V x).isClosed
  have hconv : ∀ t, Convex ℝ ((fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ) :=
    fun t => by
      rw [show (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ =
        placeMap V t '' stdSimplex ℝ (Fin 4) from Set.ext fun q =>
          ⟨fun ⟨v, _, hv⟩ => ⟨v, v.2, hv⟩, fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, mem_univ _, h⟩⟩]
      exact (convex_stdSimplex ℝ (Fin 4)).linear_image (placeMap V t)
  -- it suffices to join the points to one centre
  suffices h : ∃ U ∈ 𝓝 y, ∀ C ⊆ U \ flatSet V x, IsPreconnected C → C.Nonempty →
      ∃ c : ↥(flatSet V x)ᶜ, ∀ p : ↥(flatSet V x)ᶜ, (p : tetrahedraSpace d) ∈ C →
        FurtherTheory.pathEDist (flatSet V x) p c < ε / 2 by
    obtain ⟨U, hU, h⟩ := h
    refine ⟨U, hU, fun C hC hCc p q hp hq => ?_⟩
    obtain ⟨c, hc⟩ := h C hC hCc ⟨_, hp⟩
    calc _ ≤ _ := FurtherTheory.pathEDist_triangle p c q
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hc p hp)
        (by rw [FurtherTheory.pathEDist_comm]; exact hc q hq)
      _ = ε := ENNReal.add_halves ε
  have hnear := eventually_forall_mem_image_placeMap (V := V) y
  by_cases hy : y ∈ flatSet V x
  · obtain ⟨t₀, v₀, hband, hv₀⟩ := id hy
    obtain ⟨w, hw⟩ := exists_isOffset hx hspace
      (show v₀ ∈ flatBand x t₀ {r | |r| < 1 / 2} from hband.imp fun k h => h.imp fun j h =>
        ⟨h.1, by rw [mem_singleton_iff.1 h.2]; norm_num⟩)
    rw [hv₀] at hw
    obtain ⟨hb, -⟩ := hw.isBetween hx hv₀
    have hy0 := (mem_flatSet_iff hspace hx hw).1 hy
    have hslide : slide w (y : Fin (d.1 + 1) → ℝ) 0 = y := by
      conv_lhs => rw [← hy0]
      exact hb.slide_self
    have hcont : ContinuousAt (fun r : ℝ => slide w (y : Fin (d.1 + 1) → ℝ) r) 0 :=
      (hb.continuousAt_slide 0).comp (f := fun r : ℝ => ((y : Fin (d.1 + 1) → ℝ), r)) (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ r : ℝ, |r| ≤ δ → |r| < 1 / 2 ∧
        edist (slide w (y : Fin (d.1 + 1) → ℝ) r) y < ε / 2 / 2 := by
      have h1 : ∀ᶠ r : ℝ in 𝓝 0,
          edist (slide w (y : Fin (d.1 + 1) → ℝ) r) y < ε / 2 / 2 := by
        simpa only [hslide] using hcont.eventually (Metric.eball_mem_nhds _
          (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'))
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨min (δ / 2) (1 / 4), by positivity, fun r hr => ⟨?_, h ?_⟩⟩
      · linarith [hr.trans (min_le_right _ _)]
      · rw [Real.dist_eq, sub_zero]
        linarith [hr.trans (min_le_left _ _)]
    refine ⟨_, inter_mem (Metric.eball_mem_nhds y (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'))
      (inter_mem hnear (hw.eventually hx hspace)), fun C hC hCc ⟨p₀, hp₀⟩ => ?_⟩
    set f : tetrahedraSpace d → ℝ := fun q => ∑ i, (q : Fin (d.1 + 1) → ℝ) i * w i
    have hne : ∀ p ∈ C, f p ≠ 0 := fun p hp h0 =>
      (hC hp).2 ((mem_flatSet_iff hspace hx (hC hp).1.2.2).2 h0)
    -- the points are on the side of the first
    obtain ⟨s, hs, hside⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ p ∈ C, 0 < s * f p := by
      have hC0 : ∀ a ∈ C, ∀ b ∈ C, f a < 0 → ¬0 < f b := fun a ha b hb h1 h2 => by
        obtain ⟨c, hc, h⟩ := hCc.intermediate_value ha hb (continuous_level w).continuousOn
          ⟨h1.le, h2.le⟩
        exact hne c hc h
      rcases lt_or_gt_of_ne (hne p₀ hp₀) with h | h
      · refine ⟨-1, by norm_num, fun p hp => ?_⟩
        have := lt_of_le_of_ne (not_lt.1 (hC0 _ hp₀ p hp h)) (hne p hp)
        linarith
      · refine ⟨1, by norm_num, fun p hp => ?_⟩
        have := lt_of_le_of_ne (not_lt.1 fun h' => hC0 p hp _ hp₀ h' h) (hne p hp).symm
        linarith
    have hsδ : |s * δ| ≤ δ := by rw [abs_mul, hs, one_mul, abs_of_pos hδ]
    obtain ⟨hc1, hc2⟩ := hball _ hsδ
    obtain ⟨hcw, u₀, hu₀⟩ := hw.isOffset_slide hx hv₀ hc1
    let c : tetrahedraSpace d := ⟨slide w y (s * δ),
      hspace.superset (mem_iUnion.2 ⟨t₀, u₀, mem_univ _, hu₀⟩)⟩
    have hcf : f c = s * δ := hb.level_slide
    have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    have hc0 : 0 < s * f c := by rw [hcf, ← mul_assoc, hss, one_mul]; exact hδ
    have hcS : c ∉ flatSet V x := fun h => hc0.ne' (by
      rw [show f c = 0 from (mem_flatSet_iff hspace hx hcw).1 h, mul_zero])
    refine ⟨⟨c, hcS⟩, fun p hp => ?_⟩
    obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := hC hp
    obtain ⟨t, ht⟩ := mem_iUnion.1 (hspace.subset p.1.2)
    obtain ⟨v, -, hv⟩ := hp2 t ht
    obtain ⟨-, u, hu⟩ := hw.isOffset_slide hx hv hc1
    let L : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] ℝ := s • ∑ i, w i • LinearMap.proj i
    have hL : ∀ q, L q = s * ∑ i, q i * w i := fun q => by simp [L, mul_comm]
    have hD : Convex ℝ ((fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ ∩
        {q | 0 < L q ∧ L q < 1 / 2}) :=
      (hconv t).inter ((convex_halfSpace_gt L.isLinear 0).inter
        (convex_halfSpace_lt L.isLinear (1 / 2)))
    have hcL : L c = δ := (hL _).trans ((congrArg (s * ·) hcf).trans
      (by rw [← mul_assoc, hss, one_mul]))
    have hδ2 : δ < 1 / 2 := by rwa [abs_mul, hs, one_mul, abs_of_pos hδ] at hc1
    refine (pathEDist_le hspace hD inter_subset_left (fun q ⟨⟨a, _, ha⟩, hq, hq'⟩ hqS => ?_)
      ⟨ht, ?_⟩ ⟨⟨u, mem_univ _, hu⟩, ?_⟩).trans_lt ?_
    · -- the only disc near the point is the one through the given point
      obtain ⟨k, j, σ, hj, -, hσ, hu⟩ := hw t v hv
      obtain ⟨k', j', hj', h'⟩ := exists_disc_of_mem_flatSet hx hqS ha
      have hLq : L q = s * (σ * (discLevel x t k a - (j + 1))) := by rw [hL, ← hu, ← ha]
      have hlt : |discLevel x t k a - (j + 1)| < 1 / 2 := by
        have := abs_lt.2 ⟨by linarith, hq'⟩
        rwa [hLq, abs_mul, abs_mul, hs, hσ, one_mul, one_mul] at this
      obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj' hj (by rw [h']; norm_num) hlt
      rw [hLq, h'] at hq
      simp at hq
    · have h1 := hside p hp
      have h2 := (hp3.isBetween hx ht.choose_spec.2).2
      refine ⟨(hL _).symm ▸ h1, (hL _).symm ▸ ?_⟩
      exact (le_abs_self _).trans_lt (by rwa [abs_mul, hs, one_mul])
    · exact ⟨hcL.symm ▸ hδ, hcL.symm ▸ hδ2⟩
    · calc edist (p : tetrahedraSpace d) c ≤ edist (p : tetrahedraSpace d) y + edist y c :=
            edist_triangle _ _ _
        _ < ε / 2 / 2 + ε / 2 / 2 := ENNReal.add_lt_add hp1 (by rw [edist_comm]; exact hc2)
        _ = ε / 2 := ENNReal.add_halves _
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds hy)
    refine ⟨_, inter_mem (Metric.eball_mem_nhds y (ENNReal.half_pos hε.ne'))
      (inter_mem hnear (Metric.ball_mem_nhds y hr)), fun C hC _ _ => ⟨⟨y, hy⟩, fun p hp => ?_⟩⟩
    obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := hC hp
    obtain ⟨t, ht⟩ := mem_iUnion.1 (hspace.subset p.1.2)
    refine (pathEDist_le hspace ((hconv t).inter (convex_ball (y : Fin (d.1 + 1) → ℝ) r))
      inter_subset_left (fun q hq => hball hq.2) ⟨ht, hp3⟩
      ⟨hp2 t ht, Metric.mem_ball_self hr⟩).trans_lt hp1

/-- **The path-metric closure of the complement of the flat discs is the space cut along them.** -/
theorem isCutAlongSurface_pathClosure
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) :
    IsCutAlongSurface (flatSet V x)
      (FurtherTheory.PathClosure.toSpace :
        FurtherTheory.PathClosure (flatSet V x) → tetrahedraSpace d) :=
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  FurtherTheory.PathClosure.isCutAlongSurface_toSpace (hasShortPaths_flatSet hspace hx)
    (FurtherTheory.exists_isSliceChart hM (isProperSubmanifold_flatSet hspace hx hM))

end Links5
