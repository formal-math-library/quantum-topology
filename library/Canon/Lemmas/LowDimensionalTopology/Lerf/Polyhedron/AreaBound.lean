/-
A linear bound on the area of the frontier of polyhedra near hulls of free orbits.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.BoundaryBound
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Barycentric
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Colouring
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Connected
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Equivariance
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Euler
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.FundamentalSet
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.LimitSet
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.OuterFamily
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.StarDeficit

/-!
# Area of the frontier of a polyhedron near a hull

A free group of rank `k` acts properly on hyperbolic 3-space, the points between two orbit points
staying near the orbit.  Within every distance of the hull of the orbit of a finite set `V` there
is a convex invariant set whose frontier has area, modulo the group, at most a universal multiple
of `k + |V| + 1`.

The frontier of an outer polyhedron is triangulated equivariantly.  By Gauss–Bonnet its area is
linear in `k` and in the angle deficits at representative vertices, and for outer polyhedra that
shrink to the hull these deficits add up to at most `4π` for each point of `V` in the limit.

## Main results

* `LowDimensionalTopology.Polyhedron.exists_convex_frontier_area_le`
-/

open MeasureTheory Real Set Filter Metric Topology Hyperbolic UpperHalfSpace
open scoped RealInnerProductSpace ENNReal Classical

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- **The area of the frontier of a triangulated outer polyhedron.**  Some finite union of its
triangles meets every orbit of the frontier and has area bounded by the rank and the normal
volumes at representative vertices in a compact fundamental set. -/
theorem exists_cover_area_le {k : ℕ} {ρ : FreeGroup (Fin k) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfin : ∀ r : ℝ, {g | dist basePoint (ρ g basePoint) ≤ r}.Finite) {A : Set E3}
    (hA : IsPolyhedron A) (hdir : IsPreconnected (directions A))
    (hinv : ∀ g, ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ⟪a, klein p⟫ = 1 → ⟪a', klein (ρ g p)⟫ = 1)
    (hbody : ∀ g p, klein p ∈ body A → klein (ρ g p) ∈ body A) {C : Set UpperHalfSpace}
    (hC : IsCompact C)
    (hcover : ∀ p, klein p ∈ body A → ∃ g, ρ g p ∈ C) {P : Set E3}
    (hP : ∀ y ∈ P, ∀ a ∈ A, ⟪a, y⟫ ≤ 1) :
    ∃ (F : Set UpperHalfSpace) (X : Finset E3),
      (∀ p ∈ frontier (klein ⁻¹' body A), ∃ g, ρ g p ∈ F) ∧
      (∀ x ∈ X, x ∈ klein '' C ∧ x ∈ body A) ∧
      μH[2] F ≤ ENNReal.ofReal
        (448 * (4 * π * k + ∑ x ∈ X, 4 * π * Lerf.normalVolume P x / ballVolume)) := by
  let _ : MulAction (FreeGroup (Fin k)) UpperHalfSpace :=
    { smul := fun g x => ρ g x
      one_smul := fun x => show ρ 1 x = x by rw [map_one]; rfl
      mul_smul := fun g h x => show ρ (g * h) x = ρ g (ρ h x) by rw [map_mul]; rfl }
  obtain ⟨T, hT, hTinv, hTface, hTfin⟩ := hA.exists_triangulation ρ hinv hbody
  have hsmul : ∀ (g : FreeGroup (Fin k)), ∀ t ∈ T, t.image (g • ·) ∈ T := fun g t ht => by
    convert hTinv g t ht using 1
    rfl
  have hfree : ∀ (g : FreeGroup (Fin k)) (x : UpperHalfSpace), g • x = x → g = 1 := fun g x hx =>
    eq_one_of_mapsTo hfin (finite_singleton x) (singleton_nonempty x)
      fun y hy => by rw [mem_singleton_iff.1 hy]; exact hx
  have hTfree : ∀ t ∈ T, ∀ g : FreeGroup (Fin k), t.image (g • ·) = t → g = 1 := by
    intro t ht g hg
    obtain ⟨x, hx⟩ : t.Nonempty := Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num)
    refine eq_one_of_mapsTo hfin t.finite_toSet ⟨x, hx⟩ fun y hy => ?_
    rw [Finset.mem_coe, ← hg]
    exact Finset.mem_image.2 ⟨y, hy, rfl⟩
  have hTC : ∀ t ∈ T, ∀ x ∈ t, ∃ g : FreeGroup (Fin k), g • x ∈ C := fun t ht x hx => by
    obtain ⟨a, -, ha⟩ := hTface t ht
    exact hcover x (ha x hx).1
  -- representatives of the orbits of triangles and of vertices
  set W : Set UpperHalfSpace := {x | ∃ t ∈ T, x ∈ t}
  obtain ⟨Q, hQsub, hQ⟩ := exists_transversal (G := FreeGroup (Fin k)) (s := W)
    (fun x _ g hg => hfree g x hg) (F := {x | x ∈ C ∧ x ∈ W})
    (((hTfin C hC).biUnion fun t _ => t.finite_toSet).subset fun x ⟨hxC, t, ht, hxt⟩ =>
      mem_biUnion ⟨ht, x, hxt, hxC⟩ hxt)
    (fun x ⟨t, ht, hxt⟩ => by
      obtain ⟨g, hg⟩ := hTC t ht x hxt
      exact ⟨g, hg, _, hsmul g t ht, Finset.mem_image_of_mem _ hxt⟩)
  let _ : MulAction (FreeGroup (Fin k)) (Finset UpperHalfSpace) :=
    { smul := fun g t => t.image (g • ·)
      one_smul := fun t => show t.image ((1 : FreeGroup (Fin k)) • ·) = t by simp
      mul_smul := fun g h t => show t.image ((g * h) • ·) = (t.image (h • ·)).image (g • ·) by
        rw [Finset.image_image]
        exact Finset.image_congr fun a _ => mul_smul g h a }
  obtain ⟨R, hRsub, hR⟩ := exists_transversal (G := FreeGroup (Fin k)) (s := T)
    (fun t ht g hg => hTfree t ht g hg) (hTfin C hC) fun t ht => by
      obtain ⟨x, hx⟩ : t.Nonempty := Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num)
      obtain ⟨g, hg⟩ := hTC t ht x hx
      exact ⟨g, hsmul g t ht, g • x, Finset.mem_image_of_mem _ hx, hg⟩
  have hRT : ∀ t ∈ R, t ∈ T := fun t ht => (hRsub ht).1
  have hEuler : R.card ≤ 2 * Q.card + 4 * k := by
    refine card_le_of_colouring hfree hT.card_eq hsmul
      (fun t ht a ha => by convert hT.existsUnique_other ht ha)
      (fun S hS hne hS2 => by convert hT.eq_of_forall_adjacent hdir hS hne (by convert hS2))
      (fun z hz he => by convert hT.exists_colouring z hz (by convert he)) hRT
      (fun t ht => hR t ht) Q fun t ht x hx => (hQ x ⟨t, ht, hx⟩).exists
  set star : UpperHalfSpace → Finset (Finset UpperHalfSpace) := fun x => (hT.finite_star x).toFinset
  have hstar : ∀ x t, t ∈ star x ↔ t ∈ T ∧ x ∈ t := fun x t =>
    (hT.finite_star x).mem_toFinset
  have hv : ∀ (g : FreeGroup (Fin k)) (a b : UpperHalfSpace), 
      dist (id (g • a)) (id (g • b)) = dist a b :=
    fun g a b => (ρ g).dist_eq a b
  have hdef : ∀ x ∈ Q, 2 * π - ∑ t ∈ star x, cornerAngle id x t ≤
      4 * π * Lerf.normalVolume P (klein x) / ballVolume := by
    intro x hx
    obtain ⟨-, t₀, ht₀, hxt₀⟩ := hQsub hx
    refine two_pi_sub_sum_cornerAngle_le (v := id) hT (fun t ht b hb a ha => ?_) (fun t ht => ?_)
      hP ht₀ hxt₀ (hA.finite_active (norm_klein_lt_one x)) (hstar x)
    · obtain ⟨a', -, ha'⟩ := hTface t ht
      exact (ha' b hb).1.2 a ha
    · obtain ⟨a, ha, ha'⟩ := hTface t ht
      exact ⟨a, ha, fun b hb => (ha' b hb).2⟩
  refine ⟨⋃ t ∈ R, triangleSet id t, Q.image klein, fun p hp => ?_, fun y hy => ?_, ?_⟩
  · have hpb := hA.frontier_preimage_subset hp
    obtain ⟨t, ht, w, hw, hpw⟩ := hT.exists_mem_coneHull _ (boundary_subset_directions hpb)
    obtain ⟨⟨-, hpb⟩, a₀, ha₀, ha₀p⟩ := hpb
    obtain ⟨a, ha, hat⟩ := hTface t ht
    have hsum : ∀ b : E3, ⟪b, klein p⟫ = ∑ c ∈ t, w c * ⟪b, klein c⟫ := fun b => by
      rw [hpw, inner_sum]
      simp [real_inner_smul_right]
    have hone : ∑ c ∈ t, w c = 1 := by
      refine le_antisymm ?_ ?_
      · have h := hsum a
        rw [Finset.sum_congr rfl fun c hc => by rw [(hat c hc).2, mul_one]] at h
        exact h ▸ hpb a ha
      · rw [← ha₀p, hsum a₀]
        exact Finset.sum_le_sum fun c hc =>
          mul_le_of_le_one_right (hw c hc) ((hat c hc).1.2 a₀ ha₀)
    obtain ⟨g, hg, -⟩ := hR t ht
    refine ⟨g, mem_iUnion₂.2 ⟨g • t, hg, ?_⟩⟩
    show klein (ρ g p) ∈ convexHull ℝ (klein '' (id '' ((t.image (g • ·) :
      Finset UpperHalfSpace) : Set UpperHalfSpace)))
    rw [Finset.coe_image, image_id]
    refine klein_apply_mem_convexHull (ρ g) ?_
    rw [hpw]
    exact (convex_convexHull ℝ _).sum_mem hw hone fun c hc =>
      subset_convexHull ℝ _ (mem_image_of_mem klein hc)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hxC, t, ht, hxt⟩ := hQsub hx
    obtain ⟨a, -, ha⟩ := hTface t ht
    exact ⟨mem_image_of_mem klein hxC, (ha x hxt).1⟩
  · refine (hausdorffMeasure_biUnion_triangleSet_le (v := id) star hv hT.card_eq
      (fun t _ => Function.injective_id.injOn) hsmul hRT (fun t ht => hR t ht)
      (fun t ht x hx => hQ x ⟨t, ht, hx⟩) fun x _ => hstar x).1.trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Finset.sum_image klein_injective.injOn]
    have hE : (R.card : ℝ) ≤ 2 * Q.card + 4 * k := by exact_mod_cast hEuler
    have hsum := Finset.sum_le_sum hdef
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hE pi_pos.le]

/-- **Linear frontier area near the hull.**  Near the hull of the orbit of a finite set under a
free group with segments near its orbit there is a convex invariant set whose frontier has area
modulo the group linear in the rank and in the number of points. -/
theorem exists_convex_frontier_area_le {k : ℕ}
    (ρ : FreeGroup (Fin k) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hfin : ∀ r : ℝ, {g | dist basePoint (ρ g basePoint) ≤ r}.Finite) {R : ℝ}
    (hR : ∀ g h x, dist (ρ g basePoint) x + dist x (ρ h basePoint) =
      dist (ρ g basePoint) (ρ h basePoint) → ∃ u, dist x (ρ u basePoint) ≤ R)
    (V : Finset UpperHalfSpace) (hV : basePoint ∈ V) {η : ℝ} (hη : 0 < η) :
    ∃ P F : Set UpperHalfSpace, IsClosed P ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ u, dist p u + dist u q = dist p q → u ∈ P) ∧
      (∀ u, ρ u '' P = P) ∧ (∀ u, ∀ v ∈ V, ρ u v ∈ P) ∧
      (∀ x ∈ P, ∃ y, dist x y ≤ η ∧
        klein y ∈ closure (convexHull ℝ (klein '' {p | ∃ u, ∃ v ∈ V, ρ u v = p}))) ∧
      (∀ p ∈ frontier P, ∃ u, ρ u p ∈ F) ∧
      μH[2] F ≤ ((7168 * (k + V.card + 1) : ℕ) : ℝ≥0∞) := by
  set O : Set UpperHalfSpace := {p | ∃ u, ∃ v ∈ V, ρ u v = p} with hO
  have ho : basePoint ∈ O := ⟨1, _, hV, by rw [map_one]; rfl⟩
  have hinv : ∀ g, ∀ s ∈ O, ρ g s ∈ O := by
    rintro g _ ⟨u, v, hv, rfl⟩
    exact ⟨g * u, v, hv, by rw [map_mul]; rfl⟩
  obtain ⟨d, hd0⟩ := (V.finite_toSet.image fun v => dist v basePoint).bddAbove
  have hd : ∀ s ∈ O, ∃ g, dist s (ρ g basePoint) ≤ d := by
    rintro _ ⟨u, v, hv, rfl⟩
    exact ⟨u, by rw [(ρ u).dist_eq]; exact hd0 ⟨v, hv, rfl⟩⟩
  set ηs : ℕ → ℝ := fun j => min η (1 / (j + 1))
  have hηs : ∀ j, 0 < ηs j := fun j => lt_min hη (by positivity)
  choose A hA using fun j => exists_isOuterFamily hfin hR ho hinv hd (hηs j)
  obtain ⟨R', hR'⟩ := exists_dist_le_of_mem_hullPoints (S := O) hR hd
  have hconn : ∀ j, IsPreconnected (directions (A j)) := fun j => by
    rw [(hA j).directions_eq ho hinv hd]
    exact isPreconnected_compl_limitSet hfin hR
  have : Countable (FreeGroup (Fin k)) := countable_univ_iff.1
    ((countable_iUnion fun r : ℕ => (hfin r).countable).mono fun g _ =>
      mem_iUnion.2 (exists_nat_ge (dist basePoint (ρ g basePoint))))
  obtain ⟨C, hC, hCcover, S₀, hS₀, hS₀mem⟩ :=
    exists_compact_fundamentalSet ρ basePoint hfin V (η + R')
  have hbody : ∀ j p, klein p ∈ body (A j) → ∃ g, ρ g p ∈ C := fun j p hp => by
    obtain ⟨q, hq, hpq⟩ := (hA j).exists_dist_le p hp.2
    obtain ⟨g, hg⟩ := hR' q hq
    exact hCcover p ⟨g, by
      linarith [dist_triangle p q (ρ g basePoint), min_le_left η (1 / (j + 1))]⟩
  set P' : ℕ → Set E3 := fun j => {y | ‖y‖ ≤ 1 ∧ ∀ a ∈ A j, ⟪a, y⟫ ≤ 1}
  choose F X hF hX harea using fun j => exists_cover_area_le hfin (hA j).isPolyhedron (hconn j)
    (hA j).exists_transport_plane (fun g p hp => (hA j).klein_apply_mem_body g hp) hC (hbody j)
    (P := P' j) fun y hy => hy.2
  set G := closure (klein '' O)
  have hsub : klein '' O ⊆ closedBall 0 1 := by
    rintro _ ⟨p, -, rfl⟩
    exact mem_closedBall_zero_iff.2 (norm_klein_lt_one p).le
  have hG : IsCompact G := (isCompact_closedBall (0 : E3) 1).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)
  have hOclosed : ∀ p, p ∈ closure O → p ∈ O := by
    intro p hp
    have hfinite : (O ∩ closedBall p 1).Finite := by
      refine ((hfin (d + 1 + dist basePoint p)).prod V.finite_toSet |>.image
        fun z => ρ z.1 z.2).subset ?_
      rintro _ ⟨⟨u, v, hv, rfl⟩, hd1⟩
      refine ⟨(u, v), ⟨?_, hv⟩, rfl⟩
      have h1 := dist_triangle4 basePoint p (ρ u v) (ρ u basePoint)
      rw [(ρ u).dist_eq] at h1
      show dist basePoint (ρ u basePoint) ≤ _
      linarith [hd0 ⟨v, hv, rfl⟩, mem_closedBall.1 hd1, dist_comm p (ρ u v)]
    refine (hfinite.isClosed.closure_subset_iff.2 subset_rfl ?_).1
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨q, hq, hqO⟩ := mem_closure_iff_nhds.1 hp (U ∩ closedBall p 1)
      (inter_mem hU (closedBall_mem_nhds p one_pos))
    exact ⟨q, hq.1, hqO, hq.2⟩
  have hGS : G ∩ klein '' C ⊆ ↑(S₀.image klein) := by
    rintro _ ⟨hy, p, hp, rfl⟩
    have hpO : p ∈ closure O :=
      mem_of_klein_mem_closure_image isClosed_closure (closure_mono (image_mono subset_closure) hy)
    obtain ⟨u, v, hv, rfl⟩ := hOclosed p hpO
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem klein (hS₀mem v hv u hp))
  have hnear : ∀ j, ∀ y ∈ P' j, ∃ q ∈ convexHull ℝ G, dist y q ≤ 3 * (1 / (j + 1)) := by
    rintro j y ⟨hy1, hy⟩
    have hpos : (0 : ℝ) < 1 / (j + 1) := by positivity
    rcases hy1.eq_or_lt with h1 | h1
    · exact ⟨y, subset_convexHull ℝ _ ((hA j).mem_closure y h1 hy), by rw [dist_self]; positivity⟩
    obtain ⟨p, rfl⟩ := exists_klein_eq h1
    obtain ⟨q, hq, hpq⟩ := (hA j).exists_dist_le p hy
    obtain ⟨z, hz, hqz⟩ := Metric.mem_closure_iff.1 (mem_preimage.1 hq) _ hpos
    refine ⟨z, convexHull_mono subset_closure hz, ?_⟩
    have h2 := lipschitzWith_klein.dist_le_mul p q
    rw [NNReal.coe_ofNat] at h2
    linarith [dist_triangle (klein p) (klein q) z, min_le_right η (1 / (j + 1 : ℝ))]
  have hGP : ∀ j, G ⊆ P' j := fun j y hy =>
    ⟨by simpa using closure_minimal hsub isClosed_closedBall hy,
    fun a ha => ((hA j).inner_lt_one a ha y (closure_mono (subset_convexHull ℝ _) hy)).le⟩
  have hlim : Tendsto (fun j : ℕ => 3 * (1 / (j + 1) : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
  have hball : (0 : ℝ) < ballVolume := ballVolume_pos
  obtain ⟨j, hj⟩ := (Lerf.eventually_sum_normalVolume_le hG
    (Set.Nonempty.closure ⟨_, mem_image_of_mem klein ho⟩)
    (hC.image lipschitzWith_klein.continuous)
    (image_subset_iff.2 fun p _ => mem_ball_zero_iff.2 (norm_klein_lt_one p))
    (S₀.image klein) hGS P' _ hlim hGP hnear X
    (fun j x hx => ⟨(hX j x hx).1, (hX j x hx).2.1.le, (hX j x hx).2.2⟩) hball).exists
  refine ⟨klein ⁻¹' body (A j), F j, ?_, ?_, ?_, ?_, ?_, hF j, ?_⟩
  · have he : klein ⁻¹' body (A j) = ⋂ a ∈ A j, {p | ⟪a, klein p⟫ ≤ 1} := by
      ext p; simp [klein_mem_body_iff]
    rw [he]
    exact isClosed_biInter fun a _ =>
      isClosed_le (continuous_const.inner lipschitzWith_klein.continuous) continuous_const
  · exact fun p hp q hq u hu =>
      (convex_body (A j)).segment_subset hp hq (klein_mem_segment_of_between hu)
  · refine fun u => subset_antisymm ?_ fun p hp => ?_
    · exact image_subset_iff.2 fun p hp => (hA j).klein_apply_mem_body u hp
    · refine ⟨ρ u⁻¹ p, (hA j).klein_apply_mem_body u⁻¹ hp, ?_⟩
      rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  · exact fun u v hv => (hA j).klein_mem_body (subset_hullPoints O ⟨u, v, hv, rfl⟩)
  · intro x hx
    obtain ⟨q, hq, hxq⟩ := (hA j).exists_dist_le x hx.2
    exact ⟨q, hxq.trans (min_le_left _ _), hq⟩
  · refine (harea j).trans ?_
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hS : ((S₀.image klein).card : ℝ) ≤ V.card := by
      exact_mod_cast Finset.card_image_le.trans hS₀
    have hvol : volume.real (Metric.ball (0 : E3) 1) = ballVolume := rfl
    rw [hvol] at hj
    have h1 : ∑ x ∈ X j, 4 * π * Lerf.normalVolume (P' j) x / ballVolume ≤
        4 * π * (V.card + 1) := by
      rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ hball]
      calc 4 * π * ∑ x ∈ X j, Lerf.normalVolume (P' j) x
          ≤ 4 * π * ((V.card + 1) * ballVolume) := mul_le_mul_of_nonneg_left
            (by nlinarith [mul_le_mul_of_nonneg_right hS hball.le]) (by positivity)
        _ = 4 * π * (V.card + 1) * ballVolume := by ring
    push_cast
    nlinarith [pi_le_four, pi_pos, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) V.card]

end LowDimensionalTopology.Polyhedron
