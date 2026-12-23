/-
Invariant families of walls on the sphere at infinity of hyperbolic 3-space.
-/
import Canon.Lemmas.SurfaceSubgroups.Walls.Side
import Canon.Hyperbolic.Manifold

/-!
# Wall systems

A wall system for a group `Γ` of isometries of hyperbolic 3-space is a set of sides of walls,
closed under exteriors and under `Γ`, with only finitely many walls of diameter above any given
bound, and such that from every point every geodesic through it has its ends separated by a wall
that keeps a definite visual distance from one of them.

* `SurfaceSubgroups.Walls.exists_isBigFrom_of_frontier_small`: over a compact set of points the
  walls of small diameter have a side that is big from all of them.
* `SurfaceSubgroups.Walls.exists_common_point`: pairwise meeting walls are seen big from one
  point.
* `SurfaceSubgroups.Walls.WallSystem.infinite_setOf_small_side`: every point at infinity has
  infinitely many walls whose small side contains it.
-/

open Set Metric Filter Topology

namespace SurfaceSubgroups.Walls

open Hyperbolic UpperHalfSpace

/-- A set of sides of walls on the sphere at infinity, invariant under `Γ`, finite above every
diameter, and separating the ends of every geodesic robustly. -/
structure WallSystem (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) where
  /-- The sides of the walls. -/
  sides : Set (Set IdealSphere)
  isWallSide : ∀ U ∈ sides, IsWallSide U
  outside_mem : ∀ U ∈ sides, outside U ∈ sides
  image_mem : ∀ g ∈ Γ, ∀ U ∈ sides, idealHomeo g '' U ∈ sides
  finite_large : ∀ ε > 0,
    {U ∈ sides | ∃ a ∈ frontier U, ∃ b ∈ frontier U, ε ≤ dist a b}.Finite
  separates : ∃ ε > 0, ∀ x ξ, ∃ U ∈ sides, ξ ∈ U ∧ visualAntipode x ξ ∈ outside U ∧
    ∀ c ∈ frontier U, ε ≤ visualDist x (visualAntipode x ξ) c

/-- An isometry carries the other end of a geodesic through `x` to the other end of its image. -/
theorem idealMap_visualAntipode (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x : UpperHalfSpace)
    (ξ : IdealSphere) :
    idealMap g (visualAntipode x ξ) = visualAntipode (g x) (idealMap g ξ) := by
  have h := visualDist_sq_add_visualDist_antipode_sq (g x) (idealMap g ξ)
    (idealMap g (visualAntipode x ξ))
  rw [visualDist_idealMap, visualDist_visualAntipode] at h
  have h0 : visualDist (g x) (visualAntipode (g x) (idealMap g ξ))
      (idealMap g (visualAntipode x ξ)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have := visualHeight_pos (g x) (visualAntipode (g x) (idealMap g ξ))
  have := visualHeight_pos (g x) (idealMap g (visualAntipode x ξ))
  rw [visualDist, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact (dist_eq_zero.1 h0).symm
  · exact absurd h0 (by positivity)

/-- For `r > 0` there is a point on the diameter through `ξ` at which the visual height of `ξ` is
`r`. -/
theorem exists_ray_point (ξ : IdealSphere) {r : ℝ} (hr : 0 < r) :
    ∃ x, ballPoint x = ((1 - r ^ 2) / (1 + r ^ 2)) • (ξ : EuclideanSpace ℝ (Fin 3)) ∧
      ∀ η : IdealSphere, (η : EuclideanSpace ℝ (Fin 3)) = -(ξ : EuclideanSpace ℝ (Fin 3)) →
        visualAntipode x ξ = η := by
  set X : Fin 4 → ℝ := ![(1 + r ^ 2) / (2 * r), (1 - r ^ 2) / (2 * r) * sphereNullVector ξ 1,
    (1 - r ^ 2) / (2 * r) * sphereNullVector ξ 2, (1 - r ^ 2) / (2 * r) * sphereNullVector ξ 3]
        with hX
  have hX1 : lorentz X X = -1 := by
    simp only [hX, lorentz_apply, sphereNullVector, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp
    linear_combination (1 - r ^ 2) ^ 2 * ξ.sum_sq
  obtain ⟨x, hx⟩ := exists_toHyperboloid_eq hX1 (by rw [hX]; simp; positivity)
  refine ⟨x, ?_, fun η hη => ?_⟩
  · rw [ballPoint, hx]
    ext i
    have hne : (1 + r ^ 2) ≠ 0 := by positivity
    fin_cases i <;> simp [hX, sphereNullVector] <;> field_simp
  · have hP : visualHeight x ξ = r := by
      rw [visualHeight, hx, lorentz_apply]
      simp only [hX, sphereNullVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      linear_combination (r ^ 2 - 1) * ξ.sum_sq
    refine eq_of_sphereNullVector_eq_smul (c := (antipodeVector x ξ 0)⁻¹ * r ^ 2) ?_
    rw [sphereNullVector_visualAntipode, mul_smul]
    congr 1
    funext i
    simp only [antipodeVector, hP, hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [hX, sphereNullVector, hη] <;> field_simp <;> ring

/-- Over a compact set of points a wall of small diameter has a side that is big from all the
points of the set. -/
theorem exists_isBigFrom_of_frontier_small {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ r > 0, ∀ U, IsWallSide U → (∀ a ∈ frontier U, ∀ b ∈ frontier U, dist a b ≤ r) →
      ∃ W ∈ ({U, outside U} : Set (Set IdealSphere)), ∀ x ∈ K, IsBigFrom x W := by
  obtain ⟨m, M, -, hM, hb⟩ := exists_pos_visualDist_bounds hK
  refine ⟨1 / (8 * M), by positivity, fun U hU h => ?_⟩
  obtain ⟨W, hW, hd⟩ := exists_side_dist_le hU (by positivity) h
  refine ⟨W, hW, fun x hx a ha b hb' => ?_⟩
  calc visualDist x a b ≤ M * dist a b := (hb x hx a b).2
    _ ≤ M * (2 * (1 / (8 * M))) := mul_le_mul_of_nonneg_left (hd a ha b hb') hM.le
    _ < 1 / 2 := by field_simp; norm_num

/-- Every wall has two frontier points at the greatest distance. -/
theorem exists_dist_max {U : Set IdealSphere} (hU : IsWallSide U) :
    ∃ a ∈ frontier U, ∃ b ∈ frontier U, ∀ c ∈ frontier U, ∀ d ∈ frontier U,
      dist c d ≤ dist a b := by
  have hc : IsCompact (frontier U) := isClosed_frontier.isCompact
  obtain ⟨q, hq, hmax⟩ := (hc.prod hc).exists_isMaxOn
    (hU.frontier_nonempty.prod hU.frontier_nonempty)
    (f := fun q : IdealSphere × IdealSphere => dist q.1 q.2) continuous_dist.continuousOn
  rw [isMaxOn_iff] at hmax
  exact ⟨q.1, hq.1, q.2, hq.2, fun c hc' d hd => hmax (c, d) ⟨hc', hd⟩⟩

/-- Finitely many walls with pairwise meeting frontiers of positive diameters are all seen big
from one point. -/
theorem exists_common_point {T : Set (Set IdealSphere)} (hT : T.Finite)
    (hside : ∀ U ∈ T, IsWallSide U)
    (hmeet : ∀ U ∈ T, ∀ V ∈ T, (frontier U ∩ frontier V).Nonempty)
    (hpos : ∀ U ∈ T, ∃ a ∈ frontier U, ∃ b ∈ frontier U, a ≠ b) :
    ∃ x, ∀ U ∈ T, ∃ a ∈ frontier U, ∃ b ∈ frontier U, 1 / 8 ≤ visualDist x a b := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨basePoint, by simp⟩
  have : Nonempty IdealSphere := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  choose! A hA B hB hAB using fun U (hU : U ∈ T) => exists_dist_max (hside U hU)
  obtain ⟨U₀, hU₀, hmin⟩ := Set.exists_min_image T (fun U => dist (A U) (B U)) hT hne
  set d := dist (A U₀) (B U₀)
  have hd : 0 < d := by
    obtain ⟨a, ha, b, hb, hab⟩ := hpos U₀ hU₀
    exact (dist_pos.2 hab).trans_le (hAB U₀ hU₀ a ha b hb)
  have hle2 : ∀ p q : IdealSphere, dist p q ≤ 2 := fun p q => by
    rw [Subtype.dist_eq]
    refine (dist_le_norm_add_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 p.2, mem_sphere_zero_iff_norm.1 q.2]
    norm_num
  set ρ := min d 1 with hρ
  have hρ0 : 0 < ρ := lt_min hd one_pos
  obtain ⟨x, hx⟩ := exists_le_visualDist_of_dist_le (A U₀) hρ0 (min_le_right _ _)
  refine ⟨x, fun U hU => ?_⟩
  obtain ⟨a, ha₀, ha⟩ := hmeet U₀ hU₀ U hU
  have haξ : dist a (A U₀) ≤ d := hAB U₀ hU₀ a ha₀ _ (hA U₀ hU₀)
  obtain ⟨q, hq, hqd⟩ : ∃ q ∈ frontier U, ρ / 2 ≤ dist a q := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon _ (hA U hU)
    have h2 := hcon _ (hB U hU)
    have h3 := dist_triangle_left (A U) (B U) a
    have h4 : ρ ≤ dist (A U) (B U) := (min_le_left _ _).trans (hmin U hU)
    linarith
  obtain ⟨b, hb, hbd⟩ := (hside U hU).isPreconnected_frontier.intermediate_value ha hq
    (continuous_const.dist continuous_id).continuousOn
    (show ρ / 2 ∈ Icc (dist a a) (dist a q) from ⟨by rw [dist_self]; positivity, hqd⟩)
  simp only [id] at hbd
  have hnear : ∀ p, dist p (A U₀) ≤ d + ρ / 2 → dist p (A U₀) ≤ 2 * ρ := fun p hp => by
    rcases le_total d 1 with h | h
    · rw [hρ, min_eq_left h] at hp ⊢
      linarith
    · rw [hρ, min_eq_right h]
      linarith [hle2 p (A U₀)]
  refine ⟨a, ha, b, hb, le_trans ?_ (hx a b (hnear a (by linarith))
    (hnear b (by linarith [dist_triangle_left b (A U₀) a, hbd, dist_comm a b])))⟩
  rw [hbd]
  field_simp
  norm_num

namespace WallSystem

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (W : WallSystem Γ)

/-- The frontier of a wall of a system has two points. -/
theorem exists_ne_of_mem {U : Set IdealSphere} (hU : U ∈ W.sides) :
    ∃ a ∈ frontier U, ∃ b ∈ frontier U, a ≠ b := by
  have h := W.isWallSide U hU
  have hpt : ∀ p : IdealSphere, IsPreconnected ({p}ᶜ : Set IdealSphere) := fun p => by
    have : ({p}ᶜ : Set IdealSphere) = {b | 0 < dist p b} := by
      ext b
      simp [eq_comm]
    rw [this]
    exact isPreconnected_setOf_lt_dist p le_rfl
  obtain ⟨a, ha⟩ := h.frontier_nonempty
  by_contra hcon
  push Not at hcon
  have hsub : ({a}ᶜ : Set IdealSphere) ⊆ U ∪ outside U := by
    rw [← h.compl_frontier]
    exact fun b hb hb' => hb (hcon a ha b hb').symm
  obtain ⟨u, hu⟩ := h.nonempty
  obtain ⟨v, hv⟩ := h.outside_nonempty
  have haU : a ∉ U ∧ a ∉ outside U := by
    have : a ∉ (frontier U)ᶜ := not_not.2 ha
    rw [h.compl_frontier] at this
    exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
  rcases (hpt a).subset_or_subset h.isOpen (isOpen_outside U) (disjoint_outside U) hsub with hs | hs
  · exact Set.disjoint_left.1 (disjoint_outside U)
      (hs (show v ≠ a from fun e => haU.2 (e ▸ hv))) hv
  · exact Set.disjoint_left.1 (disjoint_outside U) hu
      (hs (show u ≠ a from fun e => haU.1 (e ▸ hu)))

/-- For every point at infinity infinitely many walls have it in one side while the other side is
big from the centre. -/
theorem infinite_setOf_small_side (ξ : IdealSphere) :
    {U ∈ W.sides | ξ ∈ U ∧ IsBigFrom basePoint (outside U)}.Infinite := by
  intro hfin
  obtain ⟨ε, hε, hsep⟩ := W.separates
  set η : IdealSphere := ⟨-(ξ : EuclideanSpace ℝ (Fin 3)), by
    simp [mem_sphere_zero_iff_norm.1 ξ.2]⟩
  have hηξ : dist η ξ = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    show ‖-(ξ : EuclideanSpace ℝ (Fin 3)) - (ξ : EuclideanSpace ℝ (Fin 3))‖ = 2
    rw [show -(ξ : EuclideanSpace ℝ (Fin 3)) - (ξ : EuclideanSpace ℝ (Fin 3)) =
      (-2 : ℝ) • (ξ : EuclideanSpace ℝ (Fin 3)) by rw [neg_smul, two_smul]; abel, norm_smul,
      mem_sphere_zero_iff_norm.1 ξ.2]
    norm_num
  -- a positive distance of `ξ` from the walls in question
  obtain ⟨δ, hδ, hδ1, hfar⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧
      ∀ U ∈ {U ∈ W.sides | ξ ∈ U ∧ IsBigFrom basePoint (outside U)},
        ∀ c ∈ frontier U, δ < dist c ξ := by
    have hcl : IsClosed (⋃ U ∈ {U ∈ W.sides | ξ ∈ U ∧
        IsBigFrom basePoint (outside U)}, frontier U) :=
      hfin.isClosed_biUnion fun U _ => isClosed_frontier
    have hnot : ξ ∈ (⋃ U ∈ {U ∈ W.sides | ξ ∈ U ∧
        IsBigFrom basePoint (outside U)}, frontier U)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro U hU hmem
      rw [frontier, (W.isWallSide U hU.1).isOpen.interior_eq] at hmem
      exact hmem.2 hU.2.1
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl ξ hnot
    refine ⟨min (δ / 2) (1 / 4), by positivity, min_le_right _ _, fun U hU c hc => ?_⟩
    have : c ∉ ball ξ δ := fun h => hball h (mem_biUnion hU hc)
    rw [mem_ball, not_lt] at this
    linarith [min_le_left (δ / 2) (1 / 4 : ℝ)]
  -- a point far towards `ξ` gives one more such wall
  have hr : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
    exact ⟨by positivity, div_le_one_of_le₀ this (by positivity)⟩
  choose x hball hanti using fun n => exists_ray_point ξ (hr n).1
  have hlim : Tendsto (fun n => ballPoint (x n)) atTop (𝓝 (ξ : EuclideanSpace ℝ (Fin 3))) := by
    simp only [hball]
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => (1 - (1 / ((n : ℝ) + 1)) ^ 2) / (1 + (1 / ((n : ℝ) + 1)) ^ 2))
        atTop (𝓝 ((1 - 0 ^ 2) / (1 + 0 ^ 2))) :=
      ((h0.pow 2).const_sub 1).div ((h0.pow 2).const_add 1) (by norm_num)
    simpa using h1.smul_const (ξ : EuclideanSpace ℝ (Fin 3))
  obtain ⟨n, hn⟩ := (eventually_visualDist_lt hlim hδ hε).exists
  obtain ⟨U, hU, hξU, hηU, hcU⟩ := hsep (x n) ξ
  rw [hanti n η rfl] at hηU hcU
  have hside := W.isWallSide U hU
  have hclose : ∀ c ∈ frontier U, dist c ξ ≤ δ := fun c hc => by
    by_contra hlt
    exact absurd (hn η c (by rw [hηξ]; linarith) (le_of_lt (not_le.1 hlt))) (not_lt.2 (hcU c hc))
  obtain ⟨c, hc⟩ := hside.frontier_nonempty
  refine absurd (hclose c hc) (not_le.2 (hfar U ⟨hU, hξU, ?_⟩ c hc))
  have hsub : {b : IdealSphere | δ < dist ξ b} ⊆ U ∪ outside U := by
    rw [← hside.compl_frontier]
    exact fun b hb hb' => absurd (hclose b hb') (by rw [dist_comm]; exact not_le.2 hb)
  have hη' : δ < dist ξ η := by rw [dist_comm, hηξ]; linarith
  rcases (isPreconnected_setOf_lt_dist ξ hδ.le).subset_or_subset hside.isOpen
    (isOpen_outside U) (disjoint_outside U) hsub with hs | hs
  · exact absurd (hs hη') fun h => Set.disjoint_left.1 (disjoint_outside U) h hηU
  · intro a ha b hb
    have ha' : dist ξ a ≤ δ := not_lt.1 fun h' => ha (hs h')
    have hb' : dist ξ b ≤ δ := not_lt.1 fun h' => hb (hs h')
    rw [visualDist_basePoint]
    linarith [dist_triangle_left a b ξ]

end WallSystem

end SurfaceSubgroups.Walls
