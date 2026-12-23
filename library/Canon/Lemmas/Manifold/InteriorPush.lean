/-
Pushing compact subsets of a manifold with boundary into its interior.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Path
import Canon.Lemmas.Manifold.ChartExtension

/-!
# Pushing compact sets into the interior of a manifold

Let `S` be a finite-dimensional Hausdorff manifold of class `C¹`, possibly with boundary, and
`x₀` an interior point of `S`.  The range of the model with corners is a closed convex set with
non-empty interior, so in a chart around a boundary point the points near it can be moved towards
a point of the interior of the range; this pushes a neighbourhood of the boundary point into the
interior of `S`, keeps interior points interior, and moves nothing far away.  Finitely many such
pushes move any given compact set into the interior.

## Main statements

* `Manifold.exists_interiorPush_fixing`: for every compact subset `K` of `S` and closed set `L` of
  interior points there is a homotopy of the identity of `S`, fixing `L`, keeping its complement
  in itself and interior points interior, that ends at a map sending `K` into the interior.
* `Manifold.exists_interiorPush`: the case of one fixed interior point.
* `Manifold.exists_path_homotopic_isInteriorPoint`: every loop at `x₀` is homotopic to a loop
  through interior points.
* `Manifold.exists_path_interior_homotopic`: two loops at `x₀` through interior points that are
  homotopic in `S` are homotopic in the interior of `S`.
-/

open scoped Manifold Topology
open Set Metric

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I 1 S]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A point of the chart domain at `b` whose chart coordinate lies in the interior of the chart
target is an interior point of the manifold. -/
theorem isInteriorPoint_extChartAt_symm {b : S} {z : E}
    (hz : z ∈ interior (extChartAt I b).target) :
    I.IsInteriorPoint ((extChartAt I b).symm z) := by
  have hzt : z ∈ (extChartAt I b).target := interior_subset hz
  have hsrc : (extChartAt I b).symm z ∈ (chartAt H b).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I b).map_target hzt
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H b) hsrc]
  have e : (chartAt H b).extend I ((extChartAt I b).symm z) = z := (extChartAt I b).right_inv hzt
  rw [e]
  exact hz

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The chart coordinate of an interior point of the chart domain at `b` lies in the interior of
the chart target. -/
theorem extChartAt_mem_interior_target {b x : S} (hx : x ∈ (extChartAt I b).source)
    (hxi : I.IsInteriorPoint x) : extChartAt I b x ∈ interior (extChartAt I b).target := by
  have hsrc : x ∈ (chartAt H b).source := by
    rwa [← extChartAt_source I]
  exact (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H b) hsrc).1 hxi

/-- The local step.  Near every point `b` there is a homotopy of the identity of `S` that fixes
the closed set `L` of interior points and brings no other point into it, keeps interior points
interior, ends at a map sending a neighbourhood of `b` into the interior, and whose end moves a
point only to put it into the interior. -/
theorem exists_localInteriorPush {L : Set S} (hL : IsClosed L) (hLi : L ⊆ I.interior S) (b : S) :
    ∃ (h : unitInterval × S → S) (W : Set S), Continuous h ∧ IsOpen W ∧ b ∈ W ∧
      (∀ x, h (0, x) = x) ∧ (∀ t, ∀ x ∈ L, h (t, x) = x) ∧ (∀ t, ∀ x ∉ L, h (t, x) ∉ L) ∧
      (∀ t x, I.IsInteriorPoint x → I.IsInteriorPoint (h (t, x))) ∧
      (∀ x ∈ W, I.IsInteriorPoint (h (1, x))) ∧
      ∀ x, h (1, x) = x ∨ I.IsInteriorPoint (h (1, x)) := by
  classical
  by_cases hb : I.IsInteriorPoint b
  · exact ⟨Prod.snd, I.interior S, continuous_snd,
      I.isOpen_interior (M := S) (n := 1) one_ne_zero, hb,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ hx => hx, fun _ _ hx => hx, fun _ hx => hx,
      fun _ => Or.inl rfl⟩
  set φ := extChartAt I b with hφ
  set c₀ : E := φ b with hc₀
  have hc₀r : c₀ ∈ range I := extChartAt_target_subset_range b (mem_extChartAt_target b)
  -- a radius for which the part of the ball in the range lies in the chart and off `L`
  obtain ⟨R₁, hR₁, hR₁t⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) b)
  obtain ⟨R₂, hR₂, hR₂L⟩ : ∃ R₂ : ℝ, 0 < R₂ ∧ ∀ y ∈ ball c₀ R₂ ∩ range I, φ.symm y ∉ L := by
    have hmem : φ.symm ⁻¹' Lᶜ ∈ 𝓝[range I] c₀ := by
      refine ((continuousAt_extChartAt_symm b).continuousWithinAt).preimage_mem_nhdsWithin ?_
      rw [show (extChartAt I b).symm c₀ = b from extChartAt_to_inv b]
      exact hL.isOpen_compl.mem_nhds fun h => hb (hLi h)
    obtain ⟨R₂, hR₂, h⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    exact ⟨R₂, hR₂, fun y hy => h hy⟩
  obtain ⟨R, hR, hRR₁, hRR₂⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ R₁ ∧ R ≤ R₂ :=
    ⟨min R₁ R₂, lt_min hR₁ hR₂, min_le_left _ _, min_le_right _ _⟩
  have hR2 : 0 < R / 2 := by positivity
  -- a point of the interior of the range near `c₀`
  obtain ⟨c, hci, hcd⟩ : ∃ c ∈ interior (range I), dist c₀ c < R / 2 :=
    Metric.mem_closure_iff.1 (I.range_subset_closure_interior hc₀r) (R / 2) hR2
  have hcr : c ∈ range I := interior_subset hci
  have hcK : c ∈ closedBall c₀ (R / 2) := by
    rw [mem_closedBall, dist_comm]
    exact hcd.le
  set K : Set E := closedBall c₀ (R / 2) with hKdef
  have hKsub : K ∩ range I ⊆ φ.target := fun y hy =>
    hR₁t ⟨lt_of_le_of_lt (mem_closedBall.1 hy.1) (by linarith), hy.2⟩
  have hconv : Convex ℝ (K ∩ range I) := (convex_closedBall c₀ (R / 2)).inter I.convex_range
  -- the open set of interior points of the range in the ball of radius `R`
  have hOt : interior (range I) ∩ ball c₀ R ⊆ φ.target := fun y hy =>
    hR₁t ⟨ball_subset_ball hRR₁ hy.2, interior_subset hy.1⟩
  have hOint : interior (range I) ∩ K ⊆ interior φ.target := fun y hy =>
    interior_maximal hOt (isOpen_interior.inter isOpen_ball)
      ⟨hy.1, closedBall_subset_ball (by linarith) hy.2⟩
  -- the bump function and the push in the model space
  set ρ : E → ℝ := fun y => max 0 (1 - dist y c₀ / (R / 2)) with hρdef
  have hρc : Continuous ρ :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const _))
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => le_max_left _ _
  have hρ1 : ∀ y, ρ y ≤ 1 := fun y =>
    max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hR2.le))
  have hρK : ∀ y, y ∉ K → ρ y = 0 := by
    intro y hy
    have h1 : R / 2 < dist y c₀ := by
      rw [hKdef, mem_closedBall, not_le] at hy
      exact hy
    have h2 : 1 < dist y c₀ / (R / 2) := (one_lt_div hR2).2 h1
    exact max_eq_left (by linarith)
  have hρpos : ∀ y, y ∈ ball c₀ (R / 2) → 0 < ρ y := by
    intro y hy
    have h2 : dist y c₀ / (R / 2) < 1 := (div_lt_one hR2).2 (mem_ball.1 hy)
    exact lt_max_of_lt_right (by linarith)
  set g : ℝ → E → E := fun t y => y + (t * ρ y) • (c - y) with hgdef
  have hgc : Continuous fun p : ℝ × E => g p.1 p.2 :=
    continuous_snd.add (((continuous_fst.mul (hρc.comp continuous_snd))).smul
      (continuous_const.sub continuous_snd))
  have hgid : ∀ t y, y ∉ K → g t y = y := by
    intro t y hy
    simp only [hgdef, hρK y hy, mul_zero, zero_smul, add_zero]
  have hmem01 : ∀ (t : unitInterval) (y : E), (t : ℝ) * ρ y ∈ Icc (0 : ℝ) 1 := fun t y =>
    ⟨mul_nonneg t.2.1 (hρ0 y), mul_le_one₀ t.2.2 (hρ0 y) (hρ1 y)⟩
  have hgmap : ∀ (t : unitInterval) (y : E), y ∈ K ∩ range I → g t y ∈ K ∩ range I := by
    intro t y hy
    have e : g t y = (1 - (t : ℝ) * ρ y) • y + ((t : ℝ) * ρ y) • c := by
      simp only [hgdef]
      module
    rw [e]
    exact hconv hy ⟨hcK, hcr⟩ (sub_nonneg.2 (hmem01 t y).2) (hmem01 t y).1 (by ring)
  have hgt : ∀ (t : unitInterval) (y : E), y ∈ φ.target → g t y ∈ φ.target := by
    intro t y hy
    by_cases hyK : y ∈ K
    · exact hKsub (hgmap t y ⟨hyK, extChartAt_target_subset_range b hy⟩)
    · rw [hgid t y hyK]
      exact hy
  -- moving a point of the range in the ball a positive amount puts it into the interior
  have hkey : ∀ (t : unitInterval) (y : E), y ∈ K ∩ range I → 0 < (t : ℝ) * ρ y →
      I.IsInteriorPoint (φ.symm (g t y)) := by
    intro t y hy hpos
    apply isInteriorPoint_extChartAt_symm
    apply hOint
    exact ⟨I.convex_range.add_smul_sub_mem_interior hy.2 hci ⟨hpos, (hmem01 t y).2⟩,
      (hgmap t y hy).1⟩
  -- the homotopy
  set h : unitInterval × S → S := fun p => chartExtend I b K (g p.1) p.2 with hhdef
  have hh_src : ∀ (t : unitInterval) (x : S), x ∈ φ.source → h (t, x) = φ.symm (g t (φ x)) :=
    fun t x hx => chartExtend_of_mem_source (hgid t) hx
  have hCcl : IsClosed (φ.symm '' (K ∩ range I)) :=
    (((isCompact_closedBall c₀ (R / 2)).inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm b).mono hKsub)).isClosed
  have hh_off : ∀ (t : unitInterval) (x : S), x ∉ φ.symm '' (K ∩ range I) → h (t, x) = x := by
    intro t x hx
    simp only [hhdef, chartExtend]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hx ⟨φ x, ⟨h2, extChartAt_target_subset_range b (φ.map_source h1)⟩, φ.left_inv h1⟩
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hx : p.2 ∈ φ.source
    · have hopen : IsOpen ((univ : Set unitInterval) ×ˢ φ.source) :=
        isOpen_univ.prod (isOpen_extChartAt_source b)
      have hmem : (univ : Set unitInterval) ×ˢ φ.source ∈ 𝓝 p := hopen.mem_nhds ⟨mem_univ _, hx⟩
      have h1 : ContinuousOn (fun q : unitInterval × S => ((q.1 : ℝ), φ q.2))
          (univ ×ˢ φ.source) :=
        (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          ((continuousOn_extChartAt b).comp continuous_snd.continuousOn fun q hq => hq.2)
      have h2 : ContinuousOn (fun q : unitInterval × S => g q.1 (φ q.2)) (univ ×ˢ φ.source) :=
        hgc.comp_continuousOn h1
      have h3 : ContinuousOn (fun q : unitInterval × S => φ.symm (g q.1 (φ q.2)))
          (univ ×ˢ φ.source) :=
        (continuousOn_extChartAt_symm b).comp h2 fun q hq => hgt q.1 _ (φ.map_source hq.2)
      refine (h3.continuousAt hmem).congr ?_
      filter_upwards [hmem] with q hq
      exact (hh_src q.1 q.2 hq.2).symm
    · have hx' : p.2 ∉ φ.symm '' (K ∩ range I) := by
        rintro ⟨y, hy, hyx⟩
        exact hx (hyx ▸ φ.map_target (hKsub hy))
      have hopen : IsOpen ((univ : Set unitInterval) ×ˢ (φ.symm '' (K ∩ range I))ᶜ) :=
        isOpen_univ.prod hCcl.isOpen_compl
      have hmem : (univ : Set unitInterval) ×ˢ (φ.symm '' (K ∩ range I))ᶜ ∈ 𝓝 p :=
        hopen.mem_nhds ⟨mem_univ _, hx'⟩
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [hmem] with q hq
      exact (hh_off q.1 q.2 hq.2).symm
  -- a point is either fixed by a stage or its coordinate lies in the ball and in the range
  have hcases : ∀ (t : unitInterval) (x : S), h (t, x) = x ∨
      (x ∈ φ.source ∧ φ x ∈ K ∩ range I ∧ h (t, x) = φ.symm (g t (φ x))) := by
    intro t x
    by_cases hx : x ∈ φ.symm '' (K ∩ range I)
    · obtain ⟨y, hy, rfl⟩ := hx
      have hs : φ.symm y ∈ φ.source := φ.map_target (hKsub hy)
      refine Or.inr ⟨hs, ?_, hh_src t _ hs⟩
      rw [φ.right_inv (hKsub hy)]
      exact hy
    · exact Or.inl (hh_off t x hx)
  refine ⟨h, φ.source ∩ φ ⁻¹' ball c₀ (R / 2), hcont, isOpen_extChartAt_preimage' b isOpen_ball,
    ⟨mem_extChartAt_source b, mem_ball_self hR2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases hcases 0 x with h0 | ⟨hs, -, h0⟩
    · exact h0
    · rw [h0]
      simp only [hgdef, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
      exact φ.left_inv hs
  · intro t x hx
    rcases hcases t x with h0 | ⟨hs, hK, -⟩
    · exact h0
    · exact absurd ((φ.left_inv hs).symm ▸ hx : φ.symm (φ x) ∈ L)
        (hR₂L _ ⟨closedBall_subset_ball (by linarith) hK.1, hK.2⟩)
  · intro t x hx
    rcases hcases t x with h0 | ⟨hs, hK, h0⟩
    · rwa [h0]
    · rw [h0]
      exact hR₂L _ ⟨closedBall_subset_ball (by linarith) (hgmap t _ hK).1, (hgmap t _ hK).2⟩
  · intro t x hxi
    rcases hcases t x with h0 | ⟨hs, hK, h0⟩
    · rw [h0]
      exact hxi
    · rw [h0]
      rcases (hmem01 t (φ x)).1.eq_or_lt with h1 | h1
      · have e : g t (φ x) = φ x := by
          simp only [hgdef, ← h1, zero_smul, add_zero]
        rw [e, φ.left_inv hs]
        exact hxi
      · exact hkey t (φ x) hK h1
  · rintro x ⟨hs, hxb⟩
    have hK : φ x ∈ K ∩ range I :=
      ⟨ball_subset_closedBall hxb, extChartAt_target_subset_range b (φ.map_source hs)⟩
    rw [hh_src 1 x hs]
    apply hkey 1 (φ x) hK
    rw [Set.Icc.coe_one, one_mul]
    exact hρpos _ hxb
  · intro x
    rcases hcases 1 x with h0 | ⟨hs, hK, h0⟩
    · exact Or.inl h0
    · rcases (hmem01 1 (φ x)).1.eq_or_lt with h1 | h1
      · left
        have e : g (1 : unitInterval) (φ x) = φ x := by
          simp only [hgdef, ← h1, zero_smul, add_zero]
        rw [h0, e, φ.left_inv hs]
      · right
        rw [h0]
        exact hkey 1 (φ x) hK h1

/-- **Pushing a compact set into the interior, fixing a closed set of interior points.**  Let
`L` be a closed set of interior points of a finite-dimensional Hausdorff manifold `S` and `K` a
compact subset of `S`.  Then there is a homotopy of the identity of `S` that fixes `L`, keeps the
complement of `L` in itself and interior points interior, and ends at a map sending `K` into the
interior of `S`. -/
theorem exists_interiorPush_fixing {L : Set S} (hL : IsClosed L) (hLi : L ⊆ I.interior S)
    {K : Set S} (hK : IsCompact K) :
    ∃ h : unitInterval × S → S, Continuous h ∧ (∀ x, h (0, x) = x) ∧
      (∀ t, ∀ x ∈ L, h (t, x) = x) ∧ (∀ t, ∀ x ∉ L, h (t, x) ∉ L) ∧
      (∀ t x, I.IsInteriorPoint x → I.IsInteriorPoint (h (t, x))) ∧
      ∀ x ∈ K, I.IsInteriorPoint (h (1, x)) := by
  classical
  choose h W hc hWo hbW h0 hx hoff hint hW hor using
    fun b : S => exists_localInteriorPush (I := I) hL hLi b
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover W fun b _ => (hWo b).mem_nhds (hbW b)
  have key : ∀ T : Finset S, ∃ k : unitInterval × S → S, Continuous k ∧ (∀ x, k (0, x) = x) ∧
      (∀ t, ∀ x ∈ L, k (t, x) = x) ∧ (∀ t, ∀ x ∉ L, k (t, x) ∉ L) ∧
      (∀ t x, I.IsInteriorPoint x → I.IsInteriorPoint (k (t, x))) ∧
      (∀ x ∈ ⋃ b ∈ T, W b, I.IsInteriorPoint (k (1, x))) ∧
      ∀ x, k (1, x) = x ∨ I.IsInteriorPoint (k (1, x)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨Prod.snd, continuous_snd, fun _ => rfl, fun _ _ _ => rfl, fun _ _ hx => hx,
        fun _ _ hx => hx, fun x hx => by simp at hx, fun _ => Or.inl rfl⟩
    | insert b T _ ih =>
      obtain ⟨k, hkc, hk0, hkx, hkoff, hkint, hkW, hkor⟩ := ih
      refine ⟨fun p => h b (p.1, k p), (hc b).comp (continuous_fst.prodMk hkc), ?_, ?_,
        fun t x hxL => hoff b t _ (hkoff t x hxL), ?_, ?_, ?_⟩
      · intro x
        change h b (0, k (0, x)) = x
        rw [hk0, h0]
      · intro t x hxL
        change h b (t, k (t, x)) = x
        rw [hkx t x hxL, hx b t x hxL]
      · intro t x hxi
        exact hint b t _ (hkint t x hxi)
      · intro x hxW
        change I.IsInteriorPoint (h b (1, k (1, x)))
        rcases hkor x with e | hi
        · rw [e]
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hxW
          rcases hxW with hxb | hxT
          · exact hW b x hxb
          · have := hkW x hxT
            rw [e] at this
            exact hint b 1 x this
        · exact hint b 1 _ hi
      · intro x
        change h b (1, k (1, x)) = x ∨ I.IsInteriorPoint (h b (1, k (1, x)))
        rcases hkor x with e | hi
        · rw [e]
          exact hor b x
        · exact Or.inr (hint b 1 _ hi)
  obtain ⟨k, hkc, hk0, hkx, hkoff, hkint, hkW, -⟩ := key T
  exact ⟨k, hkc, hk0, hkx, hkoff, hkint, fun x hxK => hkW x (hT hxK)⟩

/-- **Pushing a compact set into the interior.**  Let `x₀` be an interior point of a
finite-dimensional Hausdorff manifold `S` and `K` a compact subset of `S`.  Then there is a
homotopy of the identity of `S` that fixes `x₀`, keeps interior points interior, and ends at a
map sending `K` into the interior of `S`. -/
theorem exists_interiorPush {x₀ : S} (hx₀ : I.IsInteriorPoint x₀) {K : Set S}
    (hK : IsCompact K) :
    ∃ h : unitInterval × S → S, Continuous h ∧ (∀ x, h (0, x) = x) ∧ (∀ t, h (t, x₀) = x₀) ∧
      (∀ t x, I.IsInteriorPoint x → I.IsInteriorPoint (h (t, x))) ∧
      ∀ x ∈ K, I.IsInteriorPoint (h (1, x)) := by
  obtain ⟨h, hc, h0, hx, -, hint, hK'⟩ := exists_interiorPush_fixing (I := I)
    (isClosed_singleton (x := x₀)) (singleton_subset_iff.2 hx₀) hK
  exact ⟨h, hc, h0, fun t => hx t x₀ rfl, hint, hK'⟩

/-- Every loop at an interior point of a manifold with boundary is homotopic to a loop through
interior points. -/
theorem exists_path_homotopic_isInteriorPoint {x₀ : S} (hx₀ : I.IsInteriorPoint x₀)
    (q : Path x₀ x₀) :
    ∃ q' : Path x₀ x₀, q'.Homotopic q ∧ ∀ t, I.IsInteriorPoint (q' t) := by
  obtain ⟨h, hc, h0, hx, -, hK⟩ :=
    exists_interiorPush (I := I) hx₀ (isCompact_range q.continuous)
  let q' : Path x₀ x₀ :=
    { toFun := fun t => h (1, q t)
      continuous_toFun := hc.comp (continuous_const.prodMk q.continuous)
      source' := by rw [q.source, hx]
      target' := by rw [q.target, hx] }
  refine ⟨q', ⟨Path.Homotopy.symm ?_⟩, fun t => hK _ (mem_range_self t)⟩
  exact
    { toFun := fun p => h (p.1, q p.2)
      continuous_toFun := hc.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
      map_zero_left := fun s => h0 (q s)
      map_one_left := fun s => rfl
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · change h (t, q 0) = q 0
          rw [q.source, hx]
        · change h (t, q 1) = q 1
          rw [q.target, hx] }

/-- Two loops at an interior point `x₀` that run through interior points and are homotopic in
the manifold are homotopic in its interior: they are the images of homotopic loops of the
interior. -/
theorem exists_path_interior_homotopic {x₀ : S} (hx₀ : I.IsInteriorPoint x₀) {p p' : Path x₀ x₀}
    (hp : ∀ t, I.IsInteriorPoint (p t)) (hp' : ∀ t, I.IsInteriorPoint (p' t))
    (hpp' : p.Homotopic p') :
    ∃ P P' : Path (⟨x₀, hx₀⟩ : I.interior S) ⟨x₀, hx₀⟩,
      (∀ t, (P t : S) = p t) ∧ (∀ t, (P' t : S) = p' t) ∧ P.Homotopic P' := by
  obtain ⟨G⟩ := hpp'
  obtain ⟨h, hc, h0, hx, hint, hK⟩ :=
    exists_interiorPush (I := I) hx₀ (isCompact_range G.continuous)
  have hG0 : ∀ s, G (0, s) = p s := fun s => G.apply_zero s
  have hG1 : ∀ s, G (1, s) = p' s := fun s => G.apply_one s
  -- the loops and their pushed copies, as loops of the interior
  have mk : ∀ (r : Path x₀ x₀) (hr : ∀ t, I.IsInteriorPoint (r t)),
      ∃ R : Path (⟨x₀, hx₀⟩ : I.interior S) ⟨x₀, hx₀⟩, ∀ t, (R t : S) = r t := fun r hr =>
    ⟨{ toFun := fun t => ⟨r t, hr t⟩
       continuous_toFun := r.continuous.subtype_mk _
       source' := Subtype.ext r.source
       target' := Subtype.ext r.target }, fun _ => rfl⟩
  have push : ∀ (r : Path x₀ x₀) (hr : ∀ t, I.IsInteriorPoint (r t))
      (R : Path (⟨x₀, hx₀⟩ : I.interior S) ⟨x₀, hx₀⟩), (∀ t, (R t : S) = r t) →
      ∃ R₁ : Path (⟨x₀, hx₀⟩ : I.interior S) ⟨x₀, hx₀⟩, (∀ t, (R₁ t : S) = h (1, r t)) ∧
        R.Homotopic R₁ := by
    intro r hr R hR
    let R₁ : Path (⟨x₀, hx₀⟩ : I.interior S) ⟨x₀, hx₀⟩ :=
      { toFun := fun t => ⟨h (1, r t), hint 1 _ (hr t)⟩
        continuous_toFun := (hc.comp (continuous_const.prodMk r.continuous)).subtype_mk _
        source' := Subtype.ext (show h (1, r 0) = x₀ by rw [r.source, hx])
        target' := Subtype.ext (show h (1, r 1) = x₀ by rw [r.target, hx]) }
    refine ⟨R₁, fun _ => rfl, ⟨?_⟩⟩
    exact
      { toFun := fun q => ⟨h (q.1, r q.2), hint q.1 _ (hr q.2)⟩
        continuous_toFun :=
          (hc.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd))).subtype_mk _
        map_zero_left := fun s => Subtype.ext (show h (0, r s) = (R s : S) by rw [h0, hR])
        map_one_left := fun s => rfl
        prop' := fun t s hs => by
          apply Subtype.ext
          rcases hs with rfl | rfl
          · change h (t, r 0) = (R 0 : S)
            rw [r.source, hx, hR, r.source]
          · change h (t, r 1) = (R 1 : S)
            rw [r.target, hx, hR, r.target] }
  obtain ⟨P, hP⟩ := mk p hp
  obtain ⟨P', hP'⟩ := mk p' hp'
  obtain ⟨P₁, hP₁, hPP₁⟩ := push p hp P hP
  obtain ⟨P₁', hP₁', hPP₁'⟩ := push p' hp' P' hP'
  refine ⟨P, P', hP, hP', hPP₁.trans (Path.Homotopic.trans ⟨?_⟩ hPP₁'.symm)⟩
  exact
    { toFun := fun q => ⟨h (1, G q), hK _ (mem_range_self q)⟩
      continuous_toFun := (hc.comp (continuous_const.prodMk G.continuous)).subtype_mk _
      map_zero_left := fun s =>
        Subtype.ext (show h (1, G (0, s)) = (P₁ s : S) by rw [hP₁, hG0])
      map_one_left := fun s =>
        Subtype.ext (show h (1, G (1, s)) = (P₁' s : S) by rw [hP₁', hG1])
      prop' := fun t s hs => by
        apply Subtype.ext
        rcases hs with rfl | rfl
        · change h (1, G (t, 0)) = (P₁ 0 : S)
          rw [G.source, hx, hP₁, p.source, hx]
        · change h (1, G (t, 1)) = (P₁ 1 : S)
          rw [G.target, hx, hP₁, p.target, hx] }

end Manifold
