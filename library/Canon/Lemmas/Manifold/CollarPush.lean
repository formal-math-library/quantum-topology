/-
Pushes of a compact manifold off its boundary along the lines of a collar.
-/
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryEquation
import Canon.Lemmas.Manifold.FollowPush
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar

/-!
# Pushes along the lines of a collar

A compact manifold with boundary is pushed off its boundary along the lines of a collar, and the
points outside the collar stay where they are.

## Main results

* `Manifold.contMDiff_shift_collarFun`: the push is smooth.
* `Manifold.exists_push_injOn_boundary`: a push with positive speed at the boundary, for which the
  ways of the boundary points are disjoint.
* `Manifold.exists_height_push`: a height function on a compact surface that grows along a push.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A small smooth push of the half line away from its end. -/
theorem exists_halfLinePush : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, 0 ≤ β t) ∧ 0 < β 0 ∧
    (∀ t, 1 / 4 ≤ t → β t = 0) ∧ (∀ t, β t ≤ 1 / 4) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun t => t + β t * s := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    (by simp)
  obtain ⟨δ, hδ, hδ4, hδC⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧ δ * C ≤ 1 / 4 := by
    refine ⟨(4 * (C + 1))⁻¹, by positivity, ?_, ?_⟩
    · rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [C.coe_nonneg])
    · rw [inv_mul_le_iff₀ (by positivity)]
      linarith
  refine ⟨fun t => δ * b t, contDiff_const.mul b.contDiff, fun t => mul_nonneg hδ.le b.nonneg, ?_,
    fun t ht => ?_, fun t => ?_, fun s hs t u htu => ?_⟩
  · show 0 < δ * b 0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)), mul_one]
    exact hδ
  · show δ * b t = 0
    rw [b.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]), mul_zero]
  · exact (mul_le_of_le_one_right hδ.le b.le_one).trans hδ4
  · have h1 := (le_abs_self _).trans (hC.dist_le_mul t u)
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 htu)] at h1
    have h2 : δ * (b t - b u) ≤ 1 / 4 * (u - t) :=
      (mul_le_mul_of_nonneg_left h1 hδ.le).trans
        ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right hδC (sub_pos.2 htu).le))
    have h3 : δ * (b t - b u) * s ≤ 1 / 4 * (u - t) := by nlinarith [hs.1, hs.2]
    have h4 : δ * (b t - b u) * s = δ * b t * s - δ * b u * s := by ring
    show t + δ * b t * s < u + δ * b u * s
    linarith

section Shift

variable {m : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  {P : Type*} [Nonempty P] {c : EuclideanHalfSpace 1 × P → W}

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W] in
/-- The push moves the points of the collar along its lines. -/
theorem shift_collarFun_apply (hci : Injective c) (β : ℝ → ℝ) (t : EuclideanHalfSpace 1)
    (q : EuclideanHalfSpace 1 × P) : shift c (collarFun c β) (t, c q) =
      c (halfLineMk (halfLineCoord q.1 + β (halfLineCoord q.1) * halfLineCoord t), q.2) := by
  rw [show c q = c (q.1, q.2) from rfl, shift_apply hci, collarFun_apply hci]

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W] in
/-- The push fixes the points outside the collar. -/
theorem shift_collarFun_of_notMem (hci : Injective c) (β : ℝ → ℝ) (t : EuclideanHalfSpace 1) {x : W}
    (hx : x ∉ range c) : shift c (collarFun c β) (t, x) = x :=
  shift_eq_self hci (collarFun_of_notMem_range hx β)

/-- The push along the lines of a collar is smooth. -/
theorem contMDiff_shift_collarFun [T2Space W] [TopologicalSpace P] [CompactSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ t, 0 ≤ β t) {R : ℝ} (hβR : ∀ t, R ≤ t → β t = 0) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ (shift c (collarFun c β)) := by
  refine contMDiff_shift hc hci (contMDiff_collarFun hc hci hβ hβR) (fun x => ?_)
    (eventually_of_mem ((isClosed_image_halfLineCoord_le hc.contMDiff.continuous
      R).isOpen_compl.mem_nhdsSet.2 fun x hx hx' => hx (image_subset_range _ _ hx')) fun x hx =>
        collarFun_of_notMem_image hci hβR hx)
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    rw [collarFun_apply hci]
    exact hβ0 _
  · exact (collarFun_of_notMem_range hx β).ge

end Shift

/-- **A push along disjoint lines.**  A compact manifold with boundary has a smooth push off the
boundary, with positive speed there, for which the ways of the boundary points are disjoint. -/
theorem exists_push_injOn_boundary {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M] :
    ∃ Ψ : EuclideanHalfSpace 1 × M → M, ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ Ψ ∧
      (∀ x, Ψ (halfLineMk 0, x) = x) ∧
      (∀ t x, 0 < halfLineCoord t → (𝓡∂ (m + 1)).IsInteriorPoint (Ψ (t, x))) ∧
      (∀ x ∈ (𝓡∂ (m + 1)).boundary M, 0 < normalSpeed (m + 1) Ψ x) ∧
      InjOn Ψ (univ ×ˢ (𝓡∂ (m + 1)).boundary M) := by
  cases isEmpty_or_nonempty ((𝓡∂ (m + 1)).boundary M) with
  | inl he =>
    refine ⟨Prod.snd, contMDiff_snd, fun _ => rfl, fun _ x _ => ?_,
      fun x hx => (he.false ⟨x, hx⟩).elim, fun p hp => (he.false ⟨p.2, hp.2⟩).elim⟩
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => he.false ⟨x, h⟩
  | inr hne =>
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.isManifold_boundary (m + 1) M
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hco, hc0, hcint⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  have hci := hco.injective
  obtain ⟨β, hβ, hβn, hβ0, hβz, -, -⟩ := exists_halfLinePush
  have hb : ∀ t x (hx : x ∈ (𝓡∂ (m + 1)).boundary M), shift c (collarFun c β) (t, x) =
      c (halfLineMk (β 0 * halfLineCoord t), ⟨x, hx⟩) := fun t x hx => by
    have h := shift_collarFun_apply hci β t (halfLineMk 0, ⟨x, hx⟩)
    rwa [hc0, halfLineCoord_mk_of_nonneg le_rfl, zero_add] at h
  refine ⟨shift c (collarFun c β), contMDiff_shift_collarFun hc hci hβ hβn hβz, fun x => ?_,
    fun t x ht => ?_, fun x hx => ?_, fun p hp q hq h => ?_⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [shift_collarFun_apply hci, halfLineCoord_mk_of_nonneg le_rfl, mul_zero, add_zero,
        halfLineMk_coord]
    · exact shift_collarFun_of_notMem hci β _ hx
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [shift_collarFun_apply hci]
      refine hcint _ _ ?_
      rw [halfLineCoord_mk_of_nonneg (add_nonneg (halfLineCoord_nonneg _)
        (mul_nonneg (hβn _) ht.le))]
      rcases (halfLineCoord_nonneg q.1).eq_or_lt with h | h
      · rw [← h, zero_add]
        exact mul_pos hβ0 ht
      · exact add_pos_of_pos_of_nonneg h (mul_nonneg (hβn _) ht.le)
    · rw [shift_collarFun_of_notMem hci β _ hx,
        ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun h => hx ⟨_, hc0 ⟨x, h⟩⟩
  · refine normalSpeed_shift_pos hc hci hx ⟨_, hc0 ⟨x, hx⟩⟩ ?_
    have h : collarFun c β (c (halfLineMk 0, ⟨x, hx⟩)) = β 0 := by
      rw [collarFun_apply hci, halfLineCoord_mk_of_nonneg le_rfl]
    rw [hc0] at h
    rwa [h]
  · obtain ⟨t, x⟩ := p
    obtain ⟨s, y⟩ := q
    rw [hb t x hp.2, hb s y hq.2] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hci h)
    have h3 := congrArg halfLineCoord h1
    rw [halfLineCoord_mk_of_nonneg (mul_nonneg hβ0.le (halfLineCoord_nonneg _)),
      halfLineCoord_mk_of_nonneg (mul_nonneg hβ0.le (halfLineCoord_nonneg _))] at h3
    exact Prod.ext (halfLine_ext (mul_left_cancel₀ hβ0.ne' h3)) (congrArg Subtype.val h2)

/-- **A height function with a push.**  A compact surface has a smooth function `w` with values in
`[0, 1]` which vanishes exactly on the boundary and has no critical point there, and maps `φ t`
which push the surface along itself off the boundary: if `φ t x = φ s y` and `s < t`, then `y` is
not lower than `x`, and no boundary point. -/
theorem exists_height_push (F : Type*) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    ∃ (w : F → ℝ) (φ : ℝ × F → F), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      (∀ x, w x = 0 ↔ x ∈ (𝓡∂ 2).boundary F) ∧
      (∀ x ∈ (𝓡∂ 2).boundary F, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) w x ≠ 0) ∧
      Continuous φ ∧ (∀ x, φ (0, x) = x) ∧ (∀ t ∈ Icc (0 : ℝ) 1, Injective fun x => φ (t, x)) ∧
      ∀ s t x y, 0 ≤ s → s < t → t ≤ 1 → φ (t, x) = φ (s, y) → w x ≤ w y ∧ w y ≠ 0 := by
  cases isEmpty_or_nonempty ((𝓡∂ 2).boundary F) with
  | inl he =>
    exact ⟨fun _ => 1, Prod.snd, contMDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩,
      fun x => ⟨fun h => absurd h one_ne_zero, fun h => (he.false ⟨x, h⟩).elim⟩,
      fun x h => (he.false ⟨x, h⟩).elim, continuous_snd, fun _ => rfl, fun _ _ => injective_id,
      fun _ _ _ _ _ _ _ _ => ⟨le_rfl, one_ne_zero⟩⟩
  | inr hne =>
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
    BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := BoundaryChart.isManifold_boundary 2 F
  have : CompactSpace ((𝓡∂ 2).boundary F) := compactSpace_boundary
  obtain ⟨η, c, hc, hci, hc0, hcint, hη, hη0, hηb, hηd, hηc⟩ := exists_boundaryEquation F
  obtain ⟨β, hβ, hβn, hβ0, hβz, hβ1, hβm⟩ := exists_halfLinePush
  obtain ⟨C, hC⟩ := (isCompact_range hη.continuous).bddAbove
  have hCpos : 0 < max C 1 := lt_max_of_lt_right one_pos
  set φ : ℝ × F → F := fun p => shift c (collarFun c β) (halfLineMk p.1, p.2) with hφ
  have hφc : ∀ t, 0 ≤ t → ∀ q, φ (t, c q) =
      c (halfLineMk (halfLineCoord q.1 + β (halfLineCoord q.1) * t), q.2) := fun t ht q => by
    have h := shift_collarFun_apply hci β (halfLineMk t) q
    rwa [halfLineCoord_mk_of_nonneg ht] at h
  have hφo : ∀ t, ∀ x ∉ range c, φ (t, x) = x := fun t x hx =>
    shift_collarFun_of_notMem hci β _ hx
  -- equal values come from one line of the collar, or from one point outside it
  have key : ∀ s t x y, 0 ≤ s → 0 ≤ t → φ (t, x) = φ (s, y) → (x = y ∧ x ∉ range c) ∨
      ∃ q q' : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F, c q = x ∧ c q' = y ∧ q.2 = q'.2 ∧
        halfLineCoord q.1 + β (halfLineCoord q.1) * t =
          halfLineCoord q'.1 + β (halfLineCoord q'.1) * s := by
    intro s t x y hs ht h
    by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hy
      rw [hφc t ht, hφc s hs] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hci h)
      refine .inr ⟨q, q', rfl, rfl, h2, ?_⟩
      have h3 := congrArg halfLineCoord h1
      rwa [halfLineCoord_mk_of_nonneg (add_nonneg (halfLineCoord_nonneg _)
        (mul_nonneg (hβn _) ht)), halfLineCoord_mk_of_nonneg (add_nonneg (halfLineCoord_nonneg _)
          (mul_nonneg (hβn _) hs))] at h3
    · obtain ⟨q, rfl⟩ := hx
      rw [hφc t ht, hφo s y hy] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨q', rfl⟩ := hy
      rw [hφc s hs, hφo t x hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rw [hφo t x hx, hφo s y hy] at h
      exact .inl ⟨h, hx⟩
  refine ⟨fun x => (max C 1)⁻¹ * η x, φ, contMDiff_const.mul hη, fun x =>
    ⟨mul_nonneg (by positivity) (hη0 x), ?_⟩, fun x => ?_, fun x hx h => ?_, ?_, fun x => ?_,
    fun t ht x y h => ?_, fun s t x y hs hst ht h => ?_⟩
  · rw [inv_mul_le_iff₀ hCpos, mul_one]
    exact (hC (mem_range_self x)).trans (le_max_left _ _)
  · rw [mul_eq_zero, or_iff_right (by positivity), hηb]
  · have h1 := const_smul_mfderiv (hη.mdifferentiableAt (x := x) (by simp)) (max C 1)⁻¹
    exact hηd x hx ((smul_eq_zero_iff_right (by positivity)).1 (h1.symm.trans h))
  · exact (contMDiff_shift_collarFun hc hci hβ hβn hβz).continuous.comp
      ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [hφc 0 le_rfl, mul_zero, add_zero, halfLineMk_coord]
    · exact hφo 0 x hx
  · obtain ⟨h, -⟩ | ⟨q, q', rfl, rfl, h1, h2⟩ := key t t x y ht.1 ht.1 h
    · exact h
    · exact congrArg c (Prod.ext (halfLine_ext ((hβm t ht).injective h2)) h1)
  · obtain ⟨rfl, hx⟩ | ⟨q, q', rfl, rfl, h1, h2⟩ := key s t x y hs (hs.trans hst.le) h
    · refine ⟨le_rfl, fun h0 => hx ?_⟩
      rw [mul_eq_zero, or_iff_right (by positivity), hηb] at h0
      exact ⟨_, hc0 ⟨x, h0⟩⟩
    · have h3 : halfLineCoord q.1 ≤ halfLineCoord q'.1 := by
        by_contra h4
        have h5 := hβm s ⟨hs, hst.le.trans ht⟩ (not_le.1 h4)
        simp only at h5
        nlinarith [hβn (halfLineCoord q.1)]
      rcases le_or_gt (halfLineCoord q'.1) (1 / 2) with h4 | h4
      · simp only [hηc q (h3.trans h4), hηc q' h4]
        refine ⟨mul_le_mul_of_nonneg_left h3 (by positivity),
          mul_ne_zero (by positivity) fun h0 => ?_⟩
        have h5 : halfLineCoord q.1 = 0 := le_antisymm (h0 ▸ h3) (halfLineCoord_nonneg _)
        rw [h0, h5, zero_add, zero_add] at h2
        exact hst.ne' (mul_left_cancel₀ hβ0.ne' h2)
      · have h5 : 1 / 4 ≤ halfLineCoord q.1 := by
          by_contra h5
          rw [hβz _ (by linarith : 1 / 4 ≤ halfLineCoord q'.1), zero_mul, add_zero] at h2
          nlinarith [hβ1 (halfLineCoord q.1), hβn (halfLineCoord q.1), hs.trans hst.le]
        rw [hβz _ h5, hβz _ (by linarith : 1 / 4 ≤ halfLineCoord q'.1), zero_mul, zero_mul,
          add_zero, add_zero] at h2
        obtain rfl : q = q' := Prod.ext (halfLine_ext h2) h1
        refine ⟨le_rfl, mul_ne_zero (by positivity) fun h0 => ?_⟩
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hcint q.1 q.2 (by linarith)) ((hηb _).1 h0)

end Manifold

end
