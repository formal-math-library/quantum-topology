import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorChain
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.PlaneClass
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryDegree
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere

/-!
# The boundary curve of a surface is null-homologous

A compact connected oriented surface has a chain with the local classes away from a neighbourhood
of its boundary. Shears in the boundary charts push the boundary of the chain into the boundary
curve, where it is some multiple `k` of the fundamental class. A shear the other way leaves free
a point near the boundary, so the local class there is `k` times another; hence `k = ± 1`.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.SurfaceBoundary

variable {F : Type} [TopologicalSpace F] [ChartedSpace HalfPlane F]

/-- The height to which the shear of amount `s` and radius `r` about `(a, 0)` sends a point. -/
def shearHeight (a r s : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (p.2 + s * max (r - dist p (a, 0)) 0) 0

theorem continuous_shearHeight (a r : ℝ) :
    Continuous fun x : (ℝ × ℝ) × ℝ ↦ shearHeight a r x.2 x.1 := by
  unfold shearHeight
  fun_prop

theorem shearHeight_of_le {a r s : ℝ} {p : ℝ × ℝ} (hp : 0 ≤ p.2) (h : r ≤ dist p (a, 0)) :
    shearHeight a r s p = p.2 := by
  simp [shearHeight, h, hp]

theorem shearHeight_snd_zero {a r s : ℝ} {p : ℝ × ℝ} (hp : p.2 = 0) (hs : s ≤ 0) :
    shearHeight a r s p = 0 := by
  simp only [shearHeight, hp, zero_add, max_eq_right_iff]
  exact mul_nonpos_of_nonpos_of_nonneg hs (le_max_right _ _)

theorem dist_shearHeight_lt {a r s : ℝ} {p : ℝ × ℝ} (hr : 0 < r) (hs : |s| ≤ 1) (hp : 0 ≤ p.2)
    (h : dist p (a, 0) < 2 * r) : dist (p.1, shearHeight a r s p) (a, 0) < 2 * r := by
  rcases le_or_gt r (dist p (a, 0)) with h' | h'
  · rw [shearHeight_of_le hp h']; exact h
  rw [Prod.dist_eq] at h' ⊢
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h'
  refine max_lt (h1.trans (by linarith)) ?_
  simp only [Real.dist_eq, sub_zero] at h2 ⊢
  rw [abs_of_nonneg hp] at h2
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_lt ?_ (by linarith)
  have h3 : max (r - dist p (a, 0)) 0 ≤ r :=
    max_le (by linarith [dist_nonneg (x := p) (y := (a, 0))]) hr.le
  nlinarith [abs_le.1 hs, le_max_right (r - dist p (a, 0)) 0]

/-- Radius `r` is good at the boundary point `(a, 0)` of the chart at `x`. -/
def HasRoom (x : F) (a r : ℝ) : Prop :=
  0 < r ∧ ∀ p : ℝ × ℝ, 0 ≤ p.2 → dist p (a, 0) < 3 * r → p ∈ target x

/-- The points with coordinates closer than `t` to `(a, 0)` in the chart at `x`. -/
def chartBall (x : F) (a t : ℝ) : Set F :=
  (chartAt HalfPlane x).source ∩ coord x ⁻¹' Metric.ball (a, 0) t

open Classical in
/-- The shear of amount `s` at a boundary point of the chart at `x`. -/
def shear (x : F) (a r s : ℝ) (z : F) : F :=
  if z ∈ chartBall x a (2 * r) then param x ((coord x z).1, shearHeight a r s (coord x z)) else z

variable {x : F} {a r s : ℝ}

theorem shear_mem_target (h : HasRoom x a r) (hs : |s| ≤ 1) {z : F}
    (hz : z ∈ chartBall x a (2 * r)) :
    ((coord x z).1, shearHeight a r s (coord x z)) ∈ target x := by
  refine h.2 _ (le_max_right _ _) ?_
  have := dist_shearHeight_lt h.1 hs (snd_nonneg (coord_mem_target hz.1)) hz.2
  linarith [h.1]

theorem shear_of_notMem {z : F} (hz : z ∉ chartBall x a r) :
    shear x a r s z = z := by
  by_cases hz2 : z ∈ chartBall x a (2 * r)
  · rw [shear, if_pos hz2, shearHeight_of_le (snd_nonneg (coord_mem_target hz2.1))
      (not_lt.1 fun h' ↦ hz ⟨hz2.1, h'⟩)]
    exact param_coord hz2.1
  · rw [shear, if_neg hz2]

variable [T2Space F]

theorem continuous_shear (h : HasRoom x a r) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ1 : ∀ t, |σ t| ≤ 1) : Continuous fun p : F × ℝ ↦ shear x a r (σ p.2) p.1 := by
  let K : Set F := param x '' ({p : ℝ × ℝ | 0 ≤ p.2} ∩ Metric.closedBall (a, 0) r)
  have hsub : {p : ℝ × ℝ | 0 ≤ p.2} ∩ Metric.closedBall (a, 0) r ⊆ target x := fun p hp ↦
    h.2 p hp.1 (lt_of_le_of_lt (Metric.mem_closedBall.1 hp.2) (by linarith [h.1]))
  have hK : IsClosed K :=
    (((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_snd)
      ).image_of_continuousOn ((continuousOn_param x).mono hsub)).isClosed
  have hKB : K ⊆ chartBall x a (2 * r) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨param_mem_source (hsub hp), ?_⟩
    show coord x (param x p) ∈ Metric.ball _ _
    rw [coord_param (hsub hp)]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hp.2) (by linarith [h.1])
  have hBK : chartBall x a r ⊆ K := fun z hz ↦
    ⟨coord x z, ⟨snd_nonneg (coord_mem_target hz.1),
    Metric.mem_closedBall.2 (Metric.mem_ball.1 hz.2).le⟩, param_coord hz.1⟩
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p.1 ∈ K
  · have hO : IsOpen ((chartBall x a (2 * r)) ×ˢ (univ : Set ℝ)) :=
      (isOpen_source_inter_coord x Metric.isOpen_ball).prod isOpen_univ
    refine (ContinuousOn.congr (f := fun q : F × ℝ ↦
      param x ((coord x q.1).1, shearHeight a r (σ q.2) (coord x q.1))) ?_ fun q hq ↦ if_pos hq.1
      ).continuousAt (hO.mem_nhds ⟨hKB hp, mem_univ _⟩)
    have hc : ContinuousOn (fun q : F × ℝ ↦ coord x q.1) (chartBall x a (2 * r) ×ˢ univ) :=
      (continuousOn_coord x).comp continuous_fst.continuousOn fun q hq ↦ hq.1.1
    exact (continuousOn_param x).comp (hc.fst.prodMk ((continuous_shearHeight a r).comp_continuousOn
      (hc.prodMk (hσ.comp continuous_snd).continuousOn))) fun q hq ↦
        shear_mem_target h (hσ1 _) hq.1
  · refine continuousAt_fst.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_fst).mem_nhds hp] with q hq
    exact (shear_of_notMem fun hq' ↦ hq (hBK hq')).symm

/-- The shear with amount moving with time. -/
def shearHomotopy (h : HasRoom x a r) (σ : ℝ → ℝ) (hσ : Continuous σ) (hσ1 : ∀ t, |σ t| ≤ 1) :
    C(F × ℝ, F) :=
  ⟨fun p ↦ shear x a r (σ p.2) p.1, continuous_shear h hσ hσ1⟩

omit [T2Space F] in
theorem shear_zero (z : F) : shear x a r 0 z = z := by
  by_cases hz : z ∈ chartBall x a (2 * r)
  · rw [shear, if_pos hz]
    have := snd_nonneg (coord_mem_target hz.1)
    rw [show shearHeight a r 0 (coord x z) = (coord x z).2 by simp [shearHeight, this]]
    exact param_coord hz.1
  · rw [shear, if_neg hz]

omit [T2Space F] in
/-- A positive shear leaves a point near the boundary free. -/
theorem shear_one_ne (h : HasRoom x a r) (z : F) :
    shear x a r 1 z ≠ param x (a, r / 2) := by
  have hr : 0 ≤ r / 2 := by linarith [h.1]
  have hd : dist ((a, r / 2) : ℝ × ℝ) (a, 0) = r / 2 := by
    simp [Prod.dist_eq, abs_of_pos h.1, hr]
  have hq : (a, r / 2) ∈ target x := h.2 _ hr (by rw [hd]; linarith [h.1])
  intro he
  by_cases hz : z ∈ chartBall x a (2 * r)
  · rw [shear, if_pos hz] at he
    have he' := congrArg (coord x) he
    rw [coord_param (shear_mem_target h (by simp) hz), coord_param hq, Prod.mk.injEq] at he'
    obtain ⟨h1, h2⟩ := he'
    have hp := snd_nonneg (coord_mem_target hz.1)
    set p := coord x z
    have hdp : dist p (a, 0) = p.2 := by
      simp [Prod.dist_eq, h1, abs_of_nonneg hp, hp]
    rw [shearHeight, hdp] at h2
    rcases le_or_gt r p.2 with h3 | h3
    · rw [max_eq_right (sub_nonpos.2 h3)] at h2
      simp [hp] at h2
      linarith [h.1]
    · rw [max_eq_left (sub_nonneg.2 h3.le)] at h2
      simp [h.1.le] at h2
      linarith [h.1]
  · rw [shear, if_neg hz] at he
    refine hz ⟨he ▸ param_mem_source hq, ?_⟩
    show coord x z ∈ Metric.ball _ _
    rw [he, coord_param hq, Metric.mem_ball, hd]
    linarith [h.1]

variable [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F]

omit [T2Space F] in
/-- Every boundary point is the centre of a chart half-disc with room. -/
theorem exists_hasRoom {z : F} (hz : z ∈ ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F) :
    ∃ a r, HasRoom z a r ∧ z ∈ chartBall z a (r / 2) := by
  have hs := mem_chart_source HalfPlane z
  have h0 := (mem_boundary_iff hs).1 hz
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhdsWithin_iff.1
    (target_mem_nhdsWithin (coord_mem_target hs))
  have he : coord z z = ((coord z z).1, 0) := Prod.ext rfl h0
  refine ⟨(coord z z).1, ε / 3, ⟨by linarith, fun p hp hpd ↦ hB ⟨?_, hp⟩⟩, hs, ?_⟩
  · rw [Metric.mem_ball, he]
    linarith
  · show coord z z ∈ Metric.ball _ _
    rw [← he]
    exact Metric.mem_ball_self (by linarith)

/-- The time cut off to the unit interval. -/
def cutTime (t : ℝ) : ℝ :=
  max (min t 1) 0

omit [TopologicalSpace F] [ChartedSpace HalfPlane F] [T2Space F] in
theorem abs_cutTime_le (t : ℝ) : |cutTime t| ≤ 1 := by
  rw [cutTime, abs_of_nonneg (le_max_right _ _)]
  exact max_le (min_le_right _ _) zero_le_one

/-- Finitely many shears push a neighbourhood of the boundary into it, keeping its points
fixed. -/
theorem exists_collapse [CompactSpace F] :
    ∃ (H : C(F × ℝ, F)) (W : Set F), (∀ z, H (z, 0) = z) ∧
      (∀ t z, z ∈ ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F → H (z, t) = z) ∧
      IsOpen W ∧ ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F ⊆ W ∧
      ∀ z ∈ W, H (z, 1) ∈ ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F := by
  classical
  have hx : ∀ z ∈ ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F,
      ∃ a r, HasRoom z a r ∧ z ∈ chartBall z a (r / 2) := fun z hz ↦ exists_hasRoom hz
  choose! a r hr hm using hx
  let B := ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F
  let U : F → Set F := fun z ↦ chartBall z (a z) (r z / 2)
  have hBc : IsCompact B :=
    (((𝓡 1).prod (𝓡∂ 1)).isClosed_boundary (M := F) (n := ∞) (by simp)).isCompact
  obtain ⟨t, htB, ht⟩ := hBc.elim_nhds_subcover U fun z hz ↦
    (isOpen_source_inter_coord z Metric.isOpen_ball).mem_nhds (hm z hz)
  suffices ∀ l : List F, (∀ y ∈ l, y ∈ B) → ∃ (H : C(F × ℝ, F)) (W : Set F),
      (∀ z, H (z, 0) = z) ∧ (∀ t z, z ∈ B → H (z, t) = z) ∧ IsOpen W ∧
        (∀ z ∈ B, ∀ y ∈ l, z ∈ U y → z ∈ W) ∧ ∀ z ∈ W, H (z, 1) ∈ B by
    obtain ⟨H, W, h0, hB, hW, hWc, h1⟩ := this t.toList fun y hy ↦ htB y (Finset.mem_toList.1 hy)
    refine ⟨H, W, h0, hB, hW, fun z hz ↦ ?_, h1⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
    exact hWc z hz y (Finset.mem_toList.2 hy) hzy
  intro l
  induction l with
  | nil =>
    exact fun _ ↦ ⟨⟨Prod.fst, continuous_fst⟩, ∅, fun _ ↦ rfl, fun _ _ _ ↦ rfl, isOpen_empty,
      by simp, by simp⟩
  | cons y l ih =>
    intro hl
    obtain ⟨hy, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨H, W, h0, hB, hW, hWc, h1⟩ := ih hl
    have hσ : Continuous fun t ↦ -cutTime t := by unfold cutTime; fun_prop
    let D := shearHomotopy (hr y hy) (fun t ↦ -cutTime t) hσ fun t ↦ by
      rw [abs_neg]; exact abs_cutTime_le t
    have hD : ∀ t z, z ∈ B → D (z, t) = z := fun t z hz ↦ by
      show shear y (a y) (r y) (-cutTime t) z = z
      by_cases hzb : z ∈ chartBall y (a y) (2 * r y)
      · have h0' := (mem_boundary_iff hzb.1).1 hz
        have hs : -cutTime t ≤ 0 := neg_nonpos.2 (le_max_right _ _)
        rw [shear, if_pos hzb, shearHeight_snd_zero h0' hs, ← h0']
        exact param_coord hzb.1
      · rw [shear, if_neg hzb]
    have hD1 : ∀ z ∈ U y, D (z, 1) ∈ B := fun z hz ↦ by
      show shear y (a y) (r y) (-cutTime 1) z ∈ B
      have hd : dist (coord y z) (a y, 0) < r y / 2 := hz.2
      have hry := (hr y hy).1
      have hz2 : z ∈ chartBall y (a y) (2 * r y) := ⟨hz.1, Metric.mem_ball.2 (by linarith)⟩
      have hp := snd_nonneg (coord_mem_target hz.1)
      have hc : (-cutTime 1 : ℝ) = -1 := by simp [cutTime]
      have h2 : (coord y z).2 ≤ dist (coord y z) (a y, 0) := by
        have := (le_max_right (dist (coord y z).1 (a y)) (dist (coord y z).2 0))
        rw [Prod.dist_eq]
        refine le_trans ?_ this
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
      have hh : shearHeight (a y) (r y) (-1) (coord y z) = 0 :=
        max_eq_right (by linarith [le_max_left (r y - dist (coord y z) (a y, 0)) 0])
      have ht := shear_mem_target (s := (-1 : ℝ)) (hr y hy) (by simp) hz2
      rw [hh] at ht
      rw [hc, shear, if_pos hz2, hh]
      exact (mem_boundary_iff (param_mem_source ht)).2 (by rw [coord_param ht])
    refine ⟨⟨fun p ↦ D (H p, p.2), D.continuous.comp (H.continuous.prodMk continuous_snd)⟩,
      W ∪ (fun z ↦ H (z, 1)) ⁻¹' U y, fun z ↦ ?_, fun t z hz ↦ ?_,
      hW.union ((isOpen_source_inter_coord y Metric.isOpen_ball).preimage
        (H.continuous.comp (continuous_id.prodMk continuous_const))),
      fun z hz w hw hzw ↦ ?_, ?_⟩
    · show shear y (a y) (r y) (-cutTime 0) (H (z, 0)) = z
      rw [show (-cutTime 0 : ℝ) = 0 by simp [cutTime], shear_zero, h0]
    · show D (H (z, t), t) = z
      rw [hB t z hz, hD t z hz]
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact Or.inr (show H (z, 1) ∈ U _ by rwa [hB 1 z hz])
      · exact Or.inl (hWc z hz w hw hzw)
    · rintro z (hz | hz)
      · show D (H (z, 1), 1) ∈ B
        rw [hD 1 _ (h1 z hz)]; exact h1 z hz
      · exact hD1 _ hz

/-- The boundary curve of a compact oriented surface acts as zero on first homology. -/
theorem singularHomologyMap_boundary_eq_zero [CompactSpace F]
    (o : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F) (γ : C(Circle, F))
    (hγ : Function.Injective γ)
    (hr : range γ = ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F)
    (z : singularHomology 1 Circle) : singularHomologyMap 1 γ z = 0 := by
  set B := ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F
  -- a point free after a positive shear
  obtain ⟨a, r, hroom, -⟩ := exists_hasRoom (F := F) (z := γ 1) (hr.subset (mem_range_self 1))
  let x := γ 1
  let q := param x (a, r / 2)
  have hqt : (a, r / 2) ∈ target x := hroom.2 _ (by linarith [hroom.1]) (by
    have h2 : (0 : ℝ) ≤ r / 2 := by linarith [hroom.1]
    rw [show dist ((a, r / 2) : ℝ × ℝ) (a, 0) = r / 2 by
      simp [Prod.dist_eq, abs_of_pos hroom.1, h2]]
    linarith [hroom.1])
  have hqi : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint q := by
    rw [isInteriorPoint_iff (param_mem_source hqt), coord_param hqt]
    show 0 < r / 2
    linarith [hroom.1]
  have hqB : q ∉ B := ((((𝓡 1).prod (𝓡∂ 1)))).disjoint_interior_boundary.notMem_of_mem_left hqi
  -- the collapse, near the boundary away from the point
  obtain ⟨H, W₀, h0, hB, hW₀, hBW₀, h1⟩ := exists_collapse (F := F)
  let T : Set F := Prod.fst '' ((univ ×ˢ Icc (0 : ℝ) 1) ∩ H ⁻¹' {q})
  have hT : IsClosed T :=
    (((isCompact_univ.prod isCompact_Icc).inter_right (isClosed_singleton.preimage H.continuous)
      ).image continuous_fst).isClosed
  let W := W₀ ∩ Tᶜ
  have hW : IsOpen W := hW₀.inter hT.isOpen_compl
  have hBW : B ⊆ W := fun y hy ↦ ⟨hBW₀ hy, by
    rintro ⟨⟨y', t⟩, ⟨-, ht⟩, rfl⟩
    exact hqB ((hB t y' hy).symm.trans ht ▸ hy)⟩
  let H' : C(F × ℝ, F) := ⟨fun p ↦ H (p.1, cutTime p.2), H.continuous.comp
    (continuous_fst.prodMk (by unfold cutTime; fun_prop))⟩
  have hH'W : ∀ p ∈ W ×ˢ (univ : Set ℝ), H' p ≠ q := fun p hp he ↦
    hp.1.2 ⟨(p.1, cutTime p.2), ⟨⟨mem_univ _, le_max_right _ _,
      max_le (min_le_right _ _) zero_le_one⟩, he⟩, rfl⟩
  have hqW : q ∉ W := fun h ↦ hH'W (q, 0) ⟨h, mem_univ _⟩
    (show H (q, cutTime 0) = q by rw [show cutTime 0 = 0 by simp [cutTime], h0])
  obtain ⟨c, hc, hcl⟩ := exists_isCycleAway_hasLocalClasses (m := 1) o finrank_plane
    hW.isClosed_compl.isCompact fun y hy ↦ by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb ↦ hy (hBW hb)
  rw [isCycleAway_succ, compl_compl] at hc
  -- push the boundary of the chain into the boundary curve
  let H₁ : C(F, F) := H'.comp ((ContinuousMap.id F).prodMk (ContinuousMap.const _ 1))
  have hH₁ : MapsTo H₁ W B := fun y hy ↦ by
    show H (y, cutTime 1) ∈ B
    rw [show cutTime 1 = 1 by simp [cutTime]]
    exact h1 y hy.1
  have hH₀ : H'.comp ((ContinuousMap.id F).prodMk (ContinuousMap.const _ (0 : ℝ))) =
      ContinuousMap.id F := ContinuousMap.ext fun y ↦ by
    show H (y, cutTime 0) = y
    rw [show cutTime 0 = 0 by simp [cutTime], h0]
  set c₁ := pushChain H₁ 2 c with hc₁
  have hc₁l : HasLocalOrientationClass o q c₁ := by
    refine (hcl q hqW).congr ?_
    have e := congrArg (pushChain H' 2) (singularBoundary_prismChain (X := F) 1 c)
    rw [pushChain_singularBoundary, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp, hH₀,
      pushChain_id] at e
    refine ⟨pushChain H' 3 (prismChain F 1 2 c), ?_⟩
    rw [hc₁, e, sub_sub_cancel]
    exact pushChain_mem_chainsWithin H' (fun p hp ↦ hH'W p hp) (prismChain_mem_chainsWithin 1 hc)
  -- the boundary of the new chain is a cycle on the curve
  let e := γ.continuous.isClosedEmbedding hγ
  let b₁ := singularBoundary F 1 c₁
  have hb₁ : b₁ ∈ chainsWithin (range γ) 1 := by
    rw [hr]
    show singularBoundary F 1 c₁ ∈ _
    rw [hc₁, ← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin H₁ hH₁ hc
  let g : C(range γ, Circle) := e.isEmbedding.toHomeomorph.symm
  let i : C(Circle, range γ) := e.isEmbedding.toHomeomorph
  let z₀ := pushChain g 1 (chainRestriction (range γ) 1 b₁)
  have hz₀ : pushChain γ 1 z₀ = b₁ := by
    rw [show z₀ = pushChain g 1 _ from rfl, ← pushChain_comp,
      show γ.comp g = subtypeInclusion (range γ) from ContinuousMap.ext fun y ↦
        congrArg Subtype.val (e.isEmbedding.toHomeomorph.apply_symm_apply y),
      pushChain_chainRestriction hb₁]
  have hinj : Function.Injective (pushChain γ 0) := by
    intro u v huv
    rw [show γ = (subtypeInclusion (range γ)).comp i from ContinuousMap.ext fun _ ↦ rfl,
      pushChain_comp, pushChain_comp] at huv
    have := congrArg (pushChain g 0) (pushChain_subtypeInclusion_injective _ huv)
    rwa [← pushChain_comp, ← pushChain_comp, show g.comp i = ContinuousMap.id Circle from
      ContinuousMap.ext e.isEmbedding.toHomeomorph.symm_apply_apply, pushChain_id,
      pushChain_id] at this
  have hz₀c : z₀ ∈ singularCycles Circle 0 := hinj (by
    rw [pushChain_singularBoundary, hz₀, map_zero]
    exact singularBoundary_boundary c₁)
  -- in terms of a generator
  obtain ⟨E⟩ : Nonempty (singularHomology 1 Circle ≃+ ℤ) :=
    nonempty_singularHomology_sphere_equiv (E := ℂ) (m := 0) Complex.finrank_real_complex
  set G := E.symm 1
  have hG : ∀ w : singularHomology 1 Circle, w = E w • G := fun w ↦ E.injective (by simp [G])
  obtain ⟨ζ, hζ⟩ := cycleClass_surjective G
  set k := E (cycleClass Circle 0 ⟨z₀, hz₀c⟩)
  obtain ⟨b, hb⟩ := (cycleClass_eq_zero_iff (⟨z₀, hz₀c⟩ - k • ζ)).1 (by
    rw [map_sub, map_zsmul, hζ, ← hG, sub_self])
  set c₂ := c₁ - pushChain γ 2 b with hc₂
  have hc₂b : singularBoundary F 1 c₂ = k • pushChain γ 1 ζ.1 := by
    rw [hc₂, map_sub, ← pushChain_singularBoundary γ b, hb]
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, map_sub, map_zsmul, hz₀, b₁,
      sub_sub_cancel]
  have hc₂l : HasLocalOrientationClass o q c₂ := hc₁l.congr <| isNullAway_of_mem (by
    rw [hc₂, sub_sub_cancel_left]
    exact neg_mem (pushChain_mem γ (B := ({q}ᶜ : Set F)) (fun u h ↦
      hqB (hr ▸ (h : γ u = q) ▸ mem_range_self u)) b))
  -- shear the other way
  have hσ : Continuous cutTime := by unfold cutTime; fun_prop
  let S := shearHomotopy hroom cutTime hσ abs_cutTime_le
  let S₁ : C(F, F) := S.comp ((ContinuousMap.id F).prodMk (ContinuousMap.const _ 1))
  have hS₀ : S.comp ((ContinuousMap.id F).prodMk (ContinuousMap.const _ (0 : ℝ))) =
      ContinuousMap.id F := ContinuousMap.ext fun y ↦ by
    show shear x a r (cutTime 0) y = y
    rw [show cutTime 0 = 0 by simp [cutTime], shear_zero]
  have hS₁ : ∀ y, S₁ y ∈ ({q}ᶜ : Set F) := fun y ↦ by
    show shear x a r (cutTime 1) y ≠ q
    rw [show cutTime 1 = 1 by simp [cutTime]]
    exact shear_one_ne hroom y
  have hP : ∀ (n : ℕ) (u : singularChains F (n + 1)),
      singularBoundary F (n + 1) (pushChain S (n + 2) (prismChain F 1 (n + 1) u)) =
        pushChain S₁ (n + 1) u - u -
          pushChain S (n + 1) (prismChain F 1 n (singularBoundary F n u)) := fun n u ↦ by
    rw [← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub,
      ← pushChain_comp, ← pushChain_comp, hS₀, pushChain_id]
  let y := -pushChain S 2 (prismChain F 1 1 (pushChain γ 1 ζ.1))
  have hy : IsCycleAway {q} y := by
    rw [isCycleAway_succ, map_neg, hP 0, ← pushChain_singularBoundary,
      show singularBoundary Circle 0 ζ.1 = 0 from ζ.2, map_zero, map_zero, map_zero, sub_zero,
      neg_sub]
    exact sub_mem (pushChain_mem γ (B := ({q}ᶜ : Set F)) (fun u h ↦
      hqB (hr ▸ (h : γ u = q) ▸ mem_range_self u)) _)
      (pushChain_mem S₁ hS₁ _)
  have hnull : IsNullAway {q} (c₂ - k • y) := by
    refine ⟨-pushChain S 3 (prismChain F 1 2 c₂), ?_⟩
    rw [map_neg, hP 1, hc₂b, map_zsmul, map_zsmul]
    simp only [y, zsmul_neg]
    convert pushChain_mem S₁ hS₁ c₂ using 1
    abel
  -- the curve bounds
  have hk := Int.isUnit_iff_natAbs_eq.2 (natAbs_eq_one_of_isNullAway finrank_plane hc₂l hy hnull)
  have hzero : k • singularHomologyMap 1 γ G = 0 := by
    have hcyc : pushChain γ 1 ζ.1 ∈ singularCycles F 0 := by
      show singularBoundary F 0 _ = 0
      rw [← pushChain_singularBoundary, show singularBoundary Circle 0 ζ.1 = 0 from ζ.2, map_zero]
    rw [← hζ, singularHomologyMap_cycleClass γ ζ hcyc, ← map_zsmul]
    exact (cycleClass_eq_zero_iff _).2 ⟨c₂, hc₂b⟩
  have hG0 : singularHomologyMap 1 γ G = 0 := by
    rcases Int.isUnit_iff.1 hk with hk | hk <;> simpa [hk] using hzero
  rw [hG z, map_zsmul, hG0]
  exact zsmul_zero _

/-- The boundary curve of a compact connected oriented surface is null-homologous in it. -/
theorem isNullHomologousCurve_boundary [CompactSpace F] [ConnectedSpace F]
    (o : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F) (γ : C(Circle, F))
    (hγ : Function.Injective γ)
    (hr : range γ = ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F) :
    IsNullHomologousCurve γ := by
  have : LocallyPathConnectedSpace F :=
    locallyPathConnectedSpace_of_modelWithCorners ((𝓡 1).prod (𝓡∂ 1))
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine (Hurewicz.hurewiczIso (γ 1)).toLinearEquiv.injective
    (Eq.trans ?_ (map_zero (Hurewicz.hurewiczIso (γ 1)).toLinearEquiv).symm)
  show (Hurewicz.toHomology (γ 1)).hom (abelianizedClass (curveClass γ)) = 0
  exact ((Hurewicz.toHomology_naturality (1 : Circle) γ
    (abelianizedClass (FundamentalGroup.fromPath ⟦circlePath⟧))).trans rfl).symm.trans
    (singularHomologyMap_boundary_eq_zero o γ hγ hr _)

end Canon.SurfaceBoundary

end
