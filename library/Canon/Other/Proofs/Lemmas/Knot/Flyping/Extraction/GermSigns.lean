import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MarkNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ScheduleChanges
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TargetArms

/-!
# The signs of the spokes of a schedule on a fine mesh

A component of the target is read at the times `τ (k / N)` of a fine mesh that has all corners at
even nodes. Then each piece between nodes lies in a step, the spokes at a node of an arm and at
its neighbours follow the arm, their heights change across an even node just where a level time
is next to it, and there the node lies inside a level step and the spokes lean as the angle does.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.eventually_signs`
-/

noncomputable section

open Set Function Real Filter
open scoped Topology

namespace Canon.Flyping

/-- Nearby times have nearby images under a change of parameter of the circle. -/
theorem eventually_dist_image_lt {τ : ℝ → ℝ} (hτ : Continuous τ) (hτ₁ : ∀ t, τ (t + 1) = τ t + 1)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ a b : ℝ, |a - b| ≤ 2 / N → |τ a - τ b| < η := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hτ.continuousOn)
    η hη
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (max 2 (2 / δ))]
    with N hN a b hab
  obtain ⟨h2, hd⟩ := max_lt_iff.1 hN
  have hN0 : (0 : ℝ) < N := two_pos.trans h2
  have hd' : 2 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hδ] at hd; linarith
  have h1 : 2 / (N : ℝ) < 1 := by rw [div_lt_one hN0]; exact h2
  have hshift : ∀ (y : ℝ) (n : ℤ), τ (y - n) = τ y - n := fun y n => by
    have := add_intCast_of_add_one hτ₁ (y - n) n
    rw [sub_add_cancel, mul_one] at this
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 hab
  have := hu (a - ⌊a⌋) ⟨by linarith [Int.floor_le a], by linarith [Int.lt_floor_add_one a]⟩
    (b - ⌊a⌋) ⟨by linarith [Int.floor_le a], by linarith [Int.lt_floor_add_one a]⟩
    (by rw [Real.dist_eq, sub_sub_sub_cancel_right]; linarith)
  rwa [Real.dist_eq, hshift, hshift, sub_sub_sub_cancel_right] at this

/-- A height that changes sign wherever it vanishes vanishes finitely often on a compact set. -/
theorem finite_zeros {f : ℝ → ℝ} (hf : Continuous f)
    (hchange : ∀ x, f x = 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Ico (x - δ) x, ∀ u ∈ Ioc x (x + δ),
      f s * f u < 0) {K : Set ℝ} (hK : IsCompact K) : (K ∩ {x | f x = 0}).Finite := by
  have key : ∀ x ∈ K ∩ {x | f x = 0}, ∃ δ > (0 : ℝ),
      Ioo (x - δ) (x + δ) ∩ {y | f y = 0} ⊆ {x} := by
    intro x hx
    obtain ⟨δ, hδ, hδ0⟩ := ((hchange x hx.2).and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ0, fun y ⟨hy, (hy0 : f y = 0)⟩ => ?_⟩
    rcases lt_trichotomy y x with g | g | g
    · exact absurd (hδ y ⟨hy.1.le, g⟩ (x + δ) ⟨lt_add_of_pos_right x hδ0, le_rfl⟩)
        (by simp [hy0])
    · exact g
    · exact absurd (hδ (x - δ) ⟨le_rfl, sub_lt_self x hδ0⟩ y ⟨g, hy.2.le⟩) (by simp [hy0])
  choose δ hδ hsub using key
  obtain ⟨F, hF⟩ := (hK.inter_right (isClosed_eq hf continuous_const)).elim_nhds_subcover'
    (fun x hx => Ioo (x - δ x hx) (x + δ x hx))
    fun x hx => Ioo_mem_nhds (by linarith [hδ x hx]) (by linarith [hδ x hx])
  refine (F.finite_toSet.image Subtype.val).subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hF hy)
  exact ⟨x, hx, (hsub x.1 x.2 ⟨hyx, hy.2⟩).symm⟩

end Canon.Flyping

namespace Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid} {E : LinkDiagram}
  {e : Fin E.numCrossings ≃ Fin D.numCrossings} {r : Fin E.numCrossings → Bool}
  {hedge : ∀ x, slotEquiv e r (E.edge x) =
    D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)}
  {i : Fin (hP.routeDrawing e r hedge).numPolygons} {start : ℕ} {σ : GermSchedule} {vt : ℕ → ℕ}
  (hT : hP.IsTargetTimes e r hedge i start σ vt)
include hT

/-- **The signs on a fine mesh.** -/
theorem eventually_signs (halt : D.IsAlternating) {v : ℝ → Space}
    (hv : Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size i)
      ((hP.routeDrawing e r hedge).polygon i) v)
    {τ : ℝ → ℝ} (hτ : Continuous τ) (hτ' : StrictMono τ) (hτ₁ : ∀ t, τ (t + 1) = τ t + 1)
    (hrat : ∀ (c : Bool) (q : ℚ),
      sin ((bif c then σ.carried else σ.companion) (τ q)) ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      (∀ j : ℤ, ∃ k : ℤ, τ (2 * k / N) = j / (hP.routeDrawing e r hedge).size i) →
      let t := fun k : ℤ => τ (k / N)
      let s := (start : ℝ) / (hP.routeDrawing e r hedge).size i
      let p := fun k => Polygon.curve ((hP.routeDrawing e r hedge).size i)
        ((hP.routeDrawing e r hedge).polygon i)
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size i)) (max · 0) (t k + s)
      let α := fun c : Bool => bif c then σ.carried else σ.companion
      let W := fun c k => angleField (levelNormal (v (t k + s))) (v (t k + s)) (α c (t k))
      (∀ k, ∃ y, ∃ a < P.routeLength y, segment ℝ (p k) (p (k + 1)) ⊆
        segment ℝ (P.spotPoint (P.routeSpot y a)) (P.spotPoint (P.routeSpot y (a + 1)))) ∧
      (∀ c k y,
        p k ∈ segment ℝ (P.spotPoint (P.routeSpot y 0)) (P.spotPoint (P.routeSpot y 1)) →
        ∀ j ∈ Icc (k - 1) (k + 1),
          0 < upperSign y * W c j 2 ∧ 0 < (P.armForm y).contLinear (W c j)) ∧
      (∀ c k, W c k 2 ≠ 0) ∧
      (∀ c k, 0 < W c (k - 1) 2 * W c (k + 1) 2 → 0 < W c (k - 1) 2 * W c k 2) ∧
      (∀ c k, W c (k - 1) 2 * W c (k + 1) 2 < 0 ↔
        ∃ x ∈ Ioo (t (k - 1)) (t (k + 1)), sin (α c x) = 0) ∧
      ∀ c k, Even k → ∀ x ∈ Ioo (t (k - 1)) (t (k + 1)), sin (α c x) = 0 →
        ∃ (n : ℤ) (l : ℕ) (w : Fin E.numCrossings × Bool) (a : ℕ),
          l ≤ 2 * σ.halfEdges + 1 ∧
          (hP.routeDrawing e r hedge).place i (start + vt l) =
            (hP.routeDrawing e r hedge).atVisit w ∧
          x ∈ Ioo ((n : ℝ) + (vt l : ℝ) / (hP.routeDrawing e r hedge).size i)
            ((n : ℝ) + (vt (l + 1) : ℝ) / (hP.routeDrawing e r hedge).size i) ∧
          0 < a ∧ a + 1 < P.routeLength (Frame.overSlot (linkEdge e r w)) ∧
          p k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) a))
            (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) (a + 1))) ∧
          ∀ j ∈ Icc (k - 1) (k + 1),
            0 < cos (α c x) * (if startsOver e r w then 1 else -1) * latticeCoord 0
              (P.routeStep (Frame.overSlot (linkEdge e r w)) a + 1) (W c j) := by
  set m : ℝ := (((hP.routeDrawing e r hedge).size i : ℕ) : ℝ) with hm_def
  have hm : 0 < m := Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  set α : Bool → ℝ → ℝ := fun c => bif c then σ.carried else σ.companion with hα
  have hαc : ∀ c, Continuous (α c) := by
    intro c
    cases c
    exacts [σ.continuous_companion, σ.continuous_carried]
  have hshift : ∀ c x (n : ℤ), sin (α c (x + n)) = sin (α c x) ∧ cos (α c (x + n)) = cos (α c x) :=
    σ.sin_cos_add_intCast
  have hτn : ∀ (y : ℝ) (n : ℤ), τ (y + n) = τ y + n := fun y n => by
    rw [add_intCast_of_add_one hτ₁, mul_one]
  let V : ℝ → Space := fun x => v (x + (start : ℝ) / m)
  have hVc : Continuous V := hv.continuous.comp (by fun_prop)
  have hVn : ∀ (x : ℝ) (n : ℤ), V (x + n) = V x := fun x n => by
    show v _ = v _
    rw [add_right_comm, ← mul_one (n : ℝ), (hv.periodic.int_mul n) _]
  let γ : ℝ → Space := fun x => Polygon.curve ((hP.routeDrawing e r hedge).size i)
    ((hP.routeDrawing e r hedge).polygon i)
    (Polygon.uniformTime ((hP.routeDrawing e r hedge).size i)) (max · 0) (x + (start : ℝ) / m)
  have hγn : ∀ (x : ℝ) (n : ℤ), γ (x + n) = γ x := fun x n => by
    show Polygon.curve _ _ _ _ _ = Polygon.curve _ _ _ _ _
    rw [add_right_comm, ← mul_one (n : ℝ), ((Polygon.curve_periodic (max · 0)).int_mul n) _]
  have hcurve : Continuous γ :=
    (Polygon.isTimed_uniformTime ((hP.routeDrawing e r hedge).size_pos i)
      ((hP.routeDrawing e r hedge).polygon_size i)).continuous_curve.comp (by fun_prop)
  -- the spokes follow the arms with a margin
  let good : Bool → Fin D.numCrossings × Fin 4 → ℝ → Prop := fun c y x =>
    0 < upperSign y * sin (α c x) ∧ 0 < upperSign y * sin (α c x) + cos (α c x) *
      (-(V x 1) * (axisVector (P.armDirection y)).1 + V x 0 * (axisVector (P.armDirection y)).2)
  have hlin : ∀ c y x, good c y x ↔
      0 < upperSign y * angleField (levelNormal (V x)) (V x) (α c x) 2 ∧
        0 < (P.armForm y).contLinear (angleField (levelNormal (V x)) (V x) (α c x)) := by
    intro c y x
    obtain ⟨w0, w1, w2⟩ := coord_angleField (hv.level _) (hv.norm_eq (x + (start : ℝ) / m)) (α c x)
    have e' : (P.armForm y).contLinear (angleField (levelNormal (V x)) (V x) (α c x)) =
        upperSign y * sin (α c x) + cos (α c x) *
          (-(V x 1) * (axisVector (P.armDirection y)).1 +
            V x 0 * (axisVector (P.armDirection y)).2) := by
      simp [armForm, heightCoord, axisCoord, V, w0, w1, w2]
      ring
    rw [e', show angleField (levelNormal (V x)) (V x) (α c x) 2 = sin (α c x) from w2]
  have hgood : ∀ c y x, γ x ∈ segment ℝ (P.spotPoint (P.routeSpot y 0))
      (P.spotPoint (P.routeSpot y 1)) → good c y x := fun c y x hx =>
    (hlin c y x).2 (hT.arm_pos halt hv c y x hx)
  have hgood_n : ∀ c y x (n : ℤ), good c y (x + n) ↔ good c y x := fun c y x n => by
    simp only [good, hVn, (hshift c x n).1, (hshift c x n).2]
  have hηA : ∀ c y, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, γ x ∈ segment ℝ (P.spotPoint (P.routeSpot y 0))
      (P.spotPoint (P.routeSpot y 1)) → ∀ x', |x' - x| ≤ η → good c y x' := by
    intro c y
    have hcl : IsClosed {x | γ x ∈ segment ℝ (P.spotPoint (P.routeSpot y 0))
        (P.spotPoint (P.routeSpot y 1))} := by
      refine IsClosed.preimage hcurve ?_
      rw [← convexHull_pair]
      exact (Set.toFinite _).isClosed_convexHull ℝ
    have hsin : Continuous fun x => upperSign y * sin (α c x) :=
      continuous_const.mul (continuous_sin.comp (hαc c))
    have hV' : ∀ q, Continuous fun x => V x q := fun q =>
      (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hVc
    have hopen : IsOpen {x | good c y x} := (isOpen_lt continuous_const hsin).inter
      (isOpen_lt continuous_const (hsin.add ((continuous_cos.comp (hαc c)).mul
        (((hV' 1).neg.mul continuous_const).add ((hV' 0).mul continuous_const)))))
    obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
      hcl).exists_cthickening_subset_open hopen fun x hx => hgood c y x hx.2
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη x hx x' hx'
    rw [← sub_add_cancel x' (⌊x⌋ : ℝ), hgood_n]
    refine hsub (Metric.mem_cthickening_of_dist_le _ (Int.fract x) _ _
      ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩ ?_)
    · rw [Set.mem_ofPred_eq, Int.fract]
      rwa [← hγn (x - ⌊x⌋) ⌊x⌋, sub_add_cancel]
    · rw [Real.dist_eq, Int.fract, sub_sub_sub_cancel_right]
      exact hx'.trans hη.2.le
  -- the level times are inside steps
  have hfin : ∀ c, (Icc (0 : ℝ) 1 ∩ {x | sin (α c x) = 0}).Finite := fun c =>
    finite_zeros (continuous_sin.comp (hαc c)) (fun x hx => σ.eventually_height_changes c hx)
      isCompact_Icc
  have hηB : ∀ c, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, sin (α c x) = 0 → (∀ j : ℤ, x ≠ j / m) →
      ∀ x', |x' - x| ≤ η → (⌊x * m⌋ : ℝ) < x' * m ∧ x' * m < ⌊x * m⌋ + 1 := by
    intro c
    have key : ∀ x ∈ Icc (0 : ℝ) 1 ∩ {x | sin (α c x) = 0}, ∀ᶠ η in 𝓝[>] (0 : ℝ),
        (∀ j : ℤ, x ≠ j / m) →
          ∀ x', |x' - x| ≤ η → (⌊x * m⌋ : ℝ) < x' * m ∧ x' * m < ⌊x * m⌋ + 1 := by
      intro x _
      by_cases hc : ∀ j : ℤ, x ≠ j / m
      swap
      · exact .of_forall fun _ h => absurd h hc
      have h0 : (⌊x * m⌋ : ℝ) < x * m := (Int.floor_le _).lt_of_ne fun e =>
        hc _ (by rw [eq_div_iff hm.ne']; exact e.symm)
      have h1 := Int.lt_floor_add_one (x * m)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) <
        min ((x * m - ⌊x * m⌋) / m) ((⌊x * m⌋ + 1 - x * m) / m) from
          lt_min (div_pos (by linarith) hm) (div_pos (by linarith) hm))] with η hη _ x' hx'
      obtain ⟨a1, a2⟩ := lt_min_iff.1 hη.2
      rw [lt_div_iff₀ hm] at a1 a2
      obtain ⟨b1, b2⟩ := abs_le.1 hx'
      constructor <;> nlinarith [hη.1]
    filter_upwards [(eventually_all_finite (hfin c)).2 key] with η hη x hx hc x' hx'
    set n := ⌊x⌋ with hn
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (n : ℝ) * m = k :=
      ⟨n * ((hP.routeDrawing e r hedge).size i : ℕ), by rw [hm_def]; push_cast; ring⟩
    have hfl : ⌊(x - n) * m⌋ = ⌊x * m⌋ - k := by
      rw [sub_mul, hk, Int.floor_sub_intCast]
    obtain ⟨a1, a2⟩ := hη (x - n)
      ⟨⟨sub_nonneg.2 (Int.floor_le x), (Int.fract_lt_one x).le⟩, by
        show sin (α c (x - n)) = 0
        rw [← (hshift c (x - n) n).1, sub_add_cancel]; exact hx⟩
      (fun j e => hc (j + k) (by
        rw [eq_div_iff hm.ne'] at e ⊢
        push_cast
        linarith))
      (x' - n) (by rwa [sub_sub_sub_cancel_right])
    rw [hfl, sub_mul, hk] at a1 a2
    push_cast at a1 a2
    constructor <;> linarith
  -- the signs next to the level times, in the parameter of the mesh
  have hmark : ∀ c, ∃ η > (0 : ℝ), ∀ x, sin (α c (τ x)) = 0 →
      (∀ y ∈ Icc (x - η) (x + η), 0 < cos (α c (τ x)) * cos (α c (τ y)) ∧
        (sin (α c (τ y)) = 0 → y = x)) ∧
      ∀ y ∈ Ico (x - η) x, ∀ u ∈ Ioc x (x + η), sin (α c (τ y)) * sin (α c (τ u)) < 0 := by
    intro c
    refine exists_signRadius (f := fun x => sin (α c (τ x))) (g := fun x => cos (α c (τ x)))
      (continuous_cos.comp ((hαc c).comp hτ)) (fun x => ?_) (fun x => ?_) ?_ (fun x hx => ?_)
      fun x hx h0 => ?_
    · have := (hshift c (τ x) 1).1
      simp only [Int.cast_one] at this
      simp only [hτ₁, this]
    · have := (hshift c (τ x) 1).2
      simp only [Int.cast_one] at this
      simp only [hτ₁, this]
    · refine Set.Finite.of_finite_image (f := τ) ((finite_zeros (continuous_sin.comp (hαc c))
        (fun x hx => σ.eventually_height_changes c hx)
        ((isCompact_Icc (a := τ 0) (b := τ 1)))).subset ?_) hτ'.injective.injOn
      rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
      exact ⟨⟨hτ'.monotone hy.1, hτ'.monotone hy.2⟩, hy0⟩
    · obtain ⟨δ, hδ, hδ0⟩ := ((σ.eventually_height_changes c hx).and self_mem_nhdsWithin).exists
      obtain ⟨ε, hε, hcont⟩ := Metric.continuous_iff.1 hτ x δ hδ0
      filter_upwards [Ioo_mem_nhdsGT hε] with d hd y hy u hu
      have h1 := hcont y (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hd.2])
      have h2 := hcont u (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, hd.2])
      rw [Real.dist_eq, abs_lt] at h1 h2
      exact hδ (τ y) ⟨by linarith [h1.1], hτ' hy.2⟩ (τ u) ⟨hτ' hu.1, by linarith [h2.2]⟩
    · have hsq := sin_sq_add_cos_sq (α c (τ x))
      rw [hx, h0] at hsq
      norm_num at hsq
  choose η₁ hη₁ hmk using hmark
  obtain ⟨η, hA, hB, (hη0 : 0 < η)⟩ := ((eventually_all.2 fun c => eventually_all.2 (hηA c)).and
    ((eventually_all.2 hηB).and self_mem_nhdsWithin)).exists
  filter_upwards [eventually_dist_image_lt hτ hτ₁ hη0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (max 1 (max (2 / η₁ false) (2 / η₁ true)))] with N hclose hbig hnode t s p α' W
  have hN : (0 : ℝ) < N := zero_lt_one.trans (max_lt_iff.1 hbig).1
  have hN' : ∀ c, (2 : ℝ) / N ≤ η₁ c := fun c => by
    have h2 : 2 / η₁ c < N := by
      cases c
      exacts [((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbig,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hbig]
    rw [div_lt_iff₀ (hη₁ c)] at h2
    rw [div_le_iff₀ hN]; linarith
  have htmono : ∀ {a b : ℤ}, a < b → t a < t b := fun hab =>
    hτ' (div_lt_div_of_pos_right (Int.cast_lt.2 hab) hN)
  have hnot : ∀ c x, sin (α c x) = 0 → ∀ j : ℤ, x ≠ j / m := fun c x hx j e => by
    obtain ⟨k, hk⟩ := hnode j
    refine hrat c (2 * k / N) ?_
    push_cast
    rw [hk]
    exact e ▸ hx
  have hbetween : ∀ (j k : ℤ), ¬((j : ℝ) / m ∈ Ioo (t k) (t (k + 1))) := fun j k hj => by
    obtain ⟨k', hk'⟩ := hnode j
    rw [← hk'] at hj
    have h1 := hτ'.lt_iff_lt.1 hj.1
    have h2 := hτ'.lt_iff_lt.1 hj.2
    rw [div_lt_div_iff_of_pos_right hN] at h1 h2
    have h1' : k < 2 * k' := by exact_mod_cast h1
    have h2' : 2 * k' < k + 1 := by exact_mod_cast h2
    omega
  have hW2 : ∀ c k, W c k 2 = sin (α c (t k)) := fun c k =>
    (coord_angleField (hv.level _) (hv.norm_eq _) _).2.2
  have hs : s = (start : ℝ) / m := rfl
  have hp : ∀ k, p k = γ (t k) := fun k => rfl
  refine ⟨fun k => ?_, fun c k y hy j hj => ?_, fun c k => ?_, fun c k h => ?_, fun c k => ?_,
    fun c k hk x hx hx0 => ?_⟩
  · -- pieces lie in steps
    obtain ⟨n, l, w, a, b, -, hw, -, -, ha, hb, he⟩ := hT.exists_position (t k)
    have hlt : t (k + 1) ≤ n + ((((vt l + a : ℕ) : ℝ)) + 1) / m := by
      refine not_lt.1 fun hlt => ?_
      refine hbetween (n * ((hP.routeDrawing e r hedge).size i : ℕ) + (vt l + a + 1 : ℕ)) k ?_
      have e1 : (((n * ((hP.routeDrawing e r hedge).size i : ℕ) + (vt l + a + 1 : ℕ) : ℤ)) : ℝ) /
          m = n + ((((vt l + a : ℕ) : ℝ)) + 1) / m := by
        field_simp
        push_cast [hm_def]
        ring
      rw [e1]
      refine ⟨?_, hlt⟩
      rw [he]
      have := div_lt_div_of_pos_right (show ((vt l + a : ℕ) : ℝ) + b < (vt l + a : ℕ) + 1 by
        linarith [hb.2]) hm
      linarith
    have hlt' : t k < t (k + 1) := htmono (lt_add_one k)
    have hbb : (t (k + 1) - n) * m - (vt l + a : ℕ) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · have : (((vt l + a : ℕ) : ℝ) + b) / m < t (k + 1) - n := by linarith
        rw [div_lt_iff₀ hm] at this
        linarith [hb.1]
      · have : t (k + 1) - n ≤ (((vt l + a : ℕ) : ℝ) + 1) / m := by linarith
        rw [le_div_iff₀ hm] at this
        linarith
    refine ⟨slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w), a, ha,
      (convex_segment _ _).segment_subset ?_ ?_⟩
    · rw [hp, segment_eq_image_lineMap]
      refine ⟨b, ⟨hb.1, hb.2.le⟩, ?_⟩
      rw [he]
      exact (curve_position hw ha ⟨hb.1, hb.2.le⟩).symm
    · rw [hp, segment_eq_image_lineMap]
      refine ⟨_, hbb, ?_⟩
      rw [← curve_position (n := n) hw ha hbb]
      show _ = Polygon.curve _ _ _ _ (t (k + 1) + _)
      congr 1
      rw [← hm_def]
      field_simp
      ring
  · -- arms
    refine (hlin c y (t j)).1 (hA c y (t k) (hp k ▸ hy) (t j) (hclose _ _ ?_).le)
    rw [← sub_div, abs_div, abs_of_pos hN]
    gcongr
    obtain ⟨j1, j2⟩ := hj
    rify at j1 j2
    rw [abs_le]; constructor <;> linarith
  · rw [hW2]
    have := hrat c ((k : ℚ) / N)
    push_cast at this
    exact this
  · simp only [hW2] at h ⊢
    exact pos_mul_middle (f := fun u => sin (α c (τ u))) (continuous_sin.comp ((hαc c).comp hτ))
      (hrat c) (fun u hu => (hmk c u hu).2) (hN' c) h
  · simp only [hW2]
    refine (signChange_iff_exists_zero (f := fun u => sin (α c (τ u)))
      (continuous_sin.comp ((hαc c).comp hτ)) (hrat c) (fun u hu => (hmk c u hu).2) (hN' c)).trans
      ⟨fun ⟨u, hu, hu0⟩ => ⟨τ u, ⟨hτ' hu.1, hτ' hu.2⟩, hu0⟩, fun ⟨x, hx, hx0⟩ => ?_⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo
      (div_le_div_of_nonneg_right (Int.cast_le.2 (show k - 1 ≤ k + 1 by omega)) hN.le)
      hτ.continuousOn hx
    exact ⟨u, hu, hx0⟩
  · -- at a level time
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo
      (div_le_div_of_nonneg_right (Int.cast_le.2 (show k - 1 ≤ k + 1 by omega)) hN.le)
      hτ.continuousOn hx
    obtain ⟨n, l, w, a, b, hl, hw, hlen, hov, ha, hb, he⟩ := hT.exists_position (τ u)
    set z := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) with hz
    have ha' : a < P.routeLength z := ha
    have hnc := hnot c _ hx0
    have hb0 : 0 < b := hb.1.lt_of_ne fun e0 => by
      refine hnc (n * ((hP.routeDrawing e r hedge).size i : ℕ) + (vt l + a : ℕ)) ?_
      rw [he, ← e0, ← hm_def]
      push_cast [← hm_def]
      field_simp
      ring
    have hfloor : (⌊τ u * m⌋ : ℝ) = n * m + (vt l + a : ℕ) := by
      have : ⌊τ u * m⌋ = n * ((hP.routeDrawing e r hedge).size i : ℕ) + (vt l + a : ℕ) := by
        rw [Int.floor_eq_iff]
        have e' : τ u * m = n * m + (vt l + a : ℕ) + b := by
          rw [he, ← hm_def]; push_cast; field_simp; ring
        push_cast [← hm_def]
        constructor <;> push_cast at e' <;> linarith [hb.2]
      rw [this]; push_cast [hm_def]; ring
    -- the time is not on an arm
    have harm : ∀ y, γ (τ u) ∈ segment ℝ (P.spotPoint (P.routeSpot y 0))
        (P.spotPoint (P.routeSpot y 1)) → False := fun y hy => by
      have := (hgood c y _ hy).1
      rw [show sin (α c (τ u)) = 0 from hx0, mul_zero] at this
      exact lt_irrefl 0 this
    have hγu : γ (τ u) = AffineMap.lineMap (P.spotPoint (P.routeSpot z a))
        (P.spotPoint (P.routeSpot z (a + 1))) b := by
      rw [he]; exact curve_position hw ha ⟨hb.1, hb.2.le⟩
    have hseg : γ (τ u) ∈ segment ℝ (P.spotPoint (P.routeSpot z a))
        (P.spotPoint (P.routeSpot z (a + 1))) := by
      rw [hγu, segment_eq_image_lineMap]; exact ⟨b, ⟨hb.1, hb.2.le⟩, rfl⟩
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun e0 => harm z (by subst e0; exact hseg)
    have ha1 : a + 1 < P.routeLength z := by
      refine lt_of_le_of_ne ha' fun e1 => harm (D.edge z) ?_
      rw [segment_symm, ← hP.routeSpot_edge ha'.le, ← hP.routeSpot_edge e1.le,
        show P.routeLength z - a = 1 by omega, show P.routeLength z - (a + 1) = 0 by omega] at hseg
      exact hseg
    -- the nodes next to it are on the same step
    have hwin : ∀ j ∈ Icc (k - 1) (k + 1), (∃ b' ∈ Ioo (0 : ℝ) 1,
        t j = n + (((vt l + a : ℕ) : ℝ) + b') / m) ∧ 0 < cos (α c (τ u)) * cos (α c (t j)) := by
      intro j hj
      have h1 : ((k - 1 : ℤ) : ℝ) / N ≤ j / N :=
        div_le_div_of_nonneg_right (Int.cast_le.2 hj.1) hN.le
      have h2 : (j : ℝ) / N ≤ ((k + 1 : ℤ) : ℝ) / N :=
        div_le_div_of_nonneg_right (Int.cast_le.2 hj.2) hN.le
      have hd : ((k + 1 : ℤ) : ℝ) / N - ((k - 1 : ℤ) : ℝ) / N = 2 / N := by push_cast; ring
      have hju : |(j : ℝ) / N - u| ≤ 2 / N := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      obtain ⟨f1, f2⟩ := hB c (τ u) hx0 hnc (t j) (hclose _ _ hju).le
      rw [hfloor] at f1 f2
      refine ⟨⟨(t j - n) * m - (vt l + a : ℕ), ⟨by linarith, by linarith⟩, ?_⟩,
        ((hmk c u hx0).1 _ ⟨?_, ?_⟩).1⟩
      · field_simp
        ring
      all_goals linarith [abs_le.1 hju, hN' c]
    obtain ⟨⟨bk, hbk, hk'⟩, -⟩ := hwin k ⟨by omega, by omega⟩
    have hpk : p k ∈ openSegment ℝ (P.spotPoint (P.routeSpot z a))
        (P.spotPoint (P.routeSpot z (a + 1))) := by
      rw [hp, openSegment_eq_image_lineMap]
      exact ⟨bk, hbk, by rw [hk']; exact (curve_position hw ha (Ioo_subset_Icc_self hbk)).symm⟩
    have hdot : ∀ j ∈ Icc (k - 1) (k + 1),
        0 < cos (α c (τ u)) * latticeCoord 0 (P.routeStep z a + 1) (W c j) := by
      intro j hj
      obtain ⟨⟨b', hb', hj'⟩, hcos⟩ := hwin j hj
      have hdir := direction_pos (n := n) hw ha (Ioo_subset_Icc_self hb') hv
      rw [← hm_def, ← hj', ← hz] at hdir
      obtain ⟨w0, w1, -⟩ := coord_angleField (hv.level _) (hv.norm_eq (t j + s)) (α c (t j))
      have e1 : latticeCoord 0 (P.routeStep z a + 1) (W c j) =
          cos (α c (t j)) * (v (t j + s) 0 * (axisVector (P.routeStep z a)).1 +
            v (t j + s) 1 * (axisVector (P.routeStep z a)).2) := by
        have w0' : W c j 0 = -(cos (α c (t j)) * v (t j + s) 1) := w0
        have w1' : W c j 1 = cos (α c (t j)) * v (t j + s) 0 := w1
        obtain hd | hd | hd | hd : P.routeStep z a = 0 ∨ P.routeStep z a = 1 ∨
            P.routeStep z a = 2 ∨ P.routeStep z a = 3 := by omega
        all_goals simp [latticeCoord, hd, axisVector, w0', w1']
      rw [e1, ← mul_assoc]
      exact mul_pos hcos (by rw [hs]; exact hdir)
    have hxI : τ u ∈ Ioo ((n : ℝ) + (vt l : ℝ) / m) ((n : ℝ) + (vt (l + 1) : ℝ) / m) := by
      rw [he]
      constructor <;> refine add_lt_add_right (div_lt_div_of_pos_right ?_ hm) _
      · push_cast; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
      · have : ((vt l + a + 1 : ℕ) : ℝ) ≤ vt (l + 1) := by exact_mod_cast (by omega)
        push_cast at this ⊢
        linarith [hb.2]
    by_cases hso : startsOver e r w
    · refine ⟨n, l, w, a, hl, hw, hxI, ha0, ?_⟩
      rw [overSlot_linkEdge e r halt, if_pos hso, ← hz]
      exact ⟨ha1, hpk, fun j hj => by simpa [hso] using hdot j hj⟩
    · refine ⟨n, l, w, P.routeLength z - 1 - a, hl, hw, hxI, by omega, ?_⟩
      rw [overSlot_linkEdge e r halt, if_neg hso, ← hz, hP.routeLength_edge,
        hP.routeStep_edge z (i := P.routeLength z - 1 - a) (by omega),
        show P.routeLength z - 1 - (P.routeLength z - 1 - a) = a by omega]
      refine ⟨by omega, ?_, fun j hj => ?_⟩
      · rw [openSegment_symm, ← hP.routeSpot_edge ha'.le, ← hP.routeSpot_edge ha1.le,
          show P.routeLength z - a = P.routeLength z - 1 - a + 1 by omega,
          show P.routeLength z - (a + 1) = P.routeLength z - 1 - a by omega] at hpk
        exact hpk
      · have := hdot j hj
        rw [if_neg hso, show P.routeStep z a + 2 + 1 = P.routeStep z a + 1 + 2 by omega]
        simp only [latticeCoord, axisVector_add_two, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
          at this ⊢
        linarith

end Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes
