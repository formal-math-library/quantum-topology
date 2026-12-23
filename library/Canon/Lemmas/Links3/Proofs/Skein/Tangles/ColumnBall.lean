import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Ribbons
import Canon.Bridge.Proofs.Skein.Marked.ColumnPictures
import Canon.Lemmas.Skein.Bridge.Chart

/-!
# The standard pictures of ribbons in a column

The crossing of a tangle with vertical framing in a column, and its two smoothings, are thickened to
upright ribbons.  These are the standard pictures of ribbons in an oriented ball.

## Main results

* `Published3.Links.Tangles.isVerticalChart_column`: the column over a positive plane chart.
* `Published3.Links.Tangles.exists_uprightMap`: the coordinates of space in which upright ribbons
  over the models of a column are the standard pictures.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon hiding planePoint
open Canon.Skein Skein.MarkedBridge
open Skein (thickenedOrientation standardBall overRibbon underRibbon ribbonCrossing hill
  ribbonASmoothing ribbonBSmoothing)
open Skein.OtherBridge (smoothingCores)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The positive direction of the line is that of increasing height. -/
private theorem isPositiveFrame_line (t : ℝ) {d : ℝ} (hd : 0 < d) :
    IsPositiveFrame (Manifold3.realLine.toOther.orient t) fun _ => d := by
  unfold Manifold3.realLine
  rw [Manifold.Orientation.toOther_ofModel]
  show IsPositiveFrame (((Basis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)).orientation) fun _ => d
  rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
  simp [Basis.det_apply, Basis.toMatrix_apply, hd]

/-- **The column over a positive plane chart** is a positive embedding of space which carries
verticals to verticals. -/
theorem isVerticalChart_column (o : Manifold.Orientation (𝓡∂ 2) F)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : IsPositivePlaneChart o.toOther ψ) (c : ℝ) {r : ℝ}
    (hr : 0 < r) : IsVerticalChart o (column (ψ ∘ planePoint) c r) := by
  have hm := hψ.isPlaneChartMap
  have hd := mfderiv_columnChart hm c r
  refine ⟨⟨(isOpenEmbedding_columnChart hm hr.ne').1, contMDiff_columnChart hm c r, by simp,
    fun p => ?_⟩, fun p => ⟨r, hr, ?_⟩⟩
  · have h := (isPositiveFrame_prodOrientation_iff (o.toOther.orient (ψ (planePoint p)))
      (Manifold3.realLine.toOther.orient (c + r * p 2)) _ _).2
      (Or.inl ⟨hψ.2.2 (planePoint p), isPositiveFrame_line _ hr⟩)
    rw [show thickenedOrientation o = o.prod Manifold3.realLine from rfl,
      Manifold.Orientation.toOther_prod]
    refine Eq.mp (congrArg (IsPositiveFrame _) ?_) h
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ).surjective i
    rw [show differential (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (column (ψ ∘ planePoint) c r) p _ = _ from
      hd p _, prodFrame, comp_apply, Equiv.symm_apply_apply]
    rcases s with j | j
    · rw [show Fin.cast (by simp) (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inl j)) =
        Fin.castSucc (Fin.cast finrank_euclideanSpace_fin j) from Fin.ext rfl]
      have hk : ∀ k : Fin 2, planePoint (EuclideanSpace.single (Fin.castSucc k) (1 : ℝ)) =
          EuclideanSpace.single k 1 := fun k => by
        ext i; fin_cases i <;> fin_cases k <;> simp [planePoint]
      rw [hk]
      refine Prod.ext rfl ?_
      have h2 : (EuclideanSpace.single (Fin.castSucc (Fin.cast finrank_euclideanSpace_fin j))
          (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        simp only [PiLp.single_apply, ite_eq_right_iff]
        exact fun h => absurd h.symm (Fin.castSucc_ne_last _)
      rw [h2, mul_zero]
      rfl
    · rw [show Fin.cast (by simp) (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inr j)) = 2 from
        Fin.ext (by have hj : j.val = 0 := by have := j.isLt; simp at this; omega
                    simp [prodFrameEquiv, hj])]
      have : planePoint (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
        ext i; fin_cases i <;> simp [planePoint]
      rw [this]
      exact Prod.ext (map_zero (mfderiv (𝓡 2) (𝓡∂ 2) ψ (planePoint p))).symm (by simp)
  · refine (hd p vertical).trans ?_
    have : planePoint vertical = 0 := by
      ext i; fin_cases i <;> simp [planePoint, vertical]
    rw [this]
    exact Prod.ext (map_zero (mfderiv (𝓡 2) (𝓡∂ 2) ψ (planePoint p))) (by simp [vertical])

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Near the plane the coordinates of the cube change the heights affinely. -/
theorem cubeMap_low (k X Y : ℝ) {Z : ℝ} (h : |Z| ≤ 5 / 4) :
    cubeMap k !₂[X, Y, Z] = !₂[k * X, k * Y, (Z - cubeShift k X Y) / 32] := by
  have hg : cubeGate Z = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self Z, abs_nonneg Z])
  ext i
  fin_cases i <;> simp [cubeMap, cubeHeight, hg]

/-- The coordinates of the cube are an oriented ball. -/
theorem isOrientedBall_cubeMap {k : ℝ} (hk : 1 / 8 ≤ k) :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) (cubeMap k) := by
  have hc := isPositiveEmbedding_cubeMap hk
  refine ⟨hc.2.1, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_, hc.1.injective.injOn⟩
  rw [Manifold.Orientation.toOther_euclidean]
  exact hc.isOrientationPreserving

/-- **The coordinates of upright ribbons.**  In these coordinates of space the upright ribbons of
half width `ε` over the crossing and its smoothings in the cube are the standard pictures. -/
theorem exists_uprightMap {k ε : ℝ} (hk : 1 / 8 ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1 / 128) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) Θ ∧
      MapsTo Θ standardBall {q | ∀ i, |q i| ≤ 3 * k} ∧
      (∀ X, ∀ s ∈ Icc (-1 : ℝ) 1, Θ (overRibbon (X, s)) =
        !₂[k * X, 0, bend ((k * X) ^ 2)] + (ε * s) • vertical) ∧
      (∀ Y, ∀ s ∈ Icc (-1 : ℝ) 1,
        Θ (underRibbon (Y, s)) = !₂[0, k * Y, 0] + (ε * s) • vertical) ∧
      Θ '' (ribbonCrossing ∩ standardBall) =
        upright ε crossingModel ∩ {q | ∀ i, |q i| ≤ 3 * k} ∧
      Θ '' (ribbonASmoothing ∩ standardBall) =
        upright ε (profileModel 1 (cubeExcess k) (cubePlane k)) ∩ {q | ∀ i, |q i| ≤ 3 * k} ∧
      Θ '' (ribbonBSmoothing ∩ standardBall) =
        upright ε (profileModel (-1) (cubeExcess k) (cubePlane k)) ∩ {q | ∀ i, |q i| ≤ 3 * k} := by
  have hk0 : 0 < k := by linarith
  obtain ⟨ζ, hζ, hζ', hmono, hbd, hover, hunder, hflat⟩ :=
    Skein.Bridge.exists_thinHeight (w := 128 * ε) (by positivity) (by linarith)
  set T := Skein.Bridge.thinMap id ζ with hT
  have hTa : ∀ p, T p = !₂[p 0, p 1, ζ p] := fun p => rfl
  have hball : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) T := by
    refine ⟨(Skein.Bridge.contDiff_thinMap contDiff_id hζ).contMDiff, fun p =>
      Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_,
      (Skein.Bridge.injective_thinMap injective_id hmono).injOn⟩
    rw [Skein.Bridge.det_fderiv_thinMap contDiff_id hζ]
    simpa using hζ' p
  have hmaps : MapsTo T standardBall standardBall := fun p hp i => by
    fin_cases i
    exacts [hp 0, hp 1, hbd p (hp 2)]
  have hΘmaps : MapsTo (fun p => cubeMap k (T p)) standardBall {q | ∀ i, |q i| ≤ 3 * k} :=
    fun p hp => (cubeMap_image_standardBall hk).subset ⟨_, hmaps hp, rfl⟩
  have hb0 : bend 0 = 1 / 16 := by simp [bend, Real.smoothTransition.one_of_one_le]
  -- the two strands
  have hΘo : ∀ X, ∀ s ∈ Icc (-1 : ℝ) 1, cubeMap k (T (overRibbon (X, s))) =
      !₂[k * X, 0, bend ((k * X) ^ 2)] + (ε * s) • vertical := by
    intro X s hs
    have h1 : T (overRibbon (X, s)) = !₂[X, 0, hill X + 128 * ε * s / 4] := by
      rw [hTa]
      congr 1
      simpa [overRibbon] using hover X s (abs_le.2 hs)
    rw [h1, cubeMap_low]
    · ext i
      fin_cases i
      · simp [vertical]
      · simp [vertical]
      · simp [vertical, cubeShift, Skein.hill_zero]
        ring
    · have := abs_le.2 hs
      rw [abs_le]
      constructor <;> nlinarith [Skein.hill_nonneg X, Skein.hill_le_one X, hs.1, hs.2]
  have hΘu : ∀ Y, ∀ s ∈ Icc (-1 : ℝ) 1, cubeMap k (T (underRibbon (Y, s))) =
      !₂[0, k * Y, 0] + (ε * s) • vertical := by
    intro Y s hs
    have h1 : T (underRibbon (Y, s)) = !₂[0, Y, -hill Y + 128 * ε * s / 4] := by
      rw [hTa]
      congr 1
      simpa [underRibbon] using hunder Y s (abs_le.2 hs)
    rw [h1, cubeMap_low]
    · ext i
      fin_cases i
      · simp [vertical]
      · simp [vertical]
      · simp [vertical, cubeShift, Skein.hill_zero, hb0]
        ring
    · rw [abs_le]
      constructor <;> nlinarith [Skein.hill_nonneg Y, Skein.hill_le_one Y, hs.1, hs.2]
  -- the smoothings
  have hΘs : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) → ∀ x y z, |z| ≤ 1 / 4 →
      !₂[x, y, 0] ∈ smoothingCores κ → cubeMap k (T !₂[x, y, z]) =
        cubeMap k !₂[x, y, 0] + (ε * (4 * z)) • vertical := by
    intro κ hκ x y z hz hxy
    have hoff : (1 ≤ |x| ∨ 1 / 4 ≤ |y|) ∧ (1 ≤ |y| ∨ 1 / 4 ≤ |x|) := by
      have h := hxy.2
      simp only [Skein.OtherBridge.acrossCoord, Skein.OtherBridge.alongCoord,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      rcases hκ with rfl | rfl
      · exact Skein.Bridge.zeroArc_off_middle (by rwa [one_mul, add_comm] at h)
      · exact Skein.Bridge.inftyArc_off_middle (by
          rwa [neg_one_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at h)
    have h1 : T !₂[x, y, z] = !₂[x, y, 128 * ε * z] := by
      rw [hTa]
      congr 1
      simpa using hflat x y z hoff.1 hoff.2
    obtain ⟨z1, z2⟩ := abs_le.1 hz
    rw [h1, cubeMap_low, cubeMap_low]
    · ext i
      fin_cases i
      · simp [vertical]
      · simp [vertical]
      · simp [vertical]
        ring
    · norm_num
    · rw [abs_le]
      constructor <;> nlinarith
  have himage : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) →
      (fun p => cubeMap k (T p)) '' ({p | |p 2| ≤ 1 / 4 ∧ !₂[p 0, p 1, 0] ∈ smoothingCores κ} ∩
        standardBall) =
      upright ε (profileModel κ (cubeExcess k) (cubePlane k)) ∩ {q | ∀ i, |q i| ≤ 3 * k} := by
    intro κ hκ
    rw [← cubeMap_image_smoothingCores hk0]
    ext q
    constructor
    · rintro ⟨p, ⟨⟨hz, hc⟩, hp⟩, rfl⟩
      refine ⟨⟨_, ⟨_, hc, rfl⟩, 4 * p 2, ?_, ?_⟩, hΘmaps hp⟩
      · obtain ⟨z1, z2⟩ := abs_le.1 hz
        constructor <;> linarith
      · rw [← hΘs κ hκ _ _ _ hz hc]
        congr 2
        ext i
        fin_cases i <;> rfl
    · rintro ⟨⟨_, ⟨m, hm, rfl⟩, s, hs, rfl⟩, hq⟩
      have hm' : m = !₂[m 0, m 1, 0] := by
        ext i
        fin_cases i
        exacts [rfl, rfl, hm.1]
      have hz : |s / 4| ≤ 1 / 4 := by
        obtain ⟨s1, s2⟩ := hs
        rw [abs_le]
        constructor <;> linarith
      have hc : !₂[m 0, m 1, 0] ∈ smoothingCores κ := hm' ▸ hm
      have hle : ∀ x : ℝ, |k * x| ≤ 3 * k → |x| ≤ 3 := fun x hx => by
        rw [abs_mul, abs_of_pos hk0] at hx
        nlinarith
      refine ⟨!₂[m 0, m 1, s / 4], ⟨⟨hz, hc⟩, fun i => ?_⟩, ?_⟩
      · fin_cases i
        · exact hle _ (by simpa [vertical] using hq 0)
        · exact hle _ (by simpa [vertical] using hq 1)
        · exact hz.trans (by norm_num)
      · show cubeMap k (T _) = _
        rw [hΘs κ hκ _ _ _ hz hc, ← hm', mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  refine ⟨fun p => cubeMap k (T p), (isOrientedBall_cubeMap hk).comp_euclidean hball
    hmaps.image_subset, hΘmaps, hΘo, hΘu, ?_, ?_, ?_⟩
  · have hdiv : ∀ x : ℝ, k * (x / k) = x := fun x => mul_div_cancel₀ x hk0.ne'
    have hle : ∀ x : ℝ, |x| ≤ 3 * k → |x / k| ≤ 3 := fun x hx => by
      rwa [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
      refine ⟨?_, hΘmaps hpb⟩
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨s1, s2⟩ := abs_le.1 h2
        have hs : 4 * (p 2 - hill (p 0)) ∈ Icc (-1 : ℝ) 1 := by
          rw [hill]
          constructor <;> linarith
        have e : p = overRibbon (p 0, 4 * (p 2 - hill (p 0))) := by
          ext i
          fin_cases i
          exacts [rfl, h1, by simp [overRibbon]]
        show cubeMap k (T p) ∈ _
        rw [e, hΘo _ _ hs]
        exact ⟨_, .inl ⟨rfl, rfl⟩, _, hs, rfl⟩
      · obtain ⟨s1, s2⟩ := abs_le.1 h2
        have hs : 4 * (p 2 + hill (p 1)) ∈ Icc (-1 : ℝ) 1 := by
          rw [hill]
          constructor <;> linarith
        have e : p = underRibbon (p 1, 4 * (p 2 + hill (p 1))) := by
          ext i
          fin_cases i
          exacts [h1, rfl, by simp [underRibbon]]
        show cubeMap k (T p) ∈ _
        rw [e, hΘu _ _ hs]
        exact ⟨_, .inr ⟨rfl, rfl⟩, _, hs, rfl⟩
    · rintro ⟨⟨m, hm, s, hs, rfl⟩, hq⟩
      have hs4 : |s / 4| ≤ 1 / 4 := by
        obtain ⟨s1, s2⟩ := hs
        rw [abs_le]
        constructor <;> linarith
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hX : |m 0 / k| ≤ 3 := hle _ (by simpa [vertical] using hq 0)
        refine ⟨overRibbon (m 0 / k, s), ⟨.inl ⟨rfl, ?_⟩, fun i => ?_⟩, ?_⟩
        · simpa [overRibbon, hill] using hs4
        · fin_cases i
          · exact hX
          · simp [overRibbon]
          · obtain ⟨s1, s2⟩ := abs_le.1 hs4
            show |hill (m 0 / k) + s / 4| ≤ 3
            rw [abs_le]
            constructor <;> linarith [Skein.hill_nonneg (m 0 / k), Skein.hill_le_one (m 0 / k)]
        · show cubeMap k (T _) = _
          rw [hΘo _ _ hs, hdiv]
          congr 1
          ext i
          fin_cases i
          exacts [rfl, h1.symm, h2.symm]
      · have hY : |m 1 / k| ≤ 3 := hle _ (by simpa [vertical] using hq 1)
        refine ⟨underRibbon (m 1 / k, s), ⟨.inr ⟨rfl, ?_⟩, fun i => ?_⟩, ?_⟩
        · simpa [underRibbon, hill] using hs4
        · fin_cases i
          · simp [underRibbon]
          · exact hY
          · obtain ⟨s1, s2⟩ := abs_le.1 hs4
            show |-hill (m 1 / k) + s / 4| ≤ 3
            rw [abs_le]
            constructor <;> linarith [Skein.hill_nonneg (m 1 / k), Skein.hill_le_one (m 1 / k)]
        · show cubeMap k (T _) = _
          rw [hΘu _ _ hs, hdiv]
          congr 1
          ext i
          fin_cases i
          exacts [h1.symm, rfl, h2.symm]
  · rw [← himage 1 (.inl rfl)]
    congr 2
    ext p
    simp [smoothingCores, Skein.OtherBridge.acrossCoord, Skein.OtherBridge.alongCoord, add_comm]
  · rw [← himage (-1) (.inr rfl)]
    congr 2
    ext p
    simp [smoothingCores, Skein.OtherBridge.acrossCoord, Skein.OtherBridge.alongCoord, add_comm,
      sub_eq_add_neg]

end Published3.Links.Tangles
