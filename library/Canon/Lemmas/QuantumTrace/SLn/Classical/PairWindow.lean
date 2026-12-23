/-
Two ends of upward arcs as level legs in a box at the wall.
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartHalfDisc
import Canon.Lemmas.QuantumTrace.Lead.HeightSwap
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedPeel
import Canon.Lemmas.Skein.SLnCut.LevelClass

/-!
# Two ends of upward arcs in a box at the wall

In a thin chart at the wall the arcs of two ends are two straight lines and other arcs come only
near their own ends.  With heights which are flat near all ends and are `M + h i` at the two ends
the lifts are the webs of two level legs plugged into one web with windows at these two ends.

## Main definitions

* `Skein.RiseArcs.IsPairWindow`: the chart.
* `Skein.RiseArcs.windowHeight`: the heights.

## Main results

* `Skein.RiseArcs.exists_isPairWindow`: the chart, from two points of a chart at the wall.
* `Skein.RiseArcs.IsPairWindow.isApart`: the heights are apart.
* `Skein.RiseArcs.IsPairWindow.isBase`, `IsPairWindow.eqOn_plug`: the windows and the legs.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

open WebPicture WallTangle

/-- The tangent map of a chart at a wall with a shift of the heights keeps upward framing. -/
theorem tangentMap_wallChart_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {ψ : EuclideanHalfSpace 2 → S}
    (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) (M : ℝ) (p : EuclideanHalfSpace 2 × ℝ) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ fun x => M + x)
        ⟨p, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ =
      verticalCurve I (fun _ => ψ p.1) (fun _ => M + p.2) 0 := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ fun x => M + x) p
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = _
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => M + x :=
    (contDiff_const.add contDiff_id).contMDiff
  rw [mfderiv_prodMap (hψ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  refine Prod.ext ?_ ?_
  · exact map_zero (mfderiv (𝓡∂ 2) I ψ p.1)
  · show fderiv ℝ (fun x => M + x) p.2 1 = 1
    simp

/-- A point of a vertical curve depends on the position and the height only. -/
theorem verticalCurve_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {γ γ' : ℝ → S} {h h' : ℝ → ℝ} {t t' : ℝ} (e₁ : γ t = γ' t')
    (e₂ : h t = h' t') : verticalCurve I γ h t = verticalCurve I γ' h' t' :=
  congrArg (fun p : S × ℝ => Bundle.TotalSpace.mk' (E × ℝ)
    (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ((0 : E), (1 : ℝ))) (Prod.ext e₁ e₂)

/-- Translations are changes of height. -/
theorem isHeightChange_add (M : ℝ) : IsHeightChange fun x => M + x :=
  ⟨contDiff_const.add contDiff_id, fun x => by simp⟩

namespace RiseArcs

/-- The distance from an end. -/
theorem depth_eq_fromEnd (b : Bool) (t : ℝ) : depth b t = KRel.fromEnd b t := by
  cases b <;> rfl

/-- The depth at a given distance from an end is that distance. -/
theorem depth_fromEnd (b : Bool) (τ : ℝ) : depth b (KRel.fromEnd b τ) = τ := by
  rw [depth_eq_fromEnd, KRel.fromEnd_fromEnd]

/-- The depths from the two ends add up to one. -/
theorem depth_not (b : Bool) (t : ℝ) : depth (!b) t = 1 - depth b t := by
  cases b <;> simp [depth]

/-- The lines of the two ends. -/
def pairLine : Fin 2 → ℝ :=
  ![-1, 1]

/-- The lines of the two ends differ. -/
theorem injective_pairLine : Function.Injective pairLine := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pairLine]

/-- The lines of the two ends lie in `[-3, 3]`. -/
theorem abs_pairLine (i : Fin 2) : |pairLine i| ≤ 3 := by
  fin_cases i <;> norm_num [pairLine]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {m n : ℕ}

/-- The chart `ψ` at the wall shows the arcs of the ends `loc i` as the lines `pairLine i`, run
through with the speeds `κ i`, and other arcs come into it only near their ends on this wall. -/
structure IsPairWindow (o : Manifold.Orientation (𝓡∂ 2) S) (γ : Fin m → ℝ → S)
    (loc : Fin 2 → Fin m × Bool) (ψ : EuclideanHalfSpace 2 → S) (κ : Fin 2 → ℝ) : Prop where
  /-- The chart is a half-disc. -/
  halfDisc : IsOrientedHalfDisc o ψ
  /-- The speeds are positive. -/
  pos : ∀ i, 0 < κ i
  /-- The windows are short. -/
  le : ∀ i, κ i ≤ 1 / 18
  /-- The ends are different. -/
  injective : Function.Injective loc
  /-- The arcs are straight. -/
  straight : ∀ i, ∀ x ∈ Icc (0 : ℝ) 6,
    γ (loc i).1 (KRel.fromEnd (loc i).2 (κ i * x)) = ψ (halfPoint x (pairLine i))
  /-- The two lines are different. -/
  injOn : ∀ i, ∀ x ∈ Icc (0 : ℝ) 6, ∀ x' ∈ Icc (0 : ℝ) 6, ∀ y : ℝ, |y| ≤ 3 →
    ψ (halfPoint x' y) = ψ (halfPoint x (pairLine i)) → x' = x ∧ y = pairLine i
  /-- Other arcs come into the chart only near their ends on this wall. -/
  mem_imp : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 5, ∀ y : ℝ, |y| ≤ 3 →
    γ j t = ψ (halfPoint x y) →
    (∃ i, (loc i).1 = j ∧ ∃ x' ∈ Icc (0 : ℝ) 6, t = KRel.fromEnd (loc i).2 (κ i * x')) ∨
      ∃ e, (∀ i, loc i ≠ (j, e)) ∧ depth e t ≤ 1 / 3 ∧
        endWall (𝓡∂ 2) γ (j, e) = endWall (𝓡∂ 2) γ (loc 0)

/-- **A window at two points of a chart at the wall.** -/
theorem exists_isPairWindow [T2Space S] {ψ₀ : EuclideanHalfSpace 2 → S}
    (hψ₀ : IsOrientedHalfDisc o ψ₀) {γ : Fin m → ℝ → S} (hγ : IsArcs (𝓡∂ 2) γ)
    {a b : Fin m × Bool} (ha : γ a.1 (endTime a.2) = ψ₀ (halfPlanePt 0 (-1)))
    (hb : γ b.1 (endTime b.2) = ψ₀ (halfPlanePt 0 1))
    (hta : IsTransverseEnd (γ a.1) (endTime a.2)) (htb : IsTransverseEnd (γ b.1) (endTime b.2)) :
    ∃ ψ κ, IsPairWindow o γ ![a, b] ψ κ := by
  rw [← endParam_eq_endTime] at ha hta
  rw [← endParam_eq_endTime] at hb htb
  obtain ⟨ψs, ca, cb, hs⟩ := exists_isSwapChart_of_isOrientedHalfDisc hψ₀ hγ.contMDiffOn
    (fun j t ht h => (hγ.mem_boundary_iff j t ht).1 h) ha hb hta htb
  have hr : Real.sqrt (1 / 2) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hr2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hψ := hs.isOrientedHalfDisc.comp_halfPlaneSqueeze hr (by rw [hr2]; norm_num)
  have hsq : ∀ x y : ℝ, 0 ≤ x →
      halfPlaneSqueeze (Real.sqrt (1 / 2)) (halfPoint x y) = halfPlanePt (x / 2) y := by
    intro x y hx
    rw [show halfPoint x y = halfPlanePt x y from model_symm_eq_halfPlanePt hx y]
    refine PuncturedHalfPlane.ext_val ?_ ?_
    · rw [halfPlaneSqueeze_val_zero, hr2, halfPlanePt_val_zero, halfPlanePt_val_zero,
        max_eq_left hx, max_eq_left (by linarith)]
      ring
    · rw [halfPlaneSqueeze_val_one, halfPlanePt_val_one, halfPlanePt_val_one]
  have hmem : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 3 → |y| ≤ 3 → halfPlanePt x y ∈ standardHalfDisc := by
    intro x y hx hy l
    fin_cases l
    · change |(halfPlanePt x y).val 0| ≤ 3
      rw [halfPlanePt_val_zero, max_eq_left hx.1, abs_of_nonneg hx.1]
      exact hx.2
    · change |(halfPlanePt x y).val 1| ≤ 3
      rwa [halfPlanePt_val_one]
  have hne : a ≠ b := by
    rintro rfl
    have h : halfPlanePt 0 (-1) = halfPlanePt 0 1 :=
      hψ₀.2.2.1 (hmem _ _ ⟨le_rfl, by norm_num⟩ (by norm_num))
        (hmem _ _ ⟨le_rfl, by norm_num⟩ (by norm_num)) (ha.symm.trans hb)
    have := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
    simp only [halfPlanePt_val_one] at this
    norm_num at this
  have h2 : ∀ x ∈ Icc (0 : ℝ) 6, x / 2 ∈ Icc (0 : ℝ) 3 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨ψs ∘ halfPlaneSqueeze (Real.sqrt (1 / 2)), ![ca / 2, cb / 2], hψ, fun i => ?_,
    fun i => ?_, ?_, fun i x hx => ?_, fun i x hx x' hx' y hy he => ?_,
    fun j t ht x hx y hy he => ?_⟩
  · fin_cases i <;> simp [hs.pos_left, hs.pos_right]
  · fin_cases i
    · show ca / 2 ≤ 1 / 18
      linarith [hs.le_left]
    · show cb / 2 ≤ 1 / 18
      linarith [hs.le_right]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
  · rw [Function.comp_apply, hsq _ _ hx.1]
    fin_cases i
    · simpa [pairLine, show ca / 2 * x = ca * (x / 2) by ring] using (hs.left _ (h2 x hx)).symm
    · simpa [pairLine, show cb / 2 * x = cb * (x / 2) by ring] using (hs.right _ (h2 x hx)).symm
  · rw [Function.comp_apply, Function.comp_apply, hsq _ _ hx.1, hsq _ _ hx'.1] at he
    have h := hs.isOrientedHalfDisc.2.2.1 (hmem _ _ (h2 x' hx') hy)
      (hmem _ _ (h2 x hx) (abs_pairLine i)) he
    have e0 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
    have e1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
    simp only [halfPlanePt_val_zero, halfPlanePt_val_one,
      max_eq_left (h2 x hx).1, max_eq_left (h2 x' hx').1] at e0 e1
    exact ⟨by linarith, e1⟩
  · rw [Function.comp_apply, hsq _ _ hx.1] at he
    have hd : γ j t ∈ ψs '' standardHalfDisc :=
      ⟨_, hmem _ _ (h2 x ⟨hx.1, by linarith [hx.2]⟩) hy, he.symm⟩
    rcases hs.mem_imp j t ht hd with ⟨rfl, x', hx', rfl⟩ | ⟨rfl, x', hx', rfl⟩ |
      ⟨e, hea, heb, he3, hc⟩
    · exact .inl ⟨0, rfl, 2 * x', ⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
        congrArg _ (show ca * x' = ca / 2 * (2 * x') by ring)⟩
    · exact .inl ⟨1, rfl, 2 * x', ⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
        congrArg _ (show cb * x' = cb / 2 * (2 * x') by ring)⟩
    · refine .inr ⟨e, fun i => ?_, ?_, ?_⟩
      · fin_cases i
        · exact fun h => hea h.symm
        · exact fun h => heb h.symm
      · rwa [depth_eq_fromEnd, ← EndSwap.abs_sub_endParam e ht]
      · simpa [endWall, endParam_eq_endTime] using hc

/-- Heights which are flat near the ends, with the values `g`, except that near the ends `loc i`
they run from `M + h i` to `M` and back to `g (loc i)`. -/
def windowHeight (g : Fin m × Bool → ℝ) (loc : Fin 2 → Fin m × Bool) (κ : Fin 2 → ℝ) (M : ℝ)
    (h : Fin 2 → ℝ) (j : Fin m) (t : ℝ) : ℝ :=
  endFlatHeight (g (j, false)) (g (j, true)) t +
    ∑ i, if (loc i).1 = j then
      smoothTransition (5 - depth (loc i).2 t / κ i) *
        (M + h i * smoothTransition (5 / 2 - depth (loc i).2 t / κ i) - g (loc i))
    else 0

variable {g : Fin m × Bool → ℝ} {loc : Fin 2 → Fin m × Bool} {κ : Fin 2 → ℝ} {M : ℝ}
  {h : Fin 2 → ℝ} {γ : Fin m → ℝ → S} {ψ : EuclideanHalfSpace 2 → S}

/-- The heights with the two windows are smooth. -/
theorem contDiff_windowHeight (g : Fin m × Bool → ℝ) (loc : Fin 2 → Fin m × Bool)
    (κ : Fin 2 → ℝ) (M : ℝ) (h : Fin 2 → ℝ) (j : Fin m) :
    ContDiff ℝ ∞ (windowHeight g loc κ M h j) := by
  refine (contDiff_endFlatHeight _ _).add (ContDiff.sum fun i _ => ?_)
  by_cases hj : (loc i).1 = j
  · have hd : ContDiff ℝ ∞ fun t => depth (loc i).2 t / κ i := by
      cases (loc i).2
      · exact contDiff_id.div_const _
      · exact (contDiff_const.sub contDiff_id).div_const _
    simp only [if_pos hj]
    exact (smoothTransition.contDiff.comp (contDiff_const.sub hd)).mul
      ((contDiff_const.add (contDiff_const.mul
        (smoothTransition.contDiff.comp (contDiff_const.sub hd)))).sub contDiff_const)
  · simp only [if_neg hj]
    exact contDiff_const

/-- The flat height near an end. -/
theorem endFlatHeight_of_depth_le (g : Fin m × Bool → ℝ) (p : Fin m × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : depth p.2 t ≤ 1 / 3) :
    endFlatHeight (g (p.1, false)) (g (p.1, true)) t = g p := by
  refine endFlatHeight_eq_of_abs_le g p ?_
  rwa [EndSwap.abs_sub_endParam p.2 ht, ← depth_eq_fromEnd]

namespace IsPairWindow

/-- Away from the windows the height is flat. -/
theorem windowHeight_of_forall (hP : IsPairWindow o γ loc ψ κ) {j : Fin m} {t : ℝ}
    (ht : ∀ i, (loc i).1 = j → 5 * κ i ≤ depth (loc i).2 t) :
    windowHeight g loc κ M h j t = endFlatHeight (g (j, false)) (g (j, true)) t := by
  rw [windowHeight, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hj
  · rw [smoothTransition.zero_of_nonpos, zero_mul]
    have := (le_div_iff₀ (hP.pos i)).2 (ht i hj)
    linarith
  · rfl

/-- The height in a window. -/
theorem windowHeight_of_le (hP : IsPairWindow o γ loc ψ κ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : depth (loc i).2 t ≤ 6 * κ i) :
    windowHeight g loc κ M h (loc i).1 t = g (loc i) +
      smoothTransition (5 - depth (loc i).2 t / κ i) *
        (M + h i * smoothTransition (5 / 2 - depth (loc i).2 t / κ i) - g (loc i)) := by
  rw [windowHeight, endFlatHeight_of_depth_le g (loc i) ht (by linarith [hP.le i]),
    Finset.sum_eq_single i (fun i' _ hi => ?_) (fun hi => absurd (Finset.mem_univ i) hi),
    if_pos rfl]
  split_ifs with hj
  · have hb : (loc i').2 = !(loc i).2 := by
      have : (loc i').2 ≠ (loc i).2 := fun e => hi (hP.injective (Prod.ext hj e))
      revert this
      cases (loc i').2 <;> cases (loc i).2 <;> simp
    rw [hb, depth_not, smoothTransition.zero_of_nonpos, zero_mul]
    have : 5 ≤ (1 - depth (loc i).2 t) / κ i' := by
      rw [le_div_iff₀ (hP.pos i')]
      linarith [hP.le i, hP.le i']
    linarith
  · rfl

/-- In a window the height stays within the box. -/
theorem abs_windowHeight_sub_le (hP : IsPairWindow o γ loc ψ κ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : depth (loc i).2 t ≤ 6 * κ i) (hg : |g (loc i) - M| ≤ 3)
    (hh : |h i| ≤ 3) : |windowHeight g loc κ M h (loc i).1 t - M| ≤ 3 := by
  rw [hP.windowHeight_of_le i ht hd]
  generalize smoothTransition (5 - depth (loc i).2 t / κ i) = χ,
    hχ : smoothTransition (5 / 2 - depth (loc i).2 t / κ i) = s,
    (⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ :
      smoothTransition (5 - depth (loc i).2 t / κ i) ∈ Icc (0 : ℝ) 1) = hc
  have hs : s ∈ Icc (0 : ℝ) 1 := hχ ▸ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h1 : |h i * s| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans hh
  have := abs_interp_le hg h1 hc
  calc |g (loc i) + χ * (M + h i * s - g (loc i)) - M|
      = |(1 - χ) * (g (loc i) - M) + χ * (h i * s)| := congrArg _ (by ring)
    _ ≤ 3 := this

/-- The height at the ends. -/
theorem windowHeight_endTime (hP : IsPairWindow o γ loc ψ κ) (i : Fin 2) :
    windowHeight g loc κ M h (loc i).1 (endTime (loc i).2) = M + h i := by
  rw [hP.windowHeight_of_le i (endTime_mem _) (by rw [depth_endTime]; linarith [hP.pos i]),
    depth_endTime, zero_div, sub_zero, sub_zero, smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- At the other ends the heights are the given ones. -/
theorem windowHeight_endTime_of_ne (hP : IsPairWindow o γ loc ψ κ) {p : Fin m × Bool}
    (hp : ∀ i, loc i ≠ p) : windowHeight g loc κ M h p.1 (endTime p.2) = g p := by
  rw [hP.windowHeight_of_forall fun i hi => ?_,
    endFlatHeight_of_depth_le g p (endTime_mem _) (by rw [depth_endTime]; norm_num)]
  have hb : (loc i).2 = !p.2 := by
    have : (loc i).2 ≠ p.2 := fun e => hp i (Prod.ext hi e)
    revert this
    cases (loc i).2 <;> cases p.2 <;> simp
  rw [hb, depth_not, depth_endTime]
  linarith [hP.le i]

variable {η : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop}

/-- Another arc meeting a window is flat there, outside the box and on the side of the window
given by the relation. -/
theorem meeting (hP : IsPairWindow o γ loc ψ κ) (hs : IsSeparated (𝓡∂ 2) γ η above)
    (hout : ∀ p, (∀ i, loc i ≠ p) → endWall (𝓡∂ 2) γ p = endWall (𝓡∂ 2) γ (loc 0) →
      3 < |endHeight η p - M|)
    {i : Fin 2} {j : Fin m} (hj : (loc i).1 ≠ j) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hd : depth (loc i).2 t ≤ 5 * κ i)
    (he : γ (loc i).1 t = γ j t') :
    ∃ v, windowHeight (endHeight η) loc κ M h j t' = v ∧ 3 < |v - M| ∧
      (above (loc i).1 j → v < endHeight η (loc i)) ∧
      (above j (loc i).1 → endHeight η (loc i) < v) := by
  set x := depth (loc i).2 t / κ i with hx
  have hx5 : x ∈ Icc (0 : ℝ) 5 :=
    ⟨div_nonneg (depth_mem ht).1 (hP.pos i).le, by rw [hx, div_le_iff₀ (hP.pos i)]; linarith⟩
  have hx6 : x ∈ Icc (0 : ℝ) 6 := ⟨hx5.1, by linarith [hx5.2]⟩
  have htx : t = KRel.fromEnd (loc i).2 (κ i * x) := by
    rw [hx, mul_div_cancel₀ _ (hP.pos i).ne', depth_eq_fromEnd, KRel.fromEnd_fromEnd]
  have hpt : γ j t' = ψ (halfPoint x (pairLine i)) := by
    rw [← hP.straight i x hx6, ← htx, he]
  rcases hP.mem_imp j t' ht' x hx5 _ (abs_pairLine i) hpt with
    ⟨i', rfl, x', hx', rfl⟩ | ⟨e, hne, hde, hw⟩
  · rw [hP.straight i' x' hx'] at hpt
    have := (hP.injOn i x hx6 x' hx' _ (abs_pairLine i') hpt).2
    exact absurd (congrArg (fun k => (loc k).1) (injective_pairLine this)).symm hj
  · refine ⟨endHeight η (j, e), ?_, hout (j, e) hne hw,
      fun hab => hs.lt_of_above _ _ hab _ (endTime_mem _) _ (endTime_mem e),
      fun hab => hs.lt_of_above _ _ hab _ (endTime_mem e) _ (endTime_mem _)⟩
    rw [hP.windowHeight_of_forall fun i' hi' => ?_,
      endFlatHeight_of_depth_le _ (j, e) ht' hde]
    have hb : (loc i').2 = !e := by
      have : (loc i').2 ≠ e := fun e' => hne i' (Prod.ext hi' e')
      revert this
      cases (loc i').2 <;> cases e <;> simp
    rw [hb, depth_not]
    linarith [hP.le i']

/-- **The heights are apart**, for all values at the two ends within the box. -/
theorem isApart (hP : IsPairWindow o γ loc ψ κ) (hs : IsSeparated (𝓡∂ 2) γ η above)
    (hwidth : ∀ i, |endHeight η (loc i) - M| ≤ 3)
    (hout : ∀ p, (∀ i, loc i ≠ p) → endWall (𝓡∂ 2) γ p = endWall (𝓡∂ 2) γ (loc 0) →
      3 < |endHeight η p - M|)
    (hwall : ∀ i, endWall (𝓡∂ 2) γ (loc i) = endWall (𝓡∂ 2) γ (loc 0))
    (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h) :
    IsApart (𝓡∂ 2) γ (windowHeight (endHeight η) loc κ M h) above := by
  set w := windowHeight (endHeight η) loc κ M h
  have hflat : ∀ j t, t ∈ Icc (0 : ℝ) 1 → (∀ i, (loc i).1 = j → 5 * κ i ≤ depth (loc i).2 t) →
      ∃ r ∈ Icc (0 : ℝ) 1, w j t = (1 - r) * endHeight η (j, false) + r * endHeight η (j, true) :=
    fun j t _ hf => ⟨smoothTransition (3 * t - 1),
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
      (hP.windowHeight_of_forall hf).trans (by rw [endFlatHeight]; ring)⟩
  refine ⟨fun j => (contDiff_windowHeight _ _ _ _ _ j).contDiffOn, hs.above_or_above,
    fun j j' hne hab t ht t' ht' he => ?_, fun p q hpq hw => ?_⟩
  · by_cases hf : ∀ i, (loc i).1 = j → 5 * κ i ≤ depth (loc i).2 t
    · by_cases hf' : ∀ i, (loc i).1 = j' → 5 * κ i ≤ depth (loc i).2 t'
      · obtain ⟨r, hr, e⟩ := hflat j t ht hf
        obtain ⟨r', hr', e'⟩ := hflat j' t' ht' hf'
        have key : ∀ b b', endHeight η (j', b') < endHeight η (j, b) := fun b b' =>
          hs.lt_of_above j j' hab _ (endTime_mem b) _ (endTime_mem b')
        rw [e, e']
        have hlow : ∀ b, (1 - r') * endHeight η (j', false) + r' * endHeight η (j', true) <
            endHeight η (j, b) := fun b =>
          lt_of_le_of_lt (show _ ≤ max (endHeight η (j', false)) (endHeight η (j', true)) by
            have := mul_le_mul_of_nonneg_left (le_max_left (endHeight η (j', false))
              (endHeight η (j', true))) (sub_nonneg.2 hr'.2)
            have := mul_le_mul_of_nonneg_left (le_max_right (endHeight η (j', false))
              (endHeight η (j', true))) hr'.1
            linarith) (max_lt (key b false) (key b true))
        have := mul_le_mul_of_nonneg_left (min_le_left (endHeight η (j, false))
          (endHeight η (j, true))) (sub_nonneg.2 hr.2)
        have := mul_le_mul_of_nonneg_left (min_le_right (endHeight η (j, false))
          (endHeight η (j, true))) hr.1
        linarith [lt_min (hlow false) (hlow true)]
      · push Not at hf'
        obtain ⟨i, rfl, hd⟩ := hf'
        obtain ⟨v, hv, hvM, -, hlt⟩ := hP.meeting (h := h) hs hout hne.symm ht' ht hd.le he.symm
        have hb := abs_le.1 (hP.abs_windowHeight_sub_le (g := endHeight η) (M := M) (h := h) i
          ht' (by linarith [hP.pos i]) (hwidth i) (hh i))
        have hi := abs_le.1 (hwidth i)
        rw [show w j t = v from hv]
        rcases lt_abs.1 hvM with h1 | h1
        · linarith
        · linarith [hlt hab]
    · push Not at hf
      obtain ⟨i, rfl, hd⟩ := hf
      obtain ⟨v, hv, hvM, hlt, -⟩ := hP.meeting (h := h) hs hout hne ht ht' hd.le he
      have hb := abs_le.1 (hP.abs_windowHeight_sub_le (g := endHeight η) (M := M) (h := h) i
        ht (by linarith [hP.pos i]) (hwidth i) (hh i))
      have hi := abs_le.1 (hwidth i)
      rw [show w j' t' = v from hv]
      rcases lt_abs.1 hvM with h1 | h1
      · linarith [hlt hab]
      · linarith
  · by_cases hp : ∃ i, loc i = p <;> by_cases hq : ∃ i, loc i = q
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨i', rfl⟩ := hq
      simp only [w, hP.windowHeight_endTime]
      exact fun e => hpq (congrArg loc (hinj (add_left_cancel e)))
    · obtain ⟨i, rfl⟩ := hp
      simp only [not_exists] at hq
      simp only [w, hP.windowHeight_endTime, hP.windowHeight_endTime_of_ne hq]
      intro e
      have := hout q hq (hw.symm.trans (hwall i))
      rw [← e, add_sub_cancel_left] at this
      linarith [hh i]
    · obtain ⟨i', rfl⟩ := hq
      simp only [not_exists] at hp
      simp only [w, hP.windowHeight_endTime, hP.windowHeight_endTime_of_ne hp]
      intro e
      have := hout p hp (hw.trans (hwall i'))
      rw [e, add_sub_cancel_left] at this
      linarith [hh i']
    · simp only [not_exists] at hp hq
      simp only [w, hP.windowHeight_endTime_of_ne hp, hP.windowHeight_endTime_of_ne hq]
      exact hs.end_ne p q hpq hw

/-- The web with windows at the two ends. -/
theorem isBase (hP : IsPairWindow o γ loc ψ κ) (hγ : IsArcs (𝓡∂ 2) γ)
    (hs : IsSeparated (𝓡∂ 2) γ η above) (hwidth : ∀ i, |endHeight η (loc i) - M| ≤ 3)
    (hout : ∀ p, (∀ i, loc i ≠ p) → endWall (𝓡∂ 2) γ p = endWall (𝓡∂ 2) γ (loc 0) →
      3 < |endHeight η p - M|)
    (hwall : ∀ i, endWall (𝓡∂ 2) γ (loc i) = endWall (𝓡∂ 2) γ (loc 0))
    (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h) :
    IsBase o ψ (fun x => M + x) n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (fun j => verticalCurve (𝓡∂ 2) (γ j) (windowHeight (endHeight η) loc κ M h j))
      loc (fun i => 4 * κ i) pairLine where
  param := isWebParam hγ (hP.isApart hs hwidth hout hwall hh hinj)
  halfDisc := hP.halfDisc
  height := isHeightChange_add M
  loc_injective := hP.injective
  pos i := by linarith [hP.pos i]
  lt_half i := by linarith [hP.le i]
  germ i t ht hlo hhi := by
    obtain ⟨hlo, hhi⟩ : 3 * κ i ≤ depth (loc i).2 t ∧ depth (loc i).2 t ≤ 4 * κ i :=
      ⟨by linarith, hhi⟩
    set x := depth (loc i).2 t / κ i with hx
    have h3 : 3 ≤ x := by rw [hx, le_div_iff₀ (hP.pos i)]; linarith
    have h4 : x ≤ 4 := by rw [hx, div_le_iff₀ (hP.pos i)]; linarith
    have htx : t = KRel.fromEnd (loc i).2 (κ i * x) := by
      rw [hx, mul_div_cancel₀ _ (hP.pos i).ne', depth_eq_fromEnd, KRel.fromEnd_fromEnd]
    rw [legGerm, tangentMap_wallChart_shift hP.halfDisc.1]
    have hval : windowHeight (endHeight η) loc κ M h (loc i).1 t = M := by
      rw [hP.windowHeight_of_le i ht (by linarith [hP.pos i]), ← hx,
        smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hpos : γ (loc i).1 t = ψ (halfPoint x (pairLine i)) := by
      rw [← hP.straight i x ⟨by linarith, by linarith⟩, ← htx]
    refine verticalCurve_congr (hpos.trans ?_) (hval.trans (add_zero M).symm)
    show ψ (halfPoint x (pairLine i)) =
      ψ (halfPoint (4 * (depth (loc i).2 t / (4 * κ i))) (pairLine i))
    rw [show (4 : ℝ) * (depth (loc i).2 t / (4 * κ i)) = x by
      rw [hx]; field_simp]
  edge_mem_box j t ht p hp he := by
    obtain ⟨hp0, hpl, hph⟩ := hp
    have he1 : γ j t = ψ (halfPoint (p.1 0) (p.1 1)) := by
      refine (congrArg Prod.fst he).trans (congrArg ψ ?_)
      show (𝓡∂ 2).symm p.1 = _
      rw [halfPoint]
      congr 1
      ext l
      fin_cases l <;> rfl
    have he2 : windowHeight (endHeight η) loc κ M h j t = M + p.2 := congrArg Prod.snd he
    have hp3 : p.1 0 ≤ 3 := le_of_abs_le (hpl 0)
    rcases hP.mem_imp j t ht _ ⟨hp0, by linarith⟩ _ (hpl 1) he1 with
      ⟨i, rfl, x', hx', rfl⟩ | ⟨e, hne, hde, hw⟩
    · refine ⟨i, (loc i).2, rfl, ?_⟩
      rw [hP.straight i x' hx'] at he1
      have := (hP.injOn i x' hx' (p.1 0) ⟨hp0, by linarith⟩ _ (hpl 1) he1.symm).1
      rw [depth_fromEnd, ← this]
      nlinarith [hP.pos i]
    · exfalso
      rw [hP.windowHeight_of_forall fun i hi => ?_,
        endFlatHeight_of_depth_le _ (j, e) ht hde] at he2
      · have := hout (j, e) hne hw
        rw [he2, add_sub_cancel_left] at this
        linarith
      · have hb : (loc i).2 = !e := by
          have : (loc i).2 ≠ e := fun e' => hne i (Prod.ext hi e')
          revert this
          cases (loc i).2 <;> cases e <;> simp
        rw [hb, depth_not]
        linarith [hP.le i]
  window_mem_box i := by
    refine ⟨(!₂[0, pairLine i], h i), ⟨le_rfl, fun l => ?_, hh i⟩, ?_⟩
    · fin_cases l
      · simp
      · exact abs_pairLine i
    · refine Prod.ext ?_ (hP.windowHeight_endTime i)
      show γ (loc i).1 (endTime (loc i).2) = ψ (halfPoint 0 (pairLine i))
      rw [← hP.straight i 0 ⟨le_rfl, by norm_num⟩, mul_zero, KRel.fromEnd_zero,
        endParam_eq_endTime]
  circle_notMem_box i := i.elim0
  height_notMem p hp _ hw := by
    rintro ⟨r, hr, hre⟩
    have hcc : connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) =
        endWall (𝓡∂ 2) γ (loc 0) := by
      have h1 := connectedComponentIn_wallChart hP.halfDisc (x := (!₂[0, pairLine 0], (0 : ℝ)))
        rfl
      rw [endWall, ← endParam_eq_endTime, ← KRel.fromEnd_zero, ← mul_zero (κ 0),
        hP.straight 0 0 ⟨le_rfl, by norm_num⟩]
      exact h1.symm
    have h1 := hout p hp (hw.trans hcc)
    have h2 : windowHeight (endHeight η) loc κ M h p.1 (endTime p.2) = M + r := hre.symm
    rw [hP.windowHeight_endTime_of_ne hp] at h2
    rw [h2, add_sub_cancel_left] at h1
    linarith [abs_le.2 hr]

/-- **Plugged level legs are the lifts** with their heights at the two ends. -/
theorem eqOn_plug (hP : IsPairWindow o γ loc ψ κ) {h' : Fin 2 → ℝ}
    (hB : IsBase o ψ (fun x => M + x) n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (fun j => verticalCurve (𝓡∂ 2) (γ j) (windowHeight g loc κ M h j))
      loc (fun i => 4 * κ i) pairLine) (st : Fin 2 → Fin n) (j : Fin m) :
    EqOn
      (windowEdge ψ (fun x => M + x)
        (fun j => verticalCurve (𝓡∂ 2) (γ j) (windowHeight g loc κ M h j)) loc (fun i => 4 * κ i)
        (levelTangle (fun i => (loc i).2) pairLine pairLine h' st) j)
      (verticalCurve (𝓡∂ 2) (γ j) (windowHeight g loc κ M h' j)) (Icc 0 1) := by
  intro t ht
  by_cases hw : ∃ i b, loc i = (j, b) ∧ depth b t ≤ 4 * κ i
  · obtain ⟨i, b, hl, hd⟩ := hw
    obtain ⟨rfl, rfl⟩ : j = (loc i).1 ∧ b = (loc i).2 := by simp [hl]
    rw [hB.windowEdge_of_le hd]
    set x := depth (loc i).2 t / κ i with hx
    have h4 : x ≤ 4 := by rw [hx, div_le_iff₀ (hP.pos i)]; linarith
    have h0 : 0 ≤ x := div_nonneg (depth_mem ht).1 (hP.pos i).le
    have htx : t = KRel.fromEnd (loc i).2 (κ i * x) := by
      rw [hx, mul_div_cancel₀ _ (hP.pos i).ne', depth_eq_fromEnd, KRel.fromEnd_fromEnd]
    have hdw : 4 * depth (loc i).2 (windowTime (loc i).2 (4 * κ i) t) = x := by
      rw [depth_windowTime (show 0 < 4 * κ i by linarith [hP.pos i]), hx]
      field_simp
    have hval : windowHeight g loc κ M h' (loc i).1 t =
        M + h' i * smoothTransition (5 / 2 - x) := by
      rw [hP.windowHeight_of_le i ht (by linarith [hP.pos i]), ← hx,
        smoothTransition.one_of_one_le (by linarith)]
      ring
    have hpos : γ (loc i).1 t = ψ (halfPoint x (pairLine i)) := by
      rw [← hP.straight i x ⟨h0, by linarith⟩, ← htx]
    show tangentMap _ _ _ ⟨modelPoint (stagePoint (fun _ => pairLine i) (fun _ => h' i)
      (pairLine i) (4 * depth (loc i).2 (windowTime (loc i).2 (4 * κ i) t))),
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ = _
    rw [hdw, tangentMap_wallChart_shift hP.halfDisc.1]
    refine verticalCurve_congr (Eq.trans ?_ hpos.symm) hval.symm
    show ψ (halfPoint x (stageY (fun _ => pairLine i) (pairLine i) x)) = _
    simp [stageY]
  · rw [windowEdge, dif_neg hw]
    show verticalCurve _ _ _ t = _
    have : windowHeight g loc κ M h j t = windowHeight g loc κ M h' j t := by
      simp only [windowHeight]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hj
      · have hlt : 4 * κ i < depth (loc i).2 t := not_le.1 fun hle =>
          hw ⟨i, (loc i).2, Prod.ext hj rfl, hle⟩
        rw [smoothTransition.zero_of_nonpos (show 5 / 2 - depth (loc i).2 t / κ i ≤ 0 by
          have := (lt_div_iff₀ (hP.pos i)).2 hlt
          linarith), mul_zero, mul_zero]
      · rfl
    exact verticalCurve_congr rfl this

end IsPairWindow

end RiseArcs

end Skein
