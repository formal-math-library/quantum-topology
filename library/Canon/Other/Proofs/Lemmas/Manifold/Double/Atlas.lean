import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.Double.SheetChart
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The double as a hypersurface of the product with the line

For a boundary function `τ` of a manifold `M` the points `(x, t)` with `t² = τ x` form the double
of `M`: the sheets `t ≥ 0` and `t ≤ 0` are two copies of `M` meeting along the boundary. Oriented
charts of `M`, read on the sheets and, with first coordinate `t`, across the seam, form an
oriented smooth atlas.

## Main definitions

* `Canon.SquareRootGraph τ`: the hypersurface, `Canon.SquareRootGraph.sheet` its two sheets;
* `Canon.SquareRootGraph.IsSheetChart`: its oriented charts.

## Main results

* `Canon.SquareRootGraph.exists_isSheetChart`: every point has a chart;
* `Canon.SquareRootGraph.exists_orientation`: the charts give an oriented smooth manifold.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type} [TopologicalSpace M]

/-- The points `(x, t)` of the product with the line with `t² = τ x`. -/
abbrev SquareRootGraph (τ : M → ℝ) : Type := {p : M × ℝ // p.2 ^ 2 = max (τ p.1) 0}

namespace SquareRootGraph

variable {τ : M → ℝ}

variable (τ) in
/-- The point of a sheet over `x`, the sheet being given by its sign. -/
def sheet (s : Bool) (x : M) : SquareRootGraph τ :=
  ⟨(x, bif s then √(max (τ x) 0) else -√(max (τ x) 0)), by
    cases s <;> simp [Real.sq_sqrt]⟩

omit [TopologicalSpace M] in
/-- A point with non-negative height lies on the positive sheet, one with non-positive height on
the negative one. -/
theorem sheet_fst_eq (z : SquareRootGraph τ) :
    (0 ≤ z.1.2 → sheet τ true z.1.1 = z) ∧ (z.1.2 ≤ 0 → sheet τ false z.1.1 = z) := by
  have h : |z.1.2| = √(max (τ z.1.1) 0) := by rw [← z.2, Real.sqrt_sq_eq_abs]
  refine ⟨fun hz => ?_, fun hz => ?_⟩ <;> refine Subtype.ext (Prod.ext rfl ?_) <;>
    simp only [sheet, cond_true, cond_false]
  · rw [← h, abs_of_nonneg hz]
  · rw [← h, abs_of_nonpos hz, neg_neg]

/-- The sheets are continuous. -/
theorem continuous_sheet (hτ : Continuous τ) (s : Bool) : Continuous (sheet τ s) := by
  refine Continuous.subtype_mk (continuous_id.prodMk ?_) _
  cases s <;> simp only [cond_true, cond_false]
  · exact (hτ.max continuous_const).sqrt.neg
  · exact (hτ.max continuous_const).sqrt

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (o : ManifoldOrientation (𝓡∂ 3) M)

/-- A chart of the hypersurface, smooth both ways through `M × ℝ`, whose inverse followed by the
projection to `M` preserves orientation over the positive sheet and reverses it over the negative
one. -/
structure IsSheetChart
    (Ψ : OpenPartialHomeomorph (SquareRootGraph τ) (EuclideanSpace ℝ (Fin 3))) : Prop where
  smooth : ∃ (O : Set (M × ℝ)) (F : M × ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen O ∧
    ContMDiffOn ((𝓡∂ 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F O ∧
    ∀ p ∈ Ψ.source, p.1 ∈ O ∧ Ψ p = F p.1
  smooth_symm : ContMDiffOn (𝓡 3) ((𝓡∂ 3).prod 𝓘(ℝ, ℝ)) ∞ (fun w => (Ψ.symm w).1) Ψ.target
  preserving : ∀ w ∈ Ψ.target, 0 < (Ψ.symm w).1.2 →
    PreservesOrientationAt (standardOrientation 3) o (fun v => (Ψ.symm v).1.1) w
  reversing : ∀ w ∈ Ψ.target, (Ψ.symm w).1.2 < 0 →
    PreservesOrientationAt (standardOrientation 3) (-o) (fun v => (Ψ.symm v).1.1) w

variable {o}

/-- A point off the seam has a chart. -/
theorem exists_isSheetChart_of_ne (hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ)
    (hτ0 : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M))
    (z : SquareRootGraph τ) (hz : z.1.2 ≠ 0) : ∃ Ψ, z ∈ Ψ.source ∧ IsSheetChart o Ψ := by
  set x := z.1.1
  have hmax : ∀ y, max (τ y) 0 = τ y := fun y => max_eq_left (hτ0 y).1
  obtain ⟨C, hC, hxC, -, -, hpos⟩ := exists_positiveChart o
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 3) (n := ∞) x) (mem_chart_source _ x)
  -- the part of the chart in the interior
  set U : Set M := C.source ∩ {y | 0 < τ y}
  have hU : IsOpen U := C.open_source.inter (isOpen_lt continuous_const hτ.continuous)
  have hCpos : ∀ y ∈ U, 0 < (C y).val 0 := fun y hy => lt_of_le_of_ne (C y).2 fun h =>
    (show 0 < τ y from hy.2).ne' ((hτ0 y).2.2 (by
      rw [manifoldBoundary_eq_boundary, mem_boundary_iff_chart_zero C hy.1]
      exact h.symm))
  have hxU : x ∈ U := ⟨hxC, lt_of_le_of_ne (hτ0 x).1 fun h => hz (by
    have := z.2
    rw [hmax, show τ z.1.1 = 0 from h.symm] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)⟩
  -- the sign of the sheet
  set s : Bool := decide (0 < z.1.2)
  set c : ℝ := bif s then 1 else -1
  set R := coordScale 0 c
  have hcc : c * c = 1 := by cases hs : s <;> simp [c, hs]
  have hRR : ∀ v, R (R v) = v := fun v => by
    ext l
    simp only [R, coordScale_apply]
    by_cases hl : l = 0
    · simp [hl, ← mul_assoc, hcc]
    · simp [hl]
  set T : Set (SquareRootGraph τ) := {p | p.1.1 ∈ U ∧ 0 < c * p.1.2}
  have hT : IsOpen T :=
    (hU.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_snd.comp
        continuous_subtype_val)))
  have hsheet : ∀ p ∈ T, sheet τ s p.1.1 = p := fun p hp => by
    have h2 : 0 < c * p.1.2 := hp.2
    cases hs : s <;> simp only [c, hs, cond_true, cond_false, one_mul, neg_mul] at h2
    · exact (sheet_fst_eq p).2 (by linarith)
    · exact (sheet_fst_eq p).1 h2.le
  have hsheetT : ∀ y ∈ U, sheet τ s y ∈ T := fun y hy => by
    refine ⟨hy, ?_⟩
    show 0 < c * (sheet τ s y).1.2
    have : 0 < √(max (τ y) 0) := Real.sqrt_pos.2 (by rw [hmax]; exact hy.2)
    cases hs : s <;> simp [sheet, c, hs, this]
  set V : Set (EuclideanSpace ℝ (Fin 3)) :=
    {w | 0 < R w 0 ∧ (𝓡∂ 3).symm (R w) ∈ C.target ∩ C.symm ⁻¹' U}
  have hV : IsOpen V := (isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp R.continuous)).inter
    ((C.isOpen_inter_preimage_symm hU).preimage ((𝓡∂ 3).continuous_symm.comp R.continuous))
  let Ψ : OpenPartialHomeomorph (SquareRootGraph τ) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun p => R (C p.1.1).val
      invFun := fun w => sheet τ s (C.symm ((𝓡∂ 3).symm (R w)))
      source := T
      target := V
      map_source' := fun p hp => by
        show 0 < R (R (C p.1.1).val) 0 ∧ (𝓡∂ 3).symm (R (R (C p.1.1).val)) ∈ _
        rw [hRR, show (𝓡∂ 3).symm (C p.1.1).val = C p.1.1 from (𝓡∂ 3).left_inv _]
        exact ⟨hCpos _ hp.1, C.map_source hp.1.1, by
          rw [mem_preimage, C.left_inv hp.1.1]; exact hp.1⟩
      map_target' := fun w hw => hsheetT _ hw.2.2
      left_inv' := fun p hp => by
        show sheet τ s (C.symm ((𝓡∂ 3).symm (R (R (C p.1.1).val)))) = p
        rw [hRR, show (𝓡∂ 3).symm (C p.1.1).val = C p.1.1 from (𝓡∂ 3).left_inv _,
          C.left_inv hp.1.1]
        exact hsheet p hp
      right_inv' := fun w hw => by
        show R (C (C.symm ((𝓡∂ 3).symm (R w)))).val = w
        rw [chart_symm_model_symm hw.1.le hw.2.1, hRR]
      open_source := hT
      open_target := hV
      continuousOn_toFun := R.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
        (C.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
          fun p hp => hp.1.1))
      continuousOn_invFun := (continuous_sheet hτ.continuous s).comp_continuousOn
        (C.continuousOn_symm.comp ((𝓡∂ 3).continuous_symm.comp R.continuous).continuousOn
          fun w hw => hw.2.1) }
  have hzT : z ∈ Ψ.source := by
    refine ⟨hxU, ?_⟩
    show 0 < c * z.1.2
    rcases lt_or_gt_of_ne hz with h | h
    · simp [c, s, h.not_gt, h]
    · simp [c, s, h]
  have hfst : ∀ w, (Ψ.symm w).1.1 = C.symm ((𝓡∂ 3).symm (R w)) := fun w => rfl
  have hφ : ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ (fun w => C.symm ((𝓡∂ 3).symm (R w))) V :=
    (contMDiffOn_chart_symm_model hC).comp R.contDiff.contMDiff.contMDiffOn
      fun w hw => ⟨hw.2.1, hw.1.le⟩
  refine ⟨Ψ, hzT, ⟨⟨C.source ×ˢ univ, fun q => R (C q.1).val,
    C.open_source.prod isOpen_univ, ?_, fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, rfl⟩⟩, ?_, ?_, ?_⟩⟩
  · exact R.contDiff.contMDiff.comp_contMDiffOn ((𝓡∂ 3).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hC).comp contMDiff_fst.contMDiffOn fun q hq => hq.1))
  · refine hφ.prodMk (fun w hw => ?_)
    have hy : 0 < max (τ (C.symm ((𝓡∂ 3).symm (R w)))) 0 := by
      rw [hmax]; exact hw.2.2.2
    have hsq : ContMDiffWithinAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun v => √(τ (C.symm ((𝓡∂ 3).symm (R v))))) V w :=
      (Real.contDiffAt_sqrt (n := ∞) (by rw [hmax] at hy; exact hy.ne')).contMDiffAt
        |>.comp_contMDiffWithinAt w ((hτ.comp_contMDiffOn hφ) w hw)
    have key : ∀ v, (sheet τ s (C.symm ((𝓡∂ 3).symm (R v)))).1.2 =
        c * √(τ (C.symm ((𝓡∂ 3).symm (R v)))) := fun v => by
      cases hs : s <;> simp [sheet, c, hs, hmax]
    refine ((contMDiffWithinAt_const (c := c)).mul hsq).congr (fun v _ => key v) (key w)
  all_goals
    intro w hw ht
    have hwU : C.symm ((𝓡∂ 3).symm (R w)) ∈ U := hw.2.2
    have hsgn : 0 < c * (Ψ.symm w).1.2 := (Ψ.map_target hw).2
    have hnear : ∀ᶠ v in 𝓝 w, 0 < R v 0 := by
      filter_upwards [hV.mem_nhds hw] with v hv using hv.1
    have hCs : PreservesOrientationAt (ManifoldOrientation.halfSpace 3) o C.symm
        ((𝓡∂ 3).symm (R w)) := by
      have := preservesOrientationAt_chart_symm o hC hwU.1 (hpos _ hwU.1)
      rwa [C.right_inv hw.2.1] at this
    have hcd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) C.symm ((𝓡∂ 3).symm (R w)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hC).contMDiffAt
        (C.open_target.mem_nhds hw.2.1)).mdifferentiableAt (by simp)
    have hRd : MDifferentiableAt (𝓡 3) (𝓡∂ 3) ((𝓡∂ 3).symm ∘ R) w :=
      (hasMFDerivAt_toHalfSpace R.hasFDerivAt hnear).mdifferentiableAt
  · have hc : c = 1 := by
      cases hs : s <;> simp [c, hs] at hsgn ⊢
      linarith
    refine hCs.comp (g := C.symm) (f := (𝓡∂ 3).symm ∘ R) ?_ hcd hRd
    exact (preservesOrientationAt_toHalfSpace R.hasFDerivAt hnear).1
      (by rw [det_coordScale, hc]; norm_num)
  · have hc : c = -1 := by
      cases hs : s <;> simp [c, hs] at hsgn ⊢
      linarith
    refine (preservesOrientationAt_neg_neg_iff.2 hCs).comp (g := C.symm)
      (f := (𝓡∂ 3).symm ∘ R) ?_ hcd hRd
    exact (preservesOrientationAt_toHalfSpace R.hasFDerivAt hnear).2
      (by rw [det_coordScale, hc]; norm_num)

/-- A point of the seam has a chart, with the height as its first coordinate. -/
theorem exists_isSheetChart_of_eq (hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ)
    (hτ0 : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M))
    (hτd : ∀ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, ∀ x ∈ e.source, x ∈ manifoldBoundary 3 M →
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasFDerivWithinAt (τ ∘ e.symm ∘ (𝓡∂ 3).symm) L
          ((𝓡∂ 3).symm ⁻¹' e.target ∩ upperHalf) (e x).val ∧
        ∀ v, L v = 0 → coordProj 0 v = v)
    (z : SquareRootGraph τ) (hz : z.1.2 = 0) : ∃ Ψ, z ∈ Ψ.source ∧ IsSheetChart o Ψ := by
  set x := z.1.1
  have hmax : ∀ y, max (τ y) 0 = τ y := fun y => max_eq_left (hτ0 y).1
  have hx : τ x = 0 := by
    have := z.2
    rw [hmax, hz] at this
    simpa using this.symm
  obtain ⟨C, hC, hxC, hC0, hpos⟩ := exists_positiveChart_boundaryFunction o hτ hτ0 hτd hx
  set Q : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 3 := (𝓡∂ 3).symm ∘ squareFirst
  have hQ : Continuous Q := (𝓡∂ 3).continuous_symm.comp contDiff_squareFirst.continuous
  have hnn : ∀ w, squareFirst w ∈ upperHalf := fun w =>
    show 0 ≤ squareFirst w 0 by simp [squareFirst_apply, sq_nonneg]
  set V : Set (EuclideanSpace ℝ (Fin 3)) := Q ⁻¹' C.target
  let Φ : M × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    (C q.1).val + (q.2 - τ q.1) • EuclideanSpace.single 0 1
  -- the height of the point over a point of the chart
  have hval : ∀ w ∈ V, (C (C.symm (Q w))).val = squareFirst w := fun w hw =>
    chart_symm_model_symm (hnn w) hw
  have ht : ∀ w ∈ V, τ (C.symm (Q w)) = w 0 ^ 2 := fun w hw => by
    rw [← hC0 _ (C.map_target hw), hval w hw, squareFirst_apply, if_pos rfl]
  have hinv : ∀ w ∈ V, (sheet τ (decide (0 ≤ w 0)) (C.symm (Q w))).1.2 = w 0 := fun w hw => by
    by_cases h : 0 ≤ w 0
    · simp [sheet, h, ht w hw, Real.sqrt_sq]
    · simp [sheet, h, ht w hw, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.1 h),
        max_eq_left (sq_nonneg (w 0))]
  have hsq : ∀ p : SquareRootGraph τ, p.1.1 ∈ C.source →
      squareFirst (Φ p.1) = (C p.1.1).val := fun p hp => by
    have hp2 : p.1.2 ^ 2 = τ p.1.1 := p.2.trans (hmax _)
    ext l
    rw [squareFirst_apply]
    by_cases hl : l = 0
    · subst hl
      simp [Φ, hC0 _ hp, hp2]
    · simp [Φ, hl]
  let Ψ : OpenPartialHomeomorph (SquareRootGraph τ) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun p => Φ p.1
      invFun := fun w => sheet τ (decide (0 ≤ w 0)) (C.symm (Q w))
      source := {p | p.1.1 ∈ C.source}
      target := V
      map_source' := fun p hp => by
        show (𝓡∂ 3).symm (squareFirst (Φ p.1)) ∈ C.target
        rw [hsq p hp, show (𝓡∂ 3).symm (C p.1.1).val = C p.1.1 from (𝓡∂ 3).left_inv _]
        exact C.map_source hp
      map_target' := fun w hw => C.map_target hw
      left_inv' := fun p hp => by
        have hfst : C.symm (Q (Φ p.1)) = p.1.1 := by
          show C.symm ((𝓡∂ 3).symm (squareFirst (Φ p.1))) = _
          rw [hsq p hp, show (𝓡∂ 3).symm (C p.1.1).val = C p.1.1 from (𝓡∂ 3).left_inv _,
            C.left_inv hp]
        have h0 : Φ p.1 0 = p.1.2 := by simp [Φ, hC0 _ hp]
        show sheet τ (decide (0 ≤ Φ p.1 0)) (C.symm (Q (Φ p.1))) = p
        rw [hfst, h0]
        by_cases h : 0 ≤ p.1.2
        · simpa [h] using (sheet_fst_eq p).1 h
        · simpa [h] using (sheet_fst_eq p).2 (not_le.1 h).le
      right_inv' := fun w hw => by
        show (C (C.symm (Q w))).val + ((sheet τ (decide (0 ≤ w 0)) (C.symm (Q w))).1.2 -
          τ (C.symm (Q w))) • EuclideanSpace.single 0 1 = w
        rw [hinv w hw, ht w hw, hval w hw]
        ext l
        by_cases hl : l = 0
        · subst hl
          simp [squareFirst_apply]
        · simp [squareFirst_apply, hl]
      open_source := C.open_source.preimage (continuous_fst.comp continuous_subtype_val)
      open_target := C.open_target.preimage hQ
      continuousOn_toFun := by
        refine ContinuousOn.add (continuous_subtype_val.comp_continuousOn (C.continuousOn.comp
          (continuous_fst.comp continuous_subtype_val).continuousOn fun p hp => hp)) ?_
        exact (((continuous_snd.sub (hτ.continuous.comp continuous_fst)).comp
          continuous_subtype_val).smul continuous_const).continuousOn
      continuousOn_invFun := by
        refine (Topology.IsInducing.subtypeVal
          (t := {q : M × ℝ | q.2 ^ 2 = max (τ q.1) 0})).continuousOn_iff.2 ?_
        exact ((C.continuousOn_symm.comp hQ.continuousOn fun w hw => hw).prodMk
          (PiLp.continuous_apply 2 _ 0).continuousOn).congr fun w hw =>
            Prod.ext rfl (hinv w hw) }
  have hzs : z ∈ Ψ.source := hxC
  refine ⟨Ψ, hzs, ⟨⟨C.source ×ˢ univ, Φ, C.open_source.prod isOpen_univ, ?_,
    fun p hp => ⟨⟨hp, mem_univ _⟩, rfl⟩⟩, ?_, ?_, ?_⟩⟩
  · exact ((𝓡∂ 3).contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hC).comp
      contMDiff_fst.contMDiffOn fun q hq => hq.1)).add
        ((contMDiff_snd.sub (hτ.comp contMDiff_fst)).smul contMDiff_const).contMDiffOn
  · exact (((contMDiffOn_chart_symm_model hC).comp contDiff_squareFirst.contMDiff.contMDiffOn
      fun w hw => ⟨hw, hnn w⟩).prodMk
        (contDiff_piLp_apply 2).contMDiff.contMDiffOn).congr fun w hw => Prod.ext rfl (hinv w hw)
  all_goals
    intro w hw hw0
    rw [show (Ψ.symm w).1.2 = w 0 from hinv w hw] at hw0
    have hne : w 0 ≠ 0 := by linarith [hw0]
    have hnear : ∀ᶠ v in 𝓝 w, 0 < squareFirst v 0 := by
      filter_upwards [(PiLp.continuous_apply 2 _ 0).continuousAt.eventually_ne hne] with v hv
      simp [squareFirst_apply]
      positivity
    have hCs : PreservesOrientationAt (ManifoldOrientation.halfSpace 3) o C.symm (Q w) := by
      have := preservesOrientationAt_chart_symm o hC (C.map_target hw) (hpos _ (C.map_target hw))
      rwa [C.right_inv hw] at this
    have hcd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) C.symm (Q w) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hC).contMDiffAt
        (C.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
    have hQd : MDifferentiableAt (𝓡 3) (𝓡∂ 3) Q w :=
      (hasMFDerivAt_toHalfSpace (hasFDerivAt_squareFirst w) hnear).mdifferentiableAt
  · refine hCs.comp (g := C.symm) (f := Q) ?_ hcd hQd
    exact (preservesOrientationAt_toHalfSpace (hasFDerivAt_squareFirst w) hnear).1
      (by rw [det_coordScale]; linarith)
  · refine (preservesOrientationAt_neg_neg_iff.2 hCs).comp (g := C.symm) (f := Q) ?_ hcd hQd
    exact (preservesOrientationAt_toHalfSpace (hasFDerivAt_squareFirst w) hnear).2
      (by rw [det_coordScale]; linarith)

/-- Every point has a chart. -/
theorem exists_isSheetChart (hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ)
    (hτ0 : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M))
    (hτd : ∀ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, ∀ x ∈ e.source, x ∈ manifoldBoundary 3 M →
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasFDerivWithinAt (τ ∘ e.symm ∘ (𝓡∂ 3).symm) L
          ((𝓡∂ 3).symm ⁻¹' e.target ∩ upperHalf) (e x).val ∧
        ∀ v, L v = 0 → coordProj 0 v = v)
    (z : SquareRootGraph τ) : ∃ Ψ, z ∈ Ψ.source ∧ IsSheetChart o Ψ :=
  if hz : z.1.2 = 0 then exists_isSheetChart_of_eq hτ hτ0 hτd z hz
  else exists_isSheetChart_of_ne hτ hτ0 z hz

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- On a manifold with a boundary function the points off the seam are dense. -/
theorem dense_height_ne_zero [T2Space M] [SecondCountableTopology M] (hτ : Continuous τ)
    (hτ0 : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M)) :
    Dense {z : SquareRootGraph τ | z.1.2 ≠ 0} := by
  intro z
  set s : Bool := decide (0 ≤ z.1.2)
  have hz : sheet τ s z.1.1 = z := by
    by_cases h : 0 ≤ z.1.2
    · simpa [s, h] using (sheet_fst_eq z).1 h
    · simpa [s, h] using (sheet_fst_eq z).2 (not_le.1 h).le
  have hd : z.1.1 ∈ closure (manifoldInterior 3 M) :=
    (isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3) (M := M)).dense_manifoldInterior _
  rw [← hz]
  refine map_mem_closure (continuous_sheet hτ s) hd fun y hy => ?_
  have hy0 : 0 < √(max (τ y) 0) := Real.sqrt_pos.2 <| lt_max_of_lt_left <|
    lt_of_le_of_ne (hτ0 y).1 fun h => absurd hy ((hτ0 y).2.1 h.symm)
  cases hs : s <;> simp [sheet, hy0.ne']

/-- The charts of an atlas of sheet charts change smoothly and preserve the standard orientation,
so they give the hypersurface an oriented smooth structure. -/
theorem exists_orientation [T2Space M] [SecondCountableTopology M]
    (hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ)
    (hτ0 : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M))
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ)]
    (hat : ∀ Ψ ∈ atlas (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ), IsSheetChart o Ψ) :
    ∃ (_ : IsManifold (𝓡 3) ∞ (SquareRootGraph τ))
      (oD : ManifoldOrientation (𝓡 3) (SquareRootGraph τ)),
      ∀ z, oD.orient z = euclideanOrientation 3 := by
  have htr : ∀ {Ψ Ψ' : OpenPartialHomeomorph (SquareRootGraph τ) (EuclideanSpace ℝ (Fin 3))},
      IsSheetChart o Ψ → IsSheetChart o Ψ' →
      ContDiffOn ℝ ∞ (Ψ' ∘ Ψ.symm) (Ψ.target ∩ Ψ.symm ⁻¹' Ψ'.source) := fun {Ψ Ψ'} h h' => by
    obtain ⟨O, F, -, hF, hΨ'⟩ := h'.smooth
    refine ((hF.comp (h.smooth_symm.mono inter_subset_left) fun w hw => (hΨ' _ hw.2).1).congr
      fun w hw => (hΨ' _ hw.2).2).contDiffOn
  have hman : IsManifold (𝓡 3) ∞ (SquareRootGraph τ) := isManifold_of_contDiffOn _ _ _ <| by
    intro Ψ Ψ' hΨ hΨ'
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
    exact (htr (hat Ψ hΨ) (hat Ψ' hΨ')).mono fun w hw => hw
  refine ⟨hman, ⟨fun _ => euclideanOrientation 3, fun p => ?_⟩, fun _ => rfl⟩
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with q hq
  set Ψ := chartAt (EuclideanSpace ℝ (Fin 3)) q
  set Ψ' := chartAt (EuclideanSpace ℝ (Fin 3)) p
  have hΨ := hat Ψ (chart_mem_atlas _ q)
  have hΨ' := hat Ψ' (chart_mem_atlas _ p)
  set S := Ψ.target ∩ Ψ.symm ⁻¹' Ψ'.source
  set G := Ψ' ∘ Ψ.symm
  have hqS : Ψ q ∈ S := ⟨Ψ.map_source (mem_chart_source _ q), by
    rw [mem_preimage, Ψ.left_inv (mem_chart_source _ q)]; exact hq⟩
  have hS : IsOpen S := Ψ.isOpen_inter_preimage_symm Ψ'.open_source
  have hGs : ∀ v ∈ S, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G v := fun v hv =>
    ((htr hΨ hΨ').contMDiffOn).contMDiffAt (hS.mem_nhds hv)
  have hA : differential (𝓡 3) (𝓡 3) G (Ψ q) = tangentCoordChange (𝓡 3) q p q := by
    rw [tangentCoordChange_def, differential, mfderiv_eq_fderiv]
    simp [G, Ψ, Ψ', fderivWithin_univ]
  have hb : Function.Bijective (differential (𝓡 3) (𝓡 3) G (Ψ q)) := by
    rw [hA]
    exact ⟨Function.LeftInverse.injective (g := tangentCoordChange (𝓡 3) p q q)
        (tangentCoordChange_symm hq (mem_chart_source _ q)),
      Function.RightInverse.surjective (g := tangentCoordChange (𝓡 3) p q q)
        (tangentCoordChange_symm (mem_chart_source _ q) hq)⟩
  suffices PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) G (Ψ q) by
    show PreservesOrientation (tangentCoordChange (𝓡 3) q p q).toLinearMap _ _
    rw [← hA]
    exact this
  refine PreservesOrientationAt.of_frequently ((hGs _ hqS).of_le (by simp)) hb ?_
  -- off the seam the changes of charts preserve orientation
  have hd : ∃ᶠ y in 𝓝 q, y.1.2 ≠ 0 :=
    mem_closure_iff_frequently.1 (dense_height_ne_zero hτ.continuous hτ0 q)
  have hd' : ∃ᶠ y in 𝓝 q, y.1.2 ≠ 0 ∧ y ∈ Ψ.source ∩ Ψ'.source := hd.and_eventually
    ((Ψ.open_source.inter Ψ'.open_source).mem_nhds ⟨mem_chart_source _ q, hq⟩)
  refine (Ψ.continuousAt (mem_chart_source _ q)).tendsto.frequently (hd'.mono ?_)
  rintro y ⟨hy, hyΨ, hyΨ'⟩
  set v := Ψ y
  have hv : v ∈ S := ⟨Ψ.map_source hyΨ, by rw [mem_preimage, Ψ.left_inv hyΨ]; exact hyΨ'⟩
  have hGv : G v = Ψ' y := by simp [G, v, Ψ.left_inv hyΨ]
  have heq : (fun u => (Ψ.symm u).1.1) =ᶠ[𝓝 v] (fun u => (Ψ'.symm u).1.1) ∘ G :=
    eventually_of_mem (hS.mem_nhds hv) fun u hu => by
      simp [G, Function.comp_apply, Ψ'.left_inv hu.2]
  have hπ : MDifferentiableAt (𝓡 3) (𝓡∂ 3) (fun u => (Ψ'.symm u).1.1) (G v) := by
    rw [hGv]
    exact ((contMDiff_fst.comp_contMDiffOn hΨ'.smooth_symm).contMDiffAt
      (Ψ'.open_target.mem_nhds (Ψ'.map_source hyΨ'))).mdifferentiableAt (by simp)
  have hy1 : (Ψ.symm v).1.2 = y.1.2 := by rw [Ψ.left_inv hyΨ]
  have hy2 : (Ψ'.symm (G v)).1.2 = y.1.2 := by rw [hGv, Ψ'.left_inv hyΨ']
  rcases lt_or_gt_of_ne hy with h | h
  · exact (hGv.symm ▸ hΨ'.reversing (Ψ' y) (Ψ'.map_source hyΨ') (by
      rw [Ψ'.left_inv hyΨ']; exact h) :).of_comp_left
      ((hΨ.reversing v hv.1 (hy1 ▸ h)).congr heq.symm) hπ
      ((hGs v hv).mdifferentiableAt (by simp))
  · exact (hGv.symm ▸ hΨ'.preserving (Ψ' y) (Ψ'.map_source hyΨ') (by
      rw [Ψ'.left_inv hyΨ']; exact h) :).of_comp_left
      ((hΨ.preserving v hv.1 (hy1 ▸ h)).congr heq.symm) hπ
      ((hGs v hv).mdifferentiableAt (by simp))

end SquareRootGraph

end Canon
