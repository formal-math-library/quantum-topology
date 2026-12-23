/-
Primitives for `∂̄` with poles at given points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.Correctors
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CutOff
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts

/-!
# Primitives with poles

On a compact Riemann surface with given points on every component, a smooth form of type `(0, 1)`
which vanishes near the points is `∂̄` of a function which is meromorphic at the points.

## Main results

* `FarTopology.ConformalBlocks.exists_dbar_eq_off_points`: the primitive.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli
open scoped Topology ContDiff

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X]

/-- The Wirtinger derivative of a finite sum of multiples. -/
theorem wirtingerBar_sum_mul {ι : Type*} (s : Finset ι) {a : ι → ℂ} {F : ι → ℂ → ℂ} {z : ℂ}
    (hF : ∀ l ∈ s, DifferentiableAt ℝ (F l) z) :
    DifferentiableAt ℝ (fun w => ∑ l ∈ s, a l * F l w) z ∧
      wirtingerBar (fun w => ∑ l ∈ s, a l * F l w) z = ∑ l ∈ s, a l * wirtingerBar (F l) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2]
  | insert b s hb ih =>
    obtain ⟨h1, h2⟩ := ih fun l hl => hF l (Finset.mem_insert_of_mem hl)
    have h3 := (hF b (Finset.mem_insert_self b s)).const_mul (a b)
    simp only [Finset.sum_insert hb]
    refine ⟨h3.add h1, ?_⟩
    rw [(wirtinger_add h3 h1).2, h2, (wirtinger_const_mul _ (hF b (Finset.mem_insert_self b s))).2]

/-- **A primitive with poles.**  A form of type `(0, 1)` which vanishes near points meeting every
component is, off the points, `∂̄` of a function meromorphic at them. -/
theorem exists_dbar_eq_off_points {κ : Type*} [Finite κ] {x : κ → X} (hxi : Function.Injective x)
    (hx : ∀ y, ∃ j, x j ∈ connectedComponent y) {σ : atlas ℂ X → ℂ → ℂ}
    (hσ : σ ∈ zeroOneForms X)
    (hσ0 : ∀ j, σ (chartMem (x j)) =ᶠ[𝓝 (chartAt ℂ (x j) (x j))] 0) :
    ∃ h : X → ℂ,
      (∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ range x →
        DifferentiableAt ℝ (h ∘ e.1.symm) z ∧ wirtingerBar (h ∘ e.1.symm) z = σ e z) ∧
      ∀ j, _root_.MeromorphicAt (h ∘ (chartAt ℂ (x j)).symm) (chartAt ℂ (x j) (x j)) := by
  classical
  let := Fintype.ofFinite κ
  let e : κ → atlas ℂ X := fun j => chartMem (x j)
  let c : κ → ℂ := fun j => chartAt ℂ (x j) (x j)
  have hct : ∀ j, c j ∈ (e j).1.target := fun j => mem_chart_target ℂ (x j)
  have hcp : ∀ j, (e j).1.symm (c j) = x j := fun j =>
    (chartAt ℂ (x j)).left_inv (mem_chart_source ℂ (x j))
  -- discs about the points, free from the other points
  have hδ : ∀ j, ∃ δ > 0, closedBall (c j) δ ⊆ (e j).1.target ∧
      ∀ i, i ≠ j → x i ∉ (e j).1.symm '' closedBall (c j) δ := by
    intro j
    have hfin : (x '' {i | i ≠ j}).Finite := toFinite _
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem ((e j).1.open_target.mem_nhds (hct j))
        (((e j).1.continuousAt_symm (hct j)).preimage_mem_nhds
          (hfin.isClosed.isOpen_compl.mem_nhds (by
            rw [hcp j]
            rintro ⟨i, hi, hij⟩
            exact hi (hxi hij)))))
    refine ⟨δ, hδ, fun w hw => (hsub hw).1, ?_⟩
    rintro i hi ⟨w, hw, hwe⟩
    exact (hsub hw).2 ⟨i, hi, hwe.symm⟩
  choose δ hδ hδt hδx using hδ
  choose χ hχd hχs hχ1 using fun j => exists_cutOff (c j) (hδ j)
  obtain ⟨n, hn⟩ := exists_separating_circleIntegrals hx (r := fun j => δ j / 4)
    (fun j => by linarith [hδ j])
    (fun j => (closedBall_subset_closedBall (by linarith [hδ j])).trans (hδt j))
  let P : κ × Fin n → ℂ → ℂ := fun l w => ((w - c l.1) ^ (l.2.1 + 1))⁻¹
  have hP : ∀ l w, w ≠ c l.1 → AnalyticAt ℂ (P l) w := fun l w hw =>
    ((analyticAt_id.sub analyticAt_const).pow _).inv (pow_ne_zero _ (sub_ne_zero.2 hw))
  have hcut := fun l : κ × Fin n => cutOff_mul (e l.1) (hδ _) (hδt _) (hχd _) (hχs _)
    (hχ1 _) (P := P l) fun w _ hw => hP l w hw
  let φ : κ × Fin n → ℂ → ℂ := fun l w => wirtingerBar (χ l.1) w * P l w
  have hφb : ∀ l, tsupport (φ l) ⊆ closedBall (c l.1) (δ l.1) := fun l =>
    (hcut l).2.1.trans (closedBall_subset_closedBall (by linarith [hδ l.1]))
  have hφs : ∀ l, tsupport (φ l) ⊆ (e l.1).1.target := fun l => (hφb l).trans (hδt _)
  have hφc : ∀ l, HasCompactSupport (φ l) := fun l =>
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hcut l).2.1
  let τ : κ × Fin n → atlas ℂ X → ℂ → ℂ := fun l => chartForm (e l.1) (φ l)
  have hτm : ∀ l, τ l ∈ zeroOneForms X := fun l => chartForm_mem _ (hcut l).1 (hφc l) (hφs l)
  have hsep : ∀ θ ∈ holomorphicOneForms X, (∀ l, formPairing (τ l) θ = 0) → θ = 0 := by
    refine fun θ hθ h0 => hn θ hθ fun j i hi => ?_
    have h := h0 (j, ⟨i, hi⟩)
    simp only [τ] at h
    rw [formPairing_chartForm (φ := φ (j, ⟨i, hi⟩)) _ (hcut (j, ⟨i, hi⟩)).1 (hφc _) (hφs _) hθ]
      at h
    have hint := integral_wirtingerBar_mul_of_punctured (χ := χ j)
      (g := fun w => P (j, ⟨i, hi⟩) w * θ (e j) w) (c := c j)
      (r := δ j / 4) (R := δ j) (by linarith [hδ j]) ((hχd _).of_le (by simp))
      ((hχs _).trans (closedBall_subset_ball (by linarith [hδ j])))
      (fun w hw => by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 ((mem_closedBall.1 hw).trans_lt
          (by linarith [hδ j] : δ j / 4 < δ j / 2)))] with v hv
        exact hχ1 _ v hv)
      fun w hw => ((hP (j, ⟨i, hi⟩) w hw.2).differentiableAt.mul
        ((hθ (e j) (e j)).1.differentiableAt ((e j).1.open_target.mem_nhds
          (hδt _ (ball_subset_closedBall hw.1))))).differentiableWithinAt
    simp only [φ, mul_assoc] at h
    rw [h, mul_zero] at hint
    exact neg_eq_zero.1 hint.symm
  obtain ⟨d, θ, -, C, -, hsolve⟩ := exists_dbar_eq_sub_sum hτm hsep
  obtain ⟨a, u, hu, hdu, -⟩ := hsolve σ hσ
  let q : κ × Fin n → X → ℂ := fun l =>
    (e l.1).1.source.indicator fun y => χ l.1 ((e l.1).1 y) * P l ((e l.1).1 y)
  refine ⟨fun y => u y + ∑ l, a l * q l y, fun e' z hz hzx => ?_, fun j => ?_⟩
  · have hpiece : ∀ l, DifferentiableAt ℝ (q l ∘ e'.1.symm) z ∧
        wirtingerBar (q l ∘ e'.1.symm) z = τ l e' z := fun l =>
      (hcut l).2.2.2.2.2 e' z hz (by rw [hcp]; exact fun h => hzx ⟨l.1, h.symm⟩)
    obtain ⟨h1, h2⟩ := wirtingerBar_sum_mul Finset.univ (a := a) (F := fun l => q l ∘ e'.1.symm)
      fun l _ => (hpiece l).1
    refine ⟨(hu.differentiableAt e' hz).add h1, ?_⟩
    rw [show (fun y => u y + ∑ l, a l * q l y) ∘ e'.1.symm =
        fun w => u (e'.1.symm w) + ∑ l, a l * (q l ∘ e'.1.symm) w from rfl,
      (wirtinger_add (f := fun w => u (e'.1.symm w)) (hu.differentiableAt e' hz) h1).2, h2]
    have hue := congrFun (congrFun hdu e') z
    simp only [dbar, indicator_of_mem hz, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hue
    rw [show (fun w => u (e'.1.symm w)) = u ∘ e'.1.symm from rfl, hue,
      Finset.sum_congr rfl fun l _ => congrArg (a l * ·) (hpiece l).2]
    ring
  · set f : X → ℂ := fun y => u y + ∑ l, a l * q l y
    have hfar : ∀ l : κ × Fin n, l.1 ≠ j → ∀ᶠ w in 𝓝 (c j),
        (e j).1.symm w ∉ (e l.1).1.symm '' closedBall (c l.1) (δ l.1) := fun l hl => by
      show (e j).1.symm ⁻¹' ((e l.1).1.symm '' closedBall (c l.1) (δ l.1))ᶜ ∈ 𝓝 (c j)
      refine ((e j).1.continuousAt_symm (hct j)).preimage_mem_nhds
        (((isCompact_closedBall _ _).image_of_continuousOn
          ((e l.1).1.continuousOn_symm.mono (hδt l.1))).isClosed.isOpen_compl.mem_nhds ?_)
      rw [hcp]
      exact hδx l.1 j (Ne.symm hl)
    have hball : ball (c j) (δ j / 2) ∈ 𝓝 (c j) :=
      isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ j)))
    have hu0 : AnalyticAt ℂ (u ∘ (e j).1.symm) (c j) := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hball, (e j).1.open_target.mem_nhds (hct j), hσ0 j,
        eventually_all.2 fun l => eventually_imp_distrib_left.2 (hfar l)] with w hw hwt hw0 hwf
      refine differentiableAt_of_wirtingerBar_eq_zero (hu.differentiableAt (e j) hwt) ?_
      have hue := congrFun (congrFun hdu (e j)) w
      simp only [dbar, indicator_of_mem hwt, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hue
      rw [hue, show σ (e j) w = 0 from hw0, Finset.sum_eq_zero, sub_zero]
      intro l _
      by_cases hl : l.1 = j
      · obtain ⟨i, k⟩ := l
        subst hl
        simp only [τ]
        rw [chartForm_self _ (hφs (i, k))]
        exact mul_eq_zero_of_right _ ((hcut (i, k)).2.2.1 w hw)
      · simp only [τ]
        rw [chartForm_eq_zero_of_notMem _ _ fun h => hwf l hl (image_mono (hφb l) h), mul_zero]
    let g : κ × Fin n → ℂ → ℂ := fun l w => if l.1 = j then P l w else 0
    have hg : ∀ l, _root_.MeromorphicAt (fun w => a l * g l w) (c j) := fun l => by
      by_cases hl : l.1 = j
      · simp only [g, if_pos hl, P, hl]
        exact (MeromorphicAt.const _ _).mul
          (((MeromorphicAt.id (c j)).sub (MeromorphicAt.const (c j) _)).fun_pow _).inv
      · simp only [g, if_neg hl, mul_zero]
        exact MeromorphicAt.const _ _
    refine (hu0.meromorphicAt.add (MeromorphicAt.fun_sum (s := Finset.univ) fun l _ => hg l)).congr ?_
    refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
    filter_upwards [hball, eventually_all.2 fun l => eventually_imp_distrib_left.2 (hfar l)]
      with w hw hwf
    simp only [Pi.add_apply, Function.comp_apply]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => congrArg (a l * ·) ?_).symm
    by_cases hl : l.1 = j
    · obtain ⟨i, k⟩ := l
      subst hl
      simpa only [g, if_pos rfl, q] using (hcut (i, k)).2.2.2.2.1 w hw
    · simpa only [g, if_neg hl, q] using (hcut l).2.2.2.1 _ (hwf l hl)

end FarTopology.ConformalBlocks

end
