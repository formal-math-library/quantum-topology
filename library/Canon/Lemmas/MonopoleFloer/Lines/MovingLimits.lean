/-
Limits of paths which follow the gradients of monopole Floer theory while the metric moves.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LineFlows
import Canon.Lemmas.MonopoleFloer.Lines.MovingPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.FlowBetween

/-!
# Limits of flows on moving cylinders

Let paths of pairs converge, up to gauge transformations of the slice.  If they move against the
gradients, up to terms which tend to zero, then the limit does so.  This holds for moving frames,
too.

## Main results

* `FurtherProofs.MonopoleKnot.timeDeriv_eq_of_tendsToPath`,
  `FurtherProofs.MonopoleKnot.timeDeriv_eq_of_gaugeField`: limits at one time, in one frame.
* `FurtherProofs.MonopoleKnot.DataPath.IsLineFlow.isFlowOn_transfer`: flows while the frames rest.
* `FurtherProofs.MonopoleKnot.DataPath.isLineFlow_of_tendsToPath`: **limits of flows are flows.**
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Frame

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {R : Y → ℍ[ℝ]}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y} {a b r : ℝ}

variable (he) in
omit [T2Space Y] in
include he in
/-- Products of the spinor with a function. -/
private theorem exists_fieldNorm_mul_le (hR : Continuous R) : ∃ C : ℝ, ∀ x : MonopoleFloer.Field Y,
    IsSmoothField x → fieldNorm e 0 (0, fun y => R y * x.2 y) ≤ C * fieldNorm e 0 x := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  refine ⟨|C|, fun x hx => le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (abs_nonneg C) (Real.sqrt_nonneg _)) ?_⟩
  rw [mul_pow, fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_const_mul]
  have h1 := hx.1.continuous
  have h2 := hx.2.continuous
  refine integral_mono (integrable_frameVolume he (by fun_prop)) (integrable_frameVolume he
    (by fun_prop)) fun y => ?_
  have h3 : ‖R y * x.2 y‖ ^ 2 ≤ |C| ^ 2 * ‖x.2 y‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    gcongr
    exact (hC y trivial).trans (le_abs_self C)
  have h4 : 0 ≤ |C| ^ 2 * ∑ i, x.1 y i ^ 2 := by positivity
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  rw [mul_add]
  linarith

include hu hu0

/-- At the time `r` let paths move against the gradient, up to the product of the spinor with the
function `R` and terms that tend to zero.  **Their limit does so** without these terms. -/
theorem timeDeriv_eq_of_tendsToPath [ConnectedSpace Y] (hq : IsTame he u q)
    (hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ R) (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    (h : TendsToPath e (Icc a b) z w) (hab : a + 1 ≤ b) (hr : r ∈ Icc a b)
    {f : ℕ → MonopoleFloer.Field Y} (hf : Tendsto (fun n => fieldNorm e 0 (f n)) atTop (𝓝 0))
    (heq : ∀ n, timeDeriv 1 (z n) r =
      (0, fun y => R y * (z n r).2 y) - gradient he u q (z n r) - f n) :
    timeDeriv 1 w r = (0, fun y => R y * (w r).2 y) - gradient he u q (w r) := by
  have hsub {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y) :
      IsSmoothField (x - y) := ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hlim {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
      (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (h : TendsToPath e (Icc a b) z w)
      (k : ℕ) : Tendsto (fun n => fieldNorm e k (z n r - w r)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun r hr => .of_forall fun n => hr.trans_le (Real.sqrt_nonneg _),
      fun ε hε => ?_⟩
    filter_upwards [h.eventually_fieldNorm_le he hz hw (left_mem_Icc.2 (by linarith))
      (right_mem_Icc.2 (by linarith)) hab k (half_pos hε)] with n hn
    exact (hn r hr).trans_lt (half_lt_self hε)
  have hd {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    MonopoleFloer.isSmoothFamily_timeDeriv hw 1
  have h1 := hlim (fun n => hd (hz n)) (hd hw) (h.timeDeriv (he := he) hz hw) 0
  have hx (n : ℕ) := isSmoothField_slice (hz n) r
  have hx0 := isSmoothField_slice hw r
  obtain ⟨ε, hε, C, -, hC⟩ := exists_fieldNorm_gradient_near hu hu0 hq le_rfl hx0
  have h2 : Tendsto (fun n => fieldNorm e 0 (gradient he u q (z n r) - gradient he u q (w r))) atTop
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => Real.sqrt_nonneg _) ?_
      ((hlim hz hw h 3).const_mul C |>.trans_eq (by rw [mul_zero]))
    filter_upwards [(hlim hz hw h 2).eventually_le_const hε] with n hn
    exact (fieldNorm_mono (by omega) _).trans (hC _ (hx n) hn)
  obtain ⟨C', hC'⟩ := exists_fieldNorm_mul_le he hR.continuous
  have h3 : Tendsto (fun n => fieldNorm e 0 (0, fun y => R y * (z n r - w r).2 y)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => hC' _ (hsub (hx n) hx0)) ?_
    simpa using (hlim hz hw h 0).const_mul C'
  have hm {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      IsSmoothField (0, fun y => R y * x.2 y) :=
    ⟨contMDiff_const, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hR hx.2⟩
  have hg {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : IsSmoothField (gradient he u q x) :=
    isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) hx
  have hv {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) := isSmoothField_slice (hd hw) r
  refine eq_of_fieldNorm_sub_le_zero he (hv hw) (hsub (hm hx0) (hg hx0)) (k := 0)
    (ge_of_tendsto' (((h3.add h2).add hf).add h1 |>.trans_eq (by simp)) fun n => ?_)
  have h4 : f n = (0, fun y => R y * (z n r).2 y) - gradient he u q (z n r) - timeDeriv 1 (z n) r :=
    by rw [heq, sub_sub_cancel]
  have h5 : timeDeriv 1 w r - ((0, fun y => R y * (w r).2 y) - gradient he u q (w r)) =
      (0, fun y => R y * (z n r - w r).2 y) - (gradient he u q (z n r) - gradient he u q (w r)) -
        f n - (timeDeriv 1 (z n) r - timeDeriv 1 w r) := by
    have h6 : ((0, fun y => R y * (z n r - w r).2 y) : MonopoleFloer.Field Y) =
        (0, fun y => R y * (z n r).2 y) - (0, fun y => R y * (w r).2 y) :=
      Prod.ext (sub_self _).symm (funext fun y => mul_sub _ _ _)
    rw [h4, h6]
    abel
  have hfn : IsSmoothField (f n) := h4 ▸ hsub (hsub (hm (hx n)) (hg (hx n))) (hv (hz n))
  have h7 {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y) :
      fieldNorm e 0 (x - y) ≤ fieldNorm e 0 x + fieldNorm e 0 y := by
    have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have h8 := fieldNorm_sub_le he hx h0 hy 0
    rwa [fieldNorm_sub_comm he h0 hy, sub_zero, sub_zero] at h8
  have h8 := hm (hsub (hx n) hx0)
  have h9 := hsub h8 (hsub (hg (hx n)) (hg hx0))
  rw [h5]
  exact (h7 (hsub h9 hfn) (hsub (hv (hz n)) (hv hw))).trans (add_le_add_left ((h7 h9 hfn).trans
    (add_le_add_left (h7 h8 (hsub (hg (hx n)) (hg hx0))) _)) _)

/-- **Limits up to gauge transformations** of paths which move against the gradient, if the values
`v n` of the perturbations approach those of `q`. -/
theorem timeDeriv_eq_of_gaugeField [ConnectedSpace Y] (hq : IsTame he u q)
    (hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ R) (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    (h : TendsToPath e (Icc a b) (fun n r => gaugeField he u (g n) (z n r)) w) (hab : a + 1 ≤ b)
    (hr : r ∈ Icc a b) {v : ℕ → MonopoleFloer.Field Y}
    (hv : Tendsto (fun n => fieldNorm e 0 (v n - q (z n r))) atTop (𝓝 0))
    (heq : ∀ n, timeDeriv 1 (z n) r =
      (0, fun y => R y * (z n r).2 y) - gradient he u (fun _ => v n) (z n r)) :
    timeDeriv 1 w r = (0, fun y => R y * (w r).2 y) - gradient he u q (w r) := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  refine timeDeriv_eq_of_tendsToPath hu hu0 hq hR (fun n => isSmoothFamily_gaugeField he hu hu0
    (hz n) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2) hw h hab hr
      (f := fun n => turnField he u (g n) (v n - q (z n r))) ?_ fun n => ?_
  · simpa only [fieldNorm_zero_turnField hu0 (hg _)] using hv
  · rw [timeDeriv_gaugeField he (g n) (hz n), heq,
      gradient_gaugeField hq hu0 hn (hg n) (isSmoothField_slice (hz n) r),
      gradient_eq_add he u (fun _ => v n), gradient_eq_add he u q]
    refine Prod.ext ?_ (funext fun y => ?_)
    · simp only [turnField, Prod.fst_sub, Prod.fst_add]
      abel
    · simp only [turnField, gaugeField, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply,
        SeibergWitten.spinorSMul, sub_mul, add_mul, mul_assoc]
      abel

end Frame

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}

/-- **While the frames rest** the path, in the frame of this time, is a trajectory. -/
theorem IsLineFlow.isFlowOn_transfer {σ : ℝ → V} {hσ : ContDiff ℝ ∞ σ}
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {I : Set ℝ}
    {z : ℝ → MonopoleFloer.Field Y} (h : (P.comp hσ).IsLineFlow p I z) {s : V}
    (hs : ∀ r ∈ I, σ r = s ∧ deriv σ r = 0) : IsFlowOn (P.isLocalFrameOn s) (P.datum s).field p I
      fun r => P.transfer (σ r) s (z r) := by
  refine ⟨isSmoothFamily_transfer_comp hσ contDiff_const h.1, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hs r hr
  have h3 := h.2 r hr
  have h4 : (P.comp hσ).rate r = 0 := by
    ext y i j
    have h6 : DifferentiableAt ℝ (fun s => frameMatrix (P.isLocalFrameOn (σ r)) (P.frame s) y i j)
        (σ r) := ((P.contMDiff_frameMatrix (σ r) i j).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) _
    exact (fderiv_comp_deriv r h6 (hσ.differentiable (by simp) r)).trans (by rw [h2, map_zero]; rfl)
  simp only [h4, Pi.zero_apply, map_zero, zero_mul] at h3
  subst h1
  have h5 : P.transfer (σ r) (σ r) (z r) = z r := transfer_self
  exact (h3.trans (zero_sub _)).trans (congrArg (fun x => -MonopoleFloer.gradient
    (P.isLocalFrameOn (σ r)) (P.datum (σ r)).field (p r) x) h5.symm)

/-- **Limits of flows on a moving cylinder** are flows, if the perturbations tend to the forms. -/
theorem isLineFlow_of_tendsToPath [MeasurableSpace Y] [BorelSpace Y] {σ : ℝ → V}
    {hσ : ContDiff ℝ ∞ σ} {t : V} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, (P.comp hσ).IsLineFlow (p n) univ (z n))
    {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
    (hw : IsSmoothFamily w) (h : TendsToPath (P.frame t) univ (fun n r => gaugeField
      (P.isLocalFrameOn t) (P.datum t).field (g n) (P.transfer (σ r) t (z n r))) w)
    (hp : ∀ r, Tendsto (fun n => fieldNorm (P.frame (σ r)) 0
      (p n r (z n r) - (P.form (σ r), 0))) atTop (𝓝 0)) :
    (P.comp hσ).IsLineFlow (fun r _ => (P.form (σ r), 0)) univ
      fun r => P.transfer t (σ r) (w r) := by
  have hq (s : V) : IsTame (P.isLocalFrameOn s) (P.datum s).field fun _ => (P.form s, 0) := by
    have hM := BorelSpace.measurable_eq (α := Y)
    subst hM
    exact P.isTame s
  refine ⟨isSmoothFamily_transfer_comp contDiff_const hσ hw, fun r _ => ?_⟩
  have hv (s : V) (n : ℕ) : IsSmoothFamily fun r => P.transfer (σ r) s (z n r) :=
    isSmoothFamily_transfer_comp hσ contDiff_const (hz n).1
  have h1 := (h.mono (subset_univ (Icc (r - 2) (r + 2)))).transfer (fun n =>
    isSmoothFamily_gaugeField (P.isLocalFrameOn t) (P.datum t).contMDiff_field
      (P.datum t).field_ne_zero (hv t n) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
        fun _ => (hg n).2) hw (σ r) (c := r - 1) (d := r + 1) (by linarith) (by linarith)
  simp only [transfer_gaugeField, transfer_transfer] at h1
  have hy : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (r, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hR := (P.comp hσ).contMDiff_rateTerm.comp hy
  have hs (x : MonopoleFloer.Field Y) : P.transfer (σ r) (σ r) x = x := transfer_self
  have h2 (n : ℕ) : timeDeriv 1 (fun r' => P.transfer (σ r') (σ r) (z n r')) r =
      (0, fun y => rateTerm ((P.comp hσ).rate r y) * (P.transfer (σ r) (σ r) (z n r)).2 y) -
        MonopoleFloer.gradient (P.isLocalFrameOn (σ r)) (P.datum (σ r)).field
          (fun _ => p n r (z n r)) (P.transfer (σ r) (σ r) (z n r)) := by
    rw [hs]
    exact (hz n).2 r trivial
  have h3 := timeDeriv_eq_of_gaugeField (he := P.isLocalFrameOn (σ r)) (u := (P.datum (σ r)).field)
    (q := fun _ => (P.form (σ r), 0)) (R := fun y => rateTerm ((P.comp hσ).rate r y))
    (z := fun n r' => P.transfer (σ r') (σ r) (z n r')) (w := fun r' => P.transfer t (σ r) (w r'))
    (v := fun n => p n r (z n r)) (P.datum (σ r)).contMDiff_field
    (P.datum (σ r)).field_ne_zero (hq (σ r)) hR (hv (σ r)) (isSmoothFamily_transfer hw t (σ r))
      hg h1 (by linarith) ⟨by linarith, by linarith⟩ (hp r) h2
  have h4 : (fun r' => (P.comp hσ).transfer r' r (P.transfer t (σ r') (w r'))) =
      fun r' => P.transfer t (σ r) (w r') :=
    funext fun r' => transfer_transfer (P := P) (r := t) (s := σ r') (t := σ r)
  exact (congrArg (fun x => timeDeriv 1 x r) h4).trans h3

end DataPath

end FurtherProofs.MonopoleKnot
