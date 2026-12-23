/-
Families of first order operators with smooth coefficients on the orders of a scale.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameOrders
import Canon.Lemmas.MonopoleFloer.Stable.OperatorFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Families

/-!
# Moving coefficients

The orders of a scale on the fields of a closed framed three-manifold are the jet norms.  Operators
of first order whose coefficients are smooth in the time and the point together lower every order by
one, smoothly in the time.

## Main result

* `FurtherProofs.MonopoleKnot.IsJetScale.isSmoothOperatorFamily`: the operators.
-/

open scoped ContDiff
open Manifold Module
open FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder (hasDerivAt_operator_of_weak
  eventually_jetNorm_firstOrder_le)
open InstantonFloer.Closed (OrientedFrame)
open MonopoleFloer (IsSmoothOperatorFamily)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.IsJetScale

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : End ℝ (FrameFields e.isFrame V)}
  {hT : SolvableOperator T} (hj : IsJetScale hT) {K : ℝ → End ℝ (FrameFields e.isFrame V)}
  {Z : Fin 3 → ℝ → Y → V →L[ℝ] V} {W : ℝ → Y → V →L[ℝ] V}

section Coefficients

variable (hZ : ∀ i, IsSmoothFamily (Z i)) (hW : IsSmoothFamily W)
  (hK : ∀ t (v : FrameFields e.isFrame V), ⇑(K t v) =
    fun y => (∑ i, Z i t y (frameDeriv e.toFun i (⇑v) y)) + W t y (v y)) (n : ℕ)

include hj hZ hW hK

/-- The operators lower every order by one. -/
private theorem isScaleBounded (t : ℝ) : hT.IsScaleBounded (n + 1) n (K t) := by
  obtain ⟨a, ha⟩ := hj.exists_norm_embed_le n
  obtain ⟨b, hb⟩ := hj.exists_jetNorm_le (n + 1)
  obtain ⟨C, hC, h⟩ := exists_jetNorm_firstOrder_le e.isFrame n
    (fun i => contMDiff_slice (hZ i) t) (contMDiff_slice hW t)
  refine ⟨|a| * (C * |b|), fun v => ?_⟩
  rw [← hT.norm_embed, ← hT.norm_embed, mul_assoc, mul_assoc]
  refine (ha _).trans (mul_le_mul (le_abs_self a) ?_ (jetNorm_nonneg _ _) (abs_nonneg a))
  rw [hK]
  exact (h _ v.contMDiff).trans (mul_le_mul_of_nonneg_left ((hb v).trans
    (mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg _))) hC)

/-- The operators between two orders are continuous. -/
private theorem continuous_scaleMap :
    Continuous fun t => SolvableOperator.scaleMap (isScaleBounded hj hZ hW hK n t) := by
  obtain ⟨a, ha⟩ := hj.exists_norm_embed_le n
  obtain ⟨b, hb⟩ := hj.exists_jetNorm_le (n + 1)
  have key {X : ℝ → Y → V →L[ℝ] V} (hX : IsSmoothFamily X) (s : ℝ) (w : List (Fin 3)) :
      IsSmoothFamily fun t => w.foldr (frameDeriv e.toFun) fun y => X t y - X s y := by
    induction w with
    | nil => exact hX.sub ((contMDiff_slice hX s).comp contMDiff_snd)
    | cons i w ih =>
      exact SeibergWitten.contMDiff_frameDeriv_family e.isFrame i
        (F := fun t => w.foldr (frameDeriv e.toFun) fun y => X t y - X s y) ih
  refine continuous_iff_continuousAt.2 fun s => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_jetNorm_firstOrder_le e.isFrame (n := n) (t₀ := s)
    (Z := fun i t y => Z i t y - Z i s y) (fun i t => contMDiff_slice (key (hZ i) s []) t)
    (fun i w _ => (key (hZ i) s w).continuous) (fun _ _ => sub_self _)
    (W := fun t y => W t y - W s y) (fun t => contMDiff_slice (key hW s []) t)
    (fun w _ => (key hW s w).continuous) (fun _ => sub_self _)
    (ε := ε / 2 / (|a| * |b| + 1)) (by positivity)] with t ht
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt
    (half_lt_self hε)
  refine (hT.denseRange_embed (n + 1)).induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  rw [sub_apply, SolvableOperator.scaleMap_embed, SolvableOperator.scaleMap_embed, ← map_sub]
  have h1 : ⇑(K t v - K s v) = fun y => (∑ i, (Z i t y - Z i s y) (frameDeriv e.toFun i (⇑v) y)) +
      (W t y - W s y) (v y) := funext fun y => by
    simp only [FrameFields.coe_sub, hK, Pi.sub_apply, sub_apply, Finset.sum_sub_distrib]
    abel
  have h2 := ht _ v.contMDiff
  rw [← h1] at h2
  have h3 : ‖hT.embed n (K t v - K s v)‖ ≤
      |a| * (ε / 2 / (|a| * |b| + 1) * (|b| * ‖hT.embed (n + 1) v‖)) :=
    (ha _).trans (mul_le_mul (le_abs_self a) (h2.trans (mul_le_mul_of_nonneg_left ((hb v).trans
      (mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg _))) (by positivity)))
        (jetNorm_nonneg _ _) (abs_nonneg a))
  refine h3.trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc |a| * (ε / 2 / (|a| * |b| + 1)) * |b| = ε / 2 * (|a| * |b| / (|a| * |b| + 1)) := by ring
    _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
      (half_pos hε).le
    _ = ε / 2 := mul_one _

end Coefficients

include hj in
/-- The operators between two orders are smooth in the time. -/
private theorem contDiff_scaleMap (n k : ℕ) : ∀ {K : ℝ → End ℝ (FrameFields e.isFrame V)}
    {Z : Fin 3 → ℝ → Y → V →L[ℝ] V} {W : ℝ → Y → V →L[ℝ] V} (hZ : ∀ i, IsSmoothFamily (Z i))
    (hW : IsSmoothFamily W) (hK : ∀ t (v : FrameFields e.isFrame V), ⇑(K t v) =
      fun y => (∑ i, Z i t y (frameDeriv e.toFun i (⇑v) y)) + W t y (v y)),
    ContDiff ℝ k fun t => SolvableOperator.scaleMap (isScaleBounded hj hZ hW hK n t) := by
  induction k with
  | zero => exact fun hZ hW hK => contDiff_zero.2 (continuous_scaleMap hj hZ hW hK n)
  | succ k ih =>
    intro K Z W hZ hW hK
    have hZ' (i : Fin 3) := contMDiff_timeDeriv (hZ i)
    have hW' := contMDiff_timeDeriv hW
    let K' (t : ℝ) : End ℝ (FrameFields e.isFrame V) :=
      { toFun := fun v => .mk e.isFrame _ (contMDiff_firstOrder e.isFrame
          (fun i => contMDiff_slice (hZ' i) t) (contMDiff_slice hW' t) v.contMDiff)
        map_add' := fun u v => FrameFields.ext' <| funext fun y => by
          simp only [FrameFields.coe_mk, FrameFields.coe_add, Pi.add_apply,
            frameDeriv_add' _ u.contMDiff v.contMDiff, map_add, Finset.sum_add_distrib]
          abel
        map_smul' := fun c u => FrameFields.ext' <| funext fun y => by
          have h1 (i : Fin 3) : frameDeriv e.toFun i (c • ⇑u) y = c • frameDeriv e.toFun i (⇑u) y :=
            frameDeriv_clm_apply e.toFun i (c • ContinuousLinearMap.id ℝ V)
              (u.contMDiff.mdifferentiableAt (by simp))
          simp only [FrameFields.coe_mk, FrameFields.coe_smul, Pi.smul_apply, h1, map_smul,
            RingHom.id_apply, smul_add, Finset.smul_sum] }
    have hK' (t : ℝ) (v : FrameFields e.isFrame V) : ⇑(K' t v) = fun y =>
      (∑ i, deriv (fun s => Z i s y) t (frameDeriv e.toFun i (⇑v) y)) +
        deriv (fun s => W s y) t (v y) := rfl
    have hX {X : ℝ → Y → V →L[ℝ] V} (hX : IsSmoothFamily X) (t : ℝ) (y : Y) (p : V) :
        HasDerivAt (fun s => X s y p) (deriv (fun s => X s y) t p) t :=
      (ContinuousLinearMap.apply ℝ V p).hasFDerivAt.comp_hasDerivAt t
        (((contDiff_time hX y).differentiable (by simp)) t).hasDerivAt
    have hKs (v : FrameFields e.isFrame V) : IsSmoothFamily fun t => ⇑(K t v) := by
      simp only [hK]
      exact (ContMDiff.sum fun i _ => (hZ i).clm_apply ((contMDiff_frameDeriv' e.isFrame i
        v.contMDiff).comp contMDiff_snd)).add (hW.clm_apply (v.contMDiff.comp contMDiff_snd))
    have hd := hasDerivAt_operator_of_weak (hT.denseRange_embed (n + 1))
      (hT.denseRange_embed 0)
      (T := fun t => SolvableOperator.scaleMap (isScaleBounded hj hZ hW hK n t))
      (continuous_scaleMap hj hZ' hW' hK' n) fun u φ t => by
        simp only [SolvableOperator.scaleMap_embed]
        refine ((hj.hasDerivAt_embed (hKs u) (v := K' t u) (fun y => ?_) n).inner ℝ
          (hasDerivAt_const t _)).congr_deriv (by simp)
        simp only [hK, hK']
        exact (HasDerivAt.fun_sum fun i _ => hX (hZ i) t y _).add (hX hW t y _)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (hd t).deriv]
    exact ih hZ' hW' hK'

include hj in
/-- **Operators with smooth coefficients** lower every order by one, smoothly in the time. -/
theorem isSmoothOperatorFamily (hZ : ∀ i, IsSmoothFamily (Z i))
    (hW : IsSmoothFamily W) (hK : ∀ t (v : FrameFields e.isFrame V), ⇑(K t v) =
      fun y => (∑ i, Z i t y (frameDeriv e.toFun i (⇑v) y)) + W t y (v y)) :
    IsSmoothOperatorFamily hT K := fun n =>
  ⟨fun t => SolvableOperator.scaleMap (isScaleBounded hj hZ hW hK n t),
    contDiff_infty.2 fun k => contDiff_scaleMap hj n k hZ hW hK,
    fun _ w => SolvableOperator.scaleMap_embed _ w⟩

end FurtherProofs.MonopoleKnot.IsJetScale
