/-
Canonical neighbourhoods near new caps along blow-up sequences.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.BlowUp
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapAge
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapPersistLocal
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapScale
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Core
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CanonicalScaling
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LimitCanonical
import Canon.Lemmas.Riemannian.Surgery.Necks.SurgeryCap
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapDerivBounds
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapLimitEnd
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ClosedEnd

/-!
# Base points near new caps

Let points near the base points of a blow-up sequence be made by surgeries not long before the
present, with curvature bounded since, all at the scale of the base points.  The caps that made
them have that scale, they persist up to an age bounded away from one and contain the base points,
and their flows converge up to the present to a standard solution.  So the base points have
canonical neighbourhoods with a constant of the standard solutions alone.

* `Riemannian.Surgery.eventually_isCanonicalAt_of_coordinates`: canonical neighbourhoods pass
  back from limits in coordinates.
* `Riemannian.Surgery.exists_frequently_isCanonicalAt_of_newPoints`: the conclusion.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open SmoothConvergence (TendstoNear DerivsTendsto)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 5

noncomputable section

namespace Riemannian

open Coord (Space Form)

namespace Surgery

universe u

/-- Translations by converging vectors converge with all derivatives. -/
theorem tendstoNear_add_const {n : ℕ} {c : ℕ → Space n} {c₀ : Space n}
    (hc : Tendsto c atTop (𝓝 c₀)) (y : Space n) :
    TendstoNear atTop (fun k z => z + c k) (fun z => z + c₀) y := by
  refine ⟨univ, isOpen_univ, mem_univ y, Eventually.of_forall fun k =>
    (contDiff_id.add contDiff_const).contDiffOn, (contDiff_id.add contDiff_const).contDiffOn,
    fun k j _ ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with i hi x _
  have e : ((fun z => z + c i) - fun z : Space n => z + c₀) = fun _ => c i - c₀ := by
    funext z
    simp
  rw [e]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero, ← dist_eq_norm]
    exact hi
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simpa using hε

/-- The pullback by translated coordinates is the translated pullback. -/
theorem pullback_comp_add {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {φ : Space n → M} {c z : Space n} (hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ (z + c)) :
    pullback g (fun w => φ (w + c)) z = pullback g φ (z + c) := by
  have hd : HasFDerivAt (fun w : Space n => w + c) (ContinuousLinearMap.id ℝ (Space n)) z :=
    (hasFDerivAt_id z).add_const c
  have h : mfderiv (𝓡 n) (𝓡 n) (fun w => φ (w + c)) z = mfderiv (𝓡 n) (𝓡 n) φ (z + c) := by
    rw [show (fun w => φ (w + c)) = φ ∘ fun w => w + c from rfl,
      mfderiv_comp z hφ hd.differentiableAt.mdifferentiableAt]
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact ContinuousLinearMap.comp_id _
  unfold pullback
  dsimp only
  rw [h]

/-- A pointed limit can be centred at any point. -/
theorem _root_.Riemannian.IsPointedLimit.recentre {ι : Type*} {H : Type*} [TopologicalSpace H]
    [T2Space H] [PreconnectedSpace H] [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
    {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
    [∀ i, IsManifold (𝓡 3) ∞ (M i)] {l : Filter ι}
    {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M i => TangentSpace (𝓡 3) x)}
    {x : ∀ i, M i}
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
    {p : H} {F : ∀ i, H → M i} (hF : IsPointedLimit l g x h p F) (hc : IsComplete h) (y : H) :
    IsPointedLimit l g (fun i => F i y) h y F := by
  refine ⟨Eventually.of_forall fun _ => rfl, hF.smooth, hF.injOn, hF.tendstoNear, fun R => ?_⟩
  obtain ⟨D, hD⟩ := hF.exists_image_subset_ball hc (isCompact_singleton (x := y))
  obtain ⟨K, hK, hev⟩ := hF.exhausts (D + R)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hD, hev] with i hi hi' z hz
  exact hi' (mem_ball_add_of_mem_ball_of_mem_ball
    ((Riemannian.mem_ball_comm _).1 (hi ⟨y, rfl, rfl⟩)) hz)

/-- **Canonical neighbourhoods at converging points of coordinates.** If in coordinates on
exhausting balls the metrics tend to a complete metric with a canonical neighbourhood of positive
scalar curvature at `y`, the points with coordinates tending to `y` eventually have canonical
neighbourhoods of every worse quality and four times the constant. -/
theorem eventually_isCanonicalAt_of_coordinates {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, T2Space (M k)] [∀ k, ChartedSpace (Space 3) (M k)] [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    {g : ∀ k, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M k => TangentSpace (𝓡 3) x)}
    {φ : ∀ k, Space 3 → M k} {R : ℕ → ℝ} {v : ℕ → Space 3} {y : Space 3} {m : Space 3 → Form 3}
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    {ε ε' C : ℝ} (hφ : ∀ k, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (φ k) (Metric.ball 0 (R k)))
    (hinj : ∀ k, InjOn (φ k) (Metric.ball 0 (R k)))
    (himm : ∀ k, ∀ z ∈ Metric.ball (0 : Space 3) (R k),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (φ k) z))
    (hR : Tendsto R atTop atTop) (hv : Tendsto v atTop (𝓝 y))
    (hnear : ∀ z, TendstoNear atTop (fun k => pullback (g k) (φ k)) m z)
    (hh : ∀ z, h.inner z = m z) (hc : IsComplete h) (hε : ε < ε') (hC : 0 < C)
    (hpos : 0 < Global.scal h y) (hcan : IsCanonicalAt h ε C y) :
    ∀ᶠ k in atTop, IsCanonicalAt (g k) ε' (4 * C) (φ k (v k)) := by
  set d : ℕ → Space 3 := fun k => v k - y with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by simpa [hd] using hv.sub_const y
  set F : ∀ k, Space 3 → M k := fun k z => φ k (z + d k) with hFdef
  have hchart : ∀ r : ℝ, ∀ᶠ k in atTop, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (Metric.ball 0 r) ∧
      InjOn (F k) (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball (0 : Space 3) r, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (F k) z)) ∧
      ∀ z ∈ Metric.ball (0 : Space 3) r,
        pullback (g k) (F k) z = pullback (g k) (φ k) (z + d k) := fun r => by
    filter_upwards [hR.eventually_ge_atTop (r + 1),
      hd0.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk hk1
    have hsub : ∀ z ∈ Metric.ball (0 : Space 3) r,
        z + d k ∈ Metric.ball (0 : Space 3) (R k) := fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [dist_zero_right] at hk1
      exact (norm_add_le _ _).trans_lt (lt_of_lt_of_le (add_lt_add hz hk1) hk)
    have hadd : ContMDiff (𝓡 3) (𝓡 3) ∞ fun z : Space 3 => z + d k :=
      (contDiff_id.add contDiff_const).contMDiff
    have hdiff : ∀ z ∈ Metric.ball (0 : Space 3) r,
        MDifferentiableAt (𝓡 3) (𝓡 3) (φ k) (z + d k) := fun z hz =>
      ((hφ k).contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub z hz))).mdifferentiableAt (by simp)
    refine ⟨(hφ k).comp hadd.contMDiffOn hsub,
      fun z hz z' hz' he => add_right_cancel (hinj k (hsub z hz) (hsub z' hz') he),
      fun z hz => ?_, fun z hz => pullback_comp_add (g k) (hdiff z hz)⟩
    have hd' : HasFDerivAt (fun w : Space 3 => w + d k) (ContinuousLinearMap.id ℝ (Space 3)) z :=
      (hasFDerivAt_id z).add_const (d k)
    rw [show F k = φ k ∘ fun w => w + d k from rfl,
      mfderiv_comp z (hdiff z hz) hd'.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hd'.fderiv]
    exact fun a b hab => himm k _ (hsub z hz) hab
  have hlim : ∀ z, TendstoNear atTop (fun k => pullback (g k) (F k)) m z := fun z => by
    have h1 : TendstoNear atTop (fun k => pullback (g k) (φ k) ∘ fun w => w + d k)
        (m ∘ fun w => w + 0) z := (tendstoNear_add_const hd0 z).comp_family (hnear (z + 0))
    simp only [add_zero] at h1
    exact h1.congr (Metric.isOpen_ball.mem_nhds
      (show z ∈ Metric.ball (0 : Space 3) (‖z‖ + 1) from mem_ball_zero_iff.2 (lt_add_one _)))
      ((hchart _).mono fun k hk w hw => hk.2.2.2 w hw) fun w _ => rfl
  have hPL := (IsPointedLimit.of_coordinates
    (fun r => (hchart r).mono fun k hk => ⟨hk.1, hk.2.1, hk.2.2.1⟩) hlim hh hc).recentre hc y
  have hx : ∀ k, F k y = φ k (v k) := fun k => by simp [hFdef, hd]
  simpa only [hx] using hPL.eventually_isCanonicalAt hc hε hC hpos hcan

/-- A limit of metrics within a fixed factor of the standard cap is complete. -/
theorem isComplete_of_tendsto_capCoord {F : ℕ → Space 3 → Form 3} {m : Space 3 → Form 3}
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    {N : ℝ} (hN : 0 < N) (hg : ∀ z, g.inner z = m z)
    (hlim : ∀ z, TendstoNear atTop F m z)
    (hcmp : ∀ z w : Space 3, ∀ᶠ k in atTop, StandardCap.capCoord z w w ≤ N * F k z w w ∧
      F k z w w ≤ N * StandardCap.capCoord z w w) : IsComplete g := by
  have ht : ∀ z w : Space 3, Tendsto (fun k => F k z w w) atTop (𝓝 (m z w w)) := fun z w =>
    (((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space 3 →L[ℝ] ℝ) w).continuous).tendsto _).comp
      ((hlim z).tendsto_prod.comp (tendsto_id.prodMk tendsto_const_nhds))
  refine IsComplete.of_inner_le StandardCap.isComplete_capMetric (Real.sqrt_pos.2 hN)
    (fun z w => ?_) fun z w => ?_
  · rw [Real.sq_sqrt hN.le, hg z]
    exact le_of_tendsto (ht z w) ((hcmp z w).mono fun k hk => hk.2)
  · rw [Real.sq_sqrt hN.le, hg z]
    exact ge_of_tendsto ((ht z w).const_mul N) ((hcmp z w).mono fun k hk => hk.1)

namespace BlowUpSequence

variable {ε C κ : ℝ}

/-- A number dominating the distance of two points at the scale `V` is at least zero. -/
theorem nonneg_of_mem_ball_div {X : Type*} [TopologicalSpace X] [ChartedSpace (Space 3) X]
    [IsManifold (𝓡 3) ∞ X]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : X => TangentSpace (𝓡 3) x)}
    {x y : X} {A V : ℝ} (h : y ∈ Riemannian.ball g x (A / √V)) : 0 ≤ A :=
  le_of_not_gt fun hA => by
    have h' : _ < ENNReal.ofReal (A / √V) := h
    simp [ENNReal.ofReal_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hA.le (Real.sqrt_nonneg _))] at h'

/-- The scales of caps of the scale of the base points tend to infinity against the time. -/
theorem tendsto_capScale_mul (B : BlowUpSequence.{u} ε C κ) {T M : ℝ} (hM : 0 < M)
    {s q : ℕ → ℝ} (hV : ∀ k, 0 < B.scale k)
    (hs : ∀ k, s k ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish) (hs0 : ∀ k, 0 ≤ s k)
    (hVq : ∀ k, B.scale k ≤ M * q k) :
    Tendsto (fun k => q k * (1 + s k)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [B.scal_mul_finish_tendsto.eventually_ge_atTop (M * b + T)] with k hk
  change M * b + T ≤ B.scale k * (B.S k).finish at hk
  have h1 : ((B.S k).finish - T / B.scale k) * B.scale k ≤ s k * B.scale k :=
    mul_le_mul_of_nonneg_right (hs k).1 (hV k).le
  rw [sub_mul, div_mul_cancel₀ _ (hV k).ne'] at h1
  have h2 : B.scale k * (1 + s k) ≤ M * q k * (1 + s k) :=
    mul_le_mul_of_nonneg_right (hVq k) (by linarith [hs0 k])
  exact le_of_mul_le_mul_left (a := M) (by linarith [hV k]) hM

end BlowUpSequence

/-- **The neighbourhood from converging caps.** Along a blow-up sequence let charts of caps at the
scale of the base points, of ages at most `θ < 1`, contain the base points at bounded coordinates.
Then some base point has a canonical neighbourhood with the constant of the standard solutions. -/
theorem exists_isCanonicalAt_of_capCharts {ε' CE C κ : ℝ} {εB : ℝ}
    (hend : ∀ (G : ℝ → Space 3 → Form 3) (T : ℝ), IsStandardSolution G T →
        IsStandardSolution.IsNoncollapsedBelow κ 1 G T → T < 1 →
        Coord.IsFlowOn G (Icc 0 T) univ → (∃ K, ∀ t ∈ Icc 0 T, ∀ y, Coord.derivSq (G t) 0 y ≤ K) →
        ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x),
          (∀ y, g.inner y = G T y) → ∀ x, IsCanonicalAt g (ε' / 3) CE x ∧ 0 < Global.scal g x)
    (hend₀ : ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ y, g.inner y = StandardCap.capCoord y) →
          ∀ x, IsCanonicalAt g (ε' / 3) CE x ∧ 0 < Global.scal g x)
    (hε : 0 < ε') (hCE : 0 < CE)
    (B : BlowUpSequence.{u} εB C κ) {A K T M θ Bd L : ℝ} {w : ∀ k, (B.S k).space.carrier}
    {s q R : ℕ → ℝ} (hV : ∀ k, 0 < B.scale k)
    (hw : ∀ k, w k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k) (A / √(B.scale k)))
    (hs : ∀ k, s k ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish)
    (hlt : ∀ k, s k < (B.S k).finish)
    (hK : ∀ k, (B.H k).ScalLEBack (s k) (fun _ => K * B.scale k) (w k))
    (hM : ∀ k, B.scale k ≤ M * q k ∧ q k ≤ M * B.scale k) (hq0 : ∀ k, 0 < q k)
    (hδ1 : ∀ k, (B.P k).δ ≤ 1) (hθ1 : θ < 1)
    (hage : ∀ k, ((B.S k).finish - s k) * q k ≤ θ) (hQs : ∀ k, 1 ≤ q k * (1 + s k))
    (hQ' : Tendsto (fun k => q k * (1 + s k)) atTop atTop) (hR : Tendsto R atTop atTop)
    {ι : ∀ k, Space 3 → (B.S k).space.carrier}
    (hι : ∀ k, (B.H k).IsCapChart (s k) (B.P k).δ (q k) (R k) (ι k))
    (hιw : ∀ k, w k ∈ ι k '' Metric.closedBall 0 1)
    (hb : ∀ k, ∀ t ∈ Icc (s k) (B.S k).finish, ∀ y ∈ Metric.ball (0 : Space 3) (R k),
      Coord.scal ((B.H k).family (ι k) t) y ≤ Bd * q k)
    {v : ℕ → Space 3} (hv : ∀ k, ‖v k‖ ≤ L) (hvx : ∀ k, ι k (v k) = B.x k) :
    ∃ k, IsCanonicalAt ((B.S k).metric (B.S k).finish) (ε' / 2) (4 * CE) (B.x k) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k => (B.bubbling k).nonneg_of_isUnscathed (hK k).isUnscathed
  set τ : ℕ → ℝ := fun k => ((B.S k).finish - s k) * q k with hτ
  have hτ0 : ∀ k, 0 ≤ τ k := fun k => mul_nonneg (sub_nonneg.2 (hs k).2) (hq0 k).le
  obtain ⟨⟨T', y'⟩, hTy, φ₁, hφ₁, hlim⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := θ)).prod
    (isCompact_closedBall (0 : Space 3) L)).tendsto_subseq (x := fun k => (τ k, v k))
    fun k => ⟨⟨hτ0 k, hage k⟩, mem_closedBall_zero_iff.2 (hv k)⟩
  set G : ℕ → ℝ → Space 3 → Form 3 := fun k => (B.H k).capFlow (s k) (q k) (ι k) with hG
  have hflow : ∀ r : ℝ, ∀ᶠ k in atTop,
      Coord.IsFlowOn (G k) (Icc 0 (τ k)) (Metric.ball 0 r) := fun r =>
    (hR.eventually_ge_atTop r).mono fun k hk =>
      ((hι k).isFlowOn_capFlow (B.bubbling k) (hq0 k)).mono_set Metric.isOpen_ball
        (Metric.ball_subset_ball hk)
  have hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space 3))) atTop K := fun K hK l =>
    tendstoUniformlyOn_of_close_capCoord B.δ_pos B.δ_tendsto hR
      (fun r => (hflow r).mono fun k hk => (hk.isMetricOn 0).contDiffOn)
      (fun k j hj x hx => by
        simp only [hG, History.capFlow, mul_zero, zero_add, max_self]
        exact (hι k).close j hj x hx) hK l
  have hpin : IsPinchedScaled G (fun k => q k * (1 + s k)) τ Bd :=
    History.isPinchedScaled_capFlow B.bubbling hR hs0 hq0 hι hb
  have hτlim : Tendsto (fun k => τ (φ₁ k)) atTop (𝓝 T') := hlim.fst_nhds
  obtain ⟨φ₂, Hst, hφ₂, hzero, hmet, hpos, hKb, -, hconv⟩ :=
    IsPinchedScaled.exists_subseq_lifetimes (G := fun k => G (φ₁ k)) (L := fun k => τ (φ₁ k))
      (fun r => hφ₁.tendsto_atTop.eventually (hpin r)) (fun k => hτ0 (φ₁ k)) hτlim
      (fun r => hφ₁.tendsto_atTop.eventually (hflow r))
      (fun K hK l => (hinit K hK l).seq_tendstoUniformlyOn _ hφ₁.tendsto_atTop)
      (hQ'.comp hφ₁.tendsto_atTop)
  set φ : ℕ → ℕ := fun k => φ₁ (φ₂ k)
  have hφ : Tendsto φ atTop atTop := hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop
  -- the limit at the present is canonical everywhere
  obtain ⟨g, hg⟩ := Coord.exists_metric_inner_eq hmet
  have hcanon : IsCanonicalAt g (ε' / 3) CE y' ∧ 0 < Global.scal g y' := by
    rcases hTy.1.1.eq_or_lt with h0 | h0
    · exact hend₀ g (fun y => by rw [hg y, show T' = 0 from h0.symm, hzero]) y'
    obtain ⟨hclosed, hstd, hunif⟩ := hpos h0
    refine hend Hst T' hstd ?_ (hTy.1.2.trans_lt hθ1) hclosed hKb g hg y'
    refine (B.comp φ hφ).isNoncollapsedBelow_of_caps (w := fun k => w (φ k))
      (q := fun k => q (φ k)) (fun k => hV _) (fun k => hw _) (fun k => hs _) (fun k => hK _)
      (fun k => hq0 _) (fun k => (hM _).1) (fun k => History.IsEarlier.refl _)
      (fun k => mem_univ _) (R := fun k => R (φ k)) (hR.comp hφ) (fun k => hι _) (fun k => hιw _)
      (fun k => hlt _) hstd ?_ ?_ 1
    · intro σ hσ
      filter_upwards [(hτlim.comp hφ₂.tendsto_atTop).eventually (Ici_mem_nhds hσ.2)] with k hk
      show s (φ k) + σ / q (φ k) ≤ (B.S (φ k)).finish
      rw [← le_sub_iff_add_le', div_le_iff₀ (hq0 _)]
      exact hk
    · intro σ hσ K hK l
      refine (hunif σ hσ K hK l).congr (Eventually.of_forall fun k p hp => ?_)
      refine congrArg (fun f => iteratedFDeriv ℝ l f p.2) (funext fun z => ?_)
      show q (φ k) • (B.H (φ k)).family (ι (φ k)) (max (s (φ k)) ((q (φ k))⁻¹ * p.1 + s (φ k))) z =
        q (φ k) • (B.H (φ k)).family (ι (φ k)) (s (φ k) + p.1 / q (φ k)) z
      rw [inv_mul_eq_div, add_comm, max_eq_right
        (le_add_of_nonneg_right (div_nonneg hp.1.1 (hq0 _).le))]
  -- back to the base points
  have hlast : ∀ k, G k (τ k) = fun z => q k • pullback ((B.S k).metric (B.S k).finish) (ι k) z :=
    fun k => History.capFlow_last _ (hs k).2 (hq0 k).ne' _
  obtain ⟨N, hN, hbd⟩ := History.exists_pullback_bounds.{u} Bd θ
  have hc : IsComplete g := isComplete_of_tendsto_capCoord (one_pos.trans_le hN) hg hconv
    fun z x => by
      filter_upwards [(hR.comp hφ).eventually_gt_atTop ‖z‖] with k hk
      have h := hbd (B.δ_pos _) (hδ1 (φ k)) (B.bubbling _) (hι (φ k)) (hq0 _) (hs0 _) (hs _).2
        (hq0 _) (hQs _) (hage _) (hb _) z (mem_ball_zero_iff.2 hk) x
      show StandardCap.capCoord z x x ≤ N * G (φ k) (τ (φ k)) z x x ∧
        G (φ k) (τ (φ k)) z x x ≤ N * StandardCap.capCoord z x x
      rw [hlast]
      exact h
  have hscale : ∀ k, pullback (scaleMetric ((B.S k).metric (B.S k).finish) (q k)) (ι k) =
      G k (τ k) := fun k => by
    rw [hlast]
    funext z
    ext a b
    exact scaleMetric_inner (hq0 _) _ _ _
  obtain ⟨k, hk⟩ := (eventually_isCanonicalAt_of_coordinates
    (g := fun k => scaleMetric ((B.S (φ k)).metric (B.S (φ k)).finish) (q (φ k)))
    (φ := fun k => ι (φ k)) (v := fun k => v (φ k)) (fun k => (hι _).contMDiffOn)
    (fun k => (hι _).injOn) (fun k => (hι _).injective_mfderiv) (hR.comp hφ)
    (hlim.snd_nhds.comp hφ₂.tendsto_atTop) (fun z => by simpa only [hscale] using hconv z) hg hc
    (show ε' / 3 < ε' / 2 by linarith) hCE hcanon.2 hcanon.1).exists
  exact ⟨φ k, hvx (φ k) ▸ hk.of_scaleMetric (hq0 (φ k))⟩

/-- **Canonical neighbourhoods near new caps.** Where infinitely many base points of a blow-up
sequence have at bounded distance points made by surgeries a bounded time ago, with bounded
curvature since, all at their scale, infinitely many have canonical neighbourhoods of a constant
that depends on `ε` and the non-collapsing alone. -/
theorem exists_frequently_isCanonicalAt_of_newPoints :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C₁ : ℝ, ∀ C > C₁,
      ∀ B : BlowUpSequence.{u} ε C κ, ∀ A K T : ℝ,
        (∃ᶠ k in atTop, ∃ w ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k)
            (A / √(B.scale k)), ∃ s ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish,
          (B.H k).IsNewAt s w ∧ (B.H k).ScalLEBack s (fun _ => K * B.scale k) w) →
        ∃ᶠ k in atTop, IsCanonicalAt ((B.S k).metric (B.S k).finish) (ε / 2) C₁ (B.x k) := by
  refine ⟨1, one_pos, fun ε ⟨hε0, _⟩ κ hκ => ?_⟩
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨C₂, hC₂, hend⟩ := IsStandardSolution.exists_isCanonicalAt_end hκ one_pos hε3
  obtain ⟨C₃, -, hend₀⟩ := IsStandardSolution.exists_isCanonicalAt_capCoord hε3
  set CE := max C₂ C₃
  refine ⟨4 * CE, fun C _ B A K T hfreq => by_contra fun hnot => ?_⟩
  -- the data along a subsequence without neighbourhoods
  obtain ⟨φ₀, hφ₀, hdata⟩ := extraction_of_frequently_atTop
    (hfreq.and_eventually (B.eventually_scale_pos.and
      ((not_frequently.1 hnot).and
        (B.δ_tendsto.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))))))
  set B₁ := B.comp φ₀ hφ₀.tendsto_atTop
  choose w hw s hs hnew hK using fun k => (hdata k).1
  choose q hq using fun k => (hnew k).exists_isMadeByCap (B₁.bubbling k)
  have hlt : ∀ k, s k < (B₁.S k).finish := fun k =>
    (hnew k).le_start.trans_lt (B₁.S k).start_lt_finish
  obtain ⟨M, hM1, hMev⟩ :=
    B₁.exists_scale_le_capScale (fun k => (hdata k).2.1) hw hs hK hq
  obtain ⟨φ₁, hφ₁, hMall⟩ := extraction_of_eventually_atTop hMev
  set B₂ := B₁.comp φ₁ hφ₁.tendsto_atTop
  have hP := BlowUpSequence.capsPersistAlong hκ B₂ (w := fun k => w (φ₁ k))
    (fun k => (hdata (φ₁ k)).2.1) (fun k => hw (φ₁ k)) (fun k => hs (φ₁ k))
    (fun k => hK (φ₁ k)) (fun k => hq (φ₁ k))
  obtain ⟨θ, hθ1, hθev⟩ := B₂.exists_capAge_le hκ (w := fun k => w (φ₁ k))
    (fun k => (hdata (φ₁ k)).2.1) (fun k => hw (φ₁ k)) (fun k => hs (φ₁ k)) (fun k => hK (φ₁ k))
    (fun k => (hMall k).1) (fun k => hq (φ₁ k)) hP
  obtain ⟨Bd, hBd⟩ := hP θ hθ1
  obtain ⟨Rn, hRn, hRev⟩ := exists_radii_tendsto (fun r => (hBd r).mono fun k hk =>
    hk (History.IsEarlier.refl _) (mem_univ (w (φ₁ k))) (hlt (φ₁ k))) tendsto_natCast_atTop_atTop
  obtain ⟨L, -, hpre⟩ := History.exists_preimage_of_persist.{u} Bd θ (√M * A)
  have hq0 : ∀ k, 0 < q k := fun k =>
    lt_of_lt_of_le (half_pos (inv_pos.2 (pow_pos (B₁.h_pos k) 2))) (hq k).scale_mem.1
  have hs0 : ∀ k, 0 ≤ s k := fun k => (B₁.bubbling k).nonneg_of_isUnscathed (hK k).isUnscathed
  have hqinf : Tendsto (fun k => q (φ₁ k) * (1 + s (φ₁ k))) atTop atTop :=
    B₂.tendsto_capScale_mul (one_pos.trans_le hM1) (fun k => (hdata (φ₁ k)).2.1)
      (fun k => hs (φ₁ k)) (fun k => hs0 _) fun k => (hMall k).1
  obtain ⟨φ₂, hφ₂, hall⟩ := extraction_of_eventually_atTop (hθev.and (hRev.and
    ((hqinf.eventually_ge_atTop 1).and (hRn.eventually_gt_atTop (L + 1)))))
  set φ := fun k => φ₁ (φ₂ k)
  choose ι hι hιw hb using fun k => (hall k).2.1.1 (hall k).1
  -- the base points are in the charts
  have hmem : ∀ k, ∃ v, ‖v‖ ≤ L ∧ ι k v = B₁.x (φ k) := fun k => by
    obtain ⟨z, hz, hzw⟩ := hιw k
    refine hpre (B₁.δ_pos _) (hdata (φ k)).2.2.2 (B₁.bubbling _) (hι k) (hall k).2.2.2 (hq0 _)
      (hs0 _) (hs (φ k)).2 (hq0 _) (hall k).2.2.1 (hall k).1 (hb k) (mem_closedBall_zero_iff.1 hz)
      (d := A / √(B₁.scale (φ k))) ?_ ?_
    · have hV : 0 < B₁.scale (φ k) := (hdata (φ k)).2.1
      show √(q (φ k)) * (A / √(B₁.scale (φ k))) ≤ √M * A
      rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.2 hV), mul_right_comm _ A,
        ← Real.sqrt_mul (by linarith)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hMall (φ₂ k)).2)
        (BlowUpSequence.nonneg_of_mem_ball_div (hw (φ k)))
    · rw [hzw]
      exact (Riemannian.mem_ball_comm _).1 (hw (φ k))
  choose v hv hvx using hmem
  have hφ : Tendsto φ atTop atTop := hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop
  obtain ⟨k, hk⟩ := exists_isCanonicalAt_of_capCharts (ε' := ε) (CE := CE)
    (fun G T hG hn hT hc hK g hg x => by
      obtain ⟨h, hR⟩ := hend G T hG hn hT hc hK g hg x
      exact ⟨h.mono hR le_rfl (le_max_left _ _), hR⟩)
    (fun g hg x => by
      obtain ⟨h, hR⟩ := hend₀ g hg x
      exact ⟨h.mono hR le_rfl (le_max_right _ _), hR⟩)
    hε0 (lt_of_lt_of_le (one_pos.trans_le hC₂) (le_max_left _ _))
    (B₁.comp φ hφ) (w := fun k => w (φ k)) (s := fun k => s (φ k)) (q := fun k => q (φ k))
    (R := fun k => Rn (φ₂ k)) (fun k => (hdata _).2.1) (fun k => hw _) (fun k => hs _)
    (fun k => hlt _) (fun k => hK _) (fun k => hMall (φ₂ k)) (fun k => hq0 _)
    (fun k => (hdata _).2.2.2) hθ1 (fun k => (hall k).1) (fun k => (hall k).2.2.1)
    (hqinf.comp hφ₂.tendsto_atTop) (hRn.comp hφ₂.tendsto_atTop)
    hι hιw hb hv hvx
  exact (hdata (φ k)).2.2.1 hk

end Surgery

end Riemannian

end
