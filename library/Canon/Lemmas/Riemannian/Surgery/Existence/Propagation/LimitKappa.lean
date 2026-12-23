/-
Blow-up limits are kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedNoncollapsed
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.AncientBound
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitFlowData

/-!
# A limit of blow-ups is a kappa solution

Rescaled histories that are bounded back to every time have an ancient limit, complete, of
non-negative curvature, bounded on compact intervals of time and non-collapsed on all scales,
with `R = 1` at the base point; it is a kappa solution. With the backward induction this gives a
limit of the last slices that is the present slice of a kappa solution.

* `Riemannian.Surgery.exists_isKappaSolution_of_isBoundedBack`: the ancient limit.
* `Riemannian.Surgery.exists_isKappaSolution_limit`: the limit of a blow-up sequence.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open KappaSolutions (IsKappaSolution)

universe u

/-- Non-collapsing of a stage, read in the metric multiplied by `Q`. -/
theorem Stage.IsNoncollapsedAt.scaleMetric {S : Stage.{u}} {κ t s Q : ℝ} {z : S.space.carrier}
    (hQ : 0 < Q) (h : S.IsNoncollapsedAt κ t z (s / √Q)) [MeasurableSpace S.space.carrier]
    [BorelSpace S.space.carrier]
    (hs : ∀ w ∈ Riemannian.ball (Riemannian.scaleMetric (S.metric t) Q) z s,
      curvatureNorm (Riemannian.scaleMetric (S.metric t) Q) w ≤ (s ^ 2)⁻¹) :
    ENNReal.ofReal (κ * s ^ 3) ≤ Riemannian.volumeMeasure (Riemannian.scaleMetric (S.metric t) Q)
      (Riemannian.ball (Riemannian.scaleMetric (S.metric t) Q) z s) := by
  rw [ball_scaleMetric_eq _ hQ] at hs ⊢
  rw [volumeMeasure_scaleMetric hQ, Measure.smul_apply, smul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (h fun w hw => ?_) _)
  · rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := Real.sqrt_pos.2 hQ
    field_simp
  · have h1 := hs w hw
    rw [curvatureNorm_scaleMetric hQ, inv_mul_le_iff₀ hQ] at h1
    rwa [div_pow, Real.sq_sqrt hQ.le, inv_div, div_eq_mul_inv]

/-- **The ancient limit.** Histories bounded back to every time at the scale `Q = R` of the base
points, with balls near the trajectories of those not collapsed, have a subsequence whose rescaled
last slices tend to the present slice of a kappa solution, with `R = 1` at the base point. -/
theorem exists_isKappaSolution_of_isBoundedBack {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
    {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {κ : ℝ}
    (hH : ∀ k, (H k).IsBubblingOff (P k)) (hQ0 : ∀ k, 0 < Q k)
    (hQ : Tendsto (fun k => Q k * (S k).finish) atTop atTop) (hκ : 0 < κ)
    (hR : ∀ k, Global.scal ((S k).metric (S k).finish) (x k) = Q k)
    (hnc : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
      (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
      (H k).ScalLEBack s (fun _ => B * Q k) (x k) →
      (H k).ForallBack (fun S' t y => ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)),
        ∀ r, 0 < r → r * √(Q k) ≤ A → S'.IsNoncollapsedAt κ t z r) s (x k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hT : ∀ T, IsBoundedBack H x Q φ T) :
    ∃ (ψ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (Space 3) X)
      (_ : IsManifold (𝓡 3) ∞ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun y : X => TangentSpace (𝓡 3) y))
      (p : X) (F : ∀ i, X → (S (φ (ψ i))).space.carrier),
      StrictMono ψ ∧ ProperSpace X ∧ ConnectedSpace X ∧ IsKappaSolution κ g ∧
      (letI : RiemannianBundle (fun y : X => TangentSpace (𝓡 3) y) := ⟨(g 0).toRiemannianMetric⟩
        ∀ a b : X, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
      IsPointedLimit atTop
        (fun i => scaleMetric ((S (φ (ψ i))).metric (S (φ (ψ i))).finish) (Q (φ (ψ i))))
        (fun i => x (φ (ψ i))) (g 0) p F ∧ Global.scal (g 0) p = 1 := by
  have hφt := hφ.tendsto_atTop
  have hnc₀ : ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball
      ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (a / √(Q (φ k))), ∀ r, 0 < r →
        r * √(Q (φ k)) ≤ a → (S (φ k)).IsNoncollapsedAt κ (S (φ k)).finish z r := by
    intro a _
    obtain ⟨A', haA, -, hev⟩ := IsSliceBack.eventually_of_forallBack hnc hQ0 hφt
      (hT 1) (t := 0) ⟨by linarith, le_rfl⟩
      (P := P) (S' := fun i => S (φ i)) (y := fun i => x (φ i))
      (Eventually.of_forall fun i => ⟨by simpa using (S (φ i)).start_lt_finish, by simp, H (φ i),
        hH _, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩) a
    filter_upwards [hev] with i hi z hz r hr hra
    have hz' := ball_subset_ball (div_le_div_of_nonneg_right haA (Real.sqrt_nonneg (Q (φ i)))) hz
    simpa using hi z (by simpa using hz') r hr (hra.trans haA)
  obtain ⟨ψ, X, iM, iC, iI, gX, p, F, U, τ, A, Φ, hψ, hprop, hconn, hgX, hl0, hsl, hFU, hex, hτ,
      hdata⟩ := exists_limitFlow_of_histories (I := Iic 0) (fun k => hH (φ k)) (hQ.comp hφt) hκ
    hnc₀ ordConnected_Iic (mem_Iic.2 le_rfl) subset_rfl
    (fun t ht => ⟨t - 1, by rw [mem_Iic] at ht ⊢; linarith, by linarith⟩)
    (fun t _ a _ => by
      obtain ⟨B, hB⟩ := hT (-t)
      exact ⟨B, by simpa only [neg_div, sub_neg_eq_add] using hB a⟩)
  have h00 : (0 : ℝ) ∈ Iic (0 : ℝ) := mem_Iic.2 le_rfl
  have hτ' : ∀ t ≤ (0 : ℝ), ∀ᶠ i in atTop, t ∈ Icc (-τ i) 0 ∧ -τ i < t := fun t ht =>
    (hτ (t - 1) (by rw [mem_Iic]; linarith)).mono fun i hi => ⟨⟨by linarith, ht⟩, by linarith⟩
  have hbounded : ∀ T, IsBoundedBack H x Q (φ ∘ ψ) T := fun T =>
    (hT T).comp hψ.tendsto_atTop (Eventually.of_forall fun _ => rfl)
  have hbdd : ∀ T : ℝ, ∃ B, ∀ t ∈ Icc (-T) 0, ∀ y, Global.scal (gX t) y ≤ B := fun T => by
    obtain ⟨B, hB⟩ := hbounded (T + 1)
    refine ⟨B + 1, fun t ht y => ?_⟩
    refine scal_le_of_isPointedLimit (H := H) (φ := φ ∘ ψ) hQ0 hl0 (hsl 0 h00).1
      (T' := T + 1) (by linarith [ht.1]) (hsl t ht.2).2.2
      (A := fun i => A i t) (Φ := fun i => Φ i t) ?_ hB y
    filter_upwards [hτ' t ht.2] with i hi
    obtain ⟨hmem, -, H', -, -, -, h3, -⟩ := (hdata i).2.2.2.1 t hi.1
    exact ⟨hmem, H', fun y B r hr => h3 B _ (hFU i y) r hr⟩
  have hp : Global.scal (gX 0) p = 1 := by
    refine eq_of_forall_dist_le fun η hη => ?_
    obtain ⟨i, hi, hbase⟩ :=
      ((hl0.eventually_abs_scal_sub_lt (isCompact_singleton (x := p)) hη).and hl0.base).exists
    have h1 := hi p rfl
    rw [hbase, Global.scal_scaleMetric (hQ0 _), hR, inv_mul_cancel₀ (hQ0 _).ne'] at h1
    rw [Real.dist_eq, abs_sub_comm]
    exact h1.le
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hsol : IsKappaSolution κ gX := by
    refine isKappaSolution_of_locally_bounded hκ hgX (fun t ht => (hsl t ht).1)
      (fun t ht => (hsl t ht).2.1) hbdd (x₀ := p) (by rw [hp]; exact one_pos)
      fun t ht y r hr hb => ?_
    let _ : ∀ i, MeasurableSpace (A i t).space.carrier := fun _ => borel _
    have : ∀ i, BorelSpace (A i t).space.carrier := fun _ => ⟨rfl⟩
    refine (hsl t ht).2.2.noncollapsed_of_isComplete (hsl t ht).1 (fun D => ?_) y hr hb
    have hslice : IsSliceBack P H x Q (φ ∘ ψ) t (fun i => A i t)
        (fun i => Φ i t (x (φ (ψ i)))) := by
      filter_upwards [hτ' t ht] with i hi
      obtain ⟨hxU, -, -, hA, -⟩ := hdata i
      obtain ⟨hmem, hstart, H', hH', h1, h2, h3, -⟩ := hA t hi.1
      exact ⟨hstart hi.2, hmem.2, H', hH', h1, fun q r hr => h2 q _ hxU r hr,
        fun B r hr => h3 B _ hxU r hr⟩
    obtain ⟨A', hA', -, hev⟩ := hslice.eventually_of_forallBack hnc hQ0
      (hφ.comp hψ).tendsto_atTop (hbounded (1 - t)) ⟨by linarith, ht⟩ (max D r)
    filter_upwards [hev] with i hi z hz s hs hsr hcurv
    have hQi : 0 < Q (φ (ψ i)) := hQ0 _
    have hq := Real.sqrt_pos.2 hQi
    simp only [Function.comp_apply] at hi hz hcurv ⊢
    rw [ball_scaleMetric_eq _ hQi] at hz
    exact (hi z (ball_subset_ball (div_le_div_of_nonneg_right ((le_max_left _ _).trans hA') hq.le)
      hz) (s / √(Q (φ (ψ i)))) (div_pos hs hq) (by
        rw [div_mul_cancel₀ _ hq.ne']
        exact hsr.trans ((le_max_right _ _).trans hA'))).scaleMetric hQi hcurv
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (gX 0)
  let m' : MetricSpace X :=
    @MetricSpace.replaceTopology X iM.toUniformSpace.toTopologicalSpace m hm.symm
  exact ⟨ψ, X, m', iC, iI, inferInstance, inferInstance, gX, p, F, hψ,
    properSpace_of_isComplete (gX 0) (hsl 0 h00).1 hd, hconn, hsol, hd, hl0, hp⟩

/-- **The limit of a blow-up sequence is a kappa solution.** The hypotheses: non-collapsing and
canonical neighbourhoods near the trajectories of the base points, bounded curvature at bounded
distance in slices, a bound at the last time along a subsequence of every subsequence and the step
backwards in time, of a length that depends on the bound alone. -/
theorem exists_isKappaSolution_limit :
    ∃ ε₀ > (0 : ℝ), ∀ ε ≤ ε₀, ∀ C : ℝ, ∀ {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
      {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {κ : ℝ},
      (∀ k, (H k).IsBubblingOff (P k)) → (∀ k, 0 < Q k) →
      Tendsto (fun k => Q k * (S k).finish) atTop atTop → 0 < κ →
      (∀ k, Global.scal ((S k).metric (S k).finish) (x k) = Q k) →
      (∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
        (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) (x k) →
        (H k).ForallBack (fun S' t y => ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)),
          ∀ r, 0 < r → r * √(Q k) ≤ A → S'.IsNoncollapsedAt κ t z r) s (x k)) →
      (∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
        (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) (x k) →
        (H k).ForallBack (fun S' t y => S'.start < t →
          ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)),
            4 * Q k ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) s (x k)) →
      ∀ {K : ℝ → ℝ → ℝ},
      (∀ A B' : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, (∀ T' < T, IsBoundedBack H x Q φ T') →
        ∀ t ∈ Ioc (-T) 0, ∀ (S' : ℕ → Stage.{u}) (y : ∀ i, (S' i).space.carrier),
          IsSliceBack P H x Q φ t S' y → IsCoveredSlice P H x Q φ t S' y → ∀ D : ℝ,
          ∀ᶠ i in atTop,
            ∀ w ∈ Riemannian.ball ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) (y i)
                (D / √(Q (φ i))),
              Global.scal ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) w ≤ B' * Q (φ i) →
              ∀ z ∈ Riemannian.ball ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) w
                  (A / √(Q (φ i))),
                Global.scal ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) z ≤
                  K B' A * Q (φ i)) →
      (∀ φ : ℕ → ℕ, StrictMono φ → ∃ σ, StrictMono σ ∧ IsBoundedBack H x Q (φ ∘ σ) 0) →
      (∀ B : ℝ, ∃ η > 0, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T →
        IsBoundedBack H x Q φ T →
        (∀ A : ℝ, ∀ᶠ k in atTop,
          ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
            (H (φ k)).scalBack ((S (φ k)).finish - T / Q (φ k)) w ≤ B * Q (φ k)) →
        IsBoundedBack H x Q φ (T + η)) →
      ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (Space 3) X)
        (_ : IsManifold (𝓡 3) ∞ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
        (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun y : X => TangentSpace (𝓡 3) y))
        (p : X) (F : ∀ i, X → (S (φ i)).space.carrier),
        StrictMono φ ∧ ProperSpace X ∧ ConnectedSpace X ∧ IsKappaSolution κ g ∧
        (letI : RiemannianBundle (fun y : X => TangentSpace (𝓡 3) y) :=
            ⟨(g 0).toRiemannianMetric⟩
          ∀ a b : X, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
        IsPointedLimit atTop
          (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) (Q (φ i)))
          (fun i => x (φ i)) (g 0) p F ∧ Global.scal (g 0) p = 1 := by
  obtain ⟨ε₀, hε₀, hflow⟩ := exists_limitFlow_of_isBoundedBack.{u}
  refine ⟨ε₀, hε₀, fun ε hε C => ?_⟩
  intro P S H x Q κ hH hQ0 hQ hκ hR hnc hcan K hK hbase hback
  obtain ⟨φ, hφ, hT⟩ := exists_subseq_isBoundedBack hQ0 hbase hback
    (hflow ε hε C hH hQ0 hQ hκ hnc hcan hK)
  obtain ⟨ψ, X, iM, iC, iI, iS, iB, g, p, F, hψ, h⟩ :=
    exists_isKappaSolution_of_isBoundedBack hH hQ0 hQ hκ hR hnc hφ hT
  exact ⟨φ ∘ ψ, X, iM, iC, iI, iS, iB, g, p, F, hφ.comp hψ, h⟩

end Riemannian.Surgery

end
