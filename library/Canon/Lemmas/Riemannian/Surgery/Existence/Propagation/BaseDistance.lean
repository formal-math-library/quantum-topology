/-
The start of the backward induction in blow-up sequences.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BaseBound
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Distance

/-!
# The start of the induction in blow-up sequences

Where no points near the base points are new, `R` is bounded at bounded distance from every nearby
point where it is at most a multiple of `Q`, by a bound that does not see how far that point is
from the base points. So along a blow-up sequence without new points every subsequence has one
with `R` bounded by one multiple of `Q` at all bounded distances at the last time.

* `Riemannian.Surgery.exists_eventually_scal_le_near_of_no_new_points`: about all nearby points.
* `Riemannian.Surgery.exists_isBoundedBack_zero`: the start of the induction.

Route: bounded curvature at bounded distance, at each of the nearby points as base point.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **Bounded curvature about all nearby points.** Let points with `R ≥ 4 Q` at bounded distance
from the base points have canonical neighbourhoods now, and those near the trajectory of a nearby
point while `R` along it is bounded on the scale `Q`, and let no nearby point be new in a fixed time
at that scale with bounded `R` since. Then for all `A`, `B'` there is `K` such that at every bounded
distance from the base points a point with `R ≤ B' Q` has `R ≤ K Q` within `A / √Q` of it. -/
theorem exists_eventually_scal_le_near_of_no_new_points :
    ∃ ε₀ > 0, ∀ ε C : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∀ {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
      {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ},
      (∀ k, (H k).IsBubblingOff (P k)) → (∀ k, 0 < Q k) →
      Tendsto (fun k => Q k * (S k).finish) atTop atTop →
      (∀ A : ℝ, 0 < A → ∀ᶠ k in atTop, ∀ z ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        4 * Q k ≤ Global.scal ((S k).metric (S k).finish) z →
          IsCanonicalAt ((S k).metric (S k).finish) ε C z) →
      (∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop,
        ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)), ∀ s,
        (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) w →
        (H k).ForallBack (fun S' t y => S'.start < t →
          ∀ z ∈ ball (S'.metric t) y (A / √(Q k)),
            4 * Q k ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) s w) →
      (∃ η > 0, ∀ A K : ℝ, ∀ᶠ k in atTop,
        ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        ∀ s ∈ Ioc ((S k).finish - η / Q k) (S k).finish,
          (H k).ScalLEBack s (fun _ => K * Q k) w → ¬ (H k).IsNewAt s w) →
      ∀ A B' : ℝ, ∃ K : ℝ, ∀ D : ℝ, ∀ᶠ k in atTop,
        ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (D / √(Q k)),
          Global.scal ((S k).metric (S k).finish) w ≤ B' * Q k →
          ∀ z ∈ ball ((S k).metric (S k).finish) w (A / √(Q k)),
            Global.scal ((S k).metric (S k).finish) z ≤ K * Q k := by
  obtain ⟨ε₀, hε₀, hbound⟩ := History.exists_scal_le_at_bounded_distance_of_no_new_points.{u}
  refine ⟨ε₀, hε₀,
    fun ε C hε hεε hC {P S H x Q} hH hQ0 hfin hcan₀ hcan ⟨η, hη, hold⟩ A B' => ?_⟩
  set c := max B' 4
  have hc : 4 ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  obtain ⟨K, -, D', hD', Φ, hbound⟩ := hbound ε C (A * √c) (η * c) hε hεε hC (by positivity)
  refine ⟨K * c, fun D => ?_⟩
  set a := max D 1 + D'
  have ha : 0 < a := by
    have := lt_max_of_lt_right (b := D) one_pos
    linarith
  filter_upwards [hcan₀ a ha, hcan a ha (D' * c) (by positivity), hold a (D' * c),
    hfin.eventually_ge_atTop (max Φ 0)] with k hc₀ hck ho hΦ w hw hwB z hz
  have hq := hQ0 k
  have hsq : 0 < √(Q k) := Real.sqrt_pos.2 hq
  have hQ : 0 < c * Q k := by positivity
  have hQc : Q k ≤ c * Q k := le_mul_of_one_le_left hq.le (by linarith)
  have hrad : D' / √(c * Q k) ≤ D' / √(Q k) :=
    div_le_div_of_nonneg_left hD'.le hsq (Real.sqrt_le_sqrt hQc)
  have hmax : 0 ≤ max D 1 := zero_le_one.trans (le_max_right _ _)
  have hDa : D' ≤ a := le_add_of_nonneg_left hmax
  have hnear : ball ((S k).metric (S k).finish) w (D' / √(c * Q k)) ⊆
      ball ((S k).metric (S k).finish) (x k) (a / √(Q k)) := fun v hv => by
    let _ : RiemannianBundle (fun y : (S k).space.carrier => TangentSpace (𝓡 3) y) :=
      ⟨((S k).metric (S k).finish).toRiemannianMetric⟩
    show Manifold.riemannianEDist (𝓡 3) (x k) v < ENNReal.ofReal (a / √(Q k))
    refine (Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add
      (ball_subset_ball (div_le_div_of_nonneg_right (le_max_left D 1) hsq.le) hw)
      (ball_subset_ball hrad hv))).trans_eq ?_
    rw [← ENNReal.ofReal_add (div_nonneg hmax hsq.le) (div_nonneg hD'.le hsq.le), ← add_div]
  have hwa : w ∈ ball ((S k).metric (S k).finish) (x k) (a / √(Q k)) := ball_subset_ball
    (div_le_div_of_nonneg_right ((le_max_left D 1).trans (le_add_of_nonneg_right hD'.le)) hsq.le) hw
  have hball : ∀ {S' : Stage.{u}} {t : ℝ} {y : S'.space.carrier},
      ball (S'.metric t) y (D' / √(c * Q k)) ⊆ ball (S'.metric t) y (a / √(Q k)) :=
    @fun _ _ _ => ball_subset_ball (hrad.trans (div_le_div_of_nonneg_right hDa hsq.le))
  have htime : (S k).finish - a / Q k ≤ (S k).finish - D' / (c * Q k) :=
    sub_le_sub_left ((div_le_div_of_nonneg_left hD'.le hq hQc).trans
      (div_le_div_of_nonneg_right hDa hq.le)) _
  have h4 : ∀ {R}, c * Q k ≤ R → 4 * Q k ≤ R := fun h =>
    (mul_le_mul_of_nonneg_right hc hq.le).trans h
  have hDq : D' * (c * Q k) = D' * c * Q k := (mul_assoc _ _ _).symm
  refine (hbound (hH k) (y := w) hQ
    (hwB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)) ?_
    (fun v hv hQv => hc₀ v (hnear hv) (h4 hQv))
    (fun u hu hback => ((hck w hwa u (htime.trans hu.1) hu.2.le
      (hback.mono fun _ _ => hDq.le)).imp fun _ _ _ h hlt v hv hR => h hlt v (hball hv) (h4 hR)))
    (fun U _ _ hUball _ v hv u hu hback => ho v (hnear (hUball hv)) u
      (by rwa [mul_comm η, mul_div_mul_left _ _ hc0.ne'] at hu)
      (hback.mono fun _ _ => hDq.le)) z ?_).trans_eq (mul_assoc _ _ _).symm
  · calc Φ ≤ Q k * (S k).finish := (le_max_left _ _).trans hΦ
      _ ≤ c * (Q k * (S k).finish) :=
        le_mul_of_one_le_left ((le_max_right _ _).trans hΦ) (by linarith)
      _ = c * Q k * (S k).finish := (mul_assoc _ _ _).symm
  · rwa [Real.sqrt_mul hc0.le, mul_comm A, mul_div_mul_left _ _ (Real.sqrt_pos.2 hc0).ne']

/-- **The start of the induction.** In blow-up sequences without new points near the base points
every subsequence has one along which `R` at the last time is bounded by one multiple of the scale
at all bounded distances from the base points. -/
theorem exists_isBoundedBack_zero :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C ≥ (1 : ℝ),
      ∀ B : BlowUpSequence.{u} ε C κ, (∀ k, 0 < B.scale k) → B.HasNoNewPoints →
        ∀ φ : ℕ → ℕ, StrictMono φ →
          ∃ σ, StrictMono σ ∧ IsBoundedBack B.H B.x B.scale (φ ∘ σ) 0 := by
  obtain ⟨ε₀, hε₀, hnear⟩ := exists_eventually_scal_le_near_of_no_new_points.{u}
  refine exists_isBoundedBack_zero_of_bounded_distance
    ⟨ε₀, hε₀, fun ε hε κ _ C hC B hQ hnew A B' => ?_⟩
  exact hnear ε C hε.1 hε.2 hC B.bubbling hQ B.scal_mul_finish_tendsto B.canonical₀ B.canonical
    ⟨1, one_pos, fun A K => (hnew A K 1).mono fun k hk w hw s hs hback hn =>
      hk w hw s (Ioc_subset_Icc_self hs) hn hback⟩ A B'

end Riemannian.Surgery

end
