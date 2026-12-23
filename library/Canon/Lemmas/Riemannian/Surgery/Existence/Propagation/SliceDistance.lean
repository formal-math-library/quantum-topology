/-
Curvature at bounded distance in the slices of a blow-up.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Distance
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.SliceTransfer
import Canon.Lemmas.Riemannian.Surgery.Existence.Restriction

/-!
# Curvature at bounded distance in slices

Let histories be bounded back before a time `T / Q`, with canonical neighbourhoods near the
trajectories at bounded distance of the base points and with no new points there for a fixed time
before any time to which they are so bounded.  In the slices at the times before, which consist of
these trajectories, `R` is then bounded at bounded distance from points where it is bounded, by a
number that does not depend on the time.

* `Riemannian.Surgery.exists_scal_le_on_slices`: the bound.

Route: each slice, ended at its time, is a history to which the bound of one history applies; its
new points and its bounds along trajectories are those of points near the base points now.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

namespace History

variable {S : Stage.{u}} {H : History S} {t : ℝ} {ht : t ∈ Ioc S.start S.finish}

/-- The truncation makes the points that the history makes. -/
theorem isNewAt_truncate_iff {s : ℝ} {x : S.space.carrier} :
    (H.truncate ht).IsNewAt s x ↔ H.IsNewAt s x := by
  cases H <;> exact Iff.rfl

/-- A bound in the truncation and one back to the time of the truncation give one in the
history. -/
theorem ScalLEBack.of_truncate {s : ℝ} {B : ℝ → ℝ} {x : S.space.carrier}
    (h : (H.truncate ht).ScalLEBack s B x) (h' : H.ScalLEBack t B x) : H.ScalLEBack s B x := by
  cases H with
  | start S =>
    refine ⟨h.1, fun r hr => ?_⟩
    rcases le_total r t with hrt | hrt
    · exact h.2 r ⟨hr.1, hrt⟩
    · exact h'.2 r ⟨hrt, hr.2⟩
  | surgery H S old =>
    refine ⟨fun r hr => ?_, h.2⟩
    rcases le_total r t with hrt | hrt
    · exact h.1 r ⟨hr.1, hrt⟩
    · exact h'.1 r ⟨max_le hrt ((le_max_right _ _).trans hr.1), hr.2⟩

end History

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
  {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ}

/-- **Bounded curvature at bounded distance in slices.** -/
theorem exists_scal_le_on_slices :
    ∃ ε₀ > (0 : ℝ), ∀ ε C : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∀ {P : ℕ → SurgeryParams}
      {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ},
      (∀ k, 0 < Q k) →
      Tendsto (fun k => Q k * (S k).finish) atTop atTop →
      (∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop,
        ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (A / √(Q k)), ∀ s,
        (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) w →
        (H k).ForallBack (fun S' t y => S'.start < t →
          ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)),
            4 * Q k ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) s w) →
      ∀ η > (0 : ℝ),
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T → IsBoundedBack H x Q φ T → ∀ A K : ℝ,
        ∀ᶠ k in atTop,
          ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
          ∀ u ∈ Ioc ((S (φ k)).finish - (T + η) / Q (φ k)) ((S (φ k)).finish - T / Q (φ k)),
            (H (φ k)).ScalLEBack u (fun _ => K * Q (φ k)) w → ¬ (H (φ k)).IsNewAt u w) →
      ∀ A B' : ℝ, ∃ K : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T,
        (∀ T' < T, IsBoundedBack H x Q φ T') →
        ∀ t ∈ Ioc (-T) 0, ∀ (S' : ℕ → Stage.{u}) (y : ∀ i, (S' i).space.carrier),
          IsSliceBack P H x Q φ t S' y → IsCoveredSlice P H x Q φ t S' y → ∀ D : ℝ,
          ∀ᶠ i in atTop,
            ∀ w ∈ Riemannian.ball ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) (y i)
                (D / √(Q (φ i))),
              Global.scal ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) w ≤ B' * Q (φ i) →
              ∀ z ∈ Riemannian.ball ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) w
                  (A / √(Q (φ i))),
                Global.scal ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) z ≤ K * Q (φ i) := by
  obtain ⟨ε₀, hε₀, hbound⟩ := History.exists_scal_le_at_bounded_distance_of_no_new_points.{u}
  refine ⟨ε₀, hε₀, fun ε C hε hεε hC {P S H x Q} hQ0 hfin hcan η hη hwin A B' => ?_⟩
  set c := max B' 4
  have hc4 : 4 ≤ c := le_max_right _ _
  have hc : 0 < c := by linarith
  obtain ⟨K, -, D, hD, Φ, hbound⟩ := hbound ε C (A * √c) (η * c) hε hεε hC (by positivity)
  refine ⟨K * c, fun φ hφ T hT t ht S' y hslice hcov D₀ => ?_⟩
  have hφt := hφ.tendsto_atTop
  obtain ⟨T', hT'1, hT'2⟩ := exists_between (show -t < T by linarith [ht.1])
  obtain ⟨B₁, hB₁⟩ := hT T' hT'2
  set D₁ := |D₀| + D
  have hD₁ : 0 < D₁ := add_pos_of_nonneg_of_pos (abs_nonneg _) hD
  obtain ⟨A₁, hA₁⟩ := hcov D₁
  set A₂ := max (max A₁ (T' + D)) (max D₁ 1)
  have hA₂ : 0 < A₂ := lt_max_of_lt_right (lt_max_of_lt_right one_pos)
  set B₂ := max (max (D * c) B₁) 1
  have hB₂ : 0 < B₂ := lt_max_of_lt_right one_pos
  obtain ⟨A₃, hA₃, -, hy⟩ := hslice.eventually_of_forallBack
    (q := fun A k S' t y => S'.start < t → ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)),
      4 * Q k ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z)
    (fun A hA B hB => (hcan A hA B hB).mono fun k hk =>
      hk _ (mem_ball_self _ _ (div_pos hA (Real.sqrt_pos.2 (hQ0 k)))))
    hQ0 hφt (hT T' hT'2) ⟨by linarith, ht.2⟩ D₁
  filter_upwards [hA₁, hy, hB₁ A₁, hφt.eventually (hcan A₂ hA₂ B₂ hB₂),
    hwin φ hφ (-t) (by linarith [ht.2]) ((hT T' hT'2).mono hQ0 hT'1.le) A₁ B₂,
    hφt.eventually (hfin.eventually_ge_atTop (max Φ 0 - t)), hslice] with i hi hyi hb hci hwi hfi
      ⟨hstart, hend, _⟩
  obtain ⟨H', hH', hback⟩ := hi
  set q := Q (φ i)
  have hq : 0 < q := hQ0 _
  set u₀ := (S (φ i)).finish + t / q with hu₀
  set g := (S' i).metric u₀
  intro w hw hwB z hz
  have hmem : u₀ ∈ Ioc (S' i).start (S' i).finish := ⟨hstart, hend⟩
  have hQ : 0 < c * q := by positivity
  have hqc : q ≤ c * q := le_mul_of_one_le_left hq.le (by linarith)
  have hrad : D / √(c * q) ≤ D / √q :=
    div_le_div_of_nonneg_left hD.le (Real.sqrt_pos.2 hq) (Real.sqrt_le_sqrt hqc)
  -- the ball about `w` lies in the part of the slice that is covered
  have hball : Riemannian.ball g w (D / √(c * q)) ⊆ Riemannian.ball g (y i) (D₁ / √q) := by
    refine (ball_subset_ball hrad).trans ?_
    rw [show D₁ / √q = |D₀| / √q + D / √q from add_div _ _ _]
    exact ball_subset_ball_add g (ball_subset_ball (div_le_div_of_nonneg_right (le_abs_self D₀)
      (Real.sqrt_nonneg _)) hw) (by positivity) (by positivity)
  have h4 : ∀ {R}, c * q ≤ R → 4 * q ≤ R := fun h =>
    (mul_le_mul_of_nonneg_right hc4 hq.le).trans h
  -- trajectories of the points now
  have htb : (S (φ i)).finish - T' / q < u₀ := by
    have := div_lt_div_of_pos_right (show -T' < t by linarith) hq
    rw [neg_div] at this
    linarith
  have hlift : ∀ v ∈ Riemannian.ball g (y i) (D₁ / √q), ∀ u < u₀,
      (H'.truncate hmem).ScalLEBack u (fun _ => D * (c * q)) v → ∃ v',
        v' ∈ Riemannian.ball ((S (φ i)).metric (S (φ i)).finish) (x (φ i)) (A₁ / √q) ∧
        (H (φ i)).ScalLEBack u (fun _ => B₂ * q) v' ∧
        (∀ p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop, ∀ r < u₀,
          (H (φ i)).ForallBack p r v' → H'.ForallBack p r v) ∧
        (H'.IsNewAt u v → (H (φ i)).IsNewAt u v') := fun v hv u hu hvu => by
    obtain ⟨v', hv', hq', hfwd, hrev⟩ := hback v hv
    have hb' : (H (φ i)).ScalLEBack ((S (φ i)).finish - T' / q) (fun _ => B₂ * q) v' :=
      (hb v' hv').mono fun _ _ => mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hq.le
    refine ⟨v', hv', (hrev u hu).2 _ (hb'.mono_time htb.le) ?_, hq', (hrev u hu).1⟩
    exact (hvu.mono fun _ _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hq.le
      ).of_truncate ((hfwd _ _ htb hb').mono_time htb.le)
  have hfinal : Φ ≤ c * q * u₀ := by
    have h1 : max Φ 0 ≤ q * u₀ := by
      rw [hu₀, mul_add, mul_div_cancel₀ t hq.ne']
      linarith
    calc Φ ≤ q * u₀ := (le_max_left _ _).trans h1
      _ ≤ c * (q * u₀) := le_mul_of_one_le_left ((le_max_right _ _).trans h1) (by linarith)
      _ = c * q * u₀ := (mul_assoc _ _ _).symm
  refine (hbound (hH'.truncate hmem) (y := w) hQ
    (hwB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)) hfinal
    (fun v hv hR => hyi hstart v (ball_subset_ball (div_le_div_of_nonneg_right hA₃
      (Real.sqrt_nonneg _)) (hball hv)) (h4 hR))
    (fun u hu hwu => ?_) (fun U _ _ hUball hUR v hv u hu hvu hnew => ?_) z ?_).trans_eq
      (mul_assoc _ _ _).symm
  · have hu' : u < u₀ := hu.2
    obtain ⟨v', hv', hvb, hq', -⟩ := hlift w (hball (mem_ball_self _ _ (div_pos hD
      (Real.sqrt_pos.2 hQ)))) u hu' hwu
    have hs : (S (φ i)).finish - A₂ / q ≤ u := by
      refine le_trans ?_ hu.1
      show (S (φ i)).finish - A₂ / q ≤ u₀ - D / (c * q)
      have h1 : D / (c * q) ≤ D / q := div_le_div_of_nonneg_left hD.le hq hqc
      have h2 : (-t + D) / q ≤ A₂ / q := div_le_div_of_nonneg_right
        (((show -t + D ≤ T' + D by linarith).trans (le_max_right A₁ _)).trans (le_max_left _ _))
        hq.le
      rw [add_div, neg_div] at h2
      linarith
    have hle : u ≤ (S (φ i)).finish :=
      hu'.le.trans (by linarith [div_nonpos_of_nonpos_of_nonneg ht.2 hq.le])
    refine ((hq' _ u hu' (hci v' (ball_subset_ball (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.sqrt_nonneg _)) hv') u hs hle hvb)).truncate
      (fun S r ht' a h hlt => h hlt) hmem).imp fun _ _ _ h hlt a ha hR => h hlt a
        (ball_subset_ball (hrad.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))) ha)
        (h4 hR)
    exact le_trans (le_trans (le_add_of_nonneg_left (abs_nonneg D₀)) (le_max_left _ _))
      (le_max_right _ _)
  · rcases eq_or_lt_of_le (show u ≤ u₀ from hu.2) with rfl | hu'
    · exact absurd (History.isNewAt_truncate_iff.1 hnew).le_start hstart.not_ge
    obtain ⟨v', hv', hvb, -, hnew'⟩ := hlift v (hball (hUball hv)) u hu' hvu
    refine hwi v' hv' u ⟨?_, ?_⟩ hvb (hnew' (History.isNewAt_truncate_iff.1 hnew))
    · have h1 := hu.1
      change u₀ - η * c / (c * q) < u at h1
      rw [mul_comm η, mul_div_mul_left _ _ hc.ne'] at h1
      rw [add_div, neg_div]
      linarith
    · rw [neg_div, sub_neg_eq_add]
      exact hu'.le
  · rwa [Real.sqrt_mul hc.le, mul_comm A, mul_div_mul_left _ _ (Real.sqrt_pos.2 hc).ne']

end Riemannian.Surgery

end
