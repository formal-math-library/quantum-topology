/-
The slices of a blow-up sequence.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Along
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BackwardInduction
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Extract

/-!
# What the slices of a blow-up inherit

A sequence of histories with base points and scales `Q`, bounded back beyond the time `t / Q`, has
stages at that time. Conditions that hold near the trajectories of the base points hold there at
every bounded distance.

* `Riemannian.Surgery.IsSliceBack`: the slices at one time.
* `Riemannian.Surgery.IsCoveredSlice`: at bounded distance the slices consist of the trajectories
  of points at bounded distance now, and their histories are those of these points.
* `Riemannian.Surgery.IsSliceBack.eventually_of_forallBack`: conditions near the trajectories.
* `Riemannian.Surgery.IsSliceBack.scal_le_of_isPointedLimit`: bounds pass to a limit of slices.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
  {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ}

variable (P H x Q) in
/-- Along the subsequence `φ` the stages `S'` with the points `y` are the slices at the time
`t / Q` from the last one: they begin before it, end no earlier and have histories to which the
conditions at all times and those along the trajectories of the base points pass. -/
def IsSliceBack (φ : ℕ → ℕ) (t : ℝ) (S' : ℕ → Stage.{u})
    (y : ∀ i, (S' i).space.carrier) : Prop :=
  ∀ᶠ i in atTop, (S' i).start < (S (φ i)).finish + t / Q (φ i) ∧
    (S (φ i)).finish + t / Q (φ i) ≤ (S' i).finish ∧
    ∃ H' : History (S' i), H'.IsBubblingOff (P (φ i)) ∧
      (∀ q : Stage.{u} → ℝ → Prop, (H (φ i)).ForallTimes q → H'.ForallTimes q) ∧
      (∀ q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop,
        ∀ r < (S (φ i)).finish + t / Q (φ i),
          (H (φ i)).ForallBack q r (x (φ i)) → H'.ForallBack q r (y i)) ∧
      ∀ (B : ℝ → ℝ), ∀ r < (S (φ i)).finish + t / Q (φ i),
        (H (φ i)).ScalLEBack r B (x (φ i)) → H'.ScalLEBack r B (y i)

variable (P H x Q) in
/-- At every bounded distance from `y` the slices at the time `t / Q` consist of points of the
trajectories of points at bounded distance from the base points: the conditions and the bounds
along the latter pass to histories of the slices, and new points and bounds of these histories
come from them. -/
def IsCoveredSlice (φ : ℕ → ℕ) (t : ℝ) (S' : ℕ → Stage.{u})
    (y : ∀ i, (S' i).space.carrier) : Prop :=
  ∀ D : ℝ, ∃ A : ℝ, ∀ᶠ i in atTop, ∃ H' : History (S' i), H'.IsBubblingOff (P (φ i)) ∧
    ∀ z ∈ Riemannian.ball ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) (y i)
        (D / √(Q (φ i))),
      ∃ w ∈ Riemannian.ball ((S (φ i)).metric (S (φ i)).finish) (x (φ i)) (A / √(Q (φ i))),
        (∀ q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop,
          ∀ r < (S (φ i)).finish + t / Q (φ i),
            (H (φ i)).ForallBack q r w → H'.ForallBack q r z) ∧
        (∀ (B : ℝ → ℝ), ∀ r < (S (φ i)).finish + t / Q (φ i),
          (H (φ i)).ScalLEBack r B w → H'.ScalLEBack r B z) ∧
        ∀ r < (S (φ i)).finish + t / Q (φ i),
          (H'.IsNewAt r z → (H (φ i)).IsNewAt r w) ∧
          ∀ B : ℝ → ℝ, (H (φ i)).ScalLEBack ((S (φ i)).finish + t / Q (φ i)) B w →
            H'.ScalLEBack r B z → (H (φ i)).ScalLEBack r B w

/-- **Conditions near the trajectories.** A condition that holds along the trajectories of the
base points while `R` is bounded along them holds at the slices, at a radius as large as wanted. -/
theorem IsSliceBack.eventually_of_forallBack
    {q : ℝ → ℕ → ∀ S' : Stage.{u}, ℝ → S'.space.carrier → Prop}
    (hq : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
      (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
      (H k).ScalLEBack s (fun _ => B * Q k) (x k) → (H k).ForallBack (q A k) s (x k))
    (hQ : ∀ k, 0 < Q k) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {T' t : ℝ}
    (hB : IsBoundedBack H x Q φ T') (ht : t ∈ Ioc (-T') 0) {S' : ℕ → Stage.{u}}
    {y : ∀ i, (S' i).space.carrier} (hS : IsSliceBack P H x Q φ t S' y) (A : ℝ) :
    ∃ A', A ≤ A' ∧ 0 < A' ∧
      ∀ᶠ i in atTop, q A' (φ i) (S' i) ((S (φ i)).finish + t / Q (φ i)) (y i) := by
  obtain ⟨B, hB⟩ := hB
  have hT' : 0 < T' := by linarith [ht.1, ht.2]
  refine ⟨max A T', le_max_left _ _, lt_max_of_lt_right hT', ?_⟩
  filter_upwards [hφ.eventually (hq (max A T') (lt_max_of_lt_right hT') (max B 1)
    (lt_max_of_lt_right one_pos)), hB 1, hS] with i hi hBi ⟨hs1, hs2, H', _, _, hback, _⟩
  have hQi := hQ (φ i)
  have hlt : (S (φ i)).finish - T' / Q (φ i) < (S (φ i)).finish + t / Q (φ i) := by
    have := div_lt_div_of_pos_right ht.1 hQi
    rw [neg_div] at this
    linarith
  have hx := (hBi (x (φ i)) (mem_ball_self _ _ (by positivity))).mono
    (B' := fun _ => max B 1 * Q (φ i))
    fun _ _ => mul_le_mul_of_nonneg_right (le_max_left B 1) hQi.le
  have h := hi _ (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_right A T') hQi.le) _)
    (sub_le_self _ (by positivity)) hx
  exact (hback _ _ hlt h).last hlt.le ⟨hs1.le, hs2⟩

/-- **Bounds pass to a limit of slices.** If the rescaled slices at the time `t / Q` tend to `h`
through the maps that give the limit of the last slices, and they are read along trajectories,
a bound of `R` back beyond that time bounds `h`. -/
theorem scal_le_of_isPointedLimit {X : Type} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    [ChartedSpace (Space 3) X] [IsManifold (𝓡 3) ∞ X] {φ : ℕ → ℕ} (hQ : ∀ k, 0 < Q k)
    {h₀ h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun y : X => TangentSpace (𝓡 3) y)}
    {p : X} {F : ∀ i, X → (S (φ i)).space.carrier}
    (h0 : IsPointedLimit atTop
      (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) (Q (φ i)))
      (fun i => x (φ i)) h₀ p F) (hc : IsComplete h₀) {t T' : ℝ} (ht : -T' < t) {A : ℕ → Stage.{u}}
    {Φ : ∀ i, (S (φ i)).space.carrier → (A i).space.carrier}
    (hlim : IsPointedLimit atTop
      (fun i => scaleMetric ((A i).metric ((S (φ i)).finish + t / Q (φ i))) (Q (φ i)))
      (fun i => Φ i (x (φ i))) h p (fun i => Φ i ∘ F i))
    (hread : ∀ᶠ i in atTop,
      (S (φ i)).finish + t / Q (φ i) ∈ Icc (A i).start (A i).finish ∧
      ∃ H' : History (A i), ∀ y (B : ℝ → ℝ), ∀ r < (S (φ i)).finish + t / Q (φ i),
        (H (φ i)).ScalLEBack r B (F i y) → H'.ScalLEBack r B (Φ i (F i y)))
    {B : ℝ} (hB : ∀ a : ℝ, ∀ᶠ i in atTop, ∀ w ∈ Riemannian.ball
      ((S (φ i)).metric (S (φ i)).finish) (x (φ i)) (a / √(Q (φ i))),
      (H (φ i)).ScalLEBack ((S (φ i)).finish - T' / Q (φ i)) (fun _ => B * Q (φ i)) w)
    (y : X) : Global.scal h y ≤ B + 1 := by
  obtain ⟨R, hR⟩ := h0.exists_image_subset_ball hc (isCompact_singleton (x := y))
  obtain ⟨i, hRi, ⟨hA, H', hH'⟩, hBi, hsc⟩ := (hR.and (hread.and ((hB R).and
    (hlim.eventually_abs_scal_sub_lt (isCompact_singleton (x := y)) one_pos)))).exists
  have hQi := hQ (φ i)
  have hlt : (S (φ i)).finish - T' / Q (φ i) < (S (φ i)).finish + t / Q (φ i) := by
    have := div_lt_div_of_pos_right ht hQi
    rw [neg_div] at this
    linarith
  have hmem : F i y ∈ Riemannian.ball ((S (φ i)).metric (S (φ i)).finish) (x (φ i))
      (R / √(Q (φ i))) := by
    rw [← ball_scaleMetric_eq _ hQi]
    exact hRi ⟨y, rfl, rfl⟩
  have h1 := (hH' y _ _ hlt (hBi _ hmem)).scal_le_of_mem hlt.le hA
  have h2 := (abs_lt.1 (hsc y rfl)).1
  rw [Global.scal_scaleMetric hQi] at h2
  have h3 : (Q (φ i))⁻¹ * Global.scal ((A i).metric ((S (φ i)).finish + t / Q (φ i)))
      (Φ i (F i y)) ≤ B := by
    rw [inv_mul_le_iff₀ hQi, mul_comm]
    exact h1
  simp only [Function.comp_apply] at h2
  linarith

end Riemannian.Surgery

end
