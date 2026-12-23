/-
The levels of the lift of a map that turns forward along a field everywhere.
-/
import Canon.Lemmas.Covering.BandRetract
import Canon.Manifold3.ThurstonNorm.Proofs.CoverLift

/-!
# Lifted levels of a forward map

Let a map to the circle turn forward everywhere along a field tangent to the boundary. Along the
lifted flow on a simply connected covering space its real lift rises at a positive rate, so each
orbit meets each level once and every level is a simply connected retract of the space.

## Main results

* `Circle.exists_flow_hit`
* `Circle.isRetractOf_liftedLevel`, `Circle.isSimplyConnected_liftedLevel`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter

namespace Circle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] {f : C(W, Circle)}
  (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
  {v : (x : W) → TangentSpace (𝓡∂ n) x}
  (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
  (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
  (hfv : ∀ x, 0 < angularSpeed (𝓡∂ n) f x (v x))
  {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  {p : X → W} (hp : IsCoveringMap p) (u : C(X, ℝ))
  (hu : ∀ x, Circle.exp (2 * π * u x) = f (p x))

include hf hv htan hfv hp hu

/-- Along the lifted flow each orbit meets each level at one time, continuous in the point. -/
theorem exists_flow_hit :
    ∃ Φ : Flow ℝ X, ∀ t : ℝ, ∃ η : C(X, ℝ),
      ∀ x, u (Φ (η x) x) = t ∧ ∀ s, u (Φ s x) = t → s = η x := by
  obtain ⟨Φ, hΦ⟩ := exists_flow_lift hv htan hp
  refine ⟨Φ, ?_⟩
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  -- the least speed
  have hs : Continuous fun y => angularSpeed (𝓡∂ n) f y (v y) :=
    (contMDiff_angularSpeed hf hv).continuous
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn (nonempty_of_mem (mem_univ (p x₀)))
    hs.continuousOn
  set α := angularSpeed (𝓡∂ n) f y₀ (v y₀) / (2 * π)
  have hα : 0 < α := div_pos (hfv y₀) (by positivity)
  have hd : ∀ x s, HasDerivAt (fun r => u (Φ r x))
      (angularSpeed (𝓡∂ n) f (p (Φ s x)) (v (p (Φ s x))) / (2 * π)) s := fun x s =>
    hasDerivAt_lift (hf.of_le (by simp)) (hΦ x) (L := fun r => u (Φ r x))
      (u.continuous.comp (Φ.continuous continuous_id continuous_const)) (fun r => hu _) s
  have hrise : ∀ x s s', s ≤ s' → α * (s' - s) ≤ u (Φ s' x) - u (Φ s x) := fun x s s' hss =>
    Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc s s')
      (fun r _ => (hd x r).continuousAt.continuousWithinAt)
      (fun r _ => (hd x r).differentiableAt.differentiableWithinAt)
      (fun r _ => (hd x r).deriv ▸ (div_le_div_iff_of_pos_right (by positivity)).2
        (hy₀ (mem_univ (p (Φ r x)))))
      s (left_mem_Icc.2 hss) s' (right_mem_Icc.2 hss) hss
  have hmono : ∀ x, StrictMono fun s => u (Φ s x) := fun x s s' hss => by
    have := hrise x s s' hss.le
    nlinarith
  intro t
  have hex : ∀ x, ∃ s, u (Φ s x) = t := fun x => by
    have hc : Continuous fun s => u (Φ s x) :=
      u.continuous.comp (Φ.continuous continuous_id continuous_const)
    obtain ⟨T, hT, hT0⟩ : ∃ T, |t - u x| ≤ α * T ∧ 0 ≤ T :=
      ⟨|t - u x| / α, by rw [mul_div_cancel₀ _ hα.ne'], by positivity⟩
    have h0 : u (Φ 0 x) = u x := congrArg u (Φ.map_zero_apply x)
    have h1 := hrise x 0 T hT0
    have h2 := hrise x (-T) 0 (by linarith)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : -T ≤ T) hc.continuousOn
      (show t ∈ Icc (u (Φ (-T) x)) (u (Φ T x)) by
        rw [abs_le] at hT
        constructor <;> linarith [hT.1, hT.2])
    exact ⟨s, hs⟩
  choose η hη using hex
  have hηc : Continuous η := continuous_iff_continuousAt.2 fun x => tendsto_order.2
    ⟨fun a ha => by
      have hlt : u (Φ a x) < t := hη x ▸ hmono x ha
      filter_upwards [(u.continuous.comp (Φ.continuous continuous_const continuous_id)).continuousAt
        (x := x) |>.eventually_lt_const hlt] with y hy
      exact (hmono y).lt_iff_lt.1 (show u (Φ a y) < u (Φ (η y) y) by rw [hη]; exact hy),
    fun a ha => by
      have hlt : t < u (Φ a x) := hη x ▸ hmono x ha
      filter_upwards [(u.continuous.comp (Φ.continuous continuous_const continuous_id)).continuousAt
        (x := x) |>.eventually_const_lt hlt] with y hy
      exact (hmono y).lt_iff_lt.1 (show u (Φ (η y) y) < u (Φ a y) by rw [hη]; exact hy)⟩
  exact ⟨⟨η, hηc⟩, fun x => ⟨hη x, fun s hs => (hmono x).injective (hs.trans (hη x).symm)⟩⟩

/-- **The lifted levels are retracts.** -/
theorem isRetractOf_liftedLevel (t : ℝ) : (u ⁻¹' {t}).IsRetractOf univ := by
  obtain ⟨Φ, hΦ⟩ := exists_flow_hit hf hv htan hfv hp u hu
  obtain ⟨η, hη⟩ := hΦ t
  refine ⟨subset_univ _, fun x => Φ (η x) x, (Φ.continuous η.continuous continuous_id).continuousOn,
    fun x _ => (hη x).1, fun x hx => ?_⟩
  show Φ (η x) x = x
  rw [← (hη x).2 0 ((congrArg u (Φ.map_zero_apply x)).trans hx)]
  exact Φ.map_zero_apply x

/-- The lifted levels are simply connected. -/
theorem isSimplyConnected_liftedLevel (t : ℝ) : IsSimplyConnected (u ⁻¹' {t}) :=
  (isRetractOf_liftedLevel hf hv htan hfv hp u hu t).isSimplyConnected

end Circle
