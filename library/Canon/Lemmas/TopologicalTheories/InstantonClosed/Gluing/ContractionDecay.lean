/-
Nothing escapes from solutions along a contraction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionTails
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.NoEscape

/-!
# Nothing escapes from solutions along a contraction

Outside the window of a contraction its solutions solve the trajectories' equation at both ends,
whatever the parameter.  So when their index leaves nothing for moving trajectories, their
velocities are small far out, uniformly in the parameter, and with bounds in local gauges the
exceptional solutions decay with all derivatives at one exponential rate along subsequences.

## Main results

* `FarTopology.InstantonClosed.isEndedSolution_of_isPathSolution`: solutions as paths with two
  autonomous ends.
* `FarTopology.InstantonClosed.exists_radius_velocity_le_of_contraction`: small velocity far out.
* `FarTopology.InstantonClosed.exists_subseq_decay_exceptionalSolutions`: uniform decay of
  exceptional solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}
  (hT : 0 ≤ T) (hF : ∀ r t, T + 1 ≤ |t| → F r t = e)
  (hc : ∀ r t, T + 1 ≤ |t| → c r t = 0)

include hT hF hc in
omit [CompactSpace M] [T2Space M] in
/-- **Solutions along a contraction are trajectories outside its window.** -/
theorem isEndedSolution_of_isPathSolution {r : ℝ} {α β : Form M} {A : ℝ → Form M}
    (hA : IsPathSolution e (F r) (contractionGradient H K T c r) α β A) :
    IsEndedSolution P π P π (T + 1) α β A where
  conn := hA.1
  smooth := hA.2.1
  flow_left t ht := funext fun a => funext fun x =>
    deriv_eq_vectorField_of_lt H K hT hF hc hA (lt_abs.2 (Or.inr (by linarith))) a x
  flow_right t ht := funext fun a => funext fun x =>
    deriv_eq_vectorField_of_lt H K hT hF hc hA (lt_abs.2 (Or.inl ht)) a x
  left := hA.2.2.2.1
  right := hA.2.2.2.2

variable [Finite (CriticalClass P π)]

include hT hF hc in
/-- **Nothing escapes from solutions along a contraction** of index at most `N` between two
classes, when moving trajectories have index at least one and the solutions left inside index at
least `N`. -/
theorem exists_radius_velocity_le_of_contraction {f : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {N : ℝ}
    (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e (F r) (contractionGradient H K T c r) p q w →
        N ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {a b : Form M} (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P π) {r : ℕ → ℝ}
    {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) a
      (gaugeTransform e (g n) b) (A n))
    (hindex : ∀ n, f a - f (gaugeTransform e (g n) b) + 8 * (perturbedChernSimons P π a -
      perturbedChernSimons P π (gaugeTransform e (g n) b)) ≤ N)
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Iic (-(T + 1)))
    (hafter : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Ici (T + 1))
    (hmid : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (r₀ : ℝ) (p q : Form M) (w : ℝ → Form M)
      (hw : IsPathSolution e (F r₀) (contractionGradient H K T c r₀) p q w) (R L : ℝ),
      StrictMono χ ∧ r₀ ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ L ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
      IsOuterLimit P π P π (fun k => A (φ (χ k))) (fun _ => (hA _).1) w hw.1 R L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : ℝ, ∀ᶠ n in atTop, (∀ t ≤ -T', ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε) ∧
      ∀ t ≥ T', ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε := by
  refine exists_radius_velocity_le hinv hinv hone hone
    (fun n => isEndedSolution_of_isPathSolution H K hT hF hc (hA n)) hbefore hafter
    (fun _ => ha.1) (fun n => isConnection_gaugeTransform e (hg n) hb.1) ha hb (fun _ => rfl)
    (fun n => GaugeSpace.point_gaugeTransform hb.1 (hg n)) (N := N)
    (fun n => by simpa only [hinv _ (hg n) _ hb.1] using hindex n) (fun φ hφ => ?_) hε
  obtain ⟨χ, r₀, p, q, w, hw, R, L, hχ, hr₀, hL, hp, hq, hl⟩ := hmid φ hφ
  exact ⟨χ, p, q, w, isEndedSolution_of_isPathSolution H K hT hF hc hw, R, L, hχ, hL, hp, hq,
    hleast r₀ hr₀ p hp q hq w hw, hl⟩

variable [ConnectedSpace M]

include hT hF hc in
/-- **Exceptional solutions decay uniformly along a subsequence**, when they have index at most
minus one, moving trajectories at least one and solutions along the contraction at least minus
one, the subsequences have limits with bubbles and all derivatives are bounded near each time in
some gauge. -/
theorem exists_subseq_decay_exceptionalSolutions
    (hFs : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {d : OrientationData P π} {a b : IrreducibleCriticalClass P π} {f : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e (F r) (contractionGradient H K T c r) p q w →
        -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hindex : ∀ p ∈ exceptionalSolutions H K T c F d a b, ∀ g ∈ gaugeGroup M,
      IsPathSolution e (F p.1) (contractionGradient H K T c p.1) (d.rep a)
        (gaugeTransform e g (d.rep b)) p.2 →
      f (d.rep a) - f (gaugeTransform e g (d.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e g (d.rep b))) ≤ -1)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ * ∫ x,
        pairInner (hessian P π (d.rep a) u) (hessian P π (d.rep a) u) x
          ∂Manifold.frameVolume e.toFun)
    (hC₁ : 0 < C₁)
    (hgap' : ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₁ * ∫ x,
        pairInner (hessian P π (d.rep b) u) (hessian P π (d.rep b) u) x
          ∂Manifold.frameVolume e.toFun)
    {p : ℕ → ℝ × (ℝ → Form M)} (hp : ∀ n, p n ∈ exceptionalSolutions H K T c F d a b)
    (hconn : ∀ n t, IsConnection ((p n).2 t))
    (hbefore : HasBubbleLimits P π (fun n => (p n).2) hconn fun _ => Iic (-(T + 1)))
    (hafter : HasBubbleLimits P π (fun n => (p n).2) hconn fun _ => Ici (T + 1))
    (hmid : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (r₀ : ℝ) (p' q : Form M) (w : ℝ → Form M)
      (hw : IsPathSolution e (F r₀) (contractionGradient H K T c r₀) p' q w) (R L : ℝ),
      StrictMono χ ∧ r₀ ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ L ∧ p' ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
      IsOuterLimit P π P π (fun k => (p (φ (χ k))).2) (fun _ => hconn _) w hw.1 R L)
    {B : ℕ → List (Fin 3) → ℝ}
    (hjets : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun q => gaugeTransform e h (fixedComponents e (F (p n).1) (p n).2 q)) s i)
        x‖ ≤ B k u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (p (φ n)).2 t i) x‖ ≤
        C j w * Real.exp (-δ * |t|) := by
  choose g hg hsol _ using fun n => (hp n).2
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d b
  obtain ⟨δ, hδ, C, hC⟩ := exists_uniform_decay_of_velocity_small (P := P) (P' := P) hFs
    isCompact_Icc (fun n => Ioo_subset_Icc_self (hp n).1) (R₀ := T + 1) (by linarith)
    (fun n t ht => hF _ t (le_abs.2 (Or.inr (by linarith))))
    (fun n t ht => hF _ t (le_abs.2 (Or.inl ht.le))) ha.1 hb.1 hC₀ hgap hC₁ hgap' hg
    (fun n => isEndedSolution_of_isPathSolution H K hT hF hc (hsol n)) hjets
    fun ε hε => exists_radius_velocity_le_of_contraction H K hT hF hc hinv hone hleast ha hb hg
      hsol (fun n => hindex _ (hp n) _ (hg n) (hsol n)) hbefore hafter hmid hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  exact ⟨fun n => N + n, fun _ _ h => Nat.add_lt_add_left h N, δ, hδ, C,
    fun n => hN _ (Nat.le_add_right N n)⟩

end FarTopology.InstantonClosed

end
