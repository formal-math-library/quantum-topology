/-
Limits of solutions of interpolating data with uniformly decaying velocity.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.DecayLimit

/-!
# Limits of solutions with uniform decay

Uniform limits of connections go to limits of the gradient of interpolating data, so a limit with
two derivatives of solutions solves the equation.  Solutions which start at one connection and
whose velocities decay with all derivatives at one exponential rate have a subsequence converging
with all derivatives uniformly on the line to a solution with the same decay, and their other
ends converge.

## Main results

* `FarTopology.InstantonClosed.formVelocity_eq_of_limit`: the limit solves the equation.
* `FarTopology.InstantonClosed.exists_subseq_isFlowLine_of_decay`: the limit of a subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Uniformly convergent forms have uniformly convergent components in another frame. -/
theorem tendstoUniformly_matForm (e e' : OrientedFrame o) {ι : Type*} {l : Filter ι}
    {B : ι → Form M} {L : Form M} (h : ∀ a, TendstoUniformly (fun n => B n a) (L a) l) (a : Fin 3) :
    TendstoUniformly (fun n => matForm (e.transition e') (B n) a)
      (matForm (e.transition e') L a) l := by
  choose D hD using fun b => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_transition e e' a b).continuous.continuousOn
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have hS : 0 < ∑ b, |D b| + 1 := by positivity
  filter_upwards [eventually_all.2 fun b => Metric.tendstoUniformly_iff.1 (h b)
    (ε / (∑ b, |D b| + 1)) (div_pos hε hS)] with n hn x
  rw [dist_eq_norm]
  simp only [matForm, ← Finset.sum_sub_distrib, ← smul_sub]
  refine ((norm_sum_le_of_le _ fun b _ => (norm_smul_le _ _).trans (mul_le_mul
    ((hD b x trivial).trans (le_abs_self _)) (by rw [← dist_eq_norm]; exact (hn b x).le)
    (norm_nonneg _) (abs_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ hS]
  linarith

omit [T2Space M] [CompactSpace M] in
/-- The gradient of a perturbation passes to uniform limits of connections. -/
theorem tendsto_gradient {e : OrientedFrame o} (P : PerturbationFamily e) (π : P.Element)
    {ι : Type*} {l : Filter ι} {B : ι → Form M} {L : Form M} (hB : ∀ n, IsConnection (B n))
    (hL : IsConnection L) (h : ∀ a, TendstoUniformly (fun n => B n a) (L a) l) (a : Fin 3) (x : M) :
    Tendsto (fun n => P.gradient π (B n) a x) l (𝓝 (P.gradient π L a x)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_add_sub_le P π
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_all.2 fun b => Metric.tendstoUniformly_iff.1 (h b) (ε / (K + 1))
    (by positivity)] with n hn
  have hb := hK L (B n + (-1 : ℝ) • L) (ε / (K + 1)) hL ((hB n).add (hL.smul _)) (by positivity)
    (fun b y => by
      have := (hn b y).le
      rw [dist_eq_norm, norm_sub_rev] at this
      simpa [sub_eq_add_neg] using this) a x
  rw [show L + (B n + (-1 : ℝ) • L) = B n by module] at hb
  rw [dist_eq_norm]
  refine hb.trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

variable {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] in
/-- The gradient of interpolating data in the first frame passes to uniform limits of
connections. -/
theorem tendsto_baseGradient (t : ℝ) {ι : Type*} {l : Filter ι} {B : ι → Form M}
    {L : Form M} (hB : ∀ n, IsConnection (B n)) (hL : IsConnection L)
    (h : ∀ a, TendstoUniformly (fun n => B n a) (L a) l) (a : Fin 3) (x : M) :
    Tendsto (fun n => H.baseGradient t (B n) a x) l (𝓝 (H.baseGradient t L a x)) := by
  obtain ⟨N, hN⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN
  set ρ : P.Element := ⟨H.coeff t, (hN t).1⟩
  simp only [Homotopy.baseGradient, Pi.add_apply, Pi.smul_apply]
  exact (((tendsto_gradient P π hB hL h a x).const_smul _).add
    ((tendsto_finsetSum _ fun c _ => (tendsto_gradient P' π'
      (fun n => isConnection_matForm _ _ (hB n)) (isConnection_matForm _ _ hL)
      (tendstoUniformly_matForm e e' h) c x).const_smul _).const_smul _)).add
    (tendsto_gradient P ρ hB hL h a x)

omit [T2Space M] in
/-- The gradient of interpolating data passes to uniform limits of connections. -/
theorem tendsto_homotopyGradient (t : ℝ) {ι : Type*} {l : Filter ι} {B : ι → Form M}
    {L : Form M} (hB : ∀ n, IsConnection (B n)) (hL : IsConnection L)
    (h : ∀ a, TendstoUniformly (fun n => B n a) (L a) l) (a : Fin 3) (x : M) :
    Tendsto (fun n => H.gradient t (B n) a x) l (𝓝 (H.gradient t L a x)) := by
  simp only [Homotopy.gradient, show (fun x => (H.matrix t x)⁻¹) = (H.frame t).transition e from
    inv_transition e (H.frame t)]
  exact tendsto_finsetSum _ fun b _ => (tendsto_baseGradient H t
    (fun n => isConnection_matForm _ _ (hB n)) (isConnection_matForm _ _ hL)
    (tendstoUniformly_matForm (H.frame t) e h) b x).const_smul _

omit [T2Space M] in
/-- **A limit of solutions solves the equation**: the values and first derivatives converge
uniformly and the velocities pointwise. -/
theorem formVelocity_eq_of_limit {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → ℝ → Form M}
    {L : ℝ → Form M} {t : ℝ} (hA : ∀ n, IsConnection (A n t)) (hL : IsConnection (L t))
    (hflow : ∀ n, formVelocity (A n) t = matForm (H.frameVelocity t) (A n t) +
      starCurvature (H.frame t) (A n t) + H.gradient t (A n t))
    (h0 : ∀ a, TendstoUniformly (fun n => A n t a) (L t a) l)
    (h1 : ∀ i a x, Tendsto (fun n => (H.frame t).deriv i (A n t a) x) l
      (𝓝 ((H.frame t).deriv i (L t a) x)))
    (hv : ∀ a x, Tendsto (fun n => formVelocity (A n) t a x) l (𝓝 (formVelocity L t a x))) :
    formVelocity L t = matForm (H.frameVelocity t) (L t) + starCurvature (H.frame t) (L t) +
      H.gradient t (L t) := by
  funext a x
  have hp : ∀ b, Tendsto (fun n => A n t b x) l (𝓝 (L t b x)) := fun b => (h0 b).tendsto_at x
  refine tendsto_nhds_unique (hv a x) ((((tendsto_finsetSum _ fun b _ => (hp b).const_smul _).add
    ?_).add (tendsto_homotopyGradient H t hA hL h0 a x)).congr fun n =>
      by rw [hflow n]; rfl)
  simp only [starCurvature, Ring.lie_def]
  exact (((h1 _ _ x).sub (h1 _ _ x)).sub (tendsto_finsetSum _ fun k _ => (hp k).const_smul _)).add
    (((hp _).mul (hp _)).sub ((hp _).mul (hp _)))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The derivatives along another frame from those along the first. -/
theorem tendsto_deriv_frame (f : OrientedFrame o) {ι : Type*} {l : Filter ι}
    {B : ι → M → ℍ[ℝ]} {L : M → ℍ[ℝ]} {x : M}
    (h : ∀ k, Tendsto (fun n => e.deriv k (B n) x) l (𝓝 (e.deriv k L x))) (i : Fin 3) :
    Tendsto (fun n => f.deriv i (B n) x) l (𝓝 (f.deriv i L x)) := by
  simp only [deriv_eq_sum_transition e f]
  exact tendsto_finsetSum _ fun k _ => (h k).const_smul _

variable [ConnectedSpace M]

/-- **A subsequence converges to a solution.**  Solutions from one connection whose velocities
decay with all derivatives at one exponential rate have a subsequence converging with all
derivatives, uniformly on the line, to a solution from that connection, and their ends converge
uniformly to its end. -/
theorem exists_subseq_isFlowLine_of_decay {α : Form M} (hα : IsConnection α) {β : ℕ → Form M}
    {A : ℕ → ℝ → Form M} (hA : ∀ n, H.IsFlowLine α (β n) (A n)) {δ : ℝ} (hδ : 0 < δ)
    {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → Form M) (γ : Form M), StrictMono φ ∧ IsConnection γ ∧
      H.IsFlowLine α γ L ∧ (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop := by
  obtain ⟨φ, L, γ, hφ, hγ, hLc, hLs, hL0, hL1, hend, hu⟩ := exists_subseq_limit_from_start hα
    (fun n => (hA n).1) (fun n => (hA n).2.1) (fun n => (hA n).2.2.2.1) (fun n => (hA n).2.2.2.2)
    hδ hdec
  have hpt : ∀ j w i t x, Tendsto
      (fun n => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x) atTop
      (𝓝 (e.iteratedDeriv w (formVelocity^[j] L t i) x)) := fun j w i t x =>
    (hu j w i).tendsto_at (t, x)
  have hslice : ∀ t i, TendstoUniformly (fun n => A (φ n) t i) (L t i) atTop := fun t i =>
    Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformly_iff.1 (hu 0 [] i) ε
      hε).mono fun n hn x => hn (t, x)
  refine ⟨φ, L, γ, hφ, hγ, ⟨hLc, hLs, fun t a x => ?_, hL0, hL1⟩, hend, hu⟩
  exact congrFun (congrFun (formVelocity_eq_of_limit H (fun n => (hA (φ n)).1 t) (hLc t)
    (fun n => funext fun a => funext fun x => (hA (φ n)).2.2.1 t a x) (hslice t)
    (fun i a x => tendsto_deriv_frame (e := e) (H.frame t) (fun k => hpt 0 [k] a t x) i)
    (fun a x => hpt 1 [] a t x)) a) x

end FarTopology.InstantonClosed

end
