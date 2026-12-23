/-
The flow equation with gauge fixing near a path of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivLipschitz
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue

/-!
# The flow equation near a path

A path of connections `A + b` together with a function `γ` for its time component solves the
perturbed equation on the cylinder in the gauge `∂γ/∂t = d_A^* b` exactly when the defect of `A`,
the linearised operator at `A` and a remainder of second order in `(γ, b)` add up to zero.

* `FarTopology.InstantonClosed.cylinderRemainder`: the remainder of second order.
* `FarTopology.InstantonClosed.deriv_add_eq_iff`: the equation in terms of the linearised operator.
* `FarTopology.InstantonClosed.exists_norm_cylinderRemainder_sub_le`: the remainder is Lipschitz
  with a constant of the size of the arguments.
* `FarTopology.InstantonClosed.exists_norm_vectorField_quadratic_le`: so the vector field is
  linear up to a quadratic remainder.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e) (π : P.Element)

/-- The remainder of the gradient of the perturbation after its linearisation. -/
def gradientRemainder (A b : Form M) : Form M :=
  P.gradient π (A + b) - P.gradient π A - P.gradientDeriv π A b

/-- The terms of second order of the flow equation at the connection `A` in the pair `(γ, b)`. -/
def cylinderRemainder (A : Form M) (u : Pair M) : Pair M :=
  (0, fun a x => ⁅u.2 (a + 1) x, u.2 (a + 2) x⁆ + ⁅u.2 a x, u.1 x⁆ +
    gradientRemainder P π A u.2 a x)

/-- The vector field and the gauge direction at `A + b` are those at `A`, the linearisation and
the terms of second order. -/
theorem vectorField_add_covDeriv {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) (a : Fin 3) (x : M) :
    vectorField P π (A + u.2) a x + covDeriv e (A + u.2) u.1 a x =
      vectorField P π A a x + (hessian P π A u).2 a x + (cylinderRemainder P π A u).2 a x := by
  have h := starCurvature_add_sub (e := e) hA hu.2.2 a x
  simp only [vectorField, hessian, extendedHessian, cylinderRemainder, gradientRemainder,
    covDeriv, starCovCurl, Pi.add_apply, Pi.sub_apply, Prod.snd_add]
  rw [sub_eq_iff_eq_add.1 h]
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

/-- **The flow equation near a path**: for the pair `(γ, b)` at the time `t` the equation
`∂(A + b)/∂t = *F + grad π + d γ` at `A + b` says that the defect of `A`, the linearised operator
and the remainder cancel. -/
theorem deriv_add_eq_iff {A : ℝ → Form M} {u : PairPath M} {t : ℝ} (hA : IsConnection (A t))
    (hu : IsSmoothPair (u t)) {a : Fin 3} {x : M}
    (hAd : DifferentiableAt ℝ (fun s => A s a x) t)
    (hud : DifferentiableAt ℝ (fun s => (u s).2 a x) t) :
    deriv (fun s => (A s + (u s).2) a x) t =
        vectorField P π (A t + (u t).2) a x + covDeriv e (A t + (u t).2) (u t).1 a x ↔
      deriv (fun s => A s a x) t - vectorField P π (A t) a x +
        (linearizedOperator P π A u t).2 a x - (cylinderRemainder P π (A t) (u t)).2 a x = 0 := by
  have hl : (linearizedOperator P π A u t).2 a x =
      deriv (fun s => (u s).2 a x) t - (hessian P π (A t) (u t)).2 a x := rfl
  rw [vectorField_add_covDeriv P π hA hu, show (fun s => (A s + (u s).2) a x) =
    fun s => A s a x + (u s).2 a x from rfl, deriv_fun_add hAd hud, hl, ← sub_eq_zero]
  constructor <;> intro h <;> rw [← h] <;> abel

omit [MeasurableSpace M] [BorelSpace M] in
/-- The difference of two brackets of small quaternions is small. -/
theorem norm_lie_sub_lie_le {p q p' q' : ℍ[ℝ]} {R d : ℝ} (hp : ‖p‖ ≤ R) (hq' : ‖q'‖ ≤ R)
    (hdp : ‖p - p'‖ ≤ d) (hdq : ‖q - q'‖ ≤ d) : ‖⁅p, q⁆ - ⁅p', q'⁆‖ ≤ 4 * (R * d) := by
  have h : ⁅p, q⁆ - ⁅p', q'⁆ = ⁅p, q - q'⁆ + ⁅p - p', q'⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul]; abel
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add (norm_lie_le _ _) (norm_lie_le _ _)).trans ?_)
  have h1 : ‖p‖ * ‖q - q'‖ ≤ R * d :=
    mul_le_mul hp hdq (norm_nonneg _) ((norm_nonneg _).trans hp)
  have h2 : ‖p - p'‖ * ‖q'‖ ≤ d * R :=
    mul_le_mul hdp hq' (norm_nonneg _) ((norm_nonneg _).trans hdp)
  linarith

/-- **The remainder of the gradient is Lipschitz with a constant of the size of the arguments**,
uniformly in the connection and the perturbation. -/
theorem exists_norm_gradientRemainder_sub_le [CompactSpace M] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A b c : Form M) (R S : ℝ), IsConnection A → IsConnection b →
      IsConnection c → 0 < R → 0 < S → (∀ a x, ‖b a x‖ ≤ R) → (∀ a x, ‖c a x‖ ≤ R) →
      (∀ a x, ‖b a x - c a x‖ ≤ S) → ∀ a x,
        ‖gradientRemainder P π A b a x - gradientRemainder P π A c a x‖ ≤
          K * P.norm π * R * S := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_taylor_le P
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradientDeriv_sub_le P
  refine ⟨2 * K + L, by positivity, fun π A b c R S hA hb hc hR hS hbR hcR hd a x => ?_⟩
  have hsub : IsConnection (b - c) := by simpa [sub_eq_add_neg] using hb.add (hc.smul (-1))
  set S' := min S (2 * R) with hS'
  have hS'0 : 0 < S' := lt_min hS (by linarith)
  have hd' : ∀ i y, ‖(b - c) i y‖ ≤ S' := fun i y =>
    le_min (hd i y) ((norm_sub_le _ _).trans (by linarith [hbR i y, hcR i y]))
  have h1 := hK π (A + c) (b - c) S' (hA.add hc) hsub hS'0 hd' a x
  have h2 := hL π A c (b - c) R S' hA hc hsub hR hS'0 hcR hd' a x
  have hadd := congrFun (congrFun (gradientDeriv_add P π hA hc hsub) a) x
  rw [add_sub_cancel, Pi.add_apply, Pi.add_apply] at hadd
  rw [show A + c + (b - c) = A + b by abel] at h1
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hle : K * P.norm π * S' ^ 2 + L * P.norm π * R * S' ≤
      (2 * K + L) * P.norm π * R * S := by
    have h3 : S' ^ 2 ≤ 2 * R * S := by
      rw [sq]; exact mul_le_mul (min_le_right _ _) (min_le_left _ _) hS'0.le (by linarith)
    have h4 : R * S' ≤ R * S := mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hK0 hn),
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hL0 hn)]
  refine le_trans (le_of_eq_of_le (congrArg norm ?_)
    ((norm_add_le _ _).trans (add_le_add h1 h2))) hle
  simp only [gradientRemainder, Pi.sub_apply, hadd]
  abel

/-- **The remainder is Lipschitz with a constant of the size of the arguments**, uniformly in the
connection and the perturbation. -/
theorem exists_norm_cylinderRemainder_sub_le [CompactSpace M] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A : Form M) (u v : Pair M) (R S : ℝ), IsConnection A → IsConnection u.2 →
      IsConnection v.2 → 0 < R → 0 < S → (∀ x, ‖u.1 x‖ ≤ R ∧ ∀ a, ‖u.2 a x‖ ≤ R) →
      (∀ x, ‖v.1 x‖ ≤ R ∧ ∀ a, ‖v.2 a x‖ ≤ R) →
      (∀ x, ‖u.1 x - v.1 x‖ ≤ S ∧ ∀ a, ‖u.2 a x - v.2 a x‖ ≤ S) → ∀ a x,
        ‖(cylinderRemainder P π A u).2 a x - (cylinderRemainder P π A v).2 a x‖ ≤
          (8 + K * P.norm π) * R * S := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientRemainder_sub_le P
  refine ⟨K, hK0, fun π A u v R S hA hu hv hR hS huR hvR hd a x => ?_⟩
  have h1 := norm_lie_sub_lie_le ((huR x).2 (a + 1)) ((hvR x).2 (a + 2)) ((hd x).2 (a + 1))
    ((hd x).2 (a + 2))
  have h2 := norm_lie_sub_lie_le ((huR x).2 a) (hvR x).1 ((hd x).2 a) (hd x).1
  have h3 := hK π A u.2 v.2 R S hA hu hv hR hS (fun a x => (huR x).2 a) (fun a x => (hvR x).2 a)
    (fun a x => (hd x).2 a) a x
  simp only [cylinderRemainder]
  rw [add_sub_add_comm, add_sub_add_comm]
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq ?_
  ring

/-- **The vector field is linear up to a quadratic remainder**, uniformly in the connection. -/
theorem exists_norm_vectorField_quadratic_le [CompactSpace M] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (A b c : Form M) (R S : ℝ), IsConnection A → IsConnection b → IsConnection c → 0 < R →
      0 < S → (∀ a x, ‖b a x‖ ≤ R) → (∀ a x, ‖c a x‖ ≤ R) →
      (∀ a x, ‖b a x - c a x‖ ≤ S) → ∀ a x,
        ‖vectorField P π (A + b) a x - vectorField P π (A + c) a x -
          (hessian P π A (0, b - c)).2 a x‖ ≤ K * R * S := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_cylinderRemainder_sub_le P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  refine ⟨8 + K * P.norm π, by positivity, fun A b c R S hA hb hc hR hS hbR hcR hd a x => ?_⟩
  have hsub : IsConnection (b - c) := by simpa [sub_eq_add_neg] using hb.add (hc.smul (-1))
  have hpair : ∀ {d : Form M}, IsConnection d → IsSmoothPair ((0 : M → ℍ[ℝ]), d) := fun hd =>
    ⟨contMDiff_const, fun _ => Quaternion.re_zero, hd⟩
  have h0 : ∀ B, covDeriv e B (0 : M → ℍ[ℝ]) a x = 0 := fun B => by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero _
  have hb' := vectorField_add_covDeriv P π hA (hpair hb) a x
  have hc' := vectorField_add_covDeriv P π hA (hpair hc) a x
  simp only [h0, add_zero] at hb' hc'
  have hlin : (hessian P π A (0, b)).2 a x =
      (hessian P π A (0, b - c)).2 a x + (hessian P π A (0, c)).2 a x := by
    have h := congrArg (fun p : Pair M => p.2 a x)
      (hessian_add P π hA (hpair hsub) (hpair hc))
    simpa using h
  refine le_of_eq_of_le (congrArg norm ?_) (hK π A (0, b) (0, c) R S hA hb hc hR hS
    (fun x => ⟨by simpa using hR.le, fun a => hbR a x⟩)
    (fun x => ⟨by simpa using hR.le, fun a => hcR a x⟩)
    (fun x => ⟨by simpa using hS.le, fun a => hd a x⟩) a x)
  rw [hb', hc', hlin]
  abel

end FarTopology.InstantonClosed

end
