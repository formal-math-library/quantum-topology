/-
Spaces of holonomy perturbations with finitely many given cylinder data.
-/
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists

/-!
# Spaces of perturbations with given data

Cylinder data with a gradient and bounds can be put in front of the sequence of a space of
holonomy perturbations, with the weight of a space in which they come first.  So any finitely
many data are among those of one space, as its first terms.

## Main results

* `FarTopology.InstantonClosed.exists_perturbationSpace_cons`: one more datum in front.
* `FarTopology.InstantonClosed.exists_perturbationSpace_data`: finitely many first data.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A bound stays one when it grows. -/
theorem hasCBound_mono {m : ℕ} {R R' : ℝ} {b : Form M} (h : HasCBound e m R b) (hR : R ≤ R') :
    HasCBound e m R' b := fun w hw a x => (h w hw a x).trans hR

/-- **One more datum in front** of the sequence of a space of perturbations. -/
theorem exists_perturbationSpace_cons (D : CylinderData M) (P : PerturbationSpace e) :
    ∃ P' : PerturbationSpace e, P'.data 0 = D ∧ ∀ i, P'.data (i + 1) = P.data i := by
  obtain ⟨Q, rfl⟩ := exists_perturbationSpace e D
  refine ⟨{
    data := Nat.rec (Q.data 0) fun i _ => P.data i
    weight := Nat.rec (Q.weight 0) fun i _ => P.weight i
    grad := Nat.rec (Q.grad 0) fun i _ => P.grad i
    compactSpace := inferInstance
    weight_pos := fun i => by cases i <;> [exact Q.weight_pos 0; exact P.weight_pos _]
    isGradient := fun i => by cases i <;> [exact Q.isGradient 0; exact P.isGradient _]
    smooth := fun i => by cases i <;> [exact Q.smooth 0; exact P.smooth _]
    bound_eval := fun j => ?_
    bound_grad_smooth := fun j m => ?_
    bound_grad_sobolev := fun j m p hp hmp => ?_
    lipschitz_grad := ?_
    dense := fun D₀ N Φ hΦ k => ?_ }, rfl, fun _ => rfl⟩
  · obtain ⟨K, hK⟩ := P.bound_eval j
    obtain ⟨K₀, hK₀⟩ := Q.bound_eval j
    refine ⟨max K K₀, fun i => ?_⟩
    cases i with
    | zero =>
      exact fun A b hA hb hb1 => (hK₀ 0 A b hA hb hb1).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos 0).le)
    | succ i =>
      exact fun A b hA hb hb1 => (hK i A b hA hb hb1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos i).le)
  · obtain ⟨K, hK⟩ := P.bound_grad_smooth j m
    obtain ⟨K₀, hK₀⟩ := Q.bound_grad_smooth j m
    refine ⟨max K K₀, fun i => ?_⟩
    cases i with
    | zero =>
      exact fun A b R hA hb hR hAR hb1 =>
          hasCBound_mono e (hK₀ 0 A b R hA hb hR hAR hb1) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos 0).le) (by positivity))
    | succ i =>
      exact fun A b R hA hb hR hAR hb1 =>
          hasCBound_mono e (hK i A b R hA hb hR hAR hb1) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos i).le) (by positivity))
  · obtain ⟨K, hK⟩ := P.bound_grad_sobolev j m p hp hmp
    obtain ⟨K₀, hK₀⟩ := Q.bound_grad_sobolev j m p hp hmp
    refine ⟨max K K₀, fun i => ?_⟩
    cases i with
    | zero =>
      exact fun A b hA hb hb1 => (hK₀ 0 A b hA hb hb1).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos 0).le)
          (pow_nonneg (add_nonneg zero_le_one (sobolevNorm_nonneg e m p A)) _))
    | succ i =>
      exact fun A b hA hb hb1 => (hK i A b hA hb hb1).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos i).le)
          (pow_nonneg (add_nonneg zero_le_one (sobolevNorm_nonneg e m p A)) _))
  · obtain ⟨K, hK⟩ := P.lipschitz_grad
    obtain ⟨K₀, hK₀⟩ := Q.lipschitz_grad
    refine ⟨max K K₀, fun i => ?_⟩
    cases i with
    | zero =>
      exact fun p A A' hp hA hA' => (hK₀ 0 p A A' hp hA hA').trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos 0).le)
            (sobolevNorm_nonneg e 0 p _))
    | succ i =>
      exact fun p A A' hp hA hA' => (hK i p A A' hp hA hA').trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos i).le)
            (sobolevNorm_nonneg e 0 p _))
  · obtain ⟨i, hi⟩ := P.dense D₀ N Φ hΦ k
    exact ⟨i + 1, hi⟩

/-- **Any finitely many cylinder data are first terms of one space of perturbations.** -/
theorem exists_perturbationSpace_data {m : ℕ} (L : Fin m → CylinderData M) :
    ∃ P : PerturbationSpace e, ∀ j : Fin m, P.data j = L j := by
  induction m with
  | zero => exact (nonempty_perturbationSpace e).elim fun P => ⟨P, fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih fun j => L j.succ
    obtain ⟨P', h0, hs⟩ := exists_perturbationSpace_cons e (L 0) P
    refine ⟨P', fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => rw [Fin.val_succ, hs, hP]

end FarTopology.InstantonClosed

end
