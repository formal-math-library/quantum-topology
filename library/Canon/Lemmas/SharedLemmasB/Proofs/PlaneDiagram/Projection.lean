import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic

/-!
# Projections of links, read with period one

A plane diagram is the projection of a link in the official sense when it has the curves of the
link itself, with their parameters; for the diagrams of period one the components of the link may
be renumbered and run through with other parameters.  So the second notion is the first one for
some link with the same oriented components.

## Main results

* `SharedLemmasB.PlaneDiagram.isProjectionOf_toPeriodOne_iff`.
-/

noncomputable section

open Set Real
open scoped ContDiff Manifold

namespace SharedLemmasB.PlaneDiagram

variable {n : ℕ}

/-- A link with its components renumbered and run through with other parameters, in the same
direction. -/
def rerun (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) (h : Fin n → Canon.CircleReparam) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (fun i t => L (σ i) (2 * π * (h i).toFun (t / (2 * π))))
    (fun i => (L.contDiff (σ i)).comp
      (contDiff_const.mul ((h i).smooth.comp (contDiff_id.div_const _))))
    (fun i t => by
      have hp : (2 * π : ℝ) ≠ 0 := by positivity
      dsimp only
      rw [add_div, div_self hp, (h i).map_add_one, mul_add, mul_one, L.periodic])
    (fun i t => by
      have hp : (0 : ℝ) < 2 * π := by positivity
      have hh : HasDerivAt (fun t => 2 * π * (h i).toFun (t / (2 * π)))
          (2 * π * (deriv (h i).toFun (t / (2 * π)) * (2 * π)⁻¹)) t := by
        refine HasDerivAt.const_mul _ (HasDerivAt.comp t (h := fun t => t / (2 * π))
          ((h i).differentiable _).hasDerivAt ?_)
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 * π)⁻¹
      have hL := ((L.contDiff (σ i)).differentiable (by simp)
        (2 * π * (h i).toFun (t / (2 * π)))).hasDerivAt
      have hc : HasDerivAt (fun t => L (σ i) (2 * π * (h i).toFun (t / (2 * π)))) _ t :=
        HasDerivAt.scomp (h := fun t => 2 * π * (h i).toFun (t / (2 * π))) t hL hh
      rw [hc.deriv]
      exact smul_ne_zero (mul_pos hp (mul_pos ((h i).deriv_pos _) (inv_pos.2 hp))).ne'
        (L.deriv_ne_zero _ _))
    fun i j s t hst => by
      have hp : (2 * π : ℝ) ≠ 0 := by positivity
      obtain ⟨hij, k, hk⟩ := L.injective hst
      obtain rfl := σ.injective hij
      refine ⟨rfl, k, ?_⟩
      have : (h i).toFun (s / (2 * π)) = (h i).toFun (t / (2 * π) + k) := by
        rw [(h i).map_add_int]
        refine mul_left_cancel₀ hp ?_
        linear_combination hk
      have := (h i).strictMono.injective this
      field_simp at this
      linear_combination this

variable {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The two notions of projections agree**: read with period one, a plane diagram is a
projection of a link in the second sense exactly when it is, in the official sense, the projection
of this link with its components renumbered and run through with other parameters. -/
theorem isProjectionOf_toPeriodOne_iff :
    (toPeriodOne D).IsProjectionOf L.toPeriodOne ↔ ∃ σ h, D.IsProjectionOf (rerun L σ h) := by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have hc (t : ℝ) : 2 * π * t / (2 * π) = t := mul_div_cancel_left₀ t hp
  have hc' (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t hp
  refine exists_congr fun σ => exists_congr fun h => and_congr ?_ ?_
  · refine forall_congr' fun i => ⟨fun H t => ?_, fun H t => ?_⟩
    · have := H (t / (2 * π))
      refine coordPair.injective ?_
      have h2 : coordPair (D i (2 * π * (t / (2 * π)))) = coordPair (D i t) := by rw [hc']
      exact h2.symm.trans this.symm
    · have := congrArg coordPair (H (2 * π * t))
      refine Eq.trans ?_ this.symm
      change _ = coordPair (Diagram.vertProj (L (σ i) (2 * π * (h i).toFun (2 * π * t / (2 * π)))))
      rw [hc]
      rfl
  · constructor
    · intro H i j s t hst hne
      have := H (i, s / (2 * π)) (j, t / (2 * π)) (by
        change coordPair (D i (2 * π * (s / (2 * π)))) = coordPair (D j (2 * π * (t / (2 * π))))
        rw [hc', hc', hst]) fun h' => hne (sameParam_div_iff.1 h')
      change (D.IsOver i (2 * π * (s / (2 * π))) ↔ _) at this
      rwa [hc'] at this
    · intro H p q hpq hne
      have := H p.1 q.1 (2 * π * p.2) (2 * π * q.2) (coordPair.injective hpq) fun h' =>
        hne (Canon.CurveFamily.sameParam_iff_two_pi_mul.2 h')
      change (_ ↔ L (σ q.1) (2 * π * (h q.1).toFun (2 * π * q.2 / (2 * π))) 2 <
        L (σ p.1) (2 * π * (h p.1).toFun (2 * π * p.2 / (2 * π))) 2) at this
      rwa [hc, hc] at this

end SharedLemmasB.PlaneDiagram
