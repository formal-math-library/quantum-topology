import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# Gauge invariant functions of the angles

A linear function of the angles takes equal values on based gauge equivalent shapes exactly when
it vanishes on every change of the angles made by such an equivalence: small changes lead from
the shape with all angles `π/3` to a shape.  Where every side lies in the boundary every edge does,
so based gauge equivalence changes no angle and every linear function is gauge invariant.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.isGaugeInvariant_iff_gaugeChange`.
* `QuantumTeichmuller.OrderedTriangulation.isGaugeInvariant_of_partner_eq`.
-/

noncomputable section

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- A linear function of the angles is gauge invariant exactly when it vanishes on the changes
`π · ε g` of the angles, for the functions `g` of the edges that are zero on the boundary. -/
theorem isGaugeInvariant_iff_gaugeChange (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    X.IsGaugeInvariant l ↔ ∀ g : X.Edge → ℝ, (∀ d, ¬ X.IsInternalEdge d → g d = 0) →
      l (fun t j => Real.pi * X.cyclicDiff t (X.pairSum g t) j) = 0 := by
  constructor
  · intro h g hg
    set w : X.Tet → Fin 3 → ℝ := fun t j => Real.pi * X.cyclicDiff t (X.pairSum g t) j with hw
    set B : ℝ := ∑ t, ∑ j, |w t j|
    have hB : 0 ≤ B := Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hle : ∀ t j, |w t j| ≤ B := fun t j =>
      (Finset.single_le_sum (fun i _ => abs_nonneg (w t i)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun u => ∑ i, |w u i|)
          (fun u _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ t))
    set c : ℝ := Real.pi / (3 * (B + 1)) with hc
    have hc0 : 0 < c := by positivity
    have hsmall : ∀ t j, 0 < Real.pi / 3 + c * w t j := fun t j => by
      have h1 : c * |w t j| < Real.pi / 3 := by
        have h2 : c * |w t j| ≤ c * B := mul_le_mul_of_nonneg_left (hle t j) hc0.le
        have h3 : c * (B + 1) = Real.pi / 3 := by rw [hc]; field_simp
        linarith
      have := neg_abs_le (w t j)
      nlinarith
    have hlin : ∀ t j, c * w t j =
        Real.pi * X.cyclicDiff t (X.pairSum (fun d => c * g d) t) j := fun t j => by
      have hp : ∀ i, X.pairSum (fun d => c * g d) t i = c * X.pairSum g t i := fun i => by
        simp only [pairSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by split <;> simp
      simp only [hw, cyclicDiff, hp]
      ring
    let α : X.Shape := ⟨fun _ _ => Real.pi / 3, fun _ _ => by positivity,
      fun _ => by rw [Fin.sum_univ_three]; ring⟩
    let β : X.Shape := ⟨fun t j => Real.pi / 3 + c * w t j, hsmall, fun t => by
      simp only [hw, cyclicDiff, Fin.sum_univ_three]
      simp [show (-1 : Fin 3) = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl]
      ring⟩
    have he := h α β 0 _ ⟨fun d => c * g d, fun d hd => by simp [hg d hd],
      fun t j => congrArg (Real.pi / 3 + ·) (hlin t j), rfl⟩
    have : β.angle = α.angle + c • w := by funext t j; simp [α, β]
    rw [this, map_add, map_smul, smul_eq_mul] at he
    exact (mul_eq_zero.1 (by linarith : c * l w = 0)).resolve_left hc0.ne'
  · rintro h α β ℓ ℓ' ⟨g, hg, hβ, -⟩
    rw [show β.angle = α.angle + fun t j => Real.pi * X.cyclicDiff t (X.pairSum g t) j from
      funext fun t => funext fun j => hβ t j, map_add, h g hg, add_zero]

/-- Where every side lies in the boundary, every linear function of the angles is gauge
invariant: the functions of the edges that gauge equivalences may use are zero. -/
theorem isGaugeInvariant_of_partner_eq (h : ∀ s, X.partner s = s)
    (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) : X.IsGaugeInvariant l := by
  rw [isGaugeInvariant_iff_gaugeChange]
  intro g hg
  have h0 : ∀ t s, g (X.edge t s) = 0 := fun t s => hg _ fun hint => by
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, i ∉ (s : TuraevViro.TetEdge).1 :=
      (by decide : ∀ s : TuraevViro.TetEdge, ∃ i : Fin 4, i ∉ s.1) s
    exact hint t i s (h _) hi rfl
  have hz : (fun t j => Real.pi * X.cyclicDiff t (X.pairSum g t) j) = 0 := by
    funext t j
    simp [cyclicDiff, pairSum, h0]
  rw [hz, map_zero]

end QuantumTeichmuller.OrderedTriangulation

end
