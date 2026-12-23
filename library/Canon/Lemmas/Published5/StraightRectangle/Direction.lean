/-
A frame along the straight rectangle.
-/
import Canon.Lemmas.Published5.StraightRectangle.Solution
import Canon.Lemmas.Published5.TurnedTriangle

/-!
# A frame along the straight rectangle

The direction of the velocity of the map onto a straight rectangle is horizontal or vertical on the
edges.  Multiplication by it is a frame along the rectangle, in which the linearised equation is the
Cauchy-Riemann equation.

## Main definitions

* `Published5.StraightRectangle.direction`: the direction of the velocity.
* `Published5.StraightRectangle.turn`: multiplication by a number, as an operator.

## Main results

* `Published5.StraightRectangle.hasEnd_of_frameInChart`: the ends of such a frame.
-/

open scoped ContDiff Real Topology ComplexConjugate Manifold
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.TurnedTriangle

noncomputable section

namespace Published5.StraightRectangle

variable {h k : ℝ} {d : ℕ}

/-- The direction of the velocity of the map onto the straight rectangle. -/
def direction (h : ℝ) (p : ℝ × ℝ) : ℂ :=
  ‖slowness h (pt p)‖ / slowness h (pt p)

theorem direction_ne_zero (h : ℝ) (p : ℝ × ℝ) : direction h p ≠ 0 :=
  div_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (slowness_ne_zero h _))) (slowness_ne_zero h _)

theorem contDiffOn_norm_div :
    ContDiffOn ℝ ∞ (fun z : ℂ => (‖z‖ / z : ℂ)) {z | z ≠ 0} := fun z hz =>
  ((ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).mul
    (contDiffAt_id.inv hz)).contDiffWithinAt

theorem contDiffOn_direction (h : ℝ) :
    ContDiffOn ℝ ∞ (direction h) (strip \ {(0, 0), (0, h)}) :=
  contDiffOn_norm_div.comp (contDiffOn_slowness h) fun _ _ => slowness_ne_zero h _

/-- The limits of the directions. -/
theorem exists_endLimit_direction {N : ℝ × ℝ → ℂ} {e : ℝ × ℝ → ℝ} {l : ℝ → ℂ} {σ : ℤˣ}
    (he : ∀ p, 0 < e p) (hK : EndLimit (fun p => (e p : ℂ) * N p) l σ) (hl : ContDiff ℝ ∞ l)
    (hl0 : ∀ s, l s ≠ 0) : ∃ l' : ℝ → ℂ, ContDiff ℝ ∞ l' ∧ (∀ s, l' s ≠ 0) ∧
      EndLimit (fun p => (‖N p‖ / N p : ℂ)) l' σ := by
  refine ⟨fun s => ‖l s‖ / l s, contDiffOn_univ.1 (contDiffOn_norm_div.comp hl.contDiffOn fun s _ =>
    hl0 s), fun s => div_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hl0 s))) (hl0 s), ?_⟩
  refine (hK.comp (isOpen_ne.preimage continuous_snd) (Φ := fun a : ℝ × ℂ => (‖a.2‖ / a.2 : ℂ))
    (contDiffOn_norm_div.comp contDiffOn_snd fun a ha => ha.2) fun s _ => hl0 s).congr (T₀ := 0)
      fun p _ _ => ?_
  have h1 : (e p : ℂ) ≠ 0 := ofReal_ne_zero.2 (he p).ne'
  simp only
  rw [norm_mul, norm_real, Real.norm_of_nonneg (he p).le, ofReal_mul, mul_div_mul_left _ _ h1]

/-- The multiplication of all entries by a number. -/
def turn (d : ℕ) : ℂ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  scale.comp (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ)

@[simp]
theorem turn_apply (c : ℂ) (v : Fin d → ℂ) (j : Fin d) : turn d c v j = c * v j := rfl

theorem turn_comp (c c' : ℂ) : (turn d c).comp (turn d c') = turn d (c * c') :=
  ContinuousLinearMap.ext fun v => funext fun j => (mul_assoc c c' (v j)).symm

theorem turn_one : turn d 1 = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v => funext fun j => one_mul (v j)

/-- **Ends.**  A representative has an end where its map tends to a point and its frame is, up to a
linear isomorphism, the multiplication by numbers with a limit, if its potential is that of the
Cauchy-Riemann equation. -/
theorem hasEnd_of_frameInChart {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {r : StripRep d X} {x : X} {σ : ℤˣ} {D : ℝ × ℝ → ℂ} {l : ℝ → ℂ} {R : ℝ}
    (F : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ))
    (hs : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source)
    (hm : ConvergesAtEnd (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ)
    (hD : EndLimit D l σ) (hl : ContDiff ℝ ∞ l) (hl0 : ∀ s, l s ≠ 0)
    (hf : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.frameInChart x p = F.toContinuousLinearMap.comp (turn d (D p)))
    (hB : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → r.potential p = turn d ((D p)⁻¹ * dbar D p)) :
    r.HasEnd x σ := by
  set C : ℂ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.compL ℝ _ _ _ F.toContinuousLinearMap).comp (turn d)
  set F' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := F.symm.toContinuousLinearMap
  have hF : ∀ c c', ((turn d c).comp F').comp (C c') = turn d (c * c') := fun c c' => by
    rw [← turn_comp]
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (turn d c) (F.symm_apply_apply _)
  refine ⟨fun s => C (l s), fun s => (turn d (l s)⁻¹).comp F', fun s _ => ⟨?_, ?_⟩, ?_, ⟨R, hs⟩,
    hm, ((hD.comp_contDiff C.contDiff).congr (T₀ := R) hf).convergesAtEnd, ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg F (DFunLike.congr_fun (turn_comp (l s) (l s)⁻¹) (F.symm v))).trans ?_
    rw [mul_inv_cancel₀ (hl0 s), turn_one]
    exact F.apply_symm_apply v
  · rw [hF, inv_mul_cancel₀ (hl0 s), turn_one]
  · exact (C.contDiff.comp hl).contDiffOn
  · have h1 : EndLimit (dbar D) (fun s => deriv l s) σ :=
      ((hD.fderivWithin_apply (1, 0)).add (endLimit_mul (EndLimit.const I σ)
        (hD.fderivWithin_apply (0, 1)))).congr_limit fun s hs => by
          simp only [one_smul, zero_smul, mul_zero, add_zero]
          exact ((hl.differentiable (by simp) s).derivWithin
            (uniqueDiffOn_Icc zero_lt_one s hs)).symm
    have h2 := (endLimit_mul (endLimit_inv hD hl0) h1).comp_contDiff (turn d).contDiff
    refine ((h2.congr (T₀ := R) hB).congr_limit fun s hs => ?_).convergesAtEnd
    have h3 := (C.hasFDerivAt.comp_hasDerivAt s
      (hl.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)
    exact (congrArg _ h3).trans (hF _ _)

/-- The ends of a representative in the plane whose frame is the multiplication by numbers. -/
theorem hasEnd_of_endLimit {r : StripRep d (Fin d → ℂ)} {z : Fin d → ℂ} {σ : ℤˣ} {D : ℝ × ℝ → ℂ}
    {l : ℝ → ℂ} {R : ℝ} (hm : ConvergesAtEnd r.map (fun _ => z) σ) (hD : EndLimit D l σ)
    (hl : ContDiff ℝ ∞ l) (hl0 : ∀ s, l s ≠ 0)
    (hf : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → r.frame p = turn d (D p))
    (hB : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → r.potential p = turn d ((D p)⁻¹ * dbar D p)) :
    r.HasEnd z σ :=
  hasEnd_of_frameInChart (ContinuousLinearEquiv.refl ℝ _) (fun p _ _ => by simp [chartAt_self_eq])
    (by simpa [chartAt_self_eq] using hm) hD hl hl0 (fun p hp ht => by
      rw [frameInChart_vectorSpace, hf p hp ht]
      rfl) hB

end Published5.StraightRectangle

end
