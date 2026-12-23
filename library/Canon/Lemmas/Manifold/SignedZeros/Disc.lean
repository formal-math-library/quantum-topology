/-
The signed number of zeros of a function on a disc.
-/
import Canon.Lemmas.Manifold.SignedZeros.Graph
import Canon.Lemmas.Manifold.SignedZeros.Polydisc

/-!
# Zeros in a disc

## Main results

* `SignedZeros.hasZeroNumber_ball`: the number of zeros in a disc is the winding number of the
  function on the circle.
-/

open Complex EmbeddedContact.Ends Metric Set

noncomputable section

namespace SignedZeros

/-- **The number of zeros in a disc** of a function without zeros on the circle is its winding
number there. -/
theorem hasZeroNumber_ball {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) {m : ℤ}
    (hm : HasWinding (fun t => f (exp (2 * Real.pi * t * I))) 1 m) :
    HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) (ball 0 1) f m := by
  have h0 : ∀ x : ℂ, ‖x‖ = 1 → f x ≠ 0 := fun x hx => by
    have h1 : exp (2 * Real.pi * ((arg x / (2 * Real.pi) : ℝ) : ℂ) * I) = x := by
      have h2 : (2 * Real.pi * ((arg x / (2 * Real.pi) : ℝ) : ℂ) * I) = arg x * I := by
        push_cast
        field_simp
      rw [h2]
      conv_rhs => rw [← norm_mul_exp_arg_mul_I x, hx, ofReal_one, one_mul]
    exact h1 ▸ hm.1 (arg x / (2 * Real.pi))
  have hc : IsCompact (ball 0 1 ∩ f ⁻¹' {0}) := by
    have h1 := hf.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_singleton (x := 0))
    convert (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset h1 inter_subset_left using 1
    ext x
    refine and_congr_left fun hx => ⟨fun h => ball_subset_closedBall h, fun h => ?_⟩
    rw [mem_closedBall_zero_iff] at h
    exact mem_ball_zero_iff.2 (h.lt_of_ne fun h1 => h0 x h1 hx)
  have hκ := isOrientedAtlas_refl (E := ℂ)
  obtain ⟨n, hn⟩ := hκ.exists_hasZeroNumber isOpen_ball (hf.mono ball_subset_closedBall) hc
  have h1 := hκ.hasZeroNumber_graph (ψ := fun _ => (0 : ℂ)) (ψ₀ := id) (s := 1) hκ isOpen_ball
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)) (hf.mono ball_subset_closedBall)
    (fun x _ => contDiffAt_const) (fun x _ => contDiffAt_id) (fun x _ => ?_) one_ne_zero
    (injOn_id _) (fun x _ _ => ⟨0, by simp, rfl⟩) hn
  · have h2 := hasZeroNumber_mul (a := fun p => f p.1) (b := fun p => p.2)
      (hf.comp continuousOn_fst fun p hp => mem_closedBall_zero_iff.2 hp.1) continuousOn_snd
      (fun p hp _ => h0 p.1 hp) (fun p _ hp => norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hm
      (n := 1) ⟨fun t => exp_ne_zero _, id, continuous_id, fun t => ?_, by simp⟩
    · simp only [OpenPartialHomeomorph.refl_prod_refl, id, sub_zero, SignType.coe_one,
        one_mul] at h1
      have h3 : (ball 0 1 ×ˢ ball 0 1 : Set (ℂ × ℂ)) = {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} := by
        ext p
        simp
      have h4 := isOrientedAtlas_refl.hasZeroNumber_unique (isOpen_ball.prod isOpen_ball) ?_ h1
        (h3 ▸ mul_one m ▸ h2)
      · exact h4 ▸ hn
      · exact ((hf.mono ball_subset_closedBall).comp continuousOn_fst fun r hr => hr.1).prodMk
          continuousOn_snd
    · have h3 := norm_exp_ofReal_mul_I (2 * Real.pi * t)
      push_cast at h3
      simp [h3]
  · simp [jacobianSign, ContinuousLinearMap.det]

end SignedZeros
