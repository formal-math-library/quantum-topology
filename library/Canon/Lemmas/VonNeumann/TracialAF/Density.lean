import Canon.Lemmas.VonNeumann.TracialGNS

/-!
# Two-norm density in the von Neumann algebra of a subalgebra of a tracial datum

In a tracial datum `D`, the von Neumann algebra `D.subAlg B` of a `*`-subalgebra `B` of the
algebra is the closure of the operators of `B` for the norm `x ↦ ‖x Ω‖` at the cyclic vector.
Hence two maps on operators that are Lipschitz for this norm on `D.subAlg B` and agree on the
operators of `B` agree on `D.subAlg B`.

## Main results

* `TracialData.eq_of_forall_rep_eq`: the density principle, for maps into a normed group.
-/

open scoped InnerProductSpace

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- **Two-norm density principle.** Two maps `f`, `g` on operators, with values in a normed
group, that are Lipschitz on the von Neumann algebra of `B` for the norm `x ↦ ‖x Ω‖` at the
cyclic vector and agree on the operators of `B`, agree on the von Neumann algebra of `B`. -/
theorem eq_of_forall_rep_eq {B : StarSubalgebra ℂ D.alg} {F : Type*} [NormedAddCommGroup F]
    (f g : (D.Space →L[ℂ] D.Space) → F) (C : ℝ)
    (hf : ∀ x ∈ D.subAlg B, ∀ y ∈ D.subAlg B, ‖f x - f y‖ ≤ C * ‖(x - y) D.Ω‖)
    (hg : ∀ x ∈ D.subAlg B, ∀ y ∈ D.subAlg B, ‖g x - g y‖ ≤ C * ‖(x - y) D.Ω‖)
    (h : ∀ b ∈ B, f (D.rep b) = g (D.rep b)) {x : D.Space →L[ℂ] D.Space}
    (hx : x ∈ D.subAlg B) : f x = g x := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  rw [zero_add]
  have hC : 0 < max C 0 + 1 := by positivity
  obtain ⟨b, hb, hlt⟩ := exists_mem_norm_apply_Ω_sub_lt hx (div_pos hε (mul_pos two_pos hC))
  have hxb : ‖(x - D.rep b) D.Ω‖ < ε / (2 * (max C 0 + 1)) := by
    rwa [sub_apply, rep_Ω]
  have hbound : C * ‖(x - D.rep b) D.Ω‖ ≤ ε / 2 := by
    calc C * ‖(x - D.rep b) D.Ω‖ ≤ (max C 0 + 1) * ‖(x - D.rep b) D.Ω‖ :=
          mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))
            (norm_nonneg _)
      _ ≤ (max C 0 + 1) * (ε / (2 * (max C 0 + 1))) :=
          mul_le_mul_of_nonneg_left hxb.le hC.le
      _ = ε / 2 := by field_simp
  have h1 := (hf x hx (D.rep b) (rep_mem_subAlg hb)).trans hbound
  have h2 := (hg x hx (D.rep b) (rep_mem_subAlg hb)).trans hbound
  calc ‖f x - g x‖ = ‖(f x - f (D.rep b)) - (g x - g (D.rep b))‖ := by
        rw [h b hb, sub_sub_sub_cancel_right]
    _ ≤ ‖f x - f (D.rep b)‖ + ‖g x - g (D.rep b)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

end TracialData
