import Canon.Lemmas.VonNeumann.Modular.Subspace

/-!
# Maps between standard subspaces

An operator between two Hilbert spaces that carries one standard subspace into the other, and
whose adjoint carries the second into the first, intertwines the two modular conjugations.

## Main results

* `TomitaTakesaki.StandardSubspace.map_J_of_mapsTo`: for two standard subspaces.
* `TomitaTakesaki.IsCyclicSeparating.map_J`: for two cyclic separating vectors.
-/

open scoped InnerProductSpace

noncomputable section

namespace TomitaTakesaki

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

namespace StandardSubspace

variable (K : StandardSubspace H) (K' : StandardSubspace H') {v : H →L[ℂ] H'}
  (h : ∀ x ∈ K.carrier, v x ∈ K'.carrier)
  (h' : ∀ y ∈ K'.carrier, ContinuousLinearMap.adjoint v y ∈ K.carrier)

include h h'

/-- Such an operator intertwines the real projections. -/
theorem map_P_of_mapsTo (x : H) : v (K.P x) = K'.P (v x) := by
  have h₀ : K'.P (v (x - K.P x)) = 0 := K'.P_eq_zero fun w hw => by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact K.re_inner_sub_P (h' w hw)
  rw [map_sub, map_sub, K'.P_eq_self_iff.2 (h _ (K.P_mem x))] at h₀
  exact (sub_eq_zero.1 h₀).symm

/-- Such an operator intertwines the rotated projections. -/
theorem map_Q_of_mapsTo (x : H) : v (K.Q x) = K'.Q (v x) := by
  rw [Q_apply, Q_apply, map_smul, K.map_P_of_mapsTo K' h h', map_smul]

/-- Such an operator intertwines the continuous functions of `R`. -/
theorem map_fc_of_mapsTo {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 2)) (x : H) :
    v (fc K.R (fun r => (f r : ℂ)) x) = fc K'.R (fun r => (f r : ℂ)) (v x) := by
  have hG := K.isGapOperator
  have hG' := K'.isGapOperator
  have hR : ∀ x, v (K.R x) = K'.R (v x) := fun x => by
    rw [R_apply, R_apply, map_add, K.map_P_of_mapsTo K' h h', K.map_Q_of_mapsTo K' h h']
  have hp : ∀ (p : Polynomial ℝ) x, v (fc K.R (fun r => ((p.eval r : ℝ) : ℂ)) x) =
      fc K'.R (fun r => ((p.eval r : ℝ) : ℂ)) (v x) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      intro x
      simp only [Polynomial.eval_C, hG.fc_const, hG'.fc_const, smul_apply, one_apply_eq_self,
        map_smul]
    | add p q hp hq =>
      intro x
      simp only [Polynomial.eval_add, Complex.ofReal_add]
      rw [hG.fc_add (by fun_prop) (by fun_prop), hG'.fc_add (by fun_prop) (by fun_prop)]
      simp only [add_apply, map_add, hp, hq]
    | monomial n a ih =>
      intro x
      have e : ∀ r : ℝ, (((Polynomial.C a * Polynomial.X ^ (n + 1)).eval r : ℝ) : ℂ) =
          ((Polynomial.C a * Polynomial.X ^ n).eval r : ℝ) * (r : ℂ) := fun r => by
        simp [pow_succ, mul_assoc]
      simp only [e]
      rw [hG.fc_mul_apply (by fun_prop) (by fun_prop), hG'.fc_mul_apply (by fun_prop) (by fun_prop),
        ih, hG.fc_id, hG'.fc_id, hR]
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  set C := ‖v‖ * ‖x‖ + ‖v x‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨p, hp'⟩ := exists_polynomial_near_of_continuousOn 0 2 f hf (ε / C) (div_pos hε hC)
  have hf' : ContinuousOn (fun r => (f r : ℂ)) (Set.Icc 0 2) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have hb : ∀ r ∈ Set.Icc (0 : ℝ) 2, ‖(f r : ℂ) - ((p.eval r : ℝ) : ℂ)‖ ≤ ε / C := fun r hr => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact (hp' r hr).le
  have b₁ : ‖fc K.R (fun r => (f r : ℂ)) x - fc K.R (fun r => ((p.eval r : ℝ) : ℂ)) x‖ ≤
      ε / C * ‖x‖ := by
    rw [← sub_apply, ← hG.fc_sub hf' (by fun_prop)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hG.norm_fc_le (div_pos hε hC).le hb) (norm_nonneg x))
  have b₂ : ‖fc K'.R (fun r => (f r : ℂ)) (v x) - fc K'.R (fun r => ((p.eval r : ℝ) : ℂ)) (v x)‖ ≤
      ε / C * ‖v x‖ := by
    rw [← sub_apply, ← hG'.fc_sub hf' (by fun_prop)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hG'.norm_fc_le (div_pos hε hC).le hb) (norm_nonneg _))
  have b₃ : ‖v (fc K.R (fun r => (f r : ℂ)) x - fc K.R (fun r => ((p.eval r : ℝ) : ℂ)) x)‖ ≤
      ‖v‖ * (ε / C * ‖x‖) :=
    (v.le_opNorm _).trans (mul_le_mul_of_nonneg_left b₁ (norm_nonneg _))
  rw [map_sub, hp] at b₃
  calc ‖_‖ = ‖(v (fc K.R (fun r => (f r : ℂ)) x) -
          fc K'.R (fun r => ((p.eval r : ℝ) : ℂ)) (v x)) -
        (fc K'.R (fun r => (f r : ℂ)) (v x) -
          fc K'.R (fun r => ((p.eval r : ℝ) : ℂ)) (v x))‖ := by congr 1; abel
    _ ≤ ‖v‖ * (ε / C * ‖x‖) + ε / C * ‖v x‖ := (norm_sub_le _ _).trans (add_le_add b₃ b₂)
    _ = ε / C * (C - 1) := by ring
    _ ≤ ε / C * C := by have := (div_pos hε hC).le; nlinarith
    _ = 0 + ε := by rw [zero_add, div_mul_cancel₀ _ hC.ne']

/-- **The conjugations are intertwined.** -/
theorem map_J_of_mapsTo (x : H) : v (K.J x) = K'.J (v x) := by
  refine K.denseRange_T.induction_on x
    (isClosed_eq (v.continuous.comp K.J.continuous) (K'.J.continuous.comp v.continuous)) fun y => ?_
  have hT : v (K.T y) = K'.T (v y) := K.map_fc_of_mapsTo K' h h'
    (f := fun r => Real.sqrt (r * (2 - r))) (by fun_prop) y
  rw [J_T, hT, J_T, D_apply, D_apply, map_sub, K.map_P_of_mapsTo K' h h',
    K.map_Q_of_mapsTo K' h h']

end StandardSubspace

namespace IsCyclicSeparating

variable {M : VonNeumannAlgebra H} {Ω : H} {M' : VonNeumannAlgebra H'} {Ω' : H'}

/-- An operator that carries the self-adjoint orbit of one cyclic separating vector into the
subspace of another, and whose adjoint does the same in the other direction, intertwines the
modular conjugations. -/
theorem map_J (hΩ : IsCyclicSeparating M Ω) (hΩ' : IsCyclicSeparating M' Ω') {v : H →L[ℂ] H'}
    (h : ∀ a ∈ M, IsSelfAdjoint a → v (a Ω) ∈ hΩ'.subspace.carrier)
    (h' : ∀ b ∈ M', IsSelfAdjoint b →
      ContinuousLinearMap.adjoint v (b Ω') ∈ hΩ.subspace.carrier)
    (x : H) : v (hΩ.subspace.J x) = hΩ'.subspace.J (v x) := by
  refine hΩ.subspace.map_J_of_mapsTo hΩ'.subspace (fun x hx => ?_) (fun y hy => ?_) x
  · refine (hΩ'.subspace.isClosed.preimage v.continuous).closure_subset_iff.2 ?_
      (show x ∈ closure (selfAdjointOrbit M Ω : Set H) from hx)
    rintro _ ⟨a, ha, has, rfl⟩
    exact h a ha has
  · refine (hΩ.subspace.isClosed.preimage
      (ContinuousLinearMap.adjoint v).continuous).closure_subset_iff.2 ?_
      (show y ∈ closure (selfAdjointOrbit M' Ω' : Set H') from hy)
    rintro _ ⟨b, hb, hbs, rfl⟩
    exact h' b hb hbs

end IsCyclicSeparating

end TomitaTakesaki
