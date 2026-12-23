/-
At central representations a stratified isotopy does not move normal vectors.
-/
import Canon.Lemmas.Walker.Perturbation.CentralCharacter
import Canon.Lemmas.Walker.Sweep.CentralTwist

/-!
# Moved sets at central characters

At an abelian representation with values `1` and `-1` a stratified isotopy fixes every velocity,
since velocities are sums of velocities of reducible representations.  So it does not move normal
vectors there, and clean meetings stay clean.

## Main results

* `ComparisonTheorems.Walker.HasVelocity.image_of_sq_eq_one`: the isotopy fixes velocities.
* `ComparisonTheorems.Walker.normalVectors_image_of_sq_eq_one`: the isotopy does not move normal vectors.
* `ComparisonTheorems.Walker.meetCleanly_image_of_sq_eq_one`: the moved sets meet cleanly.
-/

open Matrix SU2Rep
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {χ : Γ →* Circle}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- The quaternion unit `i` is conjugate to every unit off the diagonal. -/
theorem exists_conj_diagI (c : Circle) : ∃ u : specialUnitaryGroup (Fin 2) ℂ,
    u.1 * diagI.1 * u⁻¹.1 = !![0, (c : ℂ); -conj (c : ℂ), 0] := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 = 1 / 2 := ⟨√(1 / 2), Real.sq_sqrt (by norm_num)⟩
  have hr' : (r : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hr]
    norm_num
  have hc : (c : ℂ) * conj (c : ℂ) = 1 := by rw [Complex.mul_conj]; simp
  refine ⟨su2Mk r (r * Complex.I * c) ?_, ?_⟩
  · simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, Circle.normSq_coe]
    push_cast
    linear_combination 2 * hr'
  · rw [coe_inv, coe_diagI]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Mk, Matrix.mul_apply, Fin.sum_univ_two, star_apply]
    · linear_combination (r : ℂ) ^ 2 * Complex.I * (c * conj (c : ℂ)) * Complex.I_sq -
        (r : ℂ) ^ 2 * Complex.I * hc
    · linear_combination -2 * (r : ℂ) ^ 2 * c * Complex.I_sq + 2 * c * hr'
    · linear_combination 2 * (r : ℂ) ^ 2 * conj (c : ℂ) * Complex.I_sq - 2 * conj (c : ℂ) * hr'
    · linear_combination -(r : ℂ) ^ 2 * Complex.I * (c * conj (c : ℂ)) * Complex.I_sq +
        (r : ℂ) ^ 2 * Complex.I * hc

/-- The values of a central abelian representation commute with all matrices. -/
theorem coe_abelianRep_mul_comm (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1) (γ : Γ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : (abelianRep χ γ).1 * A = A * (abelianRep χ γ).1 := by
  have h : χ ^ 2 = 1 := MonoidHom.ext fun γ => Circle.ext (hχ γ)
  rw [coe_abelianRep_of_sq h, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- At a central abelian representation a stratified isotopy fixes all velocities. -/
theorem HasVelocity.image_of_sq_eq_one (hΦ : IsStratifiedIsotopy Φ) (s : ℝ)
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1) {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity ρ X) (h0 : ρ 0 = abelianRep χ) :
    HasVelocity (fun t => Φ s (ρ t)) X := by
  obtain ⟨L, hL⟩ := hΦ.smooth.exists_velocityMap s (abelianRep χ)
  have hd : ∀ γ, (abelianRep χ γ).1 0 1 = 0 := fun γ => by
    rw [coe_abelianRep]
    simp
  -- velocities in the direction of a conjugate of the diagonal unit are fixed
  have hfix : ∀ (w : Additive Γ →+ ℝ) (u : specialUnitaryGroup (Fin 2) ℂ),
      L (fun γ => w (Additive.ofMul γ) • (u.1 * diagI.1 * u⁻¹.1)) =
        fun γ => w (Additive.ofMul γ) • (u.1 * diagI.1 * u⁻¹.1) := by
    intro w u
    obtain ⟨κ, hκ0, hκ, hκw⟩ := exists_hasVelocity_diag hd w
    have h1 := hκw.conj u
    have h2 : SU2Rep.conj u (κ 0) = abelianRep χ := by
      rw [hκ0]
      ext1 γ
      refine mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)
      exact (coe_abelianRep_mul_comm hχ γ u.1).symm
    have h3 := hL _ _ h2 h1
    have h4 : (fun t => Φ s (SU2Rep.conj u (κ t))) = fun t => SU2Rep.conj u (κ t) :=
      funext fun t => hΦ.map_reducible s (not_isIrreducible_conj_of_diag (hκ t) u)
    rw [h4] at h3
    simpa only [mul_smul_comm, smul_mul_assoc] using h3.unique h1
  have hX : ∀ γ δ, X (γ * δ) = X γ + X δ := fun γ δ => by
    have h1 := h.mem_cocycles.2 γ δ
    rwa [h0, coe_abelianRep_mul_comm hχ, mul_assoc, coe_mul_coe_inv, mul_one] at h1
  have hsu : ∀ γ, X γ = su2Mat (X γ 0 0).im (X γ 0 1).re (X γ 0 1).im := fun γ =>
    eq_su2Mat_of_mem (h.mem_su2 γ)
  let w₀ : Additive Γ →+ ℝ := AddMonoidHom.mk' (fun γ => (X γ.toMul 0 0).im) fun γ δ => by
    simp [hX]
  let w₁ : Additive Γ →+ ℝ := AddMonoidHom.mk' (fun γ => (X γ.toMul 0 1).re) fun γ δ => by
    simp [hX]
  let w₂ : Additive Γ →+ ℝ := AddMonoidHom.mk' (fun γ => (X γ.toMul 0 1).im) fun γ δ => by
    simp [hX]
  obtain ⟨u, hu⟩ := exists_conj_diagI 1
  obtain ⟨v, hv⟩ := exists_conj_diagI (Circle.exp (Real.pi / 2))
  have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hdec : X = (fun γ => w₀ (Additive.ofMul γ) • ((1 : specialUnitaryGroup (Fin 2) ℂ).1 *
      diagI.1 * (1 : specialUnitaryGroup (Fin 2) ℂ)⁻¹.1)) +
      (fun γ => w₁ (Additive.ofMul γ) • (u.1 * diagI.1 * u⁻¹.1)) +
      fun γ => w₂ (Additive.ofMul γ) • (v.1 * diagI.1 * v⁻¹.1) := by
    funext γ
    rw [hu, hv, hI]
    refine (hsu γ).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, w₀, w₁, w₂, coe_diagI]
  have hLX : L X = X := by
    rw [hdec, map_add, map_add, hfix, hfix, hfix]
  simpa only [hLX] using hL _ _ h0 h

/-- At a central abelian representation a stratified isotopy does not move normal vectors. -/
theorem normalVectors_image_of_sq_eq_one (hΦ : IsStratifiedIsotopy Φ) (s : ℝ)
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1) (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    normalVectors (Φ s '' Q) χ = normalVectors Q χ := by
  have key : ∀ {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)},
      IsStratifiedIsotopy Φ → ∀ Q, normalVectors Q χ ⊆ normalVectors (Φ s '' Q) χ := by
    rintro Φ hΦ Q z ⟨ρ, X, hρ, h0, hX, hz⟩
    exact ⟨fun t => Φ s (ρ t), X, fun t => ⟨ρ t, hρ t, rfl⟩,
      (congrArg (Φ s) h0).trans (hΦ.map_reducible s (not_isIrreducible_abelianRep χ)),
      HasVelocity.image_of_sq_eq_one hΦ s hχ hX h0, hz⟩
  refine Set.Subset.antisymm ?_ (key hΦ Q)
  exact (key hΦ.inv (Φ s '' Q)).trans_eq
    (congrArg (normalVectors · χ) ((Φ s).symm_image_image Q))

/-- **Central characters.**  If no homomorphism to the real numbers comes from both handlebodies,
their representations meet cleanly at every central representation that they have in common, after
every stratified isotopy. -/
theorem meetCleanly_image_of_sq_eq_one (hΦ : IsStratifiedIsotopy Φ) (s : ℝ)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂) {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (hj₁ : Function.Surjective j₁) (hj₂ : Function.Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1)
    (h₁ : abelianRep χ ∈ Set.range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁)
    (h₂ : abelianRep χ ∈ Set.range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂) :
    MeetCleanly (Φ s '' Set.range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁)
      (Set.range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂) χ := by
  rw [MeetCleanly, normalVectors_image_of_sq_eq_one hΦ s hχ]
  exact meetCleanly_of_sq_eq_one x₁ x₂ hj₁ hj₂ hj hχ h₁ h₂

end ComparisonTheorems.Walker

end
