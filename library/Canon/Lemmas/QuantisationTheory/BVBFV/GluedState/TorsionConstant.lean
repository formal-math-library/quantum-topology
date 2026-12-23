/-
The torsion factors along a gluing and the Gaussian factor of the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Constant
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.ComponentFrame
import Canon.FieldTheoryResults.BVBFV.TorsionFactor

/-!
# The constant of a fibre integral along a seam

The torsion factors of two pieces times the Gaussian factor of the seam, in any frame a fibre
integral may use, are the torsion factor of the glued manifold: in every component this is the
gluing of the torsion half-densities, read at `ħ = 1` and, for the power of `ħ`, at `ħ = 2`.

## Main results

* `QuantisationTheory.BVBFV.GluedState.phase_eq_phase_one_mul`: the power of `ħ` in the phase.
* `QuantisationTheory.BVBFV.GluedState.torsionFactor_mul_gaussianFactor`: the constant.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

/-- The two exponents of the phase together are the order. -/
theorem phase_eq_phase_one_mul (d : ℕ) {ħ : ℝ} (hħ : 0 < ħ) (β : ℕ → ℕ) :
    phase d ħ β = phase d 1 β * (ħ : ℂ) ^ torsionOrder d β := by
  have h : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have hexp : phaseExponent d β (-(1 / 4)) + phaseExponent d β (1 / 4) = torsionOrder d β := by
    simp only [phaseExponent, torsionOrder, ← Finset.sum_add_distrib, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hI : ∀ e : ℂ, (-Complex.I * ħ) ^ e = (-Complex.I) ^ e * (ħ : ℂ) ^ e := fun e => by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by simp) h),
      Complex.cpow_def_of_ne_zero h, Complex.cpow_def_of_ne_zero (by simp : -Complex.I ≠ 0),
      Complex.log_mul_ofReal ħ hħ _ (by simp), Complex.ofReal_log hħ.le, add_mul,
      Complex.exp_add]
    ring
  rw [← Complex.cpow_intCast, ← hexp, Complex.cpow_add _ _ h, phase, phase, hI, mul_one,
    Complex.ofReal_one, mul_one, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (by positivity) hħ.le]
  ring

/-- Values at `1` and at `2` fix the power of `ħ`. -/
theorem exists_order_of_values {ce co : ℕ} {τ₁ τ₂ τ : ℤ} {A₁ A₂ A : ℂ} {r : ℝ} (hA : A ≠ 0)
    (hco : Even co)
    (h : ∀ ħ : ℝ, 0 < ħ → ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((ce : ℂ) / 2) *
      (Complex.I / ħ) ^ (co / 2) * ((r : ℂ) * ((A₁ * (ħ : ℂ) ^ τ₁) * (A₂ * (ħ : ℂ) ^ τ₂))) =
        A * (ħ : ℂ) ^ τ) :
    ∃ a k : ℕ, ce = 2 * a ∧ co = 2 * k ∧ τ₁ + τ₂ + a - k = τ ∧
      ((2 * Real.pi : ℝ) : ℂ) ^ a * Complex.I ^ k * (r : ℂ) * (A₁ * A₂) = A := by
  obtain ⟨k, rfl⟩ := hco
  have hk : (k + k) / 2 = k := by omega
  have h1 := h 1 one_pos
  have h2 := h 2 two_pos
  simp only [mul_one, Complex.ofReal_one, div_one, one_zpow, hk] at h1 h2
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by norm_num),
    div_pow, ← h1] at h2
  have h2' : (((2 : ℝ) : ℂ) ^ ((ce : ℂ) / 2) * ((2 : ℝ) : ℂ) ^ τ₁ * ((2 : ℝ) : ℂ) ^ τ₂) * A =
      (((2 : ℝ) : ℂ) ^ τ * ((2 : ℝ) : ℂ) ^ k) * A := by
    have hne : ((2 : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← h1]
    linear_combination ((2 : ℝ) : ℂ) ^ k * h2 -
      (((2 * Real.pi : ℝ) : ℂ) ^ ((ce : ℂ) / 2) * ((2 : ℝ) : ℂ) ^ ((ce : ℂ) / 2) *
        Complex.I ^ k * (r : ℂ) * A₁ * A₂ * ((2 : ℝ) : ℂ) ^ τ₁ * ((2 : ℝ) : ℂ) ^ τ₂) *
        div_self hne
  have h3 := mul_right_cancel₀ hA h2'
  rw [show ((ce : ℂ) / 2) = (((ce : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by norm_num), ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
    ← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_inj, ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
    ← Real.rpow_add two_pos, Real.rpow_right_inj two_pos (by norm_num)] at h3
  have h4 : (ce : ℤ) + 2 * τ₁ + 2 * τ₂ = 2 * τ + 2 * k := by
    have : (ce : ℝ) + 2 * τ₁ + 2 * τ₂ = 2 * τ + 2 * k := by linarith
    exact_mod_cast this
  obtain ⟨a, rfl⟩ : ∃ a, ce = 2 * a := ⟨ce / 2, by omega⟩
  refine ⟨a, k, rfl, by ring, by omega, ?_⟩
  rw [← Complex.cpow_natCast, show (a : ℂ) = ((2 * a : ℕ) : ℂ) / 2 by push_cast; ring]
  linear_combination h1

/-- The factor of a power of one component. -/
theorem single_mul_imageFactor {m : ℕ} {de : Fin m → ℤ} {N a k : ℕ} {τ₁ τ₂ τ : ℤ}
    {z₁ z₂ z : ℂ} {β B : ℝ} (hβ : 0 ≤ β) (hB : B = β ^ N)
    (he : Fintype.card {r // Even (de r)} = 2 * a * N)
    (ho : Fintype.card {r // Odd (de r)} = 2 * k * N) (hτ : τ₁ + τ₂ + a - k = τ)
    (hz : ((2 * Real.pi : ℝ) : ℂ) ^ a * Complex.I ^ k * (Real.sqrt β : ℂ) * (z₁ * z₂) = z) :
    HahnSeries.single ((N : ℤ) * τ₁) (z₁ ^ N) * HahnSeries.single ((N : ℤ) * τ₂) (z₂ ^ N) *
        imageFactor de B = HahnSeries.single ((N : ℤ) * τ) (z ^ N) := by
  have hsqrt : Real.sqrt (β ^ N) = Real.sqrt β ^ N := by
    rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hβ N) (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul,
      mul_comm N 2, pow_mul, Real.sq_sqrt hβ]
  rw [hB, imageFactor, he, ho, HahnSeries.single_mul_single, HahnSeries.single_mul_single, hsqrt,
    show 2 * a * N / 2 = a * N by rw [mul_assoc]; omega,
    show 2 * k * N / 2 = k * N by rw [mul_assoc]; omega, ← hz, ← hτ,
    show ((2 * a * N : ℕ) : ℂ) / 2 = ((a * N : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast,
    Complex.ofReal_pow]
  refine congrArg₂ (fun o x => HahnSeries.single o x) ?_ ?_
  · push_cast
    ring
  · ring

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf} {ι : Type} [Fintype ι]
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- **The torsion factors of the pieces times the Gaussian factor of the seam are the torsion
factor of the glued manifold.** -/
theorem torsionFactor_mul_gaussianFactor (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    {σ : (Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m ≃
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)} {q : Matrix (Fin m) (Fin m) ℝ}
    (hdeg : ∀ r y, (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
        e r y = 0) ∧
      (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r)
      (identificationMatrix c₁ c₂ c ι Φ x) = 0)
    (hdual : ∀ r s,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (e s) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (f s) =
        if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (identificationMatrix c₁ c₂ c ι Φ) ∪ Set.range e ∪
      Set.range f) = ⊤)
    (hσ : ∀ x, Even (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (σ x)) ↔
      Even (frameDegree c.gaugeData.deg de x))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) (e r) (e s))
    {κ₁ κ₂ κ : LaurentSeries ℂ} (hκ₁ : IsTorsionFactor c₁ (Fintype.card ι) κ₁)
    (hκ₂ : IsTorsionFactor c₂ (Fintype.card ι) κ₂) (hκ : IsTorsionFactor c (Fintype.card ι) κ) :
    κ₁ * κ₂ * gaussianFactor de q (frameBerezinian c.gaugeData.deg de σ
      (identificationMatrix c₁ c₂ c ι Φ) e f) = κ := by
  obtain ⟨k₁, h₁, t₁, hk₁, ht₁, rfl⟩ := hκ₁
  obtain ⟨k₂, h₂, t₂, hk₂, ht₂, rfl⟩ := hκ₂
  obtain ⟨k, h, t, hk, ht, rfl⟩ := hκ
  obtain ⟨a₁, ha₁, ha₁', hT₁⟩ := exists_torsionBasis c₁ hk₁ ht₁
  obtain ⟨a₂, ha₂, ha₂', hT₂⟩ := exists_torsionBasis c₂ hk₂ ht₂
  obtain ⟨a, ha, ha', hT⟩ := exists_torsionBasis c hk ht
  have := fun g => finiteDimensional_residualFields P₁ g
  have := fun g => finiteDimensional_residualFields P₂ g
  obtain ⟨a₁₂, ha₁₂⟩ := exists_productBasis a₁ a₂
  have hfin := BoundaryGluing.finite_setOf_nontrivial_pairResidual (P₁ := P₁) (P₂ := P₂)
  -- lines of one component
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential hb₁ hb₂ gf₁ gf₂
  have hQ := G.differential_apply gf₁ gf₂ hD
  obtain ⟨L, hL, hnd⟩ := G.exists_seamLagrangian gf₁ gf₂ hb₁ hb₂ hb hD hΦ
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  obtain ⟨m₀, e₀, f₀, v, had⟩ := hS.exists_adapted_basis hb.isOddSymplectic hΦ.1 hL a
  have hperp : ∀ r k y, pairForm b₁ b₂ (e₀ r).1 k (e₀ r).2 (Φ k y) = 0 := fun r k y =>
    mem_orthogonal.1 ((hL _).1 (had.mem r)) k _ ⟨y, rfl⟩
  have hiso : ∀ r s, pairForm b₁ b₂ (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2 = 0 := fun r s =>
    mem_orthogonal.1 ((hL _).2.symm.le (had.mem r)).1 _ _ (had.mem s)
  have hdet₀ : (Matrix.of fun r s =>
      G.seamBilin (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2).det ≠ 0 :=
    had.det_ne_zero (Q := fun g k x y => G.seamBilin g k x y) (one_ne_zero (α := ℝ))
      (G.isQuadratic_gluedExponent gf₁ gf₂ one_ne_zero).1
      (G.hasDegree_gluedExponent gf₁ gf₂ one_ne_zero)
      (fun g k x _ y _ => by rw [G.gluedExponent_residual, G.seamForm_eq])
      (fun g x hx h0 => hnd g x hx fun k y hy => by rw [G.seamForm_eq]; exact h0 k y hy)
      fun _ _ => rfl
  obtain ⟨w, hw, -⟩ := G.exists_normalisation_mul_eq gf₁ gf₂ hb₁ hb₂ hb hD hΦ hL hnd had
    (isHalfDensity_extend hfin a₁₂ (1 : ℂ)) (one_ne_zero (α := ℝ))
  -- the value in one component
  have hglue : ∀ ħ : ℝ, 0 < ħ →
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (e₀ r).1} : ℂ) / 2) *
        (Complex.I / ħ) ^ (Fintype.card {r // Odd (e₀ r).1} / 2) *
        ((Real.sqrt |berezinian a₁₂ w| : ℂ) *
          ((phase (n + 1) 1 k₁ * t₁ * (ħ : ℂ) ^ torsionOrder (n + 1) k₁) *
            (phase (n + 1) 1 k₂ * t₂ * (ħ : ℂ) ^ torsionOrder (n + 1) k₂))) =
        phase (n + 1) 1 k * t * (ħ : ℂ) ^ torsionOrder (n + 1) k := by
    intro ħ hħ
    obtain ⟨T₁, hT₁h, hT₁v⟩ := hT₁ ħ
    obtain ⟨T₂, hT₂h, hT₂v⟩ := hT₂ ħ
    obtain ⟨T', hT'h, hT'v⟩ := hT ħ
    obtain ⟨x, y, δ, xR, yR, δR, hG⟩ := exists_isGluingSequence G
    have hcx := G.seam_complex gf₁ gf₂ hb₁ hb₂ hb hD hΦ
    have hind := eq_zero_of_det_ne_zero (b := pairForm b₁ b₂) (D := D) (e := e₀)
      (by simp only [hQ]; exact hdet₀)
    have hv := hG.torsionHalfDensity_glue hb₁ hb₂ hb hΦ hQ (fun g => (hcx g).2.1)
      (fun g => (hcx g).2.2.1) (fun g => (hcx g).1) hħ hT₁h hT₂h hT'h
      (isHalfDensity_extend hfin a₁₂ (T₁ a₁ * T₂ a₂)) (fun u₁ u₂ u hu => by
        show |berezinian a₁₂ u| ^ (1 / 2 : ℝ) • (T₁ a₁ * T₂ a₂) = _
        rw [abs_berezinian_of_productBasis (finite_setOf_nontrivial_residualFields P₁)
          (finite_setOf_nontrivial_residualFields P₂) ha₁₂ hu,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hT₁h.1 a₁ u₁, hT₂h.1 a₂ u₂,
          smul_mul_smul_comm]) hw hind
    rw [hT'v, hT₁v, hT₂v, Complex.real_smul, ← Real.sqrt_eq_rpow,
      phase_eq_phase_one_mul _ hħ k₁, phase_eq_phase_one_mul _ hħ k₂,
      phase_eq_phase_one_mul _ hħ k] at hv
    linear_combination hv
  have hA : phase (n + 1) 1 k * (t : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2
      (by positivity)))) (Complex.cpow_ne_zero_iff.2 (Or.inl (by simp))))
      (Complex.ofReal_ne_zero.2 ht.pos.ne')
  have hev : Even (Fintype.card {r // Odd (e₀ r).1}) :=
    even_card_odd (q := Matrix.of fun r s => G.seamBilin (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2)
      (fun r s => ⟨G.seamBilin_symm _ _ _ _, fun h0 => by
        simp only [Matrix.of_apply, G.seamBilin_eq_zero_of_add_ne h0, LinearMap.zero_apply]⟩) hdet₀
  obtain ⟨na, nk, hce, hco, hτ, hz⟩ := exists_order_of_values
    (ce := Fintype.card {r // Even (e₀ r).1}) (r := Real.sqrt |berezinian a₁₂ w|) hA hev hglue
  -- the frames
  obtain ⟨m', de', e', σ', he', hspan', hσ', hev', hod', hber⟩ := exists_componentFrame
    (c := c) (ι := ι) hb₁ hb₂ hb hΦ hD.1 hQ hiso hperp hdet₀ ha ha' ha₁ ha₁' ha₂ ha₂' ha₁₂ hw
  obtain ⟨hspanI, hσI, hfac⟩ :=
    gaussianFactor_eq_imageFactor G hb₁ hb₂ hΦ hdeg horth hdual hspan hσ hsymm hdet hq
  obtain ⟨⟨π, hπ⟩, hpb⟩ := imageFrame_independent
    (d := coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg))
    (fun x y hy => by
      rw [identificationMatrix_eq hb₁ hb₂ hΦ]
      exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y
        (by rwa [← c.coordinateVector_degree x.2.1]))
    (seamImage_identificationMatrix G hb₁ hb₂ hΦ)
    (seamImage_seamImage G hb₁ hb₂ hQ (G.seamDifferential_sq hb₁ hb₂ hD.1 hQ))
    (fun g v hv y hy => seamImage_eq_zero_of_degree G hv y hy) (fun r y => (hdeg r y).1) he'
    hspanI hspan' σ hσI σ' hσ'
  have key : ∀ {T : Type} [Fintype T] (i j : DecidableEq T) (d : T → ℤ) (K : Matrix T T ℝ),
      @parityBerezinian T _ i d K = @parityBerezinian T _ j d K := fun i j d K => by
    obtain rfl := Subsingleton.elim i j
    rfl
  rw [hfac]
  refine single_mul_imageFactor (β := |berezinian a₁₂ w|) (abs_nonneg _)
    (?_ : _ = |berezinian a₁₂ w| ^ Fintype.card ι) ?_ ?_ hτ hz
  · exact (key _ _ _ _).trans (hpb.trans ((key _ _ _ _).trans hber))
  · rw [← hce, ← hev']
    exact Fintype.card_congr (π.subtypeEquiv fun r => by rw [hπ])
  · rw [← hco, ← hod']
    exact Fintype.card_congr (π.subtypeEquiv fun r => by rw [hπ])

end QuantisationTheory.BVBFV.GluedState

end
