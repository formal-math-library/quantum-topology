import Canon.Lemmas.Published5.SchwartzAction.Carries

/-!
# Intertwiners and extended orbits

An operator that intertwines two families of operators along a linear map carries vectors whose
orbit extends to a tube to such vectors, and Laurent polynomials to Laurent polynomials.

## Main results

* `Published5.SchwartzAction.exists_isTubeOrbit_complexify`: the extended orbits.
* `Published5.SchwartzAction.torusValue_comp`,
  `Published5.SchwartzAction.Carries.of_intertwiner`: Laurent polynomials.
-/

open Complex Skein Skein.QuantumTorus

noncomputable section

namespace Published5.SchwartzAction

variable {ι κ : Type*}

/-- The exponents of a monomial as a multiple of a real vector. -/
theorem neg_I_mul_intCast (n : ι → ℤ) : (fun i => -(I * n i)) = fun i => -I * ((n i : ℝ) : ℂ) :=
  funext fun i => by push_cast; ring

variable [Fintype ι] [DecidableEq ι]

/-- The complex linear extension of a real linear map. -/
def complexify (Q : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (v : ι → ℂ) : κ → ℂ :=
  fun i => ∑ j, v j * Q (Pi.single j 1) i

/-- At a multiple of a real vector the extension is the multiple of the value. -/
theorem complexify_mul (Q : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (c : ℂ) (v : ι → ℝ) :
    complexify Q (fun i => c * v i) = fun i => c * Q v i := by
  funext i
  have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [complexify, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ofReal_sum, ofReal_mul, Finset.mul_sum, mul_assoc]

variable {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H']
  [NormedSpace ℂ H']

/-- An intertwiner carries vectors whose orbit extends to a tube to such vectors. -/
theorem exists_isTubeOrbit_complexify [Fintype κ] (Q : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (r : ℝ) :
    ∃ r', ∀ {W : (ι → ℝ) → H →L[ℂ] H} {W' : (κ → ℝ) → H' →L[ℂ] H'} {K : H' →L[ℂ] H},
      (∀ v x, K (W' (Q v) x) = W v (K x)) → ∀ {x F}, IsTubeOrbit W' r' x F →
        IsTubeOrbit W r (K x) fun v => K (F (complexify Q v)) := by
  set B : ℝ := 1 + ∑ i, ∑ j, |Q (Pi.single j 1) i| with hB
  have hB1 : ∀ i, ∑ j, |Q (Pi.single j 1) i| < B := fun i => by
    have h := Finset.single_le_sum (f := fun i => ∑ j, |Q (Pi.single j 1) i|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨(|r| + 1) * B, fun {W W' K} hK {x F} hF => ⟨?_, fun v => ?_⟩⟩
  · refine K.differentiable.comp_differentiableOn (hF.1.comp ?_ fun v hv i => ?_)
    · unfold complexify
      fun_prop
    · have h1 : (complexify Q v i).im = ∑ j, (v j).im * Q (Pi.single j 1) i := by
        simp [complexify]
      rw [h1]
      calc |∑ j, (v j).im * Q (Pi.single j 1) i| ≤ ∑ j, (|r| + 1) * |Q (Pi.single j 1) i| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              ((hv j).le.trans ((le_abs_self r).trans (by linarith))) (abs_nonneg _)
        _ < (|r| + 1) * B := by
            rw [← Finset.mul_sum]
            exact mul_lt_mul_of_pos_left (hB1 i) (by positivity)
  · have h1 := complexify_mul Q 1 v
    simp only [one_mul] at h1
    rw [h1, hF.2, hK]

variable {R : Type*} [CommRing R] {t : Rˣ} {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ}
  {ω' : (κ → ℤ) →+ (κ → ℤ) →+ ℤ} {A : Skein.QuantumTorus R t ω} {A' : Skein.QuantumTorus R t ω'}

omit [Fintype ι] [DecidableEq ι] in
/-- A linear map carries the value of a Laurent polynomial to the value of the polynomial with the
same coefficients. -/
theorem torusValue_comp {ω' : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {A' : Skein.QuantumTorus R t ω'}
    {χ : R →+* ℂ} (K : H' →L[ℂ] H) (F : (ι → ℂ) → H')
    (h : (basis t ω).repr A = (basis t ω').repr A') :
    torusValue χ (fun v => K (F v)) A = K (torusValue χ F A') := by
  show (((basis t ω).repr A).sum fun m a => χ a • K (F fun i => -(I * m i))) =
    K (((basis t ω').repr A').sum fun m a => χ a • F fun i => -(I * m i))
  rw [h, map_finsuppSum]
  simp only [map_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficients of the image of a Laurent polynomial under a map of the exponents. -/
theorem repr_sum_smul_e (P : (κ → ℤ) → ι → ℤ) (A' : Skein.QuantumTorus R t ω') :
    (basis t ω).repr (∑ x ∈ ((basis t ω').repr A').support, (basis t ω').repr A' x • e t ω (P x)) =
      ((basis t ω').repr A').mapDomain P := by
  rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, ← basis_apply, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- An intertwiner along a linear map carries a Laurent polynomial to the image under the map of the
exponents. -/
theorem Carries.of_intertwiner [Fintype κ] {W : (ι → ℝ) → H →L[ℂ] H} {W' : (κ → ℝ) → H' →L[ℂ] H'}
    {Q : (ι → ℝ) →ₗ[ℝ] κ → ℝ} {K : H' →L[ℂ] H} (hK : ∀ v x, K (W' (Q v) x) = W v (K x))
    {P : (κ → ℤ) → ι → ℤ} (hQ : ∀ m i, Q (fun j => P m j) i = m i)
    (hA : (basis t ω).repr A = ((basis t ω').repr A').mapDomain P) (ħ : ℝ) :
    Carries ħ W W' (fun _ => K) A A' := fun r => by
  obtain ⟨r', hr'⟩ := exists_isTubeOrbit_complexify (H := H) (H' := H') Q r
  refine ⟨r', 1, one_pos, fun s _ _ x F hF => ⟨_, hr' (W := fun v => W (s • v)) (fun v x => ?_) hF,
    fun χ _ => ?_⟩⟩
  · beta_reduce
    rw [← map_smul, hK]
  · show (((basis t ω).repr A).sum fun m a => χ a • K (F (complexify Q fun i => -(I * m i)))) =
      K (((basis t ω').repr A').sum fun m a => χ a • F fun i => -(I * m i))
    rw [hA, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by rw [map_add, add_smul],
      map_finsuppSum]
    simp only [neg_I_mul_intCast, complexify_mul, hQ, map_smul]

end Published5.SchwartzAction
