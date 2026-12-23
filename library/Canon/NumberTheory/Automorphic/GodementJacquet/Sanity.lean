import Canon.NumberTheory.Automorphic.GodementJacquet

open MeasureTheory WithZero

section AddCharConductor

variable {K R : Type*} [Field K] [Valued K ℤᵐ⁰] [Monoid R]

/-- For a uniformiser `ϖ` (`v ϖ = exp (-1)`), if `ψ` is trivial on `ϖ^{-c} 𝒪` but not on
`ϖ^{-(c+1)} 𝒪`, then `a(ψ) = c`.
Catalogue: rt-def-conductor-additive-character. -/
theorem AddChar.conductor_eq_of_uniformizer (ψ : AddChar K R) {ϖ : K}
    (hϖ : Valued.v ϖ = exp (-1 : ℤ)) (c : ℤ)
    (htriv : ∀ y : K, Valued.v y ≤ 1 → ψ (ϖ ^ (-c) * y) = 1)
    (hnt : ∃ y : K, Valued.v y ≤ 1 ∧ ψ (ϖ ^ (-(c + 1)) * y) ≠ 1) :
    ψ.conductor = c := by
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hv : ∀ k : ℤ, Valued.v (ϖ ^ k) = exp (-k) := fun k => by
    rw [map_zpow₀, hϖ, ← exp_zsmul, smul_neg, smul_eq_mul, mul_one]
  have hset : {c' : ℤ | ∀ x : K, Valued.v x ≤ exp c' → ψ x = 1} = Set.Iic c := by
    ext c'
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro h
      by_contra hlt
      obtain ⟨y, hy, hne⟩ := hnt
      apply hne
      apply h
      rw [map_mul, hv, neg_neg]
      calc exp (c + 1) * Valued.v y ≤ exp (c + 1) * 1 := by gcongr
        _ = exp (c + 1) := mul_one _
        _ ≤ exp c' := exp_le_exp.mpr (by omega)
    · intro hc' x hx
      have hx' : x = ϖ ^ (-c) * (ϖ ^ c * x) := by
        rw [← mul_assoc, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero, one_mul]
      rw [hx']
      apply htriv
      rw [map_mul, hv]
      calc exp (-c) * Valued.v x ≤ exp (-c) * exp c := by
            gcongr
            exact hx.trans (exp_le_exp.mpr hc')
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [AddChar.conductor, hset, csSup_Iic]

/-- Twisting by a uniformiser raises the conductor by one: `a(ψ(ϖ ·)) = a(ψ) + 1`
(the case `a = ϖ` of `a(ψ(a ·)) = a(ψ) + v(a)`).
Catalogue: rt-def-conductor-additive-character. -/
theorem AddChar.conductor_mulShift_uniformizer {M : Type*} [CommMonoid M] (ψ : AddChar K M) {ϖ : K}
    (hϖ : Valued.v ϖ = exp (-1 : ℤ)) (c : ℤ)
    (htriv : ∀ y : K, Valued.v y ≤ 1 → ψ (ϖ ^ (-c) * y) = 1)
    (hnt : ∃ y : K, Valued.v y ≤ 1 ∧ ψ (ϖ ^ (-(c + 1)) * y) ≠ 1) :
    (ψ.mulShift ϖ).conductor = c + 1 := by
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have key : ∀ (k : ℤ) (y : K), ϖ * (ϖ ^ (-(k + 1)) * y) = ϖ ^ (-k) * y := fun k y => by
    rw [← mul_assoc, ← zpow_one_add₀ hϖ0, show 1 + -(k + 1) = -k by ring]
  refine AddChar.conductor_eq_of_uniformizer _ hϖ (c + 1) (fun y hy => ?_) ?_
  · rw [AddChar.mulShift_apply, key]
    exact htriv y hy
  · obtain ⟨y, hy, hne⟩ := hnt
    refine ⟨y, hy, ?_⟩
    rw [AddChar.mulShift_apply, key]
    exact hne

/-- DEGENERATE: the trivial character (excluded by the source) is trivial on every `𝔪^{-c}`, so
the set of such `c` is all of `ℤ`, not bounded above, and `a(1)` is the junk `sSup ℤ = 0`.
Catalogue: rt-def-conductor-additive-character. -/
theorem AddChar.conductor_one : (1 : AddChar K R).conductor = 0 := by
  have h : {c : ℤ | ∀ x : K, Valued.v x ≤ exp c → (1 : AddChar K R) x = 1} = Set.univ :=
    Set.eq_univ_of_forall fun _ x _ => AddChar.one_apply x
  rw [AddChar.conductor, h, Int.csSup_of_not_bddAbove not_bddAbove_univ]

end AddCharConductor

section Fourier

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)] [MeasurableSingletonClass (Matrix n n K)]

/-- For the point mass at the identity and `ψ` trivial on `𝒪`, the point mass is its own
self-dual rescaling and `φ̂(y) = ψ(Tr y) φ(1)`: the pairing is `+Tr(xy)`, not `-Tr(xy)`.
Catalogue: rt-def-fourier-transform-matrix-space. -/
theorem Matrix.fourierTransform_dirac_one (ψ : AddChar K Circle)
    (hψ : ∀ x : K, Valued.v x ≤ 1 → ψ x = 1) (φ : Matrix n n K → ℂ) (y : Matrix n n K) :
    Matrix.fourierTransform ψ (Measure.dirac 1) φ y = (ψ (Matrix.trace y) : ℂ) * φ 1 := by
  have hL : (1 : Matrix n n K) ∈ {x : Matrix n n K | ∀ i j, Valued.v (x i j) ≤ 1} := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero, le_refl, zero_le]
  have hLperp : (1 : Matrix n n K) ∈ {y : Matrix n n K | ∀ x : Matrix n n K,
      (∀ i j, Valued.v (x i j) ≤ 1) → ψ (Matrix.trace (x * y)) = 1} := by
    intro x hx
    rw [Matrix.mul_one]
    exact hψ _ (Valuation.map_sum_le _ fun i _ => hx i i)
  have hμ : Matrix.selfDualMeasure ψ (Measure.dirac (1 : Matrix n n K)) = Measure.dirac 1 := by
    rw [Matrix.selfDualMeasure, Measure.dirac_apply_of_mem hL, Measure.dirac_apply_of_mem hLperp,
      one_mul, ENNReal.one_rpow, one_smul]
  rw [Matrix.fourierTransform, VectorFourier.fourierIntegral, hμ, integral_dirac]
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply_apply, mul_neg, one_mul,
    Matrix.traceLinearMap_apply, Matrix.trace_neg, neg_neg, Circle.smul_def, smul_eq_mul]

/-- On `M_0(K) = {0}` the self-dual normalisation is forced: whatever the mass of the measure
(here `4`), `φ̂ = φ`.
Catalogue: rt-def-fourier-transform-matrix-space. -/
theorem Matrix.fourierTransform_of_isEmpty [IsEmpty n] (ψ : AddChar K Circle)
    (φ : Matrix n n K → ℂ) (y : Matrix n n K) :
    Matrix.fourierTransform ψ ((4 : ENNReal) • Measure.dirac 0) φ y = φ y := by
  have h4 : ∀ s : Set (Matrix n n K), (0 : Matrix n n K) ∈ s →
      ((4 : ENNReal) • Measure.dirac (0 : Matrix n n K)) s = 4 := by
    intro s hs
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem hs, smul_eq_mul, mul_one]
  have hL : (0 : Matrix n n K) ∈ {x : Matrix n n K | ∀ i j, Valued.v (x i j) ≤ 1} :=
    fun i => isEmptyElim i
  have hLperp : (0 : Matrix n n K) ∈ {y : Matrix n n K | ∀ x : Matrix n n K,
      (∀ i j, Valued.v (x i j) ≤ 1) → ψ (Matrix.trace (x * y)) = 1} := by
    intro x _
    simp only [mul_zero, Matrix.trace_eq_zero_of_isEmpty, AddChar.map_zero_eq_one]
  have hc : ((4 : ENNReal) * 4) ^ (-(1 / 2 : ℝ)) * 4 = 1 := by
    have e : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, e, ENNReal.rpow_neg_one,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hμ : Matrix.selfDualMeasure ψ ((4 : ENNReal) • Measure.dirac (0 : Matrix n n K)) =
      Measure.dirac 0 := by
    rw [Matrix.selfDualMeasure, h4 _ hL, h4 _ hLperp, smul_smul, hc, one_smul]
  have hy : y = 0 := by
    ext i j
    exact isEmptyElim i
  rw [Matrix.fourierTransform, VectorFourier.fourierIntegral, hμ, integral_dirac, hy]
  simp only [map_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]

end Fourier

section Zeta

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)]

/-- The `dite` packaging of a coefficient
function `a` returns the Laurent series whose coefficients `a` are.
Catalogue: rt-def-godement-jacquet-zeta-integral. -/
theorem LaurentSeries.dite_ofSuppBddBelow_eq (a : ℤ → ℂ) (x : LaurentSeries ℂ) (hx : a = x.coeff)
    [Decidable (BddBelow (Function.support a))] :
    (if h : BddBelow (Function.support a) then HahnSeries.ofSuppBddBelow a h else 0) = x := by
  subst hx
  split_ifs with h
  · ext m
    rfl
  · exact absurd ⟨x.order, fun i hi => HahnSeries.order_le_of_coeff_ne_zero hi⟩ h

/-- For the point mass at `g₀` with `v(det g₀) = m`, `Z(φ, f; t) = q^{(1-n)m/2} φ(g₀) f(g₀) t^m`:
the level of `g` is the exponent of `t`, with weight `q^{(1-n)/2}` per level.
Catalogue: rt-def-godement-jacquet-zeta-integral. -/
theorem Matrix.GeneralLinearGroup.godementJacquetZeta_dirac [MeasurableSingletonClass (GL n K)]
    (φ : Matrix n n K → ℂ) (f : GL n K → ℂ) (g₀ : GL n K) (m : ℤ)
    (hg₀ : Valued.v (g₀ : Matrix n n K).det = exp (-m)) :
    Matrix.GeneralLinearGroup.godementJacquetZeta (Measure.dirac g₀) φ f =
      HahnSeries.single m ((Real.sqrt (Nat.card (Valued.ResidueField K)) : ℂ) ^
        ((1 - (Fintype.card n : ℤ)) * m) * (φ g₀ * f g₀)) := by
  classical
  unfold Matrix.GeneralLinearGroup.godementJacquetZeta
  dsimp only
  apply LaurentSeries.dite_ofSuppBddBelow_eq
  funext m'
  rw [setIntegral_dirac, HahnSeries.coeff_single]
  by_cases h : m' = m
  · subst h
    simp only [exp_neg, Set.mem_ofPred_eq, hg₀, ↓reduceIte]
  · have hmem : g₀ ∉ {g : GL n K | Valued.v (g : Matrix n n K).det = exp (-m')} := by
      intro hmem
      apply h
      simp only [Set.mem_ofPred_eq, hg₀, exp_inj, neg_inj] at hmem
      exact hmem.symm
    rw [if_neg hmem, if_neg h, mul_zero]

/-- On `GL_1`, a point mass at an element of level `1` with `φ = f = 1` gives `Z = t`: no power
of `q` for `n = 1` (Tate's normalisation, for which `L(χ; t) = 1/(1 - χ(ϖ) t)`).
Catalogue: rt-def-godement-jacquet-zeta-integral. -/
theorem Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_glOne
    [MeasurableSpace (Matrix (Fin 1) (Fin 1) K)] [MeasurableSingletonClass (GL (Fin 1) K)]
    (g₀ : GL (Fin 1) K) (hg₀ : Valued.v (g₀ : Matrix (Fin 1) (Fin 1) K).det = exp (-1 : ℤ)) :
    Matrix.GeneralLinearGroup.godementJacquetZeta (Measure.dirac g₀) (fun _ => 1) (fun _ => 1) =
      HahnSeries.single 1 1 := by
  classical
  unfold Matrix.GeneralLinearGroup.godementJacquetZeta
  dsimp only
  apply LaurentSeries.dite_ofSuppBddBelow_eq
  funext m'
  rw [setIntegral_dirac, HahnSeries.coeff_single]
  by_cases h : m' = 1
  · subst h
    rw [if_pos (show g₀ ∈ {g : GL (Fin 1) K |
      Valued.v (g : Matrix (Fin 1) (Fin 1) K).det = exp (-(1 : ℤ))} from hg₀), if_pos rfl]
    simp only [Fintype.card_unique, Nat.cast_one, sub_self, mul_one, zpow_ofNat, pow_zero]
  · have hmem :
        g₀ ∉ {g : GL (Fin 1) K | Valued.v (g : Matrix (Fin 1) (Fin 1) K).det = exp (-m')} := by
      intro hmem
      apply h
      simp only [Set.mem_ofPred_eq, hg₀, exp_inj, neg_inj] at hmem
      exact hmem.symm
    rw [if_neg hmem, if_neg h, mul_zero]

end Zeta

section Conductor

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GL n K) V} {ψ : AddChar K Circle} {μM : Measure (Matrix n n K)}
  {μ : Measure (GL n K)}

/-- The normalised `L(π; t)⁻¹` of a local-factor datum is unique.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.GodementJacquetFactors.L_eq (D D' : ρ.GodementJacquetFactors ψ μM μ) :
    D.L = D'.L := by
  have h1 : D.L ∣ D'.L := (D.L_dvd_iff _).mpr ((D'.L_dvd_iff _).mp dvd_rfl)
  have h2 : D'.L ∣ D.L := (D'.L_dvd_iff _).mpr ((D.L_dvd_iff _).mp dvd_rfl)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h2
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have h0 := congrArg (fun p => Polynomial.coeff p 0) hu
  simp only [← hr, Polynomial.coeff_mul_C, D.L_coeff_zero, D'.L_coeff_zero, one_mul] at h0
  rw [← hu, ← hr, h0, map_one, mul_one]

/-- The normalised `L(π̌; t)⁻¹` of a local-factor datum is unique.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.GodementJacquetFactors.Lv_eq (D D' : ρ.GodementJacquetFactors ψ μM μ) :
    D.Lv = D'.Lv := by
  have h1 : D.Lv ∣ D'.Lv := (D.Lv_dvd_iff _).mpr ((D'.Lv_dvd_iff _).mp dvd_rfl)
  have h2 : D'.Lv ∣ D.Lv := (D'.Lv_dvd_iff _).mpr ((D.Lv_dvd_iff _).mp dvd_rfl)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h2
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have h0 := congrArg (fun p => Polynomial.coeff p 0) hu
  simp only [← hr, Polynomial.coeff_mul_C, D.Lv_coeff_zero, D'.Lv_coeff_zero, one_mul] at h0
  rw [← hu, ← hr, h0, map_one, mul_one]

/-- The exponent `a(π, ψ)` of the `ε`-factor is the same for every local-factor datum.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.GodementJacquetFactors.exponent_eq
    (D D' : ρ.GodementJacquetFactors ψ μM μ) : D.exponent = D'.exponent := by
  obtain ⟨φ, hφ, u, hu, hZ⟩ := D.zeta_ne_zero
  have hL0 : HahnSeries.ofPowerSeries ℤ ℂ (D.L : PowerSeries ℂ) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, Polynomial.coe_eq_zero_iff]
    intro h
    have h' := D.L_coeff_zero
    rw [h, Polynomial.coeff_zero] at h'
    exact zero_ne_one h'
  have hfe : ∀ k : ℤ, D.ε * (HahnSeries.ofPowerSeries ℤ ℂ (D.L : PowerSeries ℂ) *
      Matrix.GeneralLinearGroup.godementJacquetZeta μ φ (ρ.coefficient u)).coeff
        (k - D.exponent) =
      D'.ε * (HahnSeries.ofPowerSeries ℤ ℂ (D.L : PowerSeries ℂ) *
        Matrix.GeneralLinearGroup.godementJacquetZeta μ φ (ρ.coefficient u)).coeff
          (k - D'.exponent) := by
    intro k
    rw [← D.functional_equation φ hφ u hu k, D.L_eq D', D.Lv_eq D']
    exact D'.functional_equation φ hφ u hu k
  have hA0 := mul_ne_zero hL0 hZ
  generalize HahnSeries.ofPowerSeries ℤ ℂ (D.L : PowerSeries ℂ) *
    Matrix.GeneralLinearGroup.godementJacquetZeta μ φ (ρ.coefficient u) = A at hfe hA0
  have ho : A.coeff A.order ≠ 0 := fun h => hA0 (HahnSeries.coeff_order_eq_zero.mp h)
  have h1 := hfe (A.order + D.exponent)
  have h2 := hfe (A.order + D'.exponent)
  rw [add_sub_cancel_right] at h1 h2
  have le1 : A.order ≤ A.order + D.exponent - D'.exponent := by
    apply HahnSeries.order_le_of_coeff_ne_zero
    intro h
    rw [h, mul_zero] at h1
    exact mul_ne_zero D.ε_ne_zero ho h1
  have le2 : A.order ≤ A.order + D'.exponent - D.exponent := by
    apply HahnSeries.order_le_of_coeff_ne_zero
    intro h
    rw [h, mul_zero] at h2
    exact mul_ne_zero D'.ε_ne_zero ho h2.symm
  omega

/-- The defining relation `a(π, ψ) = a(π) + n a(ψ)`: for every local-factor datum `D`,
`a(π) = D.exponent - n a(ψ)`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.conductor_eq (D : ρ.GodementJacquetFactors ψ μM μ) :
    ρ.conductor ψ μM μ = D.exponent - Fintype.card n * ψ.conductor := by
  rw [Representation.conductor, dif_pos ⟨D⟩,
    Representation.GodementJacquetFactors.exponent_eq _ D]

/-- DEGENERATE: without a local-factor datum the conductor is the junk value `0`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.conductor_of_isEmpty (h : IsEmpty (ρ.GodementJacquetFactors ψ μM μ)) :
    ρ.conductor ψ μM μ = 0 := by
  rw [Representation.conductor, dif_neg (not_nonempty_iff.mpr h)]

/-- DEGENERATE: against the zero measure on `GL_n(K)` every zeta integral vanishes, so no datum
satisfies `zeta_ne_zero` and the conductor is the junk value `0`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.conductor_zero_measure : ρ.conductor ψ μM 0 = 0 := by
  refine Representation.conductor_of_isEmpty ⟨fun D => ?_⟩
  obtain ⟨φ, -, u, -, hZ⟩ := D.zeta_ne_zero
  apply hZ
  classical
  unfold Matrix.GeneralLinearGroup.godementJacquetZeta
  simp only [Measure.restrict_zero, integral_zero_measure, mul_zero]
  split_ifs
  · ext
    rfl
  · rfl

end Conductor

section DegenerateFactors

/-- The discrete `σ`-algebra on `M_0(ℚ((X)))` (a point), for the degenerate witness below.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
@[reducible] def Representation.glZeroMeasurableSpace :
    MeasurableSpace (Matrix (Fin 0) (Fin 0) (LaurentSeries ℚ)) := ⊤

attribute [local instance] Representation.glZeroMeasurableSpace

/-- DEGENERATE (`n = 0`): on `GL_0` with point masses every zeta integral is the constant
`φ(1) f(1)`: the only level is `0` and `q^{(1-n)/2}` enters with exponent `0`.
Catalogue: rt-def-godement-jacquet-zeta-integral. -/
theorem Representation.godementJacquetZeta_glZero
    (φ : Matrix (Fin 0) (Fin 0) (LaurentSeries ℚ) → ℂ)
    (f : GL (Fin 0) (LaurentSeries ℚ) → ℂ) :
    Matrix.GeneralLinearGroup.godementJacquetZeta (Measure.dirac 1) φ f =
      HahnSeries.C (φ 1 * f 1) := by
  rw [Matrix.GeneralLinearGroup.godementJacquetZeta_dirac φ f 1 0 (by
    simp only [Units.val_one, Matrix.det_one, map_one, neg_zero, exp_zero])]
  simp only [Fintype.card_eq_zero, CharP.cast_eq_zero, sub_zero, mul_zero, zpow_ofNat, pow_zero,
    Units.val_one, one_mul, HahnSeries.C_apply]

/-- A polynomial times a constant is a
Laurent polynomial.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.support_ofPowerSeries_mul_C_finite (P : Polynomial ℂ) (c : ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ) * HahnSeries.C c).support.Finite := by
  rw [← HahnSeries.ofPowerSeries_C, ← map_mul, ← Polynomial.coe_C, ← Polynomial.coe_mul,
    HahnSeries.ofPowerSeries_apply]
  refine Set.Finite.subset (Set.Finite.image _ ?_) HahnSeries.support_embDomain_subset
  refine (P * Polynomial.C c).support.finite_toSet.subset fun m hm => ?_
  refine Polynomial.mem_support_iff.mpr fun h => hm ?_
  rw [HahnSeries.coeff_toPowerSeries_symm, Polynomial.coeff_coe, h]

/-- The identity of the trivial representation on `ℂ` has matrix coefficient `1` at every `g`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.coefficient_trivial_id (g : GL (Fin 0) (LaurentSeries ℚ)) :
    (Representation.trivial ℂ (GL (Fin 0) (LaurentSeries ℚ)) ℂ).coefficient LinearMap.id g =
      1 := by
  have h : (LinearMap.id ∘ₗ Representation.trivial ℂ (GL (Fin 0) (LaurentSeries ℚ)) ℂ g) =
      LinearMap.id := by
    ext
    simp only [Representation.isTrivial_def, LinearMap.comp_id, LinearMap.id_coe, id_eq]
  rw [Representation.coefficient, h, LinearMap.finiteRankTrace]
  have hr : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrict
      (fun x _ => LinearMap.mem_range_self LinearMap.id x) = LinearMap.id := by
    ext
    rfl
  rw [hr, LinearMap.trace_id, LinearMap.range_id, finrank_top, Module.finrank_self, Nat.cast_one]

/-- DEGENERATE witness of `GodementJacquetFactors` at `n = 0`: `GL_0(ℚ((X))) = {1}`, the trivial
representation on `ℂ`, `ψ = 1`, point masses on `M_0` and `GL_0`. Every zeta integral is the
constant `φ(1) f(1)`, so `L = L̃ = 1`, `ε = 1`, `a = 0`. It shows the laws are jointly
satisfiable; it is not a model (the source's `π` lives on `GL_n`, `n ≥ 1`, of a local field).
Catalogue: rt-def-conductor-local-representation-gl-n. -/
noncomputable def Representation.godementJacquetFactors_glZero :
    (Representation.trivial ℂ (GL (Fin 0) (LaurentSeries ℚ)) ℂ).GodementJacquetFactors 1
      ((4 : ENNReal) • Measure.dirac 0) (Measure.dirac 1) where
  L := 1
  Lv := 1
  ε := 1
  exponent := 0
  L_coeff_zero := Polynomial.coeff_one_zero
  Lv_coeff_zero := Polynomial.coeff_one_zero
  ε_ne_zero := one_ne_zero
  L_dvd_iff P := by
    simp only [one_dvd, true_iff]
    intro φ _ u _
    rw [Representation.godementJacquetZeta_glZero]
    exact Representation.support_ofPowerSeries_mul_C_finite P _
  Lv_dvd_iff P := by
    simp only [one_dvd, true_iff]
    intro φ _ u _
    rw [Representation.godementJacquetZeta_glZero]
    exact Representation.support_ofPowerSeries_mul_C_finite P _
  zeta_ne_zero := by
    refine ⟨fun _ => 1, ⟨IsLocallyConstant.const 1, ?_⟩, LinearMap.id,
      ⟨inferInstance, ⊤, isOpen_univ, fun h _ => ?_⟩, ?_⟩
    · exact (Set.toFinite _).isCompact.of_isClosed_subset isClosed_closure subset_rfl
    · constructor <;> ext <;>
        simp only [Representation.isTrivial_def, LinearMap.comp_id, LinearMap.id_coe, id_eq]
    · rw [Representation.godementJacquetZeta_glZero, Representation.coefficient_trivial_id]
      simp only [mul_one, HahnSeries.C_apply, HahnSeries.single_zero_one, ne_eq, one_ne_zero,
        not_false_eq_true]
  functional_equation φ _ u _ k := by
    rw [Representation.godementJacquetZeta_glZero, Representation.godementJacquetZeta_glZero,
      Matrix.fourierTransform_of_isEmpty, inv_one]
    simp only [Polynomial.coe_one, map_one, one_mul, sub_zero, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    by_cases hk : k = 0
    · simp only [hk, zpow_ofNat, pow_zero, neg_zero, ↓reduceIte, one_mul]
    · simp only [neg_eq_zero, hk, ↓reduceIte, mul_zero]
end DegenerateFactors

section ExponentSign

/-- A point mass at `a ∈ M_n(𝒪) ∩ M_n(𝒪)^⊥` is its own self-dual rescaling, and
`φ̂(y) = ψ(Tr(a y)) φ(a)`.
Catalogue: rt-def-fourier-transform-matrix-space. -/
theorem Matrix.fourierTransform_dirac_of_mem {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [Valued K ℤᵐ⁰] [MeasurableSpace (Matrix n n K)] [MeasurableSingletonClass (Matrix n n K)]
    (ψ : AddChar K Circle) (a : Matrix n n K) (ha : ∀ i j, Valued.v (a i j) ≤ 1)
    (haperp : ∀ x : Matrix n n K, (∀ i j, Valued.v (x i j) ≤ 1) → ψ (Matrix.trace (x * a)) = 1)
    (φ : Matrix n n K → ℂ) (y : Matrix n n K) :
    Matrix.fourierTransform ψ (Measure.dirac a) φ y = (ψ (Matrix.trace (a * y)) : ℂ) * φ a := by
  have hL : a ∈ {x : Matrix n n K | ∀ i j, Valued.v (x i j) ≤ 1} := ha
  have hLperp : a ∈ {y : Matrix n n K | ∀ x : Matrix n n K,
      (∀ i j, Valued.v (x i j) ≤ 1) → ψ (Matrix.trace (x * y)) = 1} := haperp
  have hμ : Matrix.selfDualMeasure ψ (Measure.dirac a) = Measure.dirac a := by
    rw [Matrix.selfDualMeasure, Measure.dirac_apply_of_mem hL, Measure.dirac_apply_of_mem hLperp,
      one_mul, ENNReal.one_rpow, one_smul]
  rw [Matrix.fourierTransform, VectorFourier.fourierIntegral, hμ, integral_dirac]
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply_apply, mul_neg,
    Matrix.traceLinearMap_apply, Matrix.trace_neg, neg_neg, Circle.smul_def, smul_eq_mul]

/-- A polynomial times a monomial is a
Laurent polynomial.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.support_ofPowerSeries_mul_single_finite (P : Polynomial ℂ) (m : ℤ)
    (c : ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ) * HahnSeries.single m c).support.Finite := by
  have h1 := Representation.support_ofPowerSeries_mul_C_finite P 1
  rw [map_one, mul_one] at h1
  exact (h1.add ((Set.finite_singleton m).subset HahnSeries.support_single_subset)).subset
    HahnSeries.support_mul_subset

/-- The identity of `ℂ` has trace `1`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem LinearMap.finiteRankTrace_id_complex :
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).finiteRankTrace = 1 := by
  have hr : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrict
      (fun x _ => LinearMap.mem_range_self LinearMap.id x) = LinearMap.id := by
    ext
    rfl
  rw [LinearMap.finiteRankTrace, hr, LinearMap.trace_id, LinearMap.range_id, finrank_top,
    Module.finrank_self, Nat.cast_one]

variable {K : Type*} [Field K] [Valued K ℤᵐ⁰] [MeasurableSpace (Matrix (Fin 1) (Fin 1) K)]
  [MeasurableSingletonClass (Matrix (Fin 1) (Fin 1) K)] [MeasurableSingletonClass (GL (Fin 1) K)]

omit [MeasurableSingletonClass (Matrix (Fin 1) (Fin 1) K)] in
/-- A point mass at `g₀ ∈ GL_1(K)` of level `1` gives `Z(φ, f; t) = φ(g₀) f(g₀) t`.
Catalogue: rt-def-godement-jacquet-zeta-integral. -/
theorem Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_levelOne {g₀ : GL (Fin 1) K}
    (hg₀ : Valued.v (g₀ : Matrix (Fin 1) (Fin 1) K).det = exp (-1 : ℤ))
    (φ : Matrix (Fin 1) (Fin 1) K → ℂ) (f : GL (Fin 1) K → ℂ) :
    Matrix.GeneralLinearGroup.godementJacquetZeta (Measure.dirac g₀) φ f =
      HahnSeries.single 1 (φ g₀ * f g₀) := by
  rw [Matrix.GeneralLinearGroup.godementJacquetZeta_dirac φ f g₀ 1 hg₀]
  simp only [Fintype.card_unique, Nat.cast_one, sub_self, zero_mul, zpow_zero, one_mul]

omit [Valued K ℤᵐ⁰] [MeasurableSpace (Matrix (Fin 1) (Fin 1) K)]
  [MeasurableSingletonClass (Matrix (Fin 1) (Fin 1) K)] [MeasurableSingletonClass (GL (Fin 1) K)] in
/-- The coefficients of the trivial representation on `ℂ` are constant, `f_u = tr(u)`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.coefficient_trivial_glOne (u : Module.End ℂ ℂ) (g : GL (Fin 1) K) :
    (Representation.trivial ℂ (GL (Fin 1) K) ℂ).coefficient u g = u.finiteRankTrace := by
  simp only [Representation.coefficient, Representation.isTrivial_def, LinearMap.comp_id]

omit [MeasurableSpace (Matrix (Fin 1) (Fin 1) K)]
  [MeasurableSingletonClass (Matrix (Fin 1) (Fin 1) K)] [MeasurableSingletonClass (GL (Fin 1) K)] in
/-- `Tr(x y) ∈ 𝒪` for `x, y ∈ M_1(𝒪)`.
Catalogue: rt-def-fourier-transform-matrix-space. -/
theorem Matrix.valued_trace_mul_le_one (x y : Matrix (Fin 1) (Fin 1) K)
    (hx : ∀ i j, Valued.v (x i j) ≤ 1) (hy : ∀ i j, Valued.v (y i j) ≤ 1) :
    Valued.v (Matrix.trace (x * y)) ≤ 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun i _ => Valuation.map_sum_le _ fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx i j) (hy j i)

omit [MeasurableSpace (Matrix (Fin 1) (Fin 1) K)]
  [MeasurableSingletonClass (Matrix (Fin 1) (Fin 1) K)] [MeasurableSingletonClass (GL (Fin 1) K)] in
/-- An element of `GL_1(K)` of level `1` lies in `M_1(𝒪)`.
Catalogue: rt-def-godement-jacquet-zeta-integral. -/
theorem Matrix.GeneralLinearGroup.valued_apply_le_one_of_det {g₀ : GL (Fin 1) K}
    (hg₀ : Valued.v (g₀ : Matrix (Fin 1) (Fin 1) K).det = exp (-1 : ℤ)) (i j : Fin 1) :
    Valued.v ((g₀ : Matrix (Fin 1) (Fin 1) K) i j) ≤ 1 := by
  rw [Subsingleton.elim i default, Subsingleton.elim j default,
    ← Matrix.det_unique (g₀ : Matrix (Fin 1) (Fin 1) K), hg₀, ← exp_zero, exp_le_exp]
  norm_num

omit [MeasurableSingletonClass (GL (Fin 1) K)] in
/-- For `ψ` trivial on `𝒪` and `g₀` of level `1`, the point mass at `g₀` on `M_1(K)` is
self-dual and `φ̂(g₀) = ψ(ϖ²) φ(g₀) = φ(g₀)`.
Catalogue: rt-def-fourier-transform-matrix-space. -/
theorem Matrix.fourierTransform_dirac_glOne_self {ψ : AddChar K Circle}
    (hψ : ∀ x : K, Valued.v x ≤ 1 → ψ x = 1) {g₀ : GL (Fin 1) K}
    (hg₀ : Valued.v (g₀ : Matrix (Fin 1) (Fin 1) K).det = exp (-1 : ℤ))
    (φ : Matrix (Fin 1) (Fin 1) K → ℂ) :
    Matrix.fourierTransform ψ (Measure.dirac (g₀ : Matrix (Fin 1) (Fin 1) K)) φ g₀ = φ g₀ := by
  have hent := Matrix.GeneralLinearGroup.valued_apply_le_one_of_det hg₀
  have hperp : ∀ x : Matrix (Fin 1) (Fin 1) K, (∀ i j, Valued.v (x i j) ≤ 1) →
      ψ (Matrix.trace (x * (g₀ : Matrix (Fin 1) (Fin 1) K))) = 1 := fun x hx =>
    hψ _ (Matrix.valued_trace_mul_le_one x _ hx hent)
  rw [Matrix.fourierTransform_dirac_of_mem ψ _ hent hperp, hperp _ hent, Circle.coe_one, one_mul]

/-- The sign of `a(π, ψ)`: for the point-mass datum on `GL_1(K)` (`ψ` trivial on `𝒪`, `π`
trivial, `μM = δ_ϖ`, `μ = δ_ϖ`, `v ϖ = exp (-1)`), the functional equation
`Lv Z(φ̂, ǔ)(1/(qt)) = ε t^a L Z(φ, u)(t)` forces `a = -2` for EVERY local-factor datum: both zeta
integrals are `c t` with `c ≠ 0`, so `q^{-1} c t^{-1} = ε c t^{a+1}`. The flipped `ε t^{-a}` would
force `+2`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.GodementJacquetFactors.exponent_eq_neg_two_of_dirac
    {ψ : AddChar K Circle} (hψ : ∀ x : K, Valued.v x ≤ 1 → ψ x = 1) {g₀ : GL (Fin 1) K}
    (hg₀ : Valued.v (g₀ : Matrix (Fin 1) (Fin 1) K).det = exp (-1 : ℤ))
    (D : (Representation.trivial ℂ (GL (Fin 1) K) ℂ).GodementJacquetFactors ψ
      (Measure.dirac (g₀ : Matrix (Fin 1) (Fin 1) K)) (Measure.dirac g₀)) :
    D.exponent = -2 := by
  have hZ := Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_levelOne hg₀
  have hF := Matrix.fourierTransform_dirac_glOne_self hψ hg₀
  have hone : ∀ Q : Polynomial ℂ, Q.coeff 0 = 1 → Q ∣ 1 → Q = 1 := fun Q h0 hdvd => by
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    rw [← hr, Polynomial.coeff_C_zero] at h0
    rw [← hr, h0, map_one]
  have hL : D.L = 1 := hone _ D.L_coeff_zero ((D.L_dvd_iff 1).mpr fun φ _ u _ => by
    rw [hZ]
    exact Representation.support_ofPowerSeries_mul_single_finite _ _ _)
  have hLv : D.Lv = 1 := hone _ D.Lv_coeff_zero ((D.Lv_dvd_iff 1).mpr fun φ _ u _ => by
    rw [hZ]
    exact Representation.support_ofPowerSeries_mul_single_finite _ _ _)
  obtain ⟨φ, hφ, u, hu, hne⟩ := D.zeta_ne_zero
  rw [hZ] at hne
  have hc0 : φ g₀ * (Representation.trivial ℂ (GL (Fin 1) K) ℂ).coefficient u g₀ ≠ 0 :=
    fun h => hne (by rw [h, map_zero])
  have hfe := D.functional_equation φ hφ u hu (D.exponent + 1)
  rw [hZ, hZ, hL, hLv, hF, Representation.coefficient_trivial_glOne,
    Representation.coefficient_trivial_glOne, Polynomial.coe_one, map_one, one_mul,
    add_sub_cancel_left, HahnSeries.coeff_single_same, HahnSeries.coeff_single] at hfe
  rw [Representation.coefficient_trivial_glOne] at hc0
  by_contra ha
  rw [if_neg (by omega), mul_zero] at hfe
  exact mul_ne_zero D.ε_ne_zero hc0 hfe.symm

/-- The point-mass datum on `GL_1(K)` itself, for a finite residue field and a Schwartz–Bruhat
`φ₀` with `φ₀(ϖ) ≠ 0` (on a local field, the indicator of `M_1(𝒪)`): `L = Lv = 1`, `ε = q⁻¹`,
`a = -2`. Not a model (point masses, not Haar measures); it makes the universal statement
`exponent_eq_neg_two_of_dirac` non-vacuous.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
noncomputable def Representation.godementJacquetFactors_dirac [Finite (Valued.ResidueField K)]
    {ψ : AddChar K Circle} (hψ : ∀ x : K, Valued.v x ≤ 1 → ψ x = 1) {g₀ : GL (Fin 1) K}
    (hg₀ : Valued.v (g₀ : Matrix (Fin 1) (Fin 1) K).det = exp (-1 : ℤ))
    {φ₀ : Matrix (Fin 1) (Fin 1) K → ℂ} (hφ₀ : φ₀ ∈ Matrix.schwartzBruhat) (hφ₀g₀ : φ₀ g₀ ≠ 0) :
    (Representation.trivial ℂ (GL (Fin 1) K) ℂ).GodementJacquetFactors ψ
      (Measure.dirac (g₀ : Matrix (Fin 1) (Fin 1) K)) (Measure.dirac g₀) where
  L := 1
  Lv := 1
  ε := (Nat.card (Valued.ResidueField K) : ℂ)⁻¹
  exponent := -2
  L_coeff_zero := Polynomial.coeff_one_zero
  Lv_coeff_zero := Polynomial.coeff_one_zero
  ε_ne_zero := inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  L_dvd_iff P := by
    simp only [one_dvd, true_iff]
    intro φ _ u _
    rw [Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_levelOne hg₀]
    exact Representation.support_ofPowerSeries_mul_single_finite _ _ _
  Lv_dvd_iff P := by
    simp only [one_dvd, true_iff]
    intro φ _ u _
    rw [Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_levelOne hg₀]
    exact Representation.support_ofPowerSeries_mul_single_finite _ _ _
  zeta_ne_zero := by
    refine ⟨φ₀, hφ₀, LinearMap.id, ⟨inferInstance, ⊤, isOpen_univ, fun _ _ => ?_⟩, ?_⟩
    · constructor <;> ext <;>
        simp only [Representation.isTrivial_def, LinearMap.comp_id, LinearMap.id_coe, id_eq]
    · rw [Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_levelOne hg₀,
        Representation.coefficient_trivial_glOne, LinearMap.finiteRankTrace_id_complex, mul_one]
      exact HahnSeries.single_ne_zero hφ₀g₀
  functional_equation φ _ u _ k := by
    rw [Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_levelOne hg₀,
      Matrix.GeneralLinearGroup.godementJacquetZeta_dirac_levelOne hg₀,
      Matrix.fourierTransform_dirac_glOne_self hψ hg₀, Representation.coefficient_trivial_glOne,
      Representation.coefficient_trivial_glOne, Polynomial.coe_one, map_one, one_mul,
      sub_neg_eq_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
    by_cases hk : k = -1
    · rw [if_pos (by omega), if_pos (by omega), hk, zpow_neg_one]
    · rw [if_neg (by omega), if_neg (by omega), mul_zero, mul_zero]

/-- The conductor of the point-mass datum on `GL_1(K)`: `a(π) = a(π, ψ) - a(ψ) = -2 - a(ψ)`.
Catalogue: rt-def-conductor-local-representation-gl-n. -/
theorem Representation.conductor_dirac [Finite (Valued.ResidueField K)]
    {ψ : AddChar K Circle} (hψ : ∀ x : K, Valued.v x ≤ 1 → ψ x = 1) {g₀ : GL (Fin 1) K}
    (hg₀ : Valued.v (g₀ : Matrix (Fin 1) (Fin 1) K).det = exp (-1 : ℤ))
    {φ₀ : Matrix (Fin 1) (Fin 1) K → ℂ} (hφ₀ : φ₀ ∈ Matrix.schwartzBruhat) (hφ₀g₀ : φ₀ g₀ ≠ 0) :
    (Representation.trivial ℂ (GL (Fin 1) K) ℂ).conductor ψ
      (Measure.dirac (g₀ : Matrix (Fin 1) (Fin 1) K)) (Measure.dirac g₀) = -2 - ψ.conductor := by
  rw [Representation.conductor_eq (Representation.godementJacquetFactors_dirac hψ hg₀ hφ₀ hφ₀g₀),
    Fintype.card_unique, Nat.cast_one, one_mul]
  rfl

end ExponentSign
