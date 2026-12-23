import Canon.Models.QuantumSl2H.ExpRel

noncomputable section

open PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace Deform

/-- `H + a` in `U(sl₂)`. -/
abbrev hA (a : ℚ) : U := hU + algebraMap ℚ U a

/-- `ν_a = (H + a)²`; `ν₋₁ = (H - 1)²`. -/
def nu (a : ℚ) : U := hA a ^ 2

/-- `μ = 4c + 1 = 4fe + (H + 1)²`, where `c = fe + H(H+2)/4` is the Casimir. -/
def muU : U := 4 * (fU * eU) + nu 1

theorem hA_mul_eU (a : ℚ) : hA a * eU = eU * hA (a + 2) := by
  rw [hA, add_mul, hU_mul_eU, Algebra.commutes, hA, map_add, map_ofNat]
  noncomm_ring

theorem nu_mul_eU (a : ℚ) : nu a * eU = eU * nu (a + 2) :=
  ((SemiconjBy.pow_right (hA_mul_eU a).symm 2)).symm

theorem commute_hU_hA (a : ℚ) : Commute hU (hA a) :=
  (Commute.refl hU).add_right (Algebra.commutes a hU).symm

theorem commute_hU_fe : Commute hU (fU * eU) := by
  change hU * (fU * eU) = fU * eU * hU
  calc hU * (fU * eU) = fU * ((hU - 2) * eU) := by rw [← mul_assoc, hU_mul_fU, mul_assoc]
    _ = fU * (eU * hU) := by rw [sub_mul, hU_mul_eU]; noncomm_ring
    _ = fU * eU * hU := (mul_assoc _ _ _).symm

theorem commute_hU_nu (a : ℚ) : Commute hU (nu a) := (commute_hU_hA a).pow_right 2

theorem commute_hU_muU : Commute hU muU :=
  ((Commute.ofNat_right hU 4).mul_right commute_hU_fe).add_right (commute_hU_nu 1)

theorem commute_nu_nu (a b : ℚ) : Commute (nu a) (nu b) :=
  ((commute_hU_hA b).add_left (Algebra.commutes a (hA b))).pow_pow 2 2 |>.symm.symm

theorem commute_muU_nu (a : ℚ) : Commute muU (nu a) := by
  have h1 : Commute (fU * eU) (nu a) := by
    have : Commute (fU * eU) (hA a) :=
      commute_hU_fe.symm.add_right (Algebra.commutes a (fU * eU)).symm
    exact this.pow_right 2
  exact ((Commute.ofNat_left 4 _).mul_left h1).add_left (commute_nu_nu 1 a)

theorem eU_mul_fU' : eU * fU = fU * eU + hU := by
  rw [← eU_mul_fU]; abel

theorem muU_mul_eU : muU * eU = eU * muU := by
  have h3 : nu 1 * eU = eU * nu 3 := by rw [nu_mul_eU]; norm_num
  calc muU * eU = 4 * (fU * eU * eU) + eU * nu 3 := by
        rw [muU, add_mul, h3, mul_assoc (4 : U)]
    _ = 4 * ((fU * eU + hU) * eU) - 4 * (hU * eU) + eU * nu 3 := by noncomm_ring
    _ = 4 * (eU * fU * eU) - 4 * (eU * (hU + 2)) + eU * nu 3 := by
        rw [← eU_mul_fU', hU_mul_eU]
    _ = eU * muU := by
        simp only [muU, nu, hA, map_one, map_ofNat]
        noncomm_ring

theorem four_mul (x : U) : (4 : U) * x = (4 : ℚ) • x := by
  rw [Algebra.smul_def, map_ofNat]

/-- `4 fe = μ - ν₁`. -/
theorem four_fe : fU * eU = (1 / 4 : ℚ) • (muU - nu 1) := by
  rw [muU, add_sub_cancel_right, four_mul, smul_smul]
  norm_num

/-- `4 ef = μ - ν₋₁`. -/
theorem four_ef : eU * fU = (1 / 4 : ℚ) • (muU - nu (-1)) := by
  rw [eU_mul_fU', four_fe]
  have : muU - nu (-1) = (muU - nu 1) + 4 * hU := by
    simp only [nu, hA, map_neg, map_one]
    noncomm_ring
  rw [this, smul_add, four_mul, smul_smul]
  norm_num

theorem hA_mul_fU (a : ℚ) : hA a * fU = fU * hA (a - 2) := by
  rw [hA, add_mul, hU_mul_fU, Algebra.commutes, hA, map_sub, map_ofNat]
  noncomm_ring

theorem nu_mul_fU (a : ℚ) : nu a * fU = fU * nu (a - 2) :=
  ((SemiconjBy.pow_right (hA_mul_fU a).symm 2)).symm

theorem muU_mul_fU : muU * fU = fU * muU := by
  have h3 : nu 1 * fU = fU * nu (-1) := by rw [nu_mul_fU]; norm_num
  calc muU * fU = 4 * (fU * (eU * fU)) + fU * nu (-1) := by
        rw [muU, add_mul, h3, mul_assoc (4 : U), mul_assoc fU]
    _ = 4 * (fU * (fU * eU + hU)) + fU * nu (-1) := by rw [eU_mul_fU']
    _ = fU * muU := by
        simp only [muU, nu, hA, map_one, map_neg]
        noncomm_ring

/-- Every `x ∈ sl₂` is `x₀₀ h + x₀₁ e + x₁₀ f`. -/
theorem sl2_decomp (x : L) : x = x.1 0 0 • hL + x.1 0 1 • eL + x.1 1 0 • fL := by
  have ht : x.1 0 0 + x.1 1 1 = 0 := by
    have := LinearMap.mem_ker.mp x.2
    simpa [Matrix.trace_fin_two] using this
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hL, eL, fL]
  linear_combination ht

/-- `μ = 4c + 1` is central in `U(sl₂)`. -/
theorem commute_muU (u : U) : Commute muU u := by
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ L) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r muU).symm
  | ι x =>
    change Commute muU (UniversalEnvelopingAlgebra.ι ℚ x)
    rw [sl2_decomp x, map_add, map_add, map_smul, map_smul, map_smul]
    exact ((commute_hU_muU.symm.smul_right _).add_right
      (Commute.smul_right (show Commute muU eU from muU_mul_eU) _)).add_right
      (Commute.smul_right (show Commute muU fU from muU_mul_fU) _)
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- The `hᵏ` coefficient of `σ(2)² Φ(x, y)`: `2/(8ᵏ (k+2)!) Σ_{i+j=k/2} xⁱ yʲ` for even `k`,
and `0` for odd `k`. -/
def phiCoeff (x y : U) (k : ℕ) : U :=
  if Even k then (2 / (8 ^ k * (k + 2).factorial) : ℚ) •
    ∑ i ∈ Finset.range (k / 2 + 1), x ^ i * y ^ (k / 2 + 1 - 1 - i) else 0

theorem sub_mul_phiCoeff {x y : U} (h : Commute x y) (k : ℕ) :
    (x - y) * phiCoeff x y k = if Even k then (2 / (8 ^ k * (k + 2).factorial) : ℚ) •
      (x ^ (k / 2 + 1) - y ^ (k / 2 + 1)) else 0 := by
  unfold phiCoeff
  split_ifs
  · rw [mul_smul_comm, ← h.geom_sum₂_mul]
    congr 1
    refine (Commute.sum_right _ _ _ fun i _ => ?_).eq
    exact (((Commute.refl x).sub_left h.symm).pow_right i).mul_right
      ((h.sub_left (Commute.refl y)).pow_right _)
  · rw [mul_zero]

theorem phiCoeff_mul_eU (a : ℚ) (k : ℕ) :
    phiCoeff muU (nu a) k * eU = eU * phiCoeff muU (nu (a + 2)) k := by
  unfold phiCoeff
  split_ifs
  · rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : SemiconjBy eU muU muU := muU_mul_eU.symm
    have h2 : SemiconjBy eU (nu (a + 2)) (nu a) := (nu_mul_eU a).symm
    exact ((h1.pow_right i).mul_right (h2.pow_right _)).eq.symm
  · rw [zero_mul, mul_zero]

theorem commute_hU_phiCoeff (a : ℚ) (k : ℕ) : Commute hU (phiCoeff muU (nu a) k) := by
  unfold phiCoeff
  split_ifs
  · exact (Commute.sum_right _ _ _ fun i _ =>
      (commute_hU_muU.pow_right i).mul_right ((commute_hU_nu a).pow_right _)).smul_right _
  · exact Commute.zero_right _

theorem phiCoeff_zero (x y : U) : phiCoeff x y 0 = 1 := by
  simp [phiCoeff]

/-- The bracket coefficients: `(ef) φₖ(μ, ν₋₁) - (fe) φₖ(μ, ν₁)`. -/
theorem bracket_coeff (k : ℕ) :
    eU * fU * phiCoeff muU (nu (-1)) k - fU * eU * phiCoeff muU (nu 1) k =
      if Even k then (1 / (2 * 8 ^ k * (k + 2).factorial) : ℚ) •
        (nu 1 ^ (k / 2 + 1) - nu (-1) ^ (k / 2 + 1)) else 0 := by
  rw [four_ef, four_fe, smul_mul_assoc, smul_mul_assoc, sub_mul_phiCoeff (commute_muU_nu _),
    sub_mul_phiCoeff (commute_muU_nu _)]
  split_ifs
  · rw [smul_smul, smul_smul, ← smul_sub, sub_sub_sub_cancel_left]
    congr 1
    field_simp
    ring
  · simp

/-- `exp(s h (H + a)) = Σₙ sⁿ hⁿ (H + a)ⁿ / n!`. -/
def expShift (s a : ℚ) : UU := mk fun n => (s ^ n / n.factorial : ℚ) • hA a ^ n

theorem expH_mul_expQ (s a b : ℚ) (hb : b = a * s) :
    expH s * algebraMap ℚ⟦X⟧ UU (expQ b) = expShift s a := by
  subst hb
  ext n
  rw [expShift, coeff_mk, add_const_pow_div, coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  change coeff p.1 (mk _) * coeff p.2 (PowerSeries.map (algebraMap ℚ U) _) = _
  rw [coeff_map, coeff_mk, expQ, coeff_mk, Algebra.algebraMap_eq_smul_one]

/-- `Q = Ψ(H) - Ψ(H+2)` up to the factor `σ(2)⁻²`: `Σₖ hᵏ (ν₁^{k/2+1} - ν₋₁^{k/2+1})/(2·8ᵏ(k+2)!)`
over even `k`. -/
def qSeries : UU := mk fun k => if Even k then (1 / (2 * 8 ^ k * (k + 2).factorial) : ℚ) •
  (nu 1 ^ (k / 2 + 1) - nu (-1) ^ (k / 2 + 1)) else 0

theorem sixteen_mul (x : U) : (16 : U) * x = (16 : ℚ) • x := by
  rw [Algebra.smul_def, map_ofNat]

/-- `h² Q = 16 (K - K⁻¹)(v - v⁻¹)`. -/
theorem X_sq_mul_qSeries :
    X ^ 2 * qSeries = C (16 : U) * ((K - Kinv) * algebraMap ℚ⟦X⟧ UU vDiff) := by
  have e1 : K * algebraMap ℚ⟦X⟧ UU (expQ (1 / 8)) = expShift (1 / 8) 1 :=
    expH_mul_expQ _ _ _ (by norm_num)
  have e2 : K * algebraMap ℚ⟦X⟧ UU (expQ (-1 / 8)) = expShift (1 / 8) (-1) :=
    expH_mul_expQ _ _ _ (by norm_num)
  have e3 : Kinv * algebraMap ℚ⟦X⟧ UU (expQ (1 / 8)) = expShift (-1 / 8) (-1) :=
    expH_mul_expQ _ _ _ (by norm_num)
  have e4 : Kinv * algebraMap ℚ⟦X⟧ UU (expQ (-1 / 8)) = expShift (-1 / 8) 1 :=
    expH_mul_expQ _ _ _ (by norm_num)
  rw [vDiff, map_sub, mul_sub, sub_mul, sub_mul, e1, e2, e3, e4]
  ext n
  rw [coeff_X_pow_mul', coeff_C_mul, sixteen_mul]
  simp only [map_sub, expShift, coeff_mk]
  rcases n with _ | _ | k
  · simp
  · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [if_neg (by norm_num)]
    module
  · rw [if_pos (by omega), qSeries, coeff_mk, show k + 2 - 2 = k by omega]
    simp only [show k + 1 + 1 = k + 2 from rfl]
    rcases Nat.even_or_odd k with hk | hk
    · have hn : ((-1 : ℚ) / 8) ^ (k + 2) = (1 / 8) ^ (k + 2) := by
        rw [neg_div]; exact Even.neg_pow (by simpa [Nat.even_add] using hk) _
      rw [if_pos hk, hn]
      obtain ⟨m, rfl⟩ := hk
      have hm : (m + m) / 2 + 1 = m + 1 := by omega
      rw [hm, nu, nu, ← pow_mul, ← pow_mul, show 2 * (m + 1) = m + m + 2 by ring]
      simp only [div_pow, one_pow]
      module
    · have hn : ((-1 : ℚ) / 8) ^ (k + 2) = -(1 / 8) ^ (k + 2) := by
        rw [neg_div]; exact Odd.neg_pow (by simpa [Nat.odd_add] using hk) _
      rw [if_neg (Nat.not_even_iff_odd.mpr hk), hn]
      module

theorem X_mul_divX {R : Type*} [Semiring R] (p : R⟦X⟧) (hp : coeff 0 p = 0) :
    X * divX p = p := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, hp]
  · rw [coeff_succ_X_mul, divX, coeff_mk]

theorem X_pow_mul_cancel {a b : UU} (n : ℕ) (h : X ^ n * a = X ^ n * b) : a = b := by
  ext m
  have := congrArg (coeff (m + n)) h
  simpa [coeff_X_pow_mul'] using this

theorem coeff_zero_vDiff : coeff 0 vDiff = 0 := by
  simp [vDiff, expQ]

theorem coeff_zero_K_sub_Kinv : coeff 0 (K - Kinv) = 0 := by
  simp [expH]

theorem coeff_zero_divX_vDiff : coeff 0 (divX vDiff) = 1 / 4 := by
  simp only [divX, vDiff, expQ, coeff_mk, map_sub]
  norm_num

/-- `Q = 16 ((v - v⁻¹)/h) ((K - K⁻¹)/h)`. -/
theorem qSeries_eq : qSeries = (C (16 : ℚ) * divX vDiff) • divX (K - Kinv) := by
  apply X_pow_mul_cancel 2
  rw [X_sq_mul_qSeries, Algebra.smul_def, map_mul]
  conv_lhs => rw [← X_mul_divX _ coeff_zero_K_sub_Kinv, ← X_mul_divX _ coeff_zero_vDiff]
  have hX : algebraMap ℚ⟦X⟧ UU X = X := map_X _
  have h16 : algebraMap ℚ⟦X⟧ UU (C (16 : ℚ)) = C (16 : U) := map_C _ _
  rw [map_mul, hX, h16]
  set d := algebraMap ℚ⟦X⟧ UU (divX vDiff)
  set D := divX (K - Kinv)
  have hd : Commute D d := (Algebra.commutes _ D).symm
  have h1 : X * D * (X * d) = X ^ 2 * (D * d) := by
    rw [pow_two, mul_assoc, ← mul_assoc D, (commute_X D).eq]
    simp only [mul_assoc]
  rw [mul_assoc (C (16 : U)) d D, ← hd.eq, h1, (commute_X_pow _ 2).left_comm]

/-- `σ(2)⁻² = (h / (4 (v - v⁻¹)))²`, since `σ(2) = sinh(h/8)/(h/8) = 4 (v - v⁻¹)/h`. -/
def phiScalar : ℚ⟦X⟧ := C (1 / 16 : ℚ) * (divX vDiff)⁻¹ ^ 2

/-- `σ(2)² Φ(x, y) = Σₖ hᵏ φₖ(x, y)`, with `x = μ` and `y = (H - 1)²`. -/
def phiSeries (x y : U) : UU := mk (phiCoeff x y)

/-- `Φ = σ(λ+H) σ(λ-H+2)/σ(2)²`, written through `μ = (λ+1)² = 4c + 1` and `ν₋₁ = (H - 1)²`;
`σ(x) = sinh(hx/16)/(hx/16)`, and `Φ ≡ 1` mod `h`. -/
def Phi : UU := phiScalar • phiSeries muU (nu (-1))

theorem phiScalar_mul : phiScalar * (C (16 : ℚ) * divX vDiff) = (divX vDiff)⁻¹ := by
  have hd : (divX vDiff)⁻¹ * divX vDiff = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_divX_vDiff]; norm_num)
  calc phiScalar * (C (16 : ℚ) * divX vDiff) =
      C (1 / 16 * 16 : ℚ) * (divX vDiff)⁻¹ * ((divX vDiff)⁻¹ * divX vDiff) := by
        rw [phiScalar, map_mul]; ring
    _ = _ := by rw [hd]; norm_num

theorem constantCoeff_phiScalar : constantCoeff phiScalar = 1 := by
  rw [phiScalar, map_mul, map_pow, constantCoeff_inv, constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, coeff_zero_divX_vDiff]
  norm_num

theorem coeff_zero_Phi : coeff 0 Phi = 1 := by
  rw [Phi, Algebra.smul_def, coeff_zero_eq_constantCoeff_apply, map_mul]
  change constantCoeff (PowerSeries.map (algebraMap ℚ U) phiScalar) * _ = 1
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_phiScalar, map_one, one_mul, phiSeries,
    coeff_mk, phiCoeff_zero]

/-- `Φ` is a unit of `𝕌`, so `f = F Φ⁻¹`. -/
theorem isUnit_Phi : IsUnit Phi :=
  isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_Phi]
    exact isUnit_one)

theorem phiSeries_mul_E (a : ℚ) :
    phiSeries muU (nu a) * E = E * phiSeries muU (nu (a + 2)) := by
  ext n
  rw [E, gen, coeff_mul_C, coeff_C_mul, phiSeries, phiSeries, coeff_mk, coeff_mk]
  exact phiCoeff_mul_eU a n

/-- `Φ(H) E = E Φ(H + 2)`. -/
theorem Phi_mul_E : Phi * E = E * (phiScalar • phiSeries muU (nu 1)) := by
  rw [Phi, smul_mul_assoc, phiSeries_mul_E, mul_smul_comm]
  norm_num

/-- `H Φ = Φ H`. -/
theorem H_mul_Phi : H * Phi = Phi * H := by
  have : H * phiSeries muU (nu (-1)) = phiSeries muU (nu (-1)) * H := by
    ext n
    rw [H, gen, coeff_mul_C, coeff_C_mul, phiSeries, coeff_mk]
    exact (commute_hU_phiCoeff _ n).eq
  rw [Phi, mul_smul_comm, smul_mul_assoc, this]

theorem H_mul_Fc : H * Fc = Fc * (H - 2) := by
  simp only [H, Fc, gen, ← map_mul, hU_mul_fU]
  rw [map_mul, map_sub, map_ofNat]

theorem bracket_series :
    C (eU * fU) * phiSeries muU (nu (-1)) - C (fU * eU) * phiSeries muU (nu 1) = qSeries := by
  ext k
  rw [map_sub, coeff_C_mul, coeff_C_mul, phiSeries, phiSeries, coeff_mk, coeff_mk,
    bracket_coeff, qSeries, coeff_mk]

end Deform

open Deform

/-- The deformed lowering element `F = f Φ(H, μ)`, `μ = 4c + 1`; here `Φ = Deform.Phi` is
`σ(λ+H) σ(λ-H+2)/σ(2)²` on `V_λ`, with coefficients in `ℚ[H, μ]` and `Φ ≡ 1` mod `h`. -/
def Fq : UU := Fc * Deform.Phi

/-- `F ≡ f` mod `h`. -/
theorem Fq_sub_mem : Fq - Fc ∈ (𝔥 • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  have h0 : coeff 0 (Phi - 1) = 0 := by
    rw [map_sub, coeff_zero_Phi, coeff_one, if_pos rfl, sub_self]
  have h : Fq - Fc = (X : ℚ⟦X⟧) • (Fc * divX (Phi - 1)) := by
    rw [Algebra.smul_def, show algebraMap ℚ⟦X⟧ UU X = X from map_X _, ← mul_assoc,
      ← (commute_X Fc).eq, mul_assoc, X_mul_divX _ h0,
      mul_sub, mul_one, Fq]
  rw [h]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

/-- `[H, F] = -2F`. -/
theorem H_mul_Fq : H * Fq - Fq * H = -(2 * Fq) := by
  rw [Fq, mul_assoc Fc, ← H_mul_Phi, ← mul_assoc, H_mul_Fc]
  noncomm_ring

/-- `[E, F] = (K - K⁻¹)/(v - v⁻¹)` with the classical `e` and `h`. -/
theorem E_mul_Fq : E * Fq - Fq * E = cartanQuotient := by
  have hEF : E * Fc = C (eU * fU) := by simp only [E, Fc, gen, map_mul]
  have hFE : Fc * E = C (fU * eU) := by simp only [E, Fc, gen, map_mul]
  calc E * Fq - Fq * E = phiScalar • (E * Fc * phiSeries muU (nu (-1)) -
        Fc * E * phiSeries muU (nu 1)) := by
        rw [Fq, mul_assoc Fc, Phi_mul_E, Phi, smul_sub, mul_smul_comm, mul_smul_comm,
          mul_smul_comm, mul_smul_comm, mul_assoc, mul_assoc]
    _ = phiScalar • qSeries := by rw [hEF, hFE, bracket_series]
    _ = cartanQuotient := by rw [qSeries_eq, smul_smul, phiScalar_mul, cartanQuotient]

namespace Deform

theorem mem_pow_smul_top {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] {N : ℕ} {x : M} :
    x ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ M) ↔ ∃ y : M, (X : ℚ⟦X⟧) ^ N • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

variable {A : Type} [Ring A] [Algebra ℚ⟦X⟧ A] (φ ψ : UU →ₐ[ℚ⟦X⟧] A)

theorem mul_mem_pow {N : ℕ} {a x : A} (hx : x ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A)) :
    a * x ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A) := by
  obtain ⟨y, rfl⟩ := mem_pow_smul_top.mp hx
  exact mem_pow_smul_top.mpr ⟨a * y, (mul_smul_comm _ _ _).symm⟩

theorem mem_pow_mul {N : ℕ} {a x : A} (hx : x ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A)) :
    x * a ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A) := by
  obtain ⟨y, rfl⟩ := mem_pow_smul_top.mp hx
  exact mem_pow_smul_top.mpr ⟨y * a, (smul_mul_assoc _ _ _).symm⟩

theorem UU_decomp (N : ℕ) (y : UU) : y = ∑ n ∈ Finset.range N, monomial n (coeff n y) +
    X ^ N * mk fun n => coeff (n + N) y := by
  ext m
  rw [map_add, map_sum, coeff_X_pow_mul']
  simp only [coeff_monomial, coeff_mk, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : m < N
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

/-- If `φ - ψ` maps `E`, `H`, `f` into `hᴺ A`, it maps all of `𝕌` there. -/
theorem sub_mem_of_gen (N : ℕ)
    (hE : φ E - ψ E ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A))
    (hH : φ H - ψ H ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A))
    (hF : φ Fc - ψ Fc ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A)) (y : UU) :
    φ y - ψ y ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A) := by
  set I := (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A)
  have hmul : ∀ a b : UU, φ a - ψ a ∈ I → φ b - ψ b ∈ I → φ (a * b) - ψ (a * b) ∈ I := by
    intro a b ha hb
    rw [map_mul, map_mul, show φ a * φ b - ψ a * ψ b =
      φ a * (φ b - ψ b) + (φ a - ψ a) * ψ b by noncomm_ring]
    exact add_mem (mul_mem_pow hb) (mem_pow_mul ha)
  have hadd : ∀ a b : UU, φ a - ψ a ∈ I → φ b - ψ b ∈ I → φ (a + b) - ψ (a + b) ∈ I := by
    intro a b ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  have halg : ∀ r : ℚ, φ (C (algebraMap ℚ U r)) - ψ (C (algebraMap ℚ U r)) ∈ I := by
    intro r
    rw [← map_C (algebraMap ℚ U) r]
    change φ (algebraMap ℚ⟦X⟧ UU (C r)) - ψ (algebraMap ℚ⟦X⟧ UU (C r)) ∈ I
    rw [AlgHom.commutes, AlgHom.commutes, sub_self]
    exact zero_mem _
  have hι : ∀ x : L, φ (C (UniversalEnvelopingAlgebra.ι ℚ x)) -
      ψ (C (UniversalEnvelopingAlgebra.ι ℚ x)) ∈ I := by
    intro x
    have hx : C (UniversalEnvelopingAlgebra.ι ℚ x) = C (algebraMap ℚ U (x.1 0 0)) * H +
        C (algebraMap ℚ U (x.1 0 1)) * E + C (algebraMap ℚ U (x.1 1 0)) * Fc := by
      conv_lhs => rw [sl2_decomp x]
      simp only [map_add, map_smul, Algebra.smul_def, map_mul]
      rfl
    rw [hx]
    refine hadd _ _ (hadd _ _ ?_ ?_) ?_
    · exact hmul _ _ (halg _) hH
    · exact hmul _ _ (halg _) hE
    · exact hmul _ _ (halg _) hF
  have hC : ∀ u : U, φ (C u) - ψ (C u) ∈ I := by
    intro u
    have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ L) :=
      RingCon.mkₐ_surjective _
    obtain ⟨t, rfl⟩ := hs u
    induction t using TensorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact halg r
    | ι x => exact hι x
    | mul a b ha hb => rw [map_mul, map_mul]; exact hmul _ _ ha hb
    | add a b ha hb => rw [map_add, map_add]; exact hadd _ _ ha hb
  have hsm : ∀ (p : ℚ⟦X⟧) (z : UU), φ z - ψ z ∈ I → φ (p • z) - ψ (p • z) ∈ I := by
    intro p z hz
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hz
  rw [UU_decomp N y]
  refine hadd _ _ ?_ ?_
  · rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun n _ => ?_
    have : monomial n (coeff n y) = (X : ℚ⟦X⟧) ^ n • C (coeff n y) := by
      rw [Algebra.smul_def, map_pow, show algebraMap ℚ⟦X⟧ UU X = X from map_X _, X_pow_eq,
        ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]
    rw [this]
    exact hsm _ _ (hC _)
  · rw [show (X : UU) ^ N = algebraMap ℚ⟦X⟧ UU ((X : ℚ⟦X⟧) ^ N) by
      rw [map_pow, show algebraMap ℚ⟦X⟧ UU X = X from map_X _], ← Algebra.smul_def,
      map_smul, map_smul, ← smul_sub]
    exact mem_pow_smul_top.mpr ⟨_, rfl⟩

/-- If `φ, ψ` agree on `E`, `F`, `H`, then `φ - ψ` maps `𝕌` into `hᴺ A` for every `N`. -/
theorem sub_mem_all (hE : φ E = ψ E) (hF : φ Fq = ψ Fq) (hH : φ H = ψ H) (N : ℕ) (y : UU) :
    φ y - ψ y ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A) := by
  induction N generalizing y with
  | zero => simp
  | succ N ih =>
    refine sub_mem_of_gen φ ψ (N + 1) (by rw [hE, sub_self]; exact zero_mem _)
      (by rw [hH, sub_self]; exact zero_mem _) ?_ y
    obtain ⟨w, hw⟩ := (mem_pow_smul_top (N := 1)).mp (by simpa using Fq_sub_mem)
    obtain ⟨z, hz⟩ := mem_pow_smul_top.mp (ih w)
    have hFc : Fc = Fq - (X : ℚ⟦X⟧) ^ 1 • w := by rw [hw]; abel
    refine mem_pow_smul_top.mpr ⟨-z, ?_⟩
    rw [hFc, map_sub, map_sub, map_smul, map_smul, hF, sub_sub_sub_cancel_left, ← smul_sub,
      ← neg_sub, ← hz, smul_neg, smul_neg, smul_smul, ← pow_add, add_comm]

end Deform

/-- `E`, `F`, `H` generate `𝕌` topologically: `ℚ⟦h⟧`-algebra maps into an h-adically separated
algebra agreeing on them are equal. -/
theorem algHom_ext {A : Type} [Ring A] [Algebra ℚ⟦X⟧ A] [IsHausdorff 𝔥 A]
    (φ ψ : UU →ₐ[ℚ⟦X⟧] A) (hE : φ E = ψ E) (hF : φ Fq = ψ Fq) (hH : φ H = ψ H) : φ = ψ := by
  ext y
  exact sub_eq_zero.mp (IsHausdorff.haus' (I := 𝔥) _ fun n =>
    SModEq.zero.mpr (Deform.sub_mem_all φ ψ hE hF hH n y))

end UhSl2
