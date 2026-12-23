import Canon.Models.QuantumSl2.SmallWitness

open TensorProduct

namespace UqSl2

namespace SmallGroupLike

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ}

section Shift

variable {ι M : Type*} [AddCommGroup M] [Module k M]

/-- Coordinates of `D x` when `D` maps basis vectors to multiples of basis vectors. -/
theorem repr_shift (b : Module.Basis ι k M) (D : M →ₗ[k] M) (d : ι → k) (s : ι → ι)
    (hs : Function.Injective s) (hD : ∀ i, D (b i) = d i • b (s i)) (x : M) (i : ι) :
    b.repr (D x) (s i) = d i * b.repr x i := by
  have h : b.coord (s i) ∘ₗ D = d i • b.coord i := by
    refine b.ext fun j => ?_
    simp only [LinearMap.comp_apply, hD, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, LinearMap.smul_apply, smul_eq_mul]
    classical
    by_cases h1 : j = i
    · subst h1; simp
    · simp [h1, hs.ne h1]
  simpa using LinearMap.congr_fun h x

end Shift

variable [IsSmallRoot q ℓ]

/-- `E` in `u_q(sl₂)`. -/
local notation "𝐞" => toSmall q ℓ (gen Gen.E)
/-- `F` in `u_q(sl₂)`. -/
local notation "𝐟" => toSmall q ℓ (gen Gen.F)
/-- `K` in `u_q(sl₂)`. -/
local notation "𝐤" => toSmall q ℓ (gen Gen.K)
/-- `K⁻¹` in `u_q(sl₂)`. -/
local notation "𝐤ᵢ" => toSmall q ℓ (gen Gen.Kinv)

/-- `q² ≠ 0`. -/
theorem qp_ne_zero : qp q ≠ 0 := Units.ne_zero _

/-- `q⁻² q² = 1`. -/
theorem qm_mul_qp : qm q * qp q = 1 := by
  rw [SmallBasis.qm_eq_inv, inv_mul_cancel₀ qp_ne_zero]

/-- `q^{2(n mod ℓ)} = q^{2n}`. -/
theorem qp_pow_mod (n : ℕ) : qp q ^ (n % ℓ) = qp q ^ n := by
  calc qp q ^ (n % ℓ) = qp q ^ (n % ℓ) * (qp q ^ ℓ) ^ (n / ℓ) := by
        rw [SmallBasis.qp_pow_ell (q := q) (ℓ := ℓ), one_pow, mul_one]
    _ = qp q ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- `q²` is a primitive `ℓ`-th root of unity. -/
theorem isPrimitiveRoot_qp : IsPrimitiveRoot (qp q) ℓ := by
  have h := IsSmallRoot.isPrimitiveRoot (q := q) (ℓ := ℓ)
  simpa [qp, Units.val_pow_eq_pow_val] using h

variable (q ℓ) in
/-- `F^a K^b E^c ↦ δ_{a0} δ_{c0} q^{2b}`. -/
noncomputable def phi : SmallU q ℓ →ₗ[k] k :=
  (smallPbwBasis q ℓ).constr k fun σ =>
    if (σ.1 : ℕ) = 0 ∧ (σ.2.2 : ℕ) = 0 then qp q ^ σ.2.1.val else 0

/-- `φ(F^a K^b E^c) = δ_{a0} δ_{c0} q^{2b}`. -/
theorem phi_smallPbw (σ : Fin ℓ × ZMod ℓ × Fin ℓ) : phi q ℓ (smallPbw q ℓ σ) =
    if (σ.1 : ℕ) = 0 ∧ (σ.2.2 : ℕ) = 0 then qp q ^ σ.2.1.val else 0 := by
  rw [show smallPbw q ℓ σ = smallPbwBasis q ℓ σ by rw [smallPbwBasis_eq], phi,
    Module.Basis.constr_basis]

/-- `φ(F y) = 0`. -/
theorem phi_F_mul (y : SmallU q ℓ) : phi q ℓ (𝐟 * y) = 0 := by
  have h : phi q ℓ ∘ₗ LinearMap.mulLeft k 𝐟 = 0 := by
    refine (smallPbwBasis q ℓ).ext fun σ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, smallPbwBasis_eq,
      F_mul_smallPbw, LinearMap.zero_apply]
    split_ifs <;> simp [phi_smallPbw]
  simpa using LinearMap.congr_fun h y

/-- `φ(y E) = 0`. -/
theorem phi_mul_E (y : SmallU q ℓ) : phi q ℓ (y * 𝐞) = 0 := by
  have h : phi q ℓ ∘ₗ LinearMap.mulRight k 𝐞 = 0 := by
    refine (smallPbwBasis q ℓ).ext fun σ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, smallPbwBasis_eq,
      smallPbw_mul_E, LinearMap.zero_apply]
    split_ifs <;> simp [phi_smallPbw]
  simpa using LinearMap.congr_fun h y

/-- `q^{2 (b+1)} = q² q^{2b}` for `b : ZMod ℓ`. -/
theorem qp_pow_val_succ (b : ZMod ℓ) : qp q ^ (b + 1).val = qp q * qp q ^ b.val := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  rcases Nat.lt_or_ge 1 ℓ with h | h
  · have : Fact (1 < ℓ) := ⟨h⟩
    rw [ZMod.val_add, ZMod.val_one, qp_pow_mod, pow_succ, mul_comm]
  · have h1 : ℓ = 1 := by have := IsSmallRoot.pos (q := q) (ℓ := ℓ); omega
    subst h1
    have h2 : qp q = 1 := by simpa using SmallBasis.qp_pow_ell (q := q) (ℓ := 1)
    simp [h2]

/-- `φ(K y) = q² φ(y)`. -/
theorem phi_K_mul (y : SmallU q ℓ) : phi q ℓ (𝐤 * y) = qp q * phi q ℓ y := by
  have h : phi q ℓ ∘ₗ LinearMap.mulLeft k 𝐤 = qp q • phi q ℓ := by
    refine (smallPbwBasis q ℓ).ext fun σ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, smallPbwBasis_eq,
      K_mul_smallPbw, LinearMap.smul_apply, map_smul, phi_smallPbw, smul_eq_mul]
    split_ifs with h1
    · rw [h1.1, pow_zero, one_mul, qp_pow_val_succ]
    · simp
  simpa using LinearMap.congr_fun h y

/-- `φ(y K) = q² φ(y)`. -/
theorem phi_mul_K (y : SmallU q ℓ) : phi q ℓ (y * 𝐤) = qp q * phi q ℓ y := by
  have h : phi q ℓ ∘ₗ LinearMap.mulRight k 𝐤 = qp q • phi q ℓ := by
    refine (smallPbwBasis q ℓ).ext fun σ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, smallPbwBasis_eq,
      smallPbw_mul_K, LinearMap.smul_apply, map_smul, phi_smallPbw, smul_eq_mul]
    split_ifs with h1
    · rw [h1.2, pow_zero, one_mul, qp_pow_val_succ]
    · simp
  simpa using LinearMap.congr_fun h y

/-- `φ(K⁻¹ y) = q⁻² φ(y)`. -/
theorem phi_Kinv_mul (y : SmallU q ℓ) : phi q ℓ (𝐤ᵢ * y) = qm q * phi q ℓ y := by
  have h := phi_K_mul (q := q) (ℓ := ℓ) (𝐤ᵢ * y)
  rw [← mul_assoc, SmallR.K_mul_Kinv', one_mul] at h
  rw [h, ← mul_assoc, qm_mul_qp, one_mul]

variable (q ℓ) in
/-- `y ⊗ z ↦ φ(y) z`. -/
noncomputable def lphi : SmallU q ℓ ⊗[k] SmallU q ℓ →ₗ[k] SmallU q ℓ :=
  TensorProduct.lid k (SmallU q ℓ) ∘ₗ LinearMap.rTensor _ (phi q ℓ)

variable (q ℓ) in
/-- `y ⊗ z ↦ φ(z) y`. -/
noncomputable def rphi : SmallU q ℓ ⊗[k] SmallU q ℓ →ₗ[k] SmallU q ℓ :=
  TensorProduct.rid k (SmallU q ℓ) ∘ₗ LinearMap.lTensor _ (phi q ℓ)

/-- `(φ ⊗ id)(y ⊗ z) = φ(y) z`. -/
@[simp] theorem lphi_tmul (y z : SmallU q ℓ) : lphi q ℓ (y ⊗ₜ z) = phi q ℓ y • z := by
  simp [lphi]

/-- `(id ⊗ φ)(y ⊗ z) = φ(z) y`. -/
@[simp] theorem rphi_tmul (y z : SmallU q ℓ) : rphi q ℓ (y ⊗ₜ z) = phi q ℓ z • y := by
  simp [rphi]

/-- `(φ ⊗ id)(Δ(F) Y) = q⁻² F (φ ⊗ id)(Y)`. -/
theorem lphi_comulF_mul (Y : SmallU q ℓ ⊗[k] SmallU q ℓ) :
    lphi q ℓ (Coalgebra.comul (R := k) 𝐟 * Y) = qm q • (𝐟 * lphi q ℓ Y) := by
  rw [SmallR.comul_F]
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    simp [add_mul, Algebra.TensorProduct.tmul_mul_tmul, phi_F_mul, phi_Kinv_mul, smul_smul]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add]

/-- `(φ ⊗ id)(Y Δ(E)) = (φ ⊗ id)(Y) E`. -/
theorem lphi_mul_comulE (Y : SmallU q ℓ ⊗[k] SmallU q ℓ) :
    lphi q ℓ (Y * Coalgebra.comul (R := k) 𝐞) = lphi q ℓ Y * 𝐞 := by
  rw [SmallR.comul_E]
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul, phi_mul_E]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- `(id ⊗ φ)(Δ(F) Y) = F (id ⊗ φ)(Y)`. -/
theorem rphi_comulF_mul (Y : SmallU q ℓ ⊗[k] SmallU q ℓ) :
    rphi q ℓ (Coalgebra.comul (R := k) 𝐟 * Y) = 𝐟 * rphi q ℓ Y := by
  rw [SmallR.comul_F]
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp [add_mul, Algebra.TensorProduct.tmul_mul_tmul, phi_F_mul]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- `(id ⊗ φ)(Y Δ(E)) = q² (id ⊗ φ)(Y) E`. -/
theorem rphi_mul_comulE (Y : SmallU q ℓ ⊗[k] SmallU q ℓ) :
    rphi q ℓ (Y * Coalgebra.comul (R := k) 𝐞) = qp q • (rphi q ℓ Y * 𝐞) := by
  rw [SmallR.comul_E]
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul, phi_mul_E, phi_mul_K, smul_smul]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, smul_add]

/-- `(φ ⊗ id) Δ` scales `F^a K^n E^c` by `q^{-2a} φ(K^n)`. -/
theorem lphi_comul_mono (a n c : ℕ) :
    lphi q ℓ (Coalgebra.comul (R := k) (𝐟 ^ a * (𝐤 ^ n * 𝐞 ^ c))) =
      (qm q ^ a * phi q ℓ (𝐤 ^ n)) • (𝐟 ^ a * (𝐤 ^ n * 𝐞 ^ c)) := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    induction c with
    | zero => rw [pow_zero, mul_one, SmallDrinfeld.comul_small_K_pow, lphi_tmul]
    | succ c ih =>
      rw [pow_succ, ← mul_assoc, Bialgebra.comul_mul, lphi_mul_comulE, ih, smul_mul_assoc]
  | succ a ih =>
    rw [pow_succ', mul_assoc, Bialgebra.comul_mul, lphi_comulF_mul, ih, mul_smul_comm, smul_smul,
      pow_succ]
    ring_nf

/-- `(id ⊗ φ) Δ` scales `F^a K^n E^c` by `q^{2c} φ(K^n)`. -/
theorem rphi_comul_mono (a n c : ℕ) :
    rphi q ℓ (Coalgebra.comul (R := k) (𝐟 ^ a * (𝐤 ^ n * 𝐞 ^ c))) =
      (qp q ^ c * phi q ℓ (𝐤 ^ n)) • (𝐟 ^ a * (𝐤 ^ n * 𝐞 ^ c)) := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    induction c with
    | zero => rw [pow_zero, mul_one, SmallDrinfeld.comul_small_K_pow, rphi_tmul, pow_zero, one_mul]
    | succ c ih =>
      rw [pow_succ, ← mul_assoc, Bialgebra.comul_mul, rphi_mul_comulE, ih, smul_mul_assoc,
        smul_smul, pow_succ]
      ring_nf
  | succ a ih =>
    rw [pow_succ', mul_assoc, Bialgebra.comul_mul, rphi_comulF_mul, ih, mul_smul_comm]

omit [IsSmallRoot q ℓ] in
/-- The basis vector `(a, b, c)` is `F^a (K^b E^c)`. -/
theorem smallPbw_eq_mono (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    smallPbw q ℓ σ = 𝐟 ^ (σ.1 : ℕ) * (𝐤 ^ σ.2.1.val * 𝐞 ^ (σ.2.2 : ℕ)) := by
  simp [smallPbw, map_mul, map_pow, mul_assoc]

/-- `φ(K^b) = q^{2b}`. -/
theorem phi_K_pow_val (b : ZMod ℓ) : phi q ℓ (𝐤 ^ b.val) = qp q ^ b.val := by
  have h := phi_smallPbw (q := q) (ℓ := ℓ) (⟨0, IsSmallRoot.pos q⟩, b, ⟨0, IsSmallRoot.pos q⟩)
  simpa [smallPbw] using h

/-- `(φ ⊗ id) Δ` scales the basis vector `(a, b, c)` by `q^{-2a} q^{2b}`. -/
theorem lphi_comul_smallPbw (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    lphi q ℓ (Coalgebra.comul (R := k) (smallPbw q ℓ σ)) =
      (qm q ^ (σ.1 : ℕ) * qp q ^ σ.2.1.val) • smallPbw q ℓ σ := by
  rw [smallPbw_eq_mono, lphi_comul_mono, phi_K_pow_val]

/-- `(id ⊗ φ) Δ` scales the basis vector `(a, b, c)` by `q^{2c} q^{2b}`. -/
theorem rphi_comul_smallPbw (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    rphi q ℓ (Coalgebra.comul (R := k) (smallPbw q ℓ σ)) =
      (qp q ^ (σ.2.2 : ℕ) * qp q ^ σ.2.1.val) • smallPbw q ℓ σ := by
  rw [smallPbw_eq_mono, rphi_comul_mono, phi_K_pow_val]

/-- The shift `(a, b, c) ↦ (a, b + 1, c)`. -/
def shiftK (σ : Fin ℓ × ZMod ℓ × Fin ℓ) : Fin ℓ × ZMod ℓ × Fin ℓ := (σ.1, σ.2.1 + 1, σ.2.2)

/-- The shift `(a, b, c) ↦ (a, b + 1, c)` is injective. -/
theorem shiftK_injective : Function.Injective (shiftK (ℓ := ℓ)) := by
  intro σ τ h
  simp only [shiftK, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- A central group-like element of `u_q(sl₂)` with `ε(c) = 1` is `1`, for odd `ℓ ≥ 2`. -/
theorem eq_one_of_commute_of_comul (hodd : Odd ℓ) (hℓ : 2 ≤ ℓ) (c : SmallU q ℓ)
    (hc : ∀ x, Commute c x) (hΔ : Coalgebra.comul (R := k) c = c ⊗ₜ c)
    (hε : Coalgebra.counit (R := k) c = 1) : c = 1 := by
  set B := smallPbwBasis q ℓ
  have hBσ : ∀ σ, B σ = smallPbw q ℓ σ := fun σ => by rw [smallPbwBasis_eq]
  have hL := repr_shift B (lphi q ℓ ∘ₗ Coalgebra.comul)
    (fun σ => qm q ^ (σ.1 : ℕ) * qp q ^ σ.2.1.val) id Function.injective_id
    (fun σ => by simp [hBσ, lphi_comul_smallPbw]) c
  have hR := repr_shift B (rphi q ℓ ∘ₗ Coalgebra.comul)
    (fun σ => qp q ^ (σ.2.2 : ℕ) * qp q ^ σ.2.1.val) id Function.injective_id
    (fun σ => by simp [hBσ, rphi_comul_smallPbw]) c
  have hKl := repr_shift B (LinearMap.mulLeft k 𝐤) (fun σ => qm q ^ (σ.1 : ℕ)) shiftK
    shiftK_injective (fun σ => by simp [hBσ, K_mul_smallPbw, shiftK]) c
  have hKr := repr_shift B (LinearMap.mulRight k 𝐤) (fun σ => qm q ^ (σ.2.2 : ℕ)) shiftK
    shiftK_injective (fun σ => by simp [hBσ, smallPbw_mul_K, shiftK]) c
  simp only [LinearMap.comp_apply, hΔ, lphi_tmul, rphi_tmul, map_smul, id,
    Finsupp.smul_apply, smul_eq_mul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    (hc 𝐤).eq] at hL hR hKl hKr
  have hqm : ∀ n : ℕ, qm q ^ n * qp q ^ n = 1 := fun n => by rw [← mul_pow, qm_mul_qp, one_pow]
  have hprim := isPrimitiveRoot_qp (q := q) (ℓ := ℓ)
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  have hcop : Nat.Coprime ℓ 2 := Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).2
    (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hodd))
  have key : ∀ σ, B.repr c σ ≠ 0 → (σ.1 : ℕ) = 0 ∧ (σ.2.2 : ℕ) = 0 ∧
      phi q ℓ c = qp q ^ σ.2.1.val := by
    intro σ hσ
    have e1 := mul_right_cancel₀ hσ (hL σ)
    have e2 := mul_right_cancel₀ hσ (hR σ)
    have e3 := mul_right_cancel₀ hσ ((hKl σ).symm.trans (hKr σ))
    have e4 : qm q ^ (σ.1 : ℕ) = qp q ^ (σ.2.2 : ℕ) :=
      mul_right_cancel₀ (pow_ne_zero _ qp_ne_zero) (e1.symm.trans e2)
    have hc0 : (σ.2.2 : ℕ) = 0 := by
      have h2 : qp q ^ (2 * (σ.2.2 : ℕ)) = 1 := by
        rw [two_mul, pow_add]
        nth_rewrite 1 [← e4]
        rw [e3, hqm]
      have := (hprim.pow_eq_one_iff_dvd _).1 h2
      exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left this) σ.2.2.isLt
    have ha0 : (σ.1 : ℕ) = 0 := by
      have h2 : qp q ^ (σ.1 : ℕ) = 1 := by
        have h3 : qm q ^ (σ.1 : ℕ) = 1 := by rw [e3, hc0, pow_zero]
        rw [← hqm (σ.1 : ℕ), h3, one_mul]
      exact Nat.eq_zero_of_dvd_of_lt ((hprim.pow_eq_one_iff_dvd _).1 h2) σ.1.isLt
    refine ⟨ha0, hc0, ?_⟩
    rw [e1, ha0, pow_zero, one_mul]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hε
  obtain ⟨σ0, hσ0⟩ : ∃ σ, B.repr c σ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (B.repr.injective (by ext σ; simp [h σ]))
  obtain ⟨ha, hcc, hb⟩ := key σ0 hσ0
  have huniq : ∀ σ, B.repr c σ ≠ 0 → σ = σ0 := by
    intro σ hσ
    obtain ⟨ha', hcc', hb'⟩ := key σ hσ
    have hv : σ.2.1.val = σ0.2.1.val :=
      hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hb'.symm.trans hb)
    exact Prod.ext (Fin.ext (ha'.trans ha.symm))
      (Prod.ext (ZMod.val_injective _ hv) (Fin.ext (hcc'.trans hcc.symm)))
  have hcσ : c = B.repr c σ0 • B σ0 := by
    conv_lhs => rw [← B.sum_repr c]
    refine Finset.sum_eq_single σ0 (fun σ _ hσ => ?_) (by simp)
    by_contra h
    exact hσ (huniq σ (left_ne_zero_of_smul h))
  have hB0 : B σ0 = 𝐤 ^ σ0.2.1.val := by
    rw [hBσ, smallPbw_eq_mono, ha, hcc, pow_zero, pow_zero, one_mul, mul_one]
  have hεK : ∀ n : ℕ, Coalgebra.counit (R := k) (𝐤 ^ n) = 1 := fun n => by
    rw [← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply,
      Small.counit_toSmall_gen]
    simp [counitGen]
  have hr : B.repr c σ0 = 1 := by
    have := hε
    rw [hcσ, map_smul, hB0, hεK, smul_eq_mul, mul_one] at this
    exact this
  rw [hr, one_smul, hB0] at hcσ
  have hE := (hc 𝐞).eq
  rw [hcσ] at hE
  have hK0 : 𝐤 ^ σ0.2.1.val =
      smallPbw q ℓ (⟨0, IsSmallRoot.pos q⟩, σ0.2.1, ⟨0, IsSmallRoot.pos q⟩) := by
    simp [smallPbw]
  rw [hK0, E_mul_smallPbw_zero, smallPbw_mul_E] at hE
  rw [dif_pos (by simpa using (by omega : 1 < ℓ))] at hE
  dsimp only at hE
  rw [← hBσ] at hE
  have h3 := congrArg (fun x => B.repr x (⟨0, IsSmallRoot.pos q⟩, σ0.2.1, ⟨0 + 1, by omega⟩)) hE
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h3
  have hq1 : qm q ^ σ0.2.1.val = 1 := h3.symm
  have hv0 : σ0.2.1.val = 0 := by
    have h2 : qp q ^ σ0.2.1.val = 1 := by rw [← hqm σ0.2.1.val, hq1, one_mul]
    exact Nat.eq_zero_of_dvd_of_lt ((hprim.pow_eq_one_iff_dvd _).1 h2) (ZMod.val_lt _)
  rw [hcσ, hv0, pow_zero]

end SmallGroupLike

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

/-- `Δ(K⁻¹) = K⁻¹ ⊗ K⁻¹` in `u_q(sl₂)`. -/
theorem comul_Kinv : Coalgebra.comul (R := k) (toSmall q ℓ (gen .Kinv)) =
    toSmall q ℓ (gen .Kinv) ⊗ₜ[k] toSmall q ℓ (gen .Kinv) := by
  rw [Small.comul_toSmall_gen]; simp [comulGen]

/-- `S` is onto: `x = S(S(K⁻¹ x K))`. -/
theorem antipode_antipode_Kinv_mul_K (x : SmallU q ℓ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k
      (toSmall q ℓ (gen .Kinv) * x * toSmall q ℓ (gen .K))) = x := by
  rw [SmallDrinfeld.antipode_antipode_small]
  simp only [← mul_assoc, SmallR.K_mul_Kinv', one_mul]
  rw [mul_assoc, SmallR.K_mul_Kinv', mul_one]

/-- `S(v)` is central, since `v` is central and `S` is an onto anti-homomorphism. -/
theorem antipode_ribbonV_commute (x : SmallU q ℓ) :
    Commute (HopfAlgebra.antipode k (ribbonV q ℓ)) x := by
  rw [← antipode_antipode_Kinv_mul_K x]
  set y := HopfAlgebra.antipode k (toSmall q ℓ (gen .Kinv) * x * toSmall q ℓ (gen .K))
  show _ = _
  rw [← HopfAlgebra.antipode_mul_antidistrib, ← HopfAlgebra.antipode_mul_antidistrib,
    (ribbonV_commute y).eq]

end UqSl2
