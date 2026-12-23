import Canon.NumberTheory.ModularForms.GaloisRepresentation.Attached

open CongruenceSubgroup UpperHalfPlane Polynomial NumberField

noncomputable section

namespace GaloisRepresentation

/-- Every prime number has a prime of `𝓞 ℚ̄` above it. -/
theorem exists_prime_over_of_prime (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  have hle : Ideal.comap (algebraMap ℤ (𝓞 (AlgebraicClosure ℚ))) ⊥ ≤ Ideal.span {(p : ℤ)} := by
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_bot] at hz
    have h0 : z = 0 := by
      apply (algebraMap ℤ (AlgebraicClosure ℚ)).injective_int
      rw [map_zero, IsScalarTower.algebraMap_apply ℤ (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ),
        hz, map_zero]
    simp [h0]
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(p : ℤ)})
    (⊥ : Ideal (𝓞 (AlgebraicClosure ℚ))) hle
  exact ⟨Q, hQ, hQp⟩

/-- A representative of the conjugacy class of `1` is `1`. -/
theorem exists_rep_choose_eq_one {α : Type*} [Group α] {c : ConjClasses α}
    (hc : c = ConjClasses.mk 1) : c.exists_rep.choose = 1 := by
  subst hc
  exact isConj_one_right.1 (ConjClasses.mk_eq_mk_iff_isConj.1
    (ConjClasses.mk (1 : α)).exists_rep.choose_spec.symm)

/-- The trivial representation of degree `n` has Frobenius trace `n` at every `ℓ`. -/
theorem neg_coeff_frobeniusCharpoly_one {K : Type*} [Field K] [TopologicalSpace K] {n : ℕ}
    (ℓ : ℕ) : -((1 : GaloisRepresentation K n).frobeniusCharpoly ℓ).coeff 1 = n := by
  have hc : (1 : GaloisRepresentation K n).frobeniusClass ℓ = ConjClasses.mk 1 := by
    rw [frobeniusClass]
    split_ifs
    · rfl
    · exact ConjClasses.one_eq_mk_one
  rw [frobeniusCharpoly, exists_rep_choose_eq_one hc]
  simp

/-- The determinant `GL_n(K) → Kˣ` is continuous. -/
theorem continuous_glDet {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {n : ℕ} : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin n) K → Kˣ) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩

/-- The trivial two-dimensional representation is attached to `f` at `p` if and only if
`a_ℓ(f) = 2` for every prime `ℓ ∤ Np` (its Frobenius traces are all `2`). -/
theorem one_isAttachedTo_iff {K : Type*} [Field K] [TopologicalSpace K] {N : ℕ+} {k : ℤ}
    (f : ModularForm (Gamma1 N) k) (p : ℕ) [Fact p.Prime] (j : AlgebraicClosure ℚ →+* ℂ)
    (ι : AlgebraicClosure ℚ →+* K) :
    (1 : GaloisRepresentation K 2).IsAttachedTo f p j ι ↔
      ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ (N : ℕ) * p → (qExpansion 1 f).coeff ℓ = 2 := by
  have htr : ∀ ℓ : ℕ, -((1 : GaloisRepresentation K 2).frobeniusCharpoly ℓ).coeff 1 = 2 :=
    fun ℓ => by rw [neg_coeff_frobeniusCharpoly_one]; norm_num
  have hx : ∀ x : AlgebraicClosure ℚ, (2 : K) = ι x ↔ x = 2 := fun x => by
    rw [← map_ofNat ι 2, eq_comm]
    exact ι.injective.eq_iff
  refine ⟨fun h ℓ hℓ hℓN => ?_, fun h => ⟨fun ℓ hℓ _ => ?_, fun ℓ hℓ hℓN => ⟨2, ?_, ?_⟩⟩⟩
  · obtain ⟨x, hjx, htx⟩ := h.2 ℓ hℓ hℓN
    rw [htr, hx] at htx
    rw [← hjx, htx, map_ofNat]
  · obtain ⟨P, hP, hPℓ⟩ := exists_prime_over_of_prime ℓ hℓ
    exact ⟨hℓ, P, hP, hPℓ, fun _ _ => rfl⟩
  · rw [map_ofNat, h ℓ hℓ hℓN]
  · rw [htr, map_ofNat]

/-- The trivial representation `G → GL₂(ℂ)` is not attached at `p = 2` to the zero form
of level `1` and weight `12` (`a₃(0) = 0 ≠ 2 = tr 1(Frob₃)`). -/
theorem one_not_isAttachedTo_zero (j ι : AlgebraicClosure ℚ →+* ℂ) :
    ¬ (1 : GaloisRepresentation ℂ 2).IsAttachedTo (N := 1) (k := 12) 0 2 j ι := by
  rw [one_isAttachedTo_iff]
  intro h
  have h3 := h 3 Nat.prime_three (by norm_num [PNat.one_coe])
  rw [FunLike.coe_zero, qExpansion_zero, map_zero] at h3
  norm_num at h3

/-- In degree one any two Galois representations are twists of each other, by the character
`σ ↦ det ρ(σ) · det ρ'(σ)⁻¹`. -/
theorem isTwistOf_of_degree_one {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (ρ ρ' : GaloisRepresentation K 1) : ρ.IsTwistOf ρ' := by
  let d : ContinuousMonoidHom (GL (Fin 1) K) Kˣ := ⟨Matrix.GeneralLinearGroup.det, continuous_glDet⟩
  refine ⟨d.comp ρ * (d.comp ρ')⁻¹, 1, fun σ => ?_⟩
  have hu : ((ρ' σ : Matrix (Fin 1) (Fin 1) K) 0 0) ≠ 0 := by
    have h := (Matrix.GeneralLinearGroup.det (ρ' σ)).ne_zero
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique] at h
  have hχ : (((d.comp ρ * (d.comp ρ')⁻¹) σ : Kˣ) : K) =
      (ρ σ : Matrix (Fin 1) (Fin 1) K) 0 0 * ((ρ' σ : Matrix (Fin 1) (Fin 1) K) 0 0)⁻¹ := by
    change ((Matrix.GeneralLinearGroup.det (ρ σ) * (Matrix.GeneralLinearGroup.det (ρ' σ))⁻¹ :
      Kˣ) : K) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique, Matrix.det_unique]
    rfl
  ext a b
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  simp only [inv_one, Units.val_one, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul, hχ]
  field_simp

/-- Twisting is symmetric: if `ρ ≅ ρ' ⊗ χ` then `ρ' ≅ ρ ⊗ χ⁻¹`. -/
theorem IsTwistOf.symm {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}
    {ρ ρ' : GaloisRepresentation K n} (h : ρ.IsTwistOf ρ') : ρ'.IsTwistOf ρ := by
  obtain ⟨χ, g, hg⟩ := h
  refine ⟨χ⁻¹, g⁻¹, fun σ => ?_⟩
  change _ = _ * (((χ σ)⁻¹ : Kˣ) : K) • _ * _
  rw [hg σ, inv_inv, Units.val_inv_eq_inv_val]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc, Units.inv_mul, mul_one,
    Units.inv_mul_cancel_left, inv_mul_cancel₀ (χ σ).ne_zero, one_smul]

/-- Twisting is transitive: `(ρ' ⊗ ψ) ⊗ χ ≅ ρ' ⊗ χψ`. -/
theorem IsTwistOf.trans {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}
    {ρ₁ ρ₂ ρ₃ : GaloisRepresentation K n} (h₁ : ρ₁.IsTwistOf ρ₂) (h₂ : ρ₂.IsTwistOf ρ₃) :
    ρ₁.IsTwistOf ρ₃ := by
  obtain ⟨χ, g, hg⟩ := h₁
  obtain ⟨ψ, h, hh⟩ := h₂
  refine ⟨χ * ψ, g * h, fun σ => ?_⟩
  rw [hg σ, hh σ, ContinuousMonoidHom.mul_apply, mul_inv_rev, Units.val_mul, Units.val_mul,
    Units.val_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc]

/-- A representation attached to a newform of weight `k ≥ 2` is a twist of a classical eigenform
representation (by the trivial character). -/
theorem isTwistOfClassicalEigenform_of_isAttachedTo {K : Type*} [Field K] [TopologicalSpace K]
    {N : ℕ+} {k : ℤ} {f : ModularForm (Gamma1 N) k} {p : ℕ} [Fact p.Prime]
    {j : AlgebraicClosure ℚ →+* ℂ} {ι : AlgebraicClosure ℚ →+* K} {ρ : GaloisRepresentation K 2}
    (hk : 2 ≤ k) (hf : ModularForm.IsNewform f) (hρ : ρ.IsAttachedTo f p j ι) :
    ρ.IsTwistOfClassicalEigenform p j ι :=
  ⟨N, k, f, ρ, hk, hf, hρ, 1, 1, fun σ => by simp⟩

/-- The twists of classical eigenform representations are closed under twisting by continuous
characters. -/
theorem IsTwistOfClassicalEigenform.of_isTwistOf {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {p : ℕ} [Fact p.Prime] {j : AlgebraicClosure ℚ →+* ℂ}
    {ι : AlgebraicClosure ℚ →+* K} {ρ ρ₂ : GaloisRepresentation K 2} (h₂ : ρ₂.IsTwistOf ρ)
    (h : ρ.IsTwistOfClassicalEigenform p j ι) : ρ₂.IsTwistOfClassicalEigenform p j ι := by
  obtain ⟨N, k, f, ρ', hk, hf, hρ', hρ⟩ := h
  exact ⟨N, k, f, ρ', hk, hf, hρ', h₂.trans hρ⟩

end GaloisRepresentation

end
