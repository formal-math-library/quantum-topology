import Canon.NumberTheory.Automorphic.AutomorphicForm.GLTwo.Eigenform

open UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField Matrix.GeneralLinearGroup
open scoped MatrixGroups NumberField.AdeleRing

noncomputable section

namespace ModularForm

/-- The constant function `1` on `GL₂(𝔸_ℚ)` is an adelic lift of the constant form `1` of
weight `0` and level `1`. -/
theorem isAdelicLift_const_one :
    IsAdelicLift (N := 1) (k := 0) (const 1) (fun _ => 1) := by
  intro γ g κ _ _ _
  simp only [Int.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, neg_zero, zpow_zero,
    mul_one, const_apply]

/-- The zero function is not an adelic lift of the constant form `1` of weight `0`. -/
theorem not_isAdelicLift_const_one_zero :
    ¬ IsAdelicLift (N := 1) (k := 0) (const 1) 0 := by
  intro h
  have h1 := h 1 1 1 (by simp) (by simp) (by simp)
  simp at h1
  exact zero_ne_one h1

/-- A lift of `f ∈ M_k(Γ₁(N))` takes the value `2^{k/2} f(2i)` at `(diag(2, 1), 1)`. -/
theorem IsAdelicLift.apply_diag_two {N : ℕ+} {k : ℤ} {f : ModularForm (Gamma1 N) k}
    {φ : GL (Fin 2) ℝ × GL (Fin 2) 𝔸ᶠ[ℚ] → ℂ} (hφ : IsAdelicLift f φ) :
    φ (diagLeftUnit (Units.mk0 (2 : ℝ) two_ne_zero), 1) =
      (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        f (UpperHalfPlane.mk (2 * Complex.I) (by simp)) := by
  have hdet : (diagLeftUnit (Units.mk0 (2 : ℝ) two_ne_zero)).det.val = 2 := by
    simp [diagLeftUnit, val_det_apply]
  have hpos : 0 < (diagLeftUnit (Units.mk0 (2 : ℝ) two_ne_zero)).det.val := by
    rw [hdet]; norm_num
  have hden : denom (diagLeftUnit (Units.mk0 (2 : ℝ) two_ne_zero)) I = 1 := by
    simp [denom, diagLeftUnit]
  have hsmul : diagLeftUnit (Units.mk0 (2 : ℝ) two_ne_zero) • I =
      UpperHalfPlane.mk (2 * Complex.I) (by simp) := by
    ext1
    rw [coe_smul_of_det_pos hpos, coe_mk]
    simp [num, denom, diagLeftUnit]
  have h := hφ 1 (diagLeftUnit (Units.mk0 (2 : ℝ) two_ne_zero)) 1 hpos (by simp) (by simp)
  rw [hdet, hden, hsmul, one_zpow, mul_one] at h
  simpa using h

/-- A lift is left `GL₂(ℚ)`-invariant on the elements `γ (g_∞, κ)`, `det g_∞ > 0`,
`κ ∈ K₁(N)`. -/
theorem IsAdelicLift.map_rational_mul {N : ℕ+} {k : ℤ} {f : ModularForm (Gamma1 N) k}
    {φ : GL (Fin 2) ℝ × GL (Fin 2) 𝔸ᶠ[ℚ] → ℂ} (hφ : IsAdelicLift f φ) (δ γ : GL (Fin 2) ℚ)
    (g : GL (Fin 2) ℝ) (κ : GL (Fin 2) (∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ))
    (hg : 0 < g.det.val)
    (hc : (N : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) ∣
      (κ : Matrix (Fin 2) (Fin 2) _) 1 0)
    (hd : (N : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) ∣
      (κ : Matrix (Fin 2) (Fin 2) _) 1 1 - 1) :
    φ ((δ.map (algebraMap ℚ ℝ), δ.map (algebraMap ℚ 𝔸ᶠ[ℚ])) *
        ((γ.map (algebraMap ℚ ℝ), γ.map (algebraMap ℚ 𝔸ᶠ[ℚ])) *
          (g, κ.map (FiniteAdeleRing.structureRingHom (𝓞 ℚ) ℚ)))) =
      φ ((γ.map (algebraMap ℚ ℝ), γ.map (algebraMap ℚ 𝔸ᶠ[ℚ])) *
          (g, κ.map (FiniteAdeleRing.structureRingHom (𝓞 ℚ) ℚ))) := by
  have hδγ : ((δ.map (algebraMap ℚ ℝ), δ.map (algebraMap ℚ 𝔸ᶠ[ℚ])) *
      (γ.map (algebraMap ℚ ℝ), γ.map (algebraMap ℚ 𝔸ᶠ[ℚ])) :
        GL (Fin 2) ℝ × GL (Fin 2) 𝔸ᶠ[ℚ]) =
      ((δ * γ).map (algebraMap ℚ ℝ), (δ * γ).map (algebraMap ℚ 𝔸ᶠ[ℚ])) := by
    simp only [map_mul, Prod.mk_mul_mk]
  rw [← mul_assoc, hδγ, hφ (δ * γ) g κ hg hc hd, hφ γ g κ hg hc hd]

/-- The constant function `1` lies in the representation attached to the constant form `1` of
weight `0` (the trivial representation). -/
theorem const_one_mem_automorphicRepresentation :
    (fun _ => (1 : ℂ)) ∈ automorphicRepresentation (N := 1) (k := 0) (const 1) :=
  Submodule.mem_sInf.2 fun _ hW => hW.1 _ isAdelicLift_const_one

/-- `π_f` is stable under right translation by `O(2)` and by `GL₂(𝔸_ℚ^∞)`, and under the right
derivatives along `𝔤𝔩₂(ℝ)`. -/
theorem automorphicRepresentation_stable {N : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 N) k) :
    (∀ φ ∈ automorphicRepresentation f, ∀ κ : GL (Fin 2) ℝ, (κ : Matrix (Fin 2) (Fin 2) ℝ) ∈
      Matrix.orthogonalGroup (Fin 2) ℝ → (fun x => φ (x * (κ, 1))) ∈ automorphicRepresentation f) ∧
    (∀ φ ∈ automorphicRepresentation f, ∀ h : GL (Fin 2) 𝔸ᶠ[ℚ],
      (fun x => φ (x * (1, h))) ∈ automorphicRepresentation f) ∧
    (∀ φ ∈ automorphicRepresentation f, ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      (fun x => deriv (fun t : ℝ => φ (x * ((Matrix.isUnit_exp (t • X)).unit, 1))) 0) ∈
        automorphicRepresentation f) :=
  ⟨fun φ hφ κ hκ => Submodule.mem_sInf.2 fun W hW =>
      hW.2.1 φ (Submodule.mem_sInf.1 hφ W hW) κ hκ,
    fun φ hφ h => Submodule.mem_sInf.2 fun W hW => hW.2.2.1 φ (Submodule.mem_sInf.1 hφ W hW) h,
    fun φ hφ X => Submodule.mem_sInf.2 fun W hW => hW.2.2.2 φ (Submodule.mem_sInf.1 hφ W hW) X⟩

/-- `π_f` lies in every subspace containing the lifts of `f` and stable under right translation
by `O(2)` (not necessarily by all of `GL₂(ℝ)`), by `GL₂(𝔸_ℚ^∞)`, and under `𝔤𝔩₂(ℝ)`. -/
theorem automorphicRepresentation_le {N : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 N) k)
    (W : Submodule ℂ (GL (Fin 2) ℝ × GL (Fin 2) 𝔸ᶠ[ℚ] → ℂ))
    (h₁ : ∀ φ, IsAdelicLift f φ → φ ∈ W)
    (h₂ : ∀ φ ∈ W, ∀ κ : GL (Fin 2) ℝ, (κ : Matrix (Fin 2) (Fin 2) ℝ) ∈
      Matrix.orthogonalGroup (Fin 2) ℝ → (fun x => φ (x * (κ, 1))) ∈ W)
    (h₃ : ∀ φ ∈ W, ∀ h : GL (Fin 2) 𝔸ᶠ[ℚ], (fun x => φ (x * (1, h))) ∈ W)
    (h₄ : ∀ φ ∈ W, ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      (fun x => deriv (fun t : ℝ => φ (x * ((Matrix.isUnit_exp (t • X)).unit, 1))) 0) ∈ W) :
    automorphicRepresentation f ≤ W :=
  sInf_le ⟨h₁, h₂, h₃, h₄⟩

end ModularForm

