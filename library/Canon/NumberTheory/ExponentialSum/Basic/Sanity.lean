import Canon.NumberTheory.ExponentialSum.Basic

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

/-- The identity of a scheme, read as an object over that scheme, is locally of finite type. -/
instance locallyOfFiniteType_overMk_id (X : Scheme) : LocallyOfFiniteType (Over.mk (𝟙 X)).hom :=
  inferInstanceAs (LocallyOfFiniteType (𝟙 X))

/-- The identity of a scheme, read as an object over that scheme, is quasi-compact. -/
instance quasiCompact_overMk_id (X : Scheme) : QuasiCompact (Over.mk (𝟙 X)).hom :=
  inferInstanceAs (QuasiCompact (𝟙 X))

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- The averaged Fourier transform of the character `x ↦ e(ax/N)` is the indicator of `a`:
`f̂(ξ) = 1` if `ξ = a` and `0` otherwise.
Catalogue: nt-def-fourier-transform-on-z-nz. -/
theorem averagedDFT_stdAddChar (a ξ : ZMod N) :
    averagedDFT (fun x => stdAddChar (x * a)) ξ = if ξ = a then 1 else 0 := by
  classical
  have h : ∀ j : ZMod N, stdAddChar (-(j * ξ)) • stdAddChar (j * a) = stdAddChar (j * (a - ξ)) :=
    fun j => by rw [smul_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  rw [averagedDFT, dft_apply]
  simp_rw [h]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar N)]
  by_cases hξ : ξ = a
  · rw [if_pos (sub_eq_zero.mpr hξ.symm), if_pos hξ, ZMod.card,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm hξ)), if_neg hξ]
    simp

/-- Characterisation, easiest instance: the averaged Fourier transform of the constant `1` is the
indicator of `0` (value `1`, not `N`, at `ξ = 0`).
Catalogue: nt-def-fourier-transform-on-z-nz. -/
theorem averagedDFT_one (ξ : ZMod N) :
    averagedDFT (fun _ => (1 : ℂ)) ξ = if ξ = 0 then 1 else 0 := by
  simpa using averagedDFT_stdAddChar (0 : ZMod N) ξ

/-- The averaged Fourier transform of the indicator `δ_0` of `0` is the constant `1/N`.
Catalogue: nt-def-fourier-transform-on-z-nz. -/
theorem averagedDFT_delta (ξ : ZMod N) :
    averagedDFT (fun x => if x = 0 then (1 : ℂ) else 0) ξ = (N : ℂ)⁻¹ := by
  rw [averagedDFT, dft_apply, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A character `x ↦ e(ax/N)` has Wiener norm `1` (its `ℓ¹` norm on `ℤ_N` is `N`).
Catalogue: nt-def-wiener-algebra-norm. -/
theorem wienerNorm_stdAddChar (a : ZMod N) :
    wienerNorm (fun x => stdAddChar (x * a)) = 1 := by
  classical
  simp only [wienerNorm, averagedDFT_stdAddChar]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The indicator `δ_0` of `0` has Wiener norm `1`: `N` Fourier coefficients of modulus `1/N`.
Catalogue: nt-def-wiener-algebra-norm. -/
theorem wienerNorm_delta : wienerNorm (fun x : ZMod N => if x = 0 then (1 : ℂ) else 0) = 1 := by
  simp only [wienerNorm, averagedDFT_delta, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [norm_inv, Complex.norm_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

end ZMod

namespace Complex

/-- For `σ > 0` the origin lies in `D^m_σ` (the lower bound is `-σ`, not `σ`).
Catalogue: nt-def-the-domain-d-m-and-the-c-k-d-m-norm. -/
theorem zero_mem_stripDomain (m : ℕ) {σ : ℝ} (hσ : 0 < σ) : (0 : Fin m ⊕ Fin m → ℂ) ∈ stripDomain m σ :=
  fun i => by
    simp only [Pi.zero_apply, Complex.zero_re]
    constructor <;> linarith

/-- Non-instance: the point all of whose coordinates are `100` is not in `D^1_σ` (the upper bound
is strict).
Catalogue: nt-def-the-domain-d-m-and-the-c-k-d-m-norm. -/
theorem hundred_not_mem_stripDomain (σ : ℝ) :
    (fun _ => (100 : ℂ)) ∉ stripDomain 1 σ := fun h => by
  have := (h (Sum.inl 0)).2
  simp at this

/-- For `σ > 0` a constant `c` has `C^k(D^m_σ)` norm `|c|` for every `k`: the order-`0`
derivative counts, the higher ones vanish.
Catalogue: nt-def-the-domain-d-m-and-the-c-k-d-m-norm. -/
theorem stripCkNorm_const (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (c : ℂ) :
    stripCkNorm m σ k (fun _ => c) = ‖c‖ₑ := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun _ => iSup_le fun v => iSup_le fun z => iSup_le fun _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [iteratedFDeriv_zero_apply]
    · simp [iteratedFDeriv_const_of_ne hj.ne']
  · refine le_iSup_of_le 0 (le_iSup_of_le (Nat.zero_le k) (le_iSup_of_le Fin.elim0
      (le_iSup_of_le 0 (le_iSup_of_le (zero_mem_stripDomain m hσ) ?_))))
    simp [iteratedFDeriv_zero_apply]

/-- Characterisation: first derivatives count in the `C^1` norm. For `G(z) = exp(2 z_1)` and every
`z ∈ D^1_σ`, `2 |G(z)| = |∂G/∂z_1 (z)| ≤ ‖G‖_{C^1(D^1_σ)}`; near `Re z_1 = 100` this exceeds
`sup |G| = e^{200}`.
Catalogue: nt-def-the-domain-d-m-and-the-c-k-d-m-norm. -/
theorem two_mul_le_stripCkNorm_one_exp {σ : ℝ} (z : Fin 1 ⊕ Fin 1 → ℂ) (hz : z ∈ stripDomain 1 σ) :
    2 * ‖Complex.exp (2 * z (Sum.inl 0))‖ₑ ≤
      stripCkNorm 1 σ 1 (fun w => Complex.exp (2 * w (Sum.inl 0))) := by
  have hd : HasFDerivAt (fun w : Fin 1 ⊕ Fin 1 → ℂ => Complex.exp (2 * w (Sum.inl 0)))
      (Complex.exp (2 * z (Sum.inl 0)) •
        ((2 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℂ)
          (Sum.inl 0))) z :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt z
      ((hasFDerivAt_apply (𝕜 := ℂ) (Sum.inl 0) z).const_mul (2 : ℂ))
  refine le_iSup_of_le 1 (le_iSup_of_le le_rfl (le_iSup_of_le (fun _ => Sum.inl 0)
    (le_iSup_of_le z (le_iSup_of_le hz ?_))))
  have h2 : ‖(2 : ℂ)‖ₑ = 2 := by
    rw [enorm_eq_nnnorm, Complex.nnnorm_ofNat, ENNReal.coe_ofNat]
  rw [iteratedFDeriv_one_apply, hd.fderiv]
  simp [mul_comm, h2]

end Complex

namespace FiniteField

/-- Characterisation, the point: on `V = Spec 𝔽_p` (one `𝔽_q`-point) the exponential sum of the
constant `c` is `ψ(c)`.
Catalogue: nt-def-exponential-sum. -/
theorem exponentialSum_point (p : ℕ) [Fact p.Prime] (c : ZMod p) (F : Type) [Field F] [Finite F]
    [Algebra (ZMod p) F] :
    exponentialSum p (Over.mk (𝟙 (Spec (.of (ZMod p)))))
        ((Scheme.ΓSpecIso (.of (ZMod p))).inv c) F =
      standardAddChar p F (algebraMap (ZMod p) F c) := by
  have key : ∀ x : {x : Spec (.of F) ⟶ (Over.mk (𝟙 (Spec (.of (ZMod p))))).left //
      x ≫ (Over.mk (𝟙 (Spec (.of (ZMod p))))).hom =
        Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) F))},
      standardAddChar p F ((Scheme.ΓSpecIso (.of F)).hom
        (x.1.appTop ((Scheme.ΓSpecIso (.of (ZMod p))).inv c))) =
        standardAddChar p F (algebraMap (ZMod p) F c) := by
    rintro ⟨x, hx⟩
    obtain rfl : x = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) F)) := by simpa using hx
    dsimp only
    congr 1
    have h := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap (ZMod p) F)))
      ((Scheme.ΓSpecIso (.of (ZMod p))).inv c)
    refine h.trans ?_
    simp
  have : Unique {x : Spec (.of F) ⟶ (Over.mk (𝟙 (Spec (.of (ZMod p))))).left //
      x ≫ (Over.mk (𝟙 (Spec (.of (ZMod p))))).hom =
        Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) F))} :=
    { default := ⟨Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) F)), by simp⟩
      uniq := fun x => Subtype.ext (by simpa using x.2) }
  unfold exponentialSum
  rw [finsum_unique]
  exact key _

/-- Over `𝔽_3`, the exponential sum of the constant `1` on the point `Spec 𝔽_3` is
`ψ(1) = e^{2πi/3}` (not the point count `1`, not the conjugate `e^{-2πi/3}`).
Catalogue: nt-def-exponential-sum. -/
theorem exponentialSum_point_three :
    exponentialSum 3 (Over.mk (𝟙 (Spec (.of (ZMod 3)))))
        ((Scheme.ΓSpecIso (.of (ZMod 3))).inv 1) (ZMod 3) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [exponentialSum_point, map_one, standardAddChar, AddChar.compAddMonoidHom_apply,
    LinearMap.toAddMonoidHom_coe, Algebra.trace_self_apply]
  simpa using ZMod.stdAddChar_coe (N := 3) 1

end FiniteField

