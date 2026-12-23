import Canon.NumberTheory.EllipticCurve.Modularity
import Canon.NumberTheory.ModularForms.ModularParametrization
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open Complex Filter Topology CongruenceSubgroup AlgebraicGeometry
open scoped MatrixGroups ModularForm

noncomputable section

namespace ModularParametrizationSanity

/-- `Spec ℤ` has exactly one `𝔽_{pⁿ}`-point. -/
theorem pointCount_specZ (p : Nat.Primes) (n : ℕ) :
    (Spec (CommRingCat.of ℤ)).pointCount p n = 1 := by
  unfold Scheme.pointCount
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ specZIsTerminal.hom_ext a b⟩, ⟨specZIsTerminal.from _⟩⟩

/-- The local zeta function of `Spec ℤ` at `p` is the Euler factor `(1 − p^{−s})⁻¹`. -/
theorem localZeta_specZ (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    (Spec (CommRingCat.of ℤ)).localZeta p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  have hx : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos p.2.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have h1 : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hx
    exact lt_irrefl _ hx
  simp only [Scheme.localZeta, pointCount_specZ, Nat.cast_one, one_mul]
  rw [(hasSum_taylorSeries_neg_log hx).tsum_eq, Complex.exp_neg, Complex.exp_log h1]

/-- The Hasse–Weil zeta function of `Spec ℤ` is the Riemann zeta function (for `Re s > 1`). -/
theorem hasseWeilZeta_specZ {s : ℂ} (hs : 1 < s.re) :
    (Spec (CommRingCat.of ℤ)).hasseWeilZeta s = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs]
  exact tprod_congr fun p ↦ localZeta_specZ p (by linarith)

/-- `T = (1 1; 0 1) ∈ Γ₀(N)`. -/
theorem T_mem_Gamma0 (N : ℕ) : ModularGroup.T ∈ Gamma0 N :=
  Gamma0_mem.2 (by
    simp only [ModularGroup.T, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_zero])

/-- `n · bₙ = aₙ(f)` for all `n`: the Eichler integral is a `q d/dq`-primitive of `f` with no
constant term (uses `a₀(f) = 0`). -/
theorem natCast_mul_eichlerQExpansion_coeff (N : ℕ) (f : CuspForm (Gamma0 N) 2) (n : ℕ) :
    (n : ℂ) * f.eichlerQExpansion.coeff n = (UpperHalfPlane.qExpansion 1 f).coeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_mul,
      CuspFormClass.qExpansion_coeff_zero f one_pos
        (by simp only [strictPeriods_Gamma0, AddSubgroup.mem_zmultiples])]
  · simp only [CuspForm.eichlerQExpansion, PowerSeries.coeff_mk]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')]

/-- The period of the translation `T : z ↦ z + 1` vanishes (`φ` is `1`-periodic). -/
theorem eichlerPeriod_T (N : ℕ) (f : CuspForm (Gamma0 N) 2) :
    f.eichlerPeriod ⟨ModularGroup.T, T_mem_Gamma0 N⟩ = 0 := by
  rw [CuspForm.eichlerPeriod, sub_eq_zero, CuspForm.eichlerIntegral, CuspForm.eichlerIntegral]
  congr 1
  funext n
  congr 2
  change Function.Periodic.qParam 1 ((ModularGroup.T • UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
    Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ)
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Function.Periodic.qParam,
    Function.Periodic.qParam]
  simp only [Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I, one_mul]

/-- The period lattice of the zero form is trivial. -/
theorem periodLattice_zero (N : ℕ) : (0 : CuspForm (Gamma0 N) 2).periodLattice = ⊥ := by
  rw [eq_bot_iff, CuspForm.periodLattice, AddSubgroup.closure_le]
  rintro _ ⟨γ, rfl⟩
  simp only [AddSubgroup.coe_bot, CuspForm.eichlerPeriod, CuspForm.eichlerIntegral,
    CuspForm.eichlerQExpansion, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero,
    zero_div, PowerSeries.coeff_mk, ModularGroup.sl_moeb, zero_mul, tsum_zero, UpperHalfPlane.coe_I,
    sub_self, Set.mem_singleton_iff]

/-- `J₀(1)` is trivial (`S₂(SL(2, ℤ)) = 0`). -/
theorem jacobianXZero_one_subsingleton : Subsingleton (ModularCurve.JacobianXZero 1) := by
  have hΓ : (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    rw [show Gamma0 1 = CongruenceSubgroup.Gamma 1 by
      ext γ; simp only [mem_Gamma_one, iff_true]; exact Gamma0_mem.2 (Subsingleton.elim _ _)]
    exact Gamma_one_coe_eq_SL
  have h2 : Subsingleton (CuspForm 𝒮ℒ 2) :=
    rank_zero_iff.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
  have h3 : Subsingleton (CuspForm (Gamma0 1) 2) := hΓ ▸ h2
  have h4 : Subsingleton (Module.Dual ℂ (CuspForm (Gamma0 1) 2)) :=
    ⟨fun ℓ ℓ' ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [Subsingleton.elim a b]

/-- `J₀(N)(ℂ)`, with the quotient of the module topology of `S₂(Γ₀(N))^∨`, is a topological
group. -/
theorem isTopologicalAddGroup_jacobianXZero (N : ℕ) :
    IsTopologicalAddGroup (ModularCurve.JacobianXZero N) := by
  let := moduleTopology ℂ (Module.Dual ℂ (CuspForm (Gamma0 N) 2))
  have : IsModuleTopology ℂ (Module.Dual ℂ (CuspForm (Gamma0 N) 2)) := ⟨rfl⟩
  have := IsModuleTopology.topologicalAddGroup ℂ (Module.Dual ℂ (CuspForm (Gamma0 N) 2))
  exact inferInstanceAs
    (IsTopologicalAddGroup (Module.Dual ℂ (CuspForm (Gamma0 N) 2) ⧸
      ModularCurve.jacobianPeriodLattice N))

/-- `1` is a strict period of `Γ₀(N)`. -/
theorem one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp only [strictPeriods_Gamma0, AddSubgroup.mem_zmultiples]

/-- The Eichler series `Σ (aₙ/n) qⁿ` converges on `ℍ`. -/
theorem summable_eichlerIntegral (N : ℕ) (f : CuspForm (Gamma0 N) 2) (z : UpperHalfPlane) :
    Summable fun n : ℕ ↦ f.eichlerQExpansion.coeff n * Function.Periodic.qParam 1 z ^ n := by
  have h1 := one_mem_strictPeriods_Gamma0 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := (ModularForm.hasSum_qExpansion (f := f) one_pos h1 z).summable
  refine Summable.of_norm_bounded (summable_norm_iff.2 hs) fun n ↦ ?_
  rw [CuspForm.eichlerQExpansion, PowerSeries.coeff_mk, norm_mul, norm_mul, norm_div]
  gcongr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, norm_zero, div_zero]
    exact norm_nonneg _
  · rw [Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 hn)

/-- The Eichler integral is additive in `f`. -/
theorem eichlerIntegral_add (N : ℕ) (f g : CuspForm (Gamma0 N) 2) (z : UpperHalfPlane) :
    (f + g).eichlerIntegral z = f.eichlerIntegral z + g.eichlerIntegral z := by
  have h1 := one_mem_strictPeriods_Gamma0 N
  rw [CuspForm.eichlerIntegral, CuspForm.eichlerIntegral, CuspForm.eichlerIntegral,
    ← (summable_eichlerIntegral N f z).tsum_add (summable_eichlerIntegral N g z)]
  congr 1
  funext n
  simp only [CuspForm.eichlerQExpansion, PowerSeries.coeff_mk, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos h1 f g, map_add, add_div, add_mul]

/-- The Eichler integral is `ℂ`-homogeneous in `f`. -/
theorem eichlerIntegral_smul (N : ℕ) (c : ℂ) (f : CuspForm (Gamma0 N) 2) (z : UpperHalfPlane) :
    (c • f).eichlerIntegral z = c * f.eichlerIntegral z := by
  have h1 := one_mem_strictPeriods_Gamma0 N
  rw [CuspForm.eichlerIntegral, CuspForm.eichlerIntegral, ← tsum_mul_left]
  congr 1
  funext n
  simp only [CuspForm.eichlerQExpansion, PowerSeries.coeff_mk, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos h1 c f, map_smul, smul_eq_mul, mul_div_assoc, mul_assoc]

/-- The period `f ↦ C_f(γ)` is a `ℂ`-linear functional on `S₂(Γ₀(N))`, so every `γ ∈ Γ₀(N)`
contributes a generator of `H₁` (the generating set of `jacobianPeriodLattice N` is not empty). -/
theorem exists_dual_eq_eichlerPeriod (N : ℕ) (γ : Gamma0 N) :
    ∃ ℓ : Module.Dual ℂ (CuspForm (Gamma0 N) 2), ∀ f, ℓ f = f.eichlerPeriod γ :=
  ⟨{ toFun := fun f ↦ f.eichlerPeriod γ
     map_add' := fun f g ↦ by
       simp only [CuspForm.eichlerPeriod, eichlerIntegral_add]
       ring
     map_smul' := fun c f ↦ by
       simp only [CuspForm.eichlerPeriod, eichlerIntegral_smul, RingHom.id_apply, smul_eq_mul]
       ring }, fun _ ↦ rfl⟩

/-- Evaluating `H₁` at `f` gives the period lattice `Λ_f` of `f`: the image of
`jacobianPeriodLattice N` under `ℓ ↦ ℓ(f)` is `f.periodLattice` (false for `H₁ = ⊥` at `f` with a
nonzero period, and for `H₁ = ⊤` at `f ≠ 0`). -/
theorem map_apply_jacobianPeriodLattice (N : ℕ) (f : CuspForm (Gamma0 N) 2) :
    (ModularCurve.jacobianPeriodLattice N).map
      ((LinearMap.applyₗ (R := ℂ) f : Module.Dual ℂ (CuspForm (Gamma0 N) 2) →ₗ[ℂ] ℂ)
        ).toAddMonoidHom = f.periodLattice := by
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.map_le_iff_le_comap, ModularCurve.jacobianPeriodLattice,
      AddSubgroup.closure_le]
    rintro ℓ ⟨γ, hγ⟩
    simp only [AddSubgroup.coe_comap, Set.mem_preimage, LinearMap.toAddMonoidHom_coe,
      LinearMap.applyₗ_apply_apply, SetLike.mem_coe, hγ]
    exact AddSubgroup.subset_closure ⟨γ, rfl⟩
  · rw [CuspForm.periodLattice, AddSubgroup.closure_le]
    rintro _ ⟨γ, rfl⟩
    obtain ⟨ℓ, hℓ⟩ := exists_dual_eq_eichlerPeriod N γ
    exact ⟨ℓ, AddSubgroup.subset_closure ⟨γ, hℓ⟩, hℓ f⟩

/-- The weight-`2` slash of the constant `1` by `(a b; 0 d)` is the constant `ad · d⁻²`. -/
theorem one_slash_heckeMatrix (a d : ℕ) (b : ℤ) (h : a * d ≠ 0) (z : UpperHalfPlane) :
    ((fun _ ↦ (1 : ℂ)) ∣[(2 : ℤ)] ModularForm.heckeMatrix a d b) z =
      ((a : ℂ) * d) ^ ((2 : ℤ) - 1) * (d : ℂ) ^ (-(2 : ℤ)) := by
  rw [ModularForm.slash_apply]
  simp only [ModularForm.heckeMatrix, h, ↓reduceDIte, map_one,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.det_fin_two_of, mul_zero, sub_zero, abs_mul, Nat.abs_cast, Complex.ofReal_mul,
    Complex.ofReal_natCast, one_mul, UpperHalfPlane.denom, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    Complex.ofReal_zero, zero_mul, zero_add, zpow_neg]

/-- `T_p 1 = (p + 1) · 1` in weight `2`, level `1` (`σ₁(p) = p + 1`). -/
theorem heckeFormula_one (p : ℕ) (hp : p.Prime) (z : UpperHalfPlane) :
    ModularCurve.heckeFormula 1 p (fun _ ↦ 1) z = p + 1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [ModularCurve.heckeFormula, if_neg (by rw [Nat.dvd_one]; exact hp.ne_one),
    ModularForm.heckeOperator,
    Nat.sum_divisorsAntidiagonal (fun a d ↦ ∑ b ∈ Finset.range d,
      (fun _ ↦ (1 : ℂ)) ∣[(2 : ℤ)] ModularForm.heckeMatrix a d b),
    hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos]
  simp only [Pi.add_apply, Finset.sum_apply]
  have h1 : ∀ b : ℤ, ((fun _ ↦ (1 : ℂ)) ∣[(2 : ℤ)] ModularForm.heckeMatrix 1 p b) z =
      ((1 : ℕ) * (p : ℂ)) ^ ((2 : ℤ) - 1) * (p : ℂ) ^ (-(2 : ℤ)) := fun b ↦
    by exact_mod_cast one_slash_heckeMatrix 1 p b (by rw [one_mul]; exact hp.ne_zero) z
  have h2 : ∀ b : ℤ, ((fun _ ↦ (1 : ℂ)) ∣[(2 : ℤ)] ModularForm.heckeMatrix p 1 b) z =
      ((p : ℂ) * (1 : ℕ)) ^ ((2 : ℤ) - 1) * ((1 : ℕ) : ℂ) ^ (-(2 : ℤ)) := fun b ↦
    one_slash_heckeMatrix p 1 b (by rw [mul_one]; exact hp.ne_zero) z
  simp only [h1, h2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_one, one_mul, mul_one,
    one_zpow, inv_one, zpow_neg]
  norm_num only
  field_simp
  ring

/-- The `U_p` branch: `U_p 1 = 1` at level `p` (the `p` translates `(z + j)/p`, each weighted `p⁻¹`;
no `p g(pz)` term). -/
theorem heckeFormula_self_one (p : ℕ) (hp : p.Prime) (z : UpperHalfPlane) :
    ModularCurve.heckeFormula p p (fun _ ↦ 1) z = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [ModularCurve.heckeFormula, if_pos dvd_rfl]
  simp only [Finset.sum_apply]
  have h1 : ∀ b : ℤ, ((fun _ ↦ (1 : ℂ)) ∣[(2 : ℤ)] ModularForm.heckeMatrix 1 p b) z =
      ((1 : ℕ) * (p : ℂ)) ^ ((2 : ℤ) - 1) * (p : ℂ) ^ (-(2 : ℤ)) := fun b ↦
    by exact_mod_cast one_slash_heckeMatrix 1 p b (by rw [one_mul]; exact hp.ne_zero) z
  simp only [h1]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_one, one_mul, zpow_neg]
  norm_num only
  field_simp

/-- At level `1`, `J₀(1) = 0`, so the Eichler–Shimura subgroup is trivial for every `f`. -/
theorem eichlerShimuraCurve_one_eq_bot (f : CuspForm (Gamma0 1) 2) :
    ModularCurve.eichlerShimuraCurve f = ⊥ := by
  have := jacobianXZero_one_subsingleton
  exact eq_bot_iff.2 fun x _ ↦ (AddSubgroup.mem_bot).2 (Subsingleton.elim x 0)

/-- The discriminant of the Frey curve is `16 (aⁿ bⁿ (aⁿ − bⁿ))²`; the translation `e` drops out. -/
theorem freyCurve_Δ {R : Type*} [CommRing R] (e a b : R) (n : ℕ) :
    (WeierstrassCurve.freyCurve e a b n).Δ = 16 * (a ^ n * b ^ n * (a ^ n - b ^ n)) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.freyCurve]
  ring

/-- The property used for Fermat's Last Theorem: for a solution `aⁿ + bⁿ + cⁿ = 0` of Fermat's
equation with `n` odd, the Frey curve has discriminant `16 (abc)²ⁿ`. -/
theorem freyCurve_Δ_of_fermat {R : Type*} [CommRing R] (e a b c : R) (n : ℕ) (hn : Odd n)
    (h : a ^ n + b ^ n + c ^ n = 0) :
    (WeierstrassCurve.freyCurve e a (-b) n).Δ = 16 * (a * b * c) ^ (2 * n) := by
  have hc : a ^ n + b ^ n = -c ^ n := eq_neg_of_add_eq_zero_left h
  rw [freyCurve_Δ, hn.neg_pow, sub_neg_eq_add, hc, mul_comm 2 n, pow_mul, mul_pow, mul_pow]
  ring

/-- The roots `e`, `e + aⁿ`, `e − bⁿ` of the cubic of a solution of `aⁿ + bⁿ + cⁿ = 0`, `n` odd:
the corresponding points lie on the curve, and the roots differ by `aⁿ`, `bⁿ` and `cⁿ` up to
sign. -/
theorem freyCurve_roots {R : Type*} [CommRing R] (e a b c : R) (n : ℕ) (hn : Odd n)
    (h : a ^ n + b ^ n + c ^ n = 0) : ∃ r s t : R,
      ((WeierstrassCurve.freyCurve e a (-b) n).toAffine.Equation r 0 ∧
        (WeierstrassCurve.freyCurve e a (-b) n).toAffine.Equation s 0 ∧
          (WeierstrassCurve.freyCurve e a (-b) n).toAffine.Equation t 0) ∧
      s - r = a ^ n ∧ r - t = b ^ n ∧ t - s = c ^ n := by
  refine ⟨e, e + a ^ n, e - b ^ n, ?_, by ring, by ring, by linear_combination -h⟩
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.freyCurve, hn.neg_pow]
  exact ⟨by ring, by ring, by ring⟩

/-- With `3e = bⁿ − aⁿ` the Frey curve has the form `y² = x³ + Ax + B` of the source. -/
theorem freyCurve_short {R : Type*} [CommRing R] (e a b : R) (n : ℕ) (hn : Odd n)
    (h : 3 * e = b ^ n - a ^ n) (x y : R) : ∃ A B : R,
      (WeierstrassCurve.freyCurve e a (-b) n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  refine ⟨(WeierstrassCurve.freyCurve e a (-b) n).a₄, (WeierstrassCurve.freyCurve e a (-b) n).a₆, ?_⟩
  have h₂ : (WeierstrassCurve.freyCurve e a (-b) n).a₂ = 0 := by
    simp only [WeierstrassCurve.freyCurve, hn.neg_pow]
    linear_combination -h
  rw [WeierstrassCurve.Affine.equation_iff, h₂]
  simp [WeierstrassCurve.freyCurve]

/-- The Frey curve is the library's `WeierstrassCurve.fermatFreyCurve`, which is written for the
equation `aˡ + bˡ = cˡ`, translated by `e`: they agree at `e = 0` for an odd exponent. -/
theorem freyCurve_eq_fermatFreyCurve {R : Type*} [CommRing R] (a b : R) (n : ℕ) (hn : Odd n) :
    WeierstrassCurve.freyCurve 0 a (-b) n = WeierstrassCurve.fermatFreyCurve a b n := by
  simp only [WeierstrassCurve.fermatFreyCurve, WeierstrassCurve.freyCurveAB,
    WeierstrassCurve.freyCurve, hn.neg_pow, pow_one]

/-- `[2, 1, 1]` (disc. `−7`, `2 ∣ A`, `B ≡ 1 mod 4`) is a Heegner form for `N = 2`, `r = 1`. -/
theorem heegnerForms_mem :
    BinaryQuadraticForm.mk 2 1 1 ∈ BinaryQuadraticForm.heegnerForms 2 (-7) 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [BinaryQuadraticForm.discr, discrim, BinaryQuadraticForm.coeffB, QuadraticMap.polar,
      Matrix.add_cons, Matrix.head_cons, add_zero, Matrix.tail_cons, zero_add,
      Matrix.empty_add_empty, BinaryQuadraticForm.mk_apply, Fin.isValue, Matrix.cons_val_zero,
      mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.reduceAdd, mul_zero, Int.reduceSub,
      one_pow, BinaryQuadraticForm.coeffA, Int.reduceMul, BinaryQuadraticForm.coeffC, Int.reduceNeg]
  · intro x hx
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, ne_eq, not_not] at h
      exact hx (funext fun i ↦ by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h.1, h.2, Pi.zero_apply])
    simp only [BinaryQuadraticForm.mk_apply]
    rcases h with h | h
    · nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_pos_of_ne_zero h]
    · nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h,
        sq_nonneg (2 * x 0 + x 1)]
  · simp only [BinaryQuadraticForm.IsPrimitive, BinaryQuadraticForm.coeffA,
      BinaryQuadraticForm.mk_apply, Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, BinaryQuadraticForm.coeffB, QuadraticMap.polar,
      Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons, zero_add, Matrix.empty_add_empty,
      Int.reduceAdd, Int.reduceSub, BinaryQuadraticForm.coeffC, Int.gcd_self, isUnit_one,
      Int.natAbs_of_isUnit, Nat.cast_one, Int.gcd_one]
  · exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  · simp only [Nat.cast_ofNat, BinaryQuadraticForm.coeffA, BinaryQuadraticForm.mk_apply,
      Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, dvd_refl]
  · simp only [Nat.cast_ofNat, Int.reduceMul, BinaryQuadraticForm.coeffB, QuadraticMap.polar,
      Matrix.add_cons, Matrix.head_cons, add_zero, Matrix.tail_cons, zero_add,
      Matrix.empty_add_empty, BinaryQuadraticForm.mk_apply, Fin.isValue, Matrix.cons_val_zero,
      mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.reduceAdd, mul_zero, Int.reduceSub,
      Int.ModEq.refl]

/-- `[1, 1, 2]` is not a Heegner form for `N = 2`, `r = 1`: `N ∤ A` (though `N ∣ C`). -/
theorem heegnerForms_not_mem_of_not_dvd :
    BinaryQuadraticForm.mk 1 1 2 ∉ BinaryQuadraticForm.heegnerForms 2 (-7) 1 := by
  rintro ⟨-, -, h, -⟩
  simp only [Nat.cast_ofNat, BinaryQuadraticForm.coeffA, BinaryQuadraticForm.mk_apply, Fin.isValue,
    Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
    Int.reduceDvd] at h

/-- `[2, 3, 2]` is not a Heegner form for `N = 2`, `r = 1`: `B ≡ r (mod N)` but not `(mod 2N)`. -/
theorem heegnerForms_not_mem_of_not_modEq :
    BinaryQuadraticForm.mk 2 3 2 ∉ BinaryQuadraticForm.heegnerForms 2 (-7) 1 := by
  rintro ⟨-, -, -, h⟩
  simp only [Nat.cast_ofNat, Int.reduceMul, BinaryQuadraticForm.coeffB, QuadraticMap.polar,
    Matrix.add_cons, Matrix.head_cons, add_zero, Matrix.tail_cons, zero_add, Matrix.empty_add_empty,
    BinaryQuadraticForm.mk_apply, Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.reduceAdd, mul_zero, Int.reduceSub] at h
  revert h
  decide

/-- `[2, 1, 1]` has `A > 0` and `D < 0`, so it has a point `z_Q ∈ ℍ`. -/
theorem heegnerForm_two_one_one_spec :
    0 < (BinaryQuadraticForm.mk (2 : ℤ) 1 1).coeffA ∧
      (BinaryQuadraticForm.mk (2 : ℤ) 1 1).discr < 0 := by
  refine ⟨?_, ?_⟩
  · simp only [BinaryQuadraticForm.coeffA, BinaryQuadraticForm.mk_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero]
    norm_num only
  · rw [heegnerForms_mem.1.1]
    norm_num only

/-- Nonemptiness: the class of `z_{[2,1,1]} = (−1 + √−7)/4` is a Heegner point of level `2`,
discriminant `−7`, residue `1`. -/
theorem mk_mem_heegnerPoints :
    (Quotient.mk'' (BinaryQuadraticForm.upperHalfPlanePoint _ heegnerForm_two_one_one_spec.1
        heegnerForm_two_one_one_spec.2) : MulAction.orbitRel.Quotient (Gamma0 2) UpperHalfPlane) ∈
      ModularCurve.heegnerPoints 2 (-7) 1 :=
  ⟨_, heegnerForms_mem, heegnerForm_two_one_one_spec, rfl⟩

/-- No Heegner points when `gcd(D, N) ≠ 1`: level `7`, discriminant `−7`. -/
theorem heegnerPoints_seven_eq_empty : ModularCurve.heegnerPoints 7 (-7) 1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨Q, ⟨-, hc, -, -⟩, -⟩
  rw [Int.isCoprime_iff_gcd_eq_one] at hc
  exact absurd hc (by decide)

section Height

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)

/-- `ĥ(O) = 0`. -/
theorem canonicalHeight_zero : W.canonicalHeight 0 = 0 := by
  have h : ∀ n : ℕ, W.naiveHeight (2 ^ n • (0 : W.toAffine.Point)) / (2 * 4 ^ n) = 0 := by
    intro n; rw [smul_zero, show W.naiveHeight 0 = 0 from rfl, zero_div]
  simp only [WeierstrassCurve.canonicalHeight, h]
  exact tendsto_const_nhds.limUnder_eq

/-- A `2`-torsion point has canonical height `0` (whatever its naive height). -/
theorem canonicalHeight_eq_zero_of_two_nsmul (P : W.toAffine.Point) (hP : 2 • P = 0) :
    W.canonicalHeight P = 0 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only
  rw [pow_succ, ← smul_smul, hP, smul_zero, show W.naiveHeight 0 = 0 from rfl, zero_div]

/-- Silverman's normalisation: if `4⁻ⁿ h_x(2ⁿP) → L` then `ĥ(P) = L/2` and `ĥ(2P) = 4 ĥ(P) = 2L`. -/
theorem canonicalHeight_of_tendsto (P : W.toAffine.Point) (L : ℝ)
    (hL : Tendsto (fun n : ℕ ↦ W.naiveHeight (2 ^ n • P) / 4 ^ n) atTop (𝓝 L)) :
    W.canonicalHeight P = L / 2 ∧ W.canonicalHeight (2 • P) = 2 * L := by
  constructor
  · apply Tendsto.limUnder_eq
    convert hL.div_const 2 using 2 with n
    field_simp
  · apply Tendsto.limUnder_eq
    convert ((tendsto_add_atTop_iff_nat 1).2 hL).const_mul 2 using 2 with n
    rw [smul_smul, ← pow_succ]
    field_simp
    ring

/-- `⟨P, O⟩ = 0`. -/
theorem heightPairing_zero (P : W.toAffine.Point) : W.heightPairing P 0 = 0 := by
  simp only [WeierstrassCurve.heightPairing, add_zero, sub_self, canonicalHeight_zero]

/-- `⟨P, P⟩ = 2 ĥ(P) = lim 4⁻ⁿ h_x(2ⁿP)`. -/
theorem heightPairing_self_of_tendsto (P : W.toAffine.Point) (L : ℝ)
    (hL : Tendsto (fun n : ℕ ↦ W.naiveHeight (2 ^ n • P) / 4 ^ n) atTop (𝓝 L)) :
    W.heightPairing P P = L := by
  obtain ⟨h1, h2⟩ := canonicalHeight_of_tendsto W P L hL
  rw [WeierstrassCurve.heightPairing, ← two_nsmul, h1, h2]
  ring

end Height

end ModularParametrizationSanity
