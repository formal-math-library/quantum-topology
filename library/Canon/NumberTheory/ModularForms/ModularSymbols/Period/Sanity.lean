import Canon.NumberTheory.ModularForms.ModularSymbols.Period
import Mathlib.Analysis.Complex.Cardinality

open Matrix MvPolynomial CongruenceSubgroup ExtendedUpperHalfPlane
open scoped MatrixGroups TensorProduct UpperHalfPlane Real

noncomputable section

local notation "ℍ*" => ExtendedUpperHalfPlane

namespace ModularSymbols.PeriodSanity

/-- `{z, z} = 0` in `𝕄₂` (three copies of it form a 3-term relation, and torsion is killed).
Catalogue: nt-def-extended-modular-symbols-mk. -/
theorem symbol_self (z : ℍ*) : ExtendedModularSymbols.symbol z z = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_torsion_iff _).2
    ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩)
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨(z, z, z), by dsimp only; abel⟩

/-- The 3-term relation in its two-term form: `{w, y} + {y, z} = {w, z}` for all `w, y, z ∈ ℍ*`,
including points of `ℍ` (not only cusps).
Catalogue: nt-def-extended-modular-symbols-mk. -/
theorem symbol_add_symbol (w y z : ℍ*) :
    ExtendedModularSymbols.symbol w y + ExtendedModularSymbols.symbol y z =
      ExtendedModularSymbols.symbol w z := by
  have h3 (a b c : ℍ*) : ExtendedModularSymbols.symbol a b + ExtendedModularSymbols.symbol b c +
      ExtendedModularSymbols.symbol c a = 0 := by
    have : (Submodule.Quotient.mk (Finsupp.single (a, b) 1 + Finsupp.single (b, c) 1 +
        Finsupp.single (c, a) 1) :
          (ℍ* × ℍ* →₀ ℤ) ⧸ ExtendedModularSymbols.threeTermRelations) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(a, b, c), rfl⟩)
    simp only [ExtendedModularSymbols.symbol, ← Submodule.Quotient.mk_add, this,
      Submodule.Quotient.mk_zero]
  have h1 := h3 w y z
  have h2 := h3 w z w
  rw [symbol_self, add_zero] at h2
  calc _ = (ExtendedModularSymbols.symbol w y + ExtendedModularSymbols.symbol y z +
        ExtendedModularSymbols.symbol z w) - (ExtendedModularSymbols.symbol w z +
          ExtendedModularSymbols.symbol z w) + ExtendedModularSymbols.symbol w z := by abel
    _ = _ := by rw [h1, h2]; abel

/-- The boundary of `{w, z}` is `[z] - [w]`.
Catalogue: nt-def-extended-modular-symbols-mk. -/
theorem toBoundary_symbol (w z : ℍ*) :
    ExtendedModularSymbols.toBoundary (ExtendedModularSymbols.symbol w z) =
      Finsupp.single z 1 - Finsupp.single w 1 := by
  show Finsupp.linearCombination ℤ (fun p : ℍ* × ℍ* => Finsupp.single p.2 1 - Finsupp.single p.1 1)
    (Finsupp.single (w, z) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- `{w, z} ≠ 0` for `w ≠ z`: `𝕄₂` does not collapse.
Catalogue: nt-def-extended-modular-symbols-mk. -/
theorem symbol_ne_zero {w z : ℍ*} (h : w ≠ z) : ExtendedModularSymbols.symbol w z ≠ 0 :=
  fun h0 => h <| by
    have := toBoundary_symbol w z
    rw [h0, map_zero, eq_comm, sub_eq_zero] at this
    exact ((Finsupp.single_left_inj one_ne_zero).1 this).symm

/-- The unit polynomial `1 ∈ ℤ[X,Y]_0`, the coefficient of the weight-`2` symbols.
Catalogue: nt-def-period-pairing. -/
def one₀ : homogeneousSubmodule (Fin 2) ℤ (2 - 2) :=
  ⟨1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_one _ _)⟩

/-- `g (P {w, z}) = (g P) {g w, g z}` on `𝕄_k`.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
theorem rep_tmul_symbol (k : ℕ) (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ (k - 2))
    (w z : ℍ*) : WeightExtendedModularSymbols.rep k g (P ⊗ₜ ExtendedModularSymbols.symbol w z) =
      ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ ExtendedModularSymbols.symbol (g • w) (g • z) := by
  have h : ExtendedModularSymbols.rep g (ExtendedModularSymbols.symbol w z) =
      ExtendedModularSymbols.symbol (g • w) (g • z) := by
    show (Submodule.Quotient.mk (Submodule.Quotient.mk
      (Finsupp.mapDomain (g • ·) (Finsupp.single (w, z) 1))) : ExtendedModularSymbols) = _
    rw [Finsupp.mapDomain_single]
    rfl
  show ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ
    ExtendedModularSymbols.rep g (ExtendedModularSymbols.symbol w z) = _
  rw [h]

/-- In `𝕄_k(Γ)`, `(γ P) {γ w, γ z} = P {w, z}` for `γ ∈ Γ`, for all `w, z ∈ ℍ*`.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
theorem mk_polyRep_tmul_symbol (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (w z : ℍ*) :
    SubgroupExtendedModularSymbols.mk k Γ
        (ModularSymbols.polyRep ℤ (k - 2) γ P ⊗ₜ ExtendedModularSymbols.symbol (γ • w) (γ • z)) =
      SubgroupExtendedModularSymbols.mk k Γ (P ⊗ₜ ExtendedModularSymbols.symbol w z) := by
  have h := Representation.Coinvariants.mk_self_apply
    ((WeightExtendedModularSymbols.rep k).comp Γ.subtype) ⟨γ, hγ⟩
      (P ⊗ₜ ExtendedModularSymbols.symbol w z)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at h
  rw [← rep_tmul_symbol]
  change Submodule.mkQ _ (Representation.Coinvariants.mk _ _) =
    Submodule.mkQ _ (Representation.Coinvariants.mk _ _)
  rw [h]

/-- Odd weight with `-1 ∈ Γ` (here `k = 3`, `P = X`, endpoints in `ℍ`): the class is `0`, since
`-1` acts by `-1` and `𝕄_k(Γ)` is taken modulo torsion.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
theorem mk_eq_zero_of_neg_one_mem (Γ : Subgroup SL(2, ℤ)) (hΓ : -1 ∈ Γ) (τ₁ τ₂ : ℍ) :
    SubgroupExtendedModularSymbols.mk 3 Γ
      ((⟨X 0, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 0)⟩ :
        homogeneousSubmodule (Fin 2) ℤ (3 - 2)) ⊗ₜ ExtendedModularSymbols.symbol
          (ofUpperHalfPlane τ₁) (ofUpperHalfPlane τ₂)) = 0 := by
  set P : homogeneousSubmodule (Fin 2) ℤ (3 - 2) :=
    ⟨X 0, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℤ 0)⟩
  have hP : ModularSymbols.polyRep ℤ (3 - 2) (-1) P = -P := Subtype.ext (by
    change aeval _ (X 0 : MvPolynomial (Fin 2) ℤ) = -X 0
    simp)
  have hs (τ : ℍ) : ((-1 : SL(2, ℤ)) • ofUpperHalfPlane τ) = ofUpperHalfPlane τ := by
    change Sum.inl ((-1 : SL(2, ℤ)) • τ) = Sum.inl τ
    simp
  have hy : Representation.Coinvariants.mk ((WeightExtendedModularSymbols.rep 3).comp Γ.subtype)
      (P ⊗ₜ ExtendedModularSymbols.symbol (ofUpperHalfPlane τ₁) (ofUpperHalfPlane τ₂)) =
        -Representation.Coinvariants.mk ((WeightExtendedModularSymbols.rep 3).comp Γ.subtype)
          (P ⊗ₜ ExtendedModularSymbols.symbol (ofUpperHalfPlane τ₁) (ofUpperHalfPlane τ₂)) := by
    conv_lhs => rw [← Representation.Coinvariants.mk_self_apply _ ⟨-1, hΓ⟩]
    rw [← map_neg]
    change Representation.Coinvariants.mk _ (WeightExtendedModularSymbols.rep 3 (-1) _) = _
    rw [rep_tmul_symbol, hP, hs, hs, TensorProduct.neg_tmul]
  change Submodule.mkQ _ (Representation.Coinvariants.mk _ _) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine (Submodule.mem_torsion_iff _).2 ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
  rw [Submonoid.smul_def]
  change (2 : ℤ) • Representation.Coinvariants.mk _ _ = 0
  rw [two_smul]
  nth_rw 1 [hy]
  exact neg_add_cancel _

/-- Non-collapse: for every `Γ ≤ SL(2, ℤ)` the class of `{∞, i}` in `𝕄₂(Γ)` is nonzero. The map
`{w, z} ↦ χ(z) - χ(w)` (`χ = 1` on `ℍ`, `0` on the cusps), times the constant coefficient in
degree `0`, is `Γ`-invariant into the torsion-free `ℤ`, so it descends to `𝕄₂(Γ)`, where it is `1`.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
theorem mk_one₀_symbol_ne_zero (Γ : Subgroup SL(2, ℤ)) :
    SubgroupExtendedModularSymbols.mk 2 Γ (one₀ ⊗ₜ ExtendedModularSymbols.symbol
      (cusp OnePoint.infty) (ofUpperHalfPlane UpperHalfPlane.I)) ≠ 0 := by
  let χ : ℍ* → ℤ := Sum.elim (fun _ => 1) fun _ => 0
  have hχ (g : SL(2, ℤ)) (w : ℍ*) : χ (g • w) = χ w := by rcases w with τ | α <;> rfl
  let e : ExtendedModularSymbols →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ χ ∘ₗ ExtendedModularSymbols.toBoundary
  have he (w z : ℍ*) : e (ExtendedModularSymbols.symbol w z) = χ z - χ w := by
    simp only [e, LinearMap.comp_apply, toBoundary_symbol, map_sub,
      Finsupp.linearCombination_single, one_smul]
  have hrep (g : SL(2, ℤ)) : e ∘ₗ ExtendedModularSymbols.rep g = e :=
    Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p n => by
      rw [← Finsupp.smul_single_one]
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, map_zsmul]
      congr 1
      change e (ExtendedModularSymbols.rep g (ExtendedModularSymbols.symbol p.1 p.2)) =
        e (ExtendedModularSymbols.symbol p.1 p.2)
      have hs : ExtendedModularSymbols.rep g (ExtendedModularSymbols.symbol p.1 p.2) =
          ExtendedModularSymbols.symbol (g • p.1) (g • p.2) := by
        show (Submodule.Quotient.mk (Submodule.Quotient.mk
          (Finsupp.mapDomain (g • ·) (Finsupp.single (p.1, p.2) 1))) :
            ExtendedModularSymbols) = _
        rw [Finsupp.mapDomain_single]
        rfl
      rw [hs, he, he, hχ, hχ]))
  let c : homogeneousSubmodule (Fin 2) ℤ (2 - 2) →ₗ[ℤ] ℤ :=
    lcoeff ℤ 0 ∘ₗ (homogeneousSubmodule (Fin 2) ℤ (2 - 2)).subtype
  have hc (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ (2 - 2)) :
      c (ModularSymbols.polyRep ℤ (2 - 2) g P) = c P := by
    obtain ⟨P, hP⟩ := P
    have h0 : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1
      (Nat.le_zero.1 ((mem_homogeneousSubmodule _ _).1 hP).totalDegree_le)
    change coeff 0 (aeval _ P) = coeff 0 P
    rw [h0, aeval_C, algebraMap_eq]
  let φ : WeightExtendedModularSymbols 2 →ₗ[ℤ] ℤ :=
    TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ c e)
  have hφt (P : homogeneousSubmodule (Fin 2) ℤ (2 - 2)) (x : ExtendedModularSymbols) :
      φ (P ⊗ₜ x) = c P * e x := rfl
  have hφ (γ : Γ) : φ ∘ₗ (WeightExtendedModularSymbols.rep 2).comp Γ.subtype γ = φ :=
    TensorProduct.ext' fun P x => by
      change φ (ModularSymbols.polyRep ℤ (2 - 2) (γ : SL(2, ℤ)) P ⊗ₜ
        ExtendedModularSymbols.rep (γ : SL(2, ℤ)) x) = φ (P ⊗ₜ x)
      rw [hφt, hφt, hc, ← LinearMap.comp_apply e, hrep]
  let ψ := Representation.Coinvariants.lift _ φ hφ
  let ψ' : SubgroupExtendedModularSymbols 2 Γ →ₗ[ℤ] ℤ :=
    (Submodule.torsion ℤ _).liftQ ψ fun x hx => by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
      exact LinearMap.mem_ker.2 ((smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).1
        ((ψ.map_smul (a : ℤ) x).symm.trans ((congrArg ψ ha).trans (map_zero ψ))))
  intro h0
  have h1 := congrArg ψ' h0
  rw [map_zero] at h1
  change φ (one₀ ⊗ₜ ExtendedModularSymbols.symbol (cusp OnePoint.infty)
    (ofUpperHalfPlane UpperHalfPlane.I)) = 0 at h1
  have hc1 : c one₀ = 1 := coeff_zero_one
  have hχ1 : χ (ofUpperHalfPlane UpperHalfPlane.I) - χ (cusp OnePoint.infty) = 1 := rfl
  rw [hφt, he, hc1, hχ1, mul_one] at h1
  exact one_ne_zero h1

/-- `ι {α, β} = {α, β}` on weight-`2` symbols, the cusps read in `ℍ*`.
Catalogue: nt-con-the-natural-map-iota-from-ordinary-to-extended-modular-symbo. -/
theorem toExtended_symbol (α β : OnePoint ℚ) :
    ModularSymbols.toExtended (ModularSymbols.symbol α β) =
      ExtendedModularSymbols.symbol (cusp α) (cusp β) := by
  show (Submodule.Quotient.mk (Submodule.Quotient.mk
    (Finsupp.mapDomain (Prod.map cusp cusp) (Finsupp.single (α, β) 1))) :
      ExtendedModularSymbols) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- `ι : M_k(Γ) → 𝕄_k(Γ)` sends the class of `P {α, β}` to the class of `P {α, β}`.
Catalogue: nt-con-the-natural-map-iota-from-ordinary-to-extended-modular-symbo. -/
theorem toExtended_mk_tmul_symbol (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α β : OnePoint ℚ) :
    SubgroupModularSymbols.toExtended k Γ
      (SubgroupModularSymbols.mk k Γ (P ⊗ₜ ModularSymbols.symbol α β)) =
      SubgroupExtendedModularSymbols.mk k Γ
        (P ⊗ₜ ExtendedModularSymbols.symbol (cusp α) (cusp β)) := by
  show Submodule.mkQ _ (Representation.Coinvariants.mk _
    (P ⊗ₜ ModularSymbols.toExtended (ModularSymbols.symbol α β))) = _
  rw [toExtended_symbol]
  rfl

/-- `q(τ) = e^{2πiτ}`, the test function of the example below.
Catalogue: nt-def-period-pairing. -/
def qFun : ℍ → ℂ := fun τ => Complex.exp (2 * π * Complex.I * τ)

/-- `∫_w^{i∞} e^{2πiz} dz = i e^{2πiw} / (2π)` for `w ∈ ℍ` (along `w + i t`).
Catalogue: nt-def-period-pairing. -/
theorem periodIntegral_qFun (w : ℍ) :
    ExtendedModularSymbols.periodIntegral qFun 0 0 (ofUpperHalfPlane w) =
      Complex.exp (2 * π * Complex.I * w) * Complex.I / (2 * π) := by
  change (∫ t in Set.Ioi (0 : ℝ), qFun (UpperHalfPlane.ofComplex ((w : ℂ) + Complex.I * t)) *
      ((w : ℂ) + Complex.I * t) ^ 0 * Complex.I) + ∫ t in Set.Ioi (0 : ℝ),
        (0 : ℍ → ℂ) (UpperHalfPlane.ofComplex ((w : ℂ) + Complex.I * t)) *
          ((starRingEnd ℂ) (w : ℂ) - Complex.I * t) ^ 0 * -Complex.I = _
  have hcongr : Set.EqOn (fun t : ℝ => qFun (UpperHalfPlane.ofComplex ((w : ℂ) + Complex.I * t)) *
      ((w : ℂ) + Complex.I * t) ^ 0 * Complex.I)
      (fun t : ℝ => Complex.exp (2 * π * Complex.I * w) * Complex.I *
        Complex.exp ((-2 * π : ℂ) * t)) (Set.Ioi 0) := fun t ht => by
    have him : 0 < ((w : ℂ) + Complex.I * t).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add]
      exact add_pos w.im_pos ht
    have hz : ((UpperHalfPlane.ofComplex ((w : ℂ) + Complex.I * t) : ℍ) : ℂ) =
        (w : ℂ) + Complex.I * t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    have e : (2 * π * Complex.I * ((w : ℂ) + Complex.I * t) : ℂ) =
        2 * π * Complex.I * w + (-2 * π : ℂ) * t := by
      linear_combination (2 * (π : ℂ) * t) * Complex.I_sq
    simp only [qFun, hz, pow_zero, mul_one]
    rw [e, Complex.exp_add]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul, integral_exp_mul_complex_Ioi (by simp [Real.pi_pos]) 0]
  simp only [Pi.zero_apply, zero_mul, MeasureTheory.integral_zero, add_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]
  ring

/-- At a cusp the extended integral is the integral of §8.5 (Canon's `ModularSymbols.periodIntegral`
and `conjPeriodIntegral`), so the extended pairing extends the pairing of §8.5.
Catalogue: nt-def-period-pairing. -/
theorem periodIntegral_cusp (F₁ F₂ : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) :
    ExtendedModularSymbols.periodIntegral F₁ F₂ j (cusp α) =
      ModularSymbols.periodIntegral F₁ j α + ModularSymbols.conjPeriodIntegral F₂ j α := rfl

/-- The generator formula on `𝕄_k`: `⟨(F₁, F₂), P {w, z}⟩ = I_P(w) - I_P(z)`, where
`I_P(w) = ∫_w^{i∞}` of `P` against `(F₁, F₂)`, monomial by monomial
(so `∫_w^z = ∫_w^{i∞} - ∫_z^{i∞}`).
Catalogue: nt-def-period-pairing. -/
theorem period_tmul_symbol (k : ℕ) (F₁ F₂ : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) ℤ (k - 2))
    (w z : ℍ*) :
    WeightExtendedModularSymbols.period k F₁ F₂ (P ⊗ₜ ExtendedModularSymbols.symbol w z) =
      (basisMonomials (Fin 2) ℤ).constr ℤ
          (fun m => ExtendedModularSymbols.periodIntegral F₁ F₂ (m 0) w) (P : MvPolynomial _ ℤ) -
        (basisMonomials (Fin 2) ℤ).constr ℤ
          (fun m => ExtendedModularSymbols.periodIntegral F₁ F₂ (m 0) z)
            (P : MvPolynomial _ ℤ) := by
  change -(TensorProduct.lift (Finsupp.linearCombination ℤ fun w =>
    (basisMonomials (Fin 2) ℤ).constr ℤ
      (fun m => ExtendedModularSymbols.periodIntegral F₁ F₂ (m 0) w) ∘ₗ
        (homogeneousSubmodule (Fin 2) ℤ (k - 2)).subtype).flip
    (P ⊗ₜ ExtendedModularSymbols.toBoundary (ExtendedModularSymbols.symbol w z))) = _
  rw [toBoundary_symbol, TensorProduct.lift.tmul, LinearMap.flip_apply, map_sub,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    neg_sub]

/-- Weight `2`: `⟨(F₁, F₂), {w, z}⟩ = ∫_w^{i∞} - ∫_z^{i∞} = ∫_w^z` for all `w, z ∈ ℍ*` (this fixes
the sign and the orientation of the pairing).
Catalogue: nt-def-period-pairing. -/
theorem period_one₀_symbol (F₁ F₂ : ℍ → ℂ) (w z : ℍ*) :
    WeightExtendedModularSymbols.period 2 F₁ F₂ (one₀ ⊗ₜ ExtendedModularSymbols.symbol w z) =
      ExtendedModularSymbols.periodIntegral F₁ F₂ 0 w -
        ExtendedModularSymbols.periodIntegral F₁ F₂ 0 z := by
  have hb : basisMonomials (Fin 2) ℤ 0 = 1 := by rw [coe_basisMonomials]; rfl
  change -(TensorProduct.lift (Finsupp.linearCombination ℤ fun w =>
    (basisMonomials (Fin 2) ℤ).constr ℤ
      (fun m => ExtendedModularSymbols.periodIntegral F₁ F₂ (m 0) w) ∘ₗ
        (homogeneousSubmodule (Fin 2) ℤ (2 - 2)).subtype).flip
    (one₀ ⊗ₜ ExtendedModularSymbols.toBoundary (ExtendedModularSymbols.symbol w z))) = _
  rw [toBoundary_symbol, TensorProduct.lift.tmul, LinearMap.flip_apply, map_sub,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  change -((basisMonomials (Fin 2) ℤ).constr ℤ _ (1 : MvPolynomial (Fin 2) ℤ) -
    (basisMonomials (Fin 2) ℤ).constr ℤ _ (1 : MvPolynomial (Fin 2) ℤ)) = _
  rw [← hb, Module.Basis.constr_basis, Module.Basis.constr_basis, Finsupp.coe_zero,
    Pi.zero_apply, neg_sub]

/-- By the fundamental theorem of calculus, `⟨(q, 0), {w, z}⟩ = ∫_w^z e^{2πiτ} dτ = (q(z) - q(w)) / (2πi)` for
`w, z ∈ ℍ`, `q(τ) = e^{2πiτ}`.
Catalogue: nt-def-period-pairing. -/
theorem period_qFun_symbol (w z : ℍ) :
    WeightExtendedModularSymbols.period 2 qFun 0
        (one₀ ⊗ₜ ExtendedModularSymbols.symbol (ofUpperHalfPlane w) (ofUpperHalfPlane z)) =
      (qFun z - qFun w) / (2 * π * Complex.I) := by
  rw [period_one₀_symbol, periodIntegral_qFun, periodIntegral_qFun]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [qFun]
  field_simp
  linear_combination (Complex.exp (2 * π * Complex.I * w) - Complex.exp (2 * π * Complex.I * z)) *
    Complex.I_sq

/-- The pairing of §8.5 on a generator `P {α, β}`.
Catalogue: nt-def-period-pairing. -/
theorem weightModularSymbols_period_tmul_symbol (k : ℕ) (F₁ F₂ : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α β : OnePoint ℚ) :
    WeightModularSymbols.period k F₁ F₂ (P ⊗ₜ ModularSymbols.symbol α β) =
      (basisMonomials (Fin 2) ℤ).constr ℤ (fun m => ModularSymbols.periodIntegral F₁ (m 0) α +
          ModularSymbols.conjPeriodIntegral F₂ (m 0) α) (P : MvPolynomial _ ℤ) -
        (basisMonomials (Fin 2) ℤ).constr ℤ (fun m => ModularSymbols.periodIntegral F₁ (m 0) β +
          ModularSymbols.conjPeriodIntegral F₂ (m 0) β) (P : MvPolynomial _ ℤ) := by
  have hb : ModularSymbols.toBoundary (ModularSymbols.symbol α β) =
      Finsupp.single β 1 - Finsupp.single α 1 := by
    show Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
      Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (α, β) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  change -(TensorProduct.lift (Finsupp.linearCombination ℤ fun α =>
    (basisMonomials (Fin 2) ℤ).constr ℤ (fun m => ModularSymbols.periodIntegral F₁ (m 0) α +
      ModularSymbols.conjPeriodIntegral F₂ (m 0) α) ∘ₗ
        (homogeneousSubmodule (Fin 2) ℤ (k - 2)).subtype).flip
    (P ⊗ₜ ModularSymbols.toBoundary (ModularSymbols.symbol α β))) = _
  rw [hb, TensorProduct.lift.tmul, LinearMap.flip_apply, map_sub,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    neg_sub]

/-- `⟨F, ι x⟩ = ⟨F, x⟩`: restricted along `ι : M_k → 𝕄_k` the extended pairing is the pairing
of §8.5, for all `F₁, F₂` and `x ∈ M_k`.
Catalogue: nt-def-period-pairing.
Catalogue: nt-con-the-natural-map-iota-from-ordinary-to-extended-modular-symbo. -/
theorem period_toExtended (k : ℕ) (F₁ F₂ : ℍ → ℂ) (x : WeightModularSymbols k) :
    WeightExtendedModularSymbols.period k F₁ F₂
        (LinearMap.lTensor _ ModularSymbols.toExtended x) =
      WeightModularSymbols.period k F₁ F₂ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul P m =>
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    induction c using Finsupp.induction_linear with
    | zero => simp only [Submodule.Quotient.mk_zero, TensorProduct.tmul_zero, map_zero]
    | add a b ha hb =>
      simp only [Submodule.Quotient.mk_add, TensorProduct.tmul_add, map_add, ha, hb]
    | single p n =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
        TensorProduct.tmul_smul]
      simp only [map_zsmul]
      congr 1
      change WeightExtendedModularSymbols.period k F₁ F₂
        (P ⊗ₜ ModularSymbols.toExtended (ModularSymbols.symbol p.1 p.2)) =
          WeightModularSymbols.period k F₁ F₂ (P ⊗ₜ ModularSymbols.symbol p.1 p.2)
      rw [toExtended_symbol, period_tmul_symbol, weightModularSymbols_period_tmul_symbol]
      rfl

/-- The pairing on `𝕄_k(Γ)` descends `⟨(f₁, f₂), ·⟩`: its value on the class of `x ∈ 𝕄_k` is
`⟨(f₁, f₂), x⟩`.
Catalogue: nt-def-period-pairing. -/
theorem periodPairing_mk (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (f₁ : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (f₂ : CuspForm.antiholomorphicSpace Γ k)
    (h : ∀ γ : Γ, WeightExtendedModularSymbols.period k f₁ f₂ ∘ₗ
      (WeightExtendedModularSymbols.rep k).comp Γ.subtype γ =
        WeightExtendedModularSymbols.period k f₁ f₂) (x : WeightExtendedModularSymbols k) :
    SubgroupExtendedModularSymbols.periodPairing k Γ f₁ f₂ h
        (SubgroupExtendedModularSymbols.mk k Γ x) =
      WeightExtendedModularSymbols.period k f₁ f₂ x := rfl

/-- `Φ_f(x)(g) = ⟨g, x⟩`, the pairing of §8.5 with `g ∈ V_f` in the holomorphic slot.
Catalogue: nt-def-period-map. -/
theorem periodMap_mk_apply (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+} (f : ModularForm (Gamma1 N) k)
    (hf : ModularForm.PeriodLaws k Γ f) (x : WeightModularSymbols k)
    (g : ModularForm.galoisConjugateSpan f) :
    ModularForm.periodMap k Γ f hf (SubgroupModularSymbols.mk k Γ x) g =
      WeightModularSymbols.period k ⇑g.1 0 x := rfl

/-- `Φ_f(y)(g)` is Canon's `SubgroupModularSymbols.periodPairing` of `g` (as a cusp form for `Γ`)
against `y`, for every `y ∈ M_k(Γ)`.
Catalogue: nt-def-period-map. -/
theorem periodMap_eq_periodPairing (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) k) (hf : ModularForm.PeriodLaws k Γ f)
    (g : ModularForm.galoisConjugateSpan f) (f₁ : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : ⇑g.1 = ⇑f₁)
    (h : ∀ γ : Γ, WeightModularSymbols.period k f₁ (0 : CuspForm.antiholomorphicSpace Γ k) ∘ₗ
      (WeightModularSymbols.rep k).comp Γ.subtype γ = WeightModularSymbols.period k f₁
        (0 : CuspForm.antiholomorphicSpace Γ k)) (y : SubgroupModularSymbols k Γ) :
    ModularForm.periodMap k Γ f hf y g = SubgroupModularSymbols.periodPairing k Γ f₁ 0 h y := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  change WeightModularSymbols.period k ⇑g.1 0 x = WeightModularSymbols.period k f₁ 0 x
  rw [hg]

/-- `{α, α} = 0` in `M₂` (three copies form a 3-term relation, and torsion is killed).
Catalogue: nt-def-period-map. -/
theorem modularSymbols_symbol_self (α : OnePoint ℚ) : ModularSymbols.symbol α α = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_torsion_iff _).2
    ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩)
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨(α, α, α), by dsimp only; abel⟩

/-- Degenerate case: `Φ_f` vanishes on the class of `P {α, α}` (the empty path).
Catalogue: nt-def-period-map. -/
theorem periodMap_mk_tmul_symbol_self (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) k) (hf : ModularForm.PeriodLaws k Γ f)
    (P : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (α : OnePoint ℚ) :
    ModularForm.periodMap k Γ f hf
      (SubgroupModularSymbols.mk k Γ (P ⊗ₜ ModularSymbols.symbol α α)) = 0 := by
  rw [modularSymbols_symbol_self, TensorProduct.tmul_zero, map_zero, map_zero]

/-- Weight `2`: `Φ_f({α, β})(g) = ∫_α^{i∞} g - ∫_β^{i∞} g = ∫_α^β g(z) dz` for `g ∈ V_f` and all
cusps `α, β` (this fixes the sign and the orientation of `Φ_f`).
Catalogue: nt-def-period-map. -/
theorem periodMap_mk_one₀_symbol (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) (2 : ℕ)) (hf : ModularForm.PeriodLaws 2 Γ f) (α β : OnePoint ℚ)
    (g : ModularForm.galoisConjugateSpan f) :
    ModularForm.periodMap 2 Γ f hf
        (SubgroupModularSymbols.mk 2 Γ (one₀ ⊗ₜ ModularSymbols.symbol α β)) g =
      ModularSymbols.periodIntegral ⇑g.1 0 α - ModularSymbols.periodIntegral ⇑g.1 0 β := by
  have hb : basisMonomials (Fin 2) ℤ 0 = 1 := by rw [coe_basisMonomials]; rfl
  have hC (γ : OnePoint ℚ) : ModularSymbols.conjPeriodIntegral 0 0 γ = 0 := by
    induction γ using OnePoint.rec <;> simp [ModularSymbols.conjPeriodIntegral]
  rw [periodMap_mk_apply, weightModularSymbols_period_tmul_symbol]
  change (basisMonomials (Fin 2) ℤ).constr ℤ _ (1 : MvPolynomial (Fin 2) ℤ) -
    (basisMonomials (Fin 2) ℤ).constr ℤ _ (1 : MvPolynomial (Fin 2) ℤ) = _
  rw [← hb, Module.Basis.constr_basis, Module.Basis.constr_basis, Finsupp.coe_zero,
    Pi.zero_apply, hC, hC, add_zero, add_zero]

/-- The pairing against `(0, 0)` vanishes on `M_k`.
Catalogue: nt-def-period-map. -/
theorem period_zero_zero (k : ℕ) (x : WeightModularSymbols k) :
    WeightModularSymbols.period k 0 0 x = 0 := by
  have hI (j : ℕ) (α : OnePoint ℚ) : ModularSymbols.periodIntegral 0 j α = 0 := by
    induction α using OnePoint.rec <;> simp [ModularSymbols.periodIntegral]
  have hC (j : ℕ) (α : OnePoint ℚ) : ModularSymbols.conjPeriodIntegral 0 j α = 0 := by
    induction α using OnePoint.rec <;> simp [ModularSymbols.conjPeriodIntegral]
  have h0 : (basisMonomials (Fin 2) ℤ).constr ℤ (fun _ => (0 : ℂ)) = 0 := map_zero _
  have hB (y : WeightBoundarySymbols k) : WeightBoundarySymbols.period k 0 0 y = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | tmul P b =>
      induction b using Finsupp.induction_linear with
      | zero => rw [TensorProduct.tmul_zero, map_zero]
      | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, hb, hb', add_zero]
      | single α n =>
        rw [WeightBoundarySymbols.period]
        erw [TensorProduct.lift.tmul]
        rw [LinearMap.flip_apply, Finsupp.linearCombination_single]
        simp only [hI, hC, add_zero, h0, LinearMap.zero_comp, smul_zero, LinearMap.zero_apply]
  change -(WeightBoundarySymbols.period k 0 0 (WeightModularSymbols.boundary k x)) = 0
  rw [hB, neg_zero]

/-- `V_0 = 0`, since a cusp form with all `q`-expansion coefficients `τ(0) = 0` is `0`.
Catalogue: nt-def-period-map. -/
theorem galoisConjugateSpan_zero (N : ℕ+) (k : ℤ) (g : ModularForm.galoisConjugateSpan
    (0 : ModularForm (Gamma1 N) k)) : g = 0 := by
  obtain ⟨g, hg⟩ := g
  have h1 : (1 : ℝ) ∈ (Gamma1 (N : ℕ) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : g = 0 := by
    refine Submodule.span_induction (p := fun g _ => g = 0) ?_ rfl
      (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero]) (fun c _ _ ha => by rw [ha, smul_zero]) hg
    rintro g ⟨-, τ, hτ⟩
    refine (ModularForm.qExpansion_eq_zero_iff one_pos h1 g).1 (PowerSeries.ext fun n => ?_)
    rw [hτ n, (ModularForm.qExpansion_eq_zero_iff one_pos h1 (0 : ModularForm _ k)).2 rfl]
    simp
  exact Subtype.ext this

/-- Degenerate witness (`f = 0`, so `V_f = 0`) of `PeriodLaws` at `k = 2`, `Γ = Γ₁(11)`: it shows
the two fields are jointly satisfiable and clears nothing else.
Catalogue: nt-def-period-map. -/
theorem periodLaws_zero :
    ModularForm.PeriodLaws 2 (Gamma1 11) (0 : ModularForm (Gamma1 (11 : ℕ+)) (2 : ℕ)) where
  linear x := by
    have h (g : ModularForm.galoisConjugateSpan (0 : ModularForm (Gamma1 (11 : ℕ+)) (2 : ℕ))) :
        WeightModularSymbols.period 2 ⇑g.1 0 x = 0 := by
      rw [galoisConjugateSpan_zero _ _ g]
      exact period_zero_zero 2 x
    exact ⟨fun g g' => by rw [h, h, h, add_zero], fun c g => by rw [h, h, smul_zero]⟩
  invariant γ x g := by
    rw [galoisConjugateSpan_zero _ _ g]
    exact (period_zero_zero 2 _).trans (period_zero_zero 2 x).symm

/-- `Φ_f ⊗ ℚ` itself (with `V = V_f*`) is a rational period mapping.
Catalogue: nt-def-rational-period-mapping-theta-f. -/
theorem isRationalPeriodMap_self {k : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ+}
    {f : ModularForm (Gamma1 N) k} (hf : ModularForm.PeriodLaws k Γ f) :
    ModularForm.IsRationalPeriodMap hf ((ModularForm.periodMap k Γ f hf).liftBaseChange ℚ) := rfl

/-- The identity of `M_k(Γ; ℚ)` is a rational period mapping iff `Φ_f ⊗ ℚ` is injective.
Catalogue: nt-def-rational-period-mapping-theta-f. -/
theorem isRationalPeriodMap_id_iff {k : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ+}
    {f : ModularForm (Gamma1 N) k} (hf : ModularForm.PeriodLaws k Γ f) :
    ModularForm.IsRationalPeriodMap hf
      (LinearMap.id : SubgroupModularSymbols.OverRing k Γ ℚ →ₗ[ℚ] _) ↔
      Function.Injective ((ModularForm.periodMap k Γ f hf).liftBaseChange ℚ) := by
  rw [ModularForm.IsRationalPeriodMap, LinearMap.ker_id, eq_comm, LinearMap.ker_eq_bot]

/-- Only the kernel of `Θ` matters: `e ∘ Θ` is a rational period mapping iff `Θ` is, for any
injective `ℚ`-linear `e : V → W` (Stein: any map with the same kernel).
Catalogue: nt-def-rational-period-mapping-theta-f. -/
theorem isRationalPeriodMap_comp_iff {k : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ+}
    {f : ModularForm (Gamma1 N) k} (hf : ModularForm.PeriodLaws k Γ f) {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (Θ : SubgroupModularSymbols.OverRing k Γ ℚ →ₗ[ℚ] V) (e : V →ₗ[ℚ] W)
    (he : Function.Injective e) :
    ModularForm.IsRationalPeriodMap hf (e ∘ₗ Θ) ↔ ModularForm.IsRationalPeriodMap hf Θ := by
  rw [ModularForm.IsRationalPeriodMap, ModularForm.IsRationalPeriodMap,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 he)]

/-- `i_f(v + η v) + i_f(v - η v) = 2 i_f(v)`: the two outputs add to twice the periods.
Catalogue: nt-con-computing-phi-f-via-a-dual-eigenbasis-and-real-imaginary-par. -/
theorem periodRealImagParts_add {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℂ V]
    {d : ℕ} (Φ : M →ₗ[ℤ] Module.Dual ℂ V) (g : Fin d → V) (x : Fin d → M) (i j : Fin d) :
    ModularForm.periodRealImagParts Φ g x (.inl i) j +
      ModularForm.periodRealImagParts Φ g x (.inr i) j = 2 * Φ (x i) (g j) := by
  apply Complex.ext <;> simp [ModularForm.periodRealImagParts]

/-- `i_f(v + η v) - i_f(v - η v) = 2 conj(i_f(v))`.
Catalogue: nt-con-computing-phi-f-via-a-dual-eigenbasis-and-real-imaginary-par. -/
theorem periodRealImagParts_sub {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℂ V]
    {d : ℕ} (Φ : M →ₗ[ℤ] Module.Dual ℂ V) (g : Fin d → V) (x : Fin d → M) (i j : Fin d) :
    ModularForm.periodRealImagParts Φ g x (.inl i) j -
      ModularForm.periodRealImagParts Φ g x (.inr i) j = 2 * (starRingEnd ℂ) (Φ (x i) (g j)) := by
  apply Complex.ext <;> simp [ModularForm.periodRealImagParts]

/-- The matrix `(2 1; 1 1) ∈ SL(2, ℤ)` (`a ≠ d`, `c ≠ 0`).
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
def γ₀ : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The matrix `T = (1 1; 0 1)`.
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
def T₀ : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- For `γ = (a b; c d) = (2 1; 1 1)` and `k = 4`, `P = X² - XY - Y²` is fixed by Stein's action
`P(X, Y) ↦ P(d X - b Y, -c X + a Y) = P(X - Y, -X + 2Y)`.
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
theorem aeval_fixedPolynomial_γ₀ :
    aeval ![X 0 - X 1, -X 0 + 2 * X 1]
        (ModularSymbols.fixedPolynomial 4 γ₀ : MvPolynomial (Fin 2) ℤ) =
      (ModularSymbols.fixedPolynomial 4 γ₀ : MvPolynomial (Fin 2) ℤ) := by
  simp [γ₀, ModularSymbols.fixedPolynomial]
  ring

/-- For `T = (1 1; 0 1)` and `k = 4`, `P = -Y²` (the sign of the `b` term).
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
theorem fixedPolynomial_T₀ :
    (ModularSymbols.fixedPolynomial 4 T₀ : MvPolynomial (Fin 2) ℤ) = -X 1 ^ 2 := by
  simp [T₀, ModularSymbols.fixedPolynomial]

/-- In weight `2` the polynomial is `1`.
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
theorem fixedPolynomial_two (γ : SL(2, ℤ)) :
    (ModularSymbols.fixedPolynomial 2 γ : MvPolynomial (Fin 2) ℤ) = 1 := pow_zero _

/-- For even `k` and every `γ ∈ SL(2, ℤ)`, `γ P = P` in `ℤ[X,Y]_{k-2}` (Canon's `polyRep`), where
`P = (c X² + (d - a) X Y - b Y²)^((k-2)/2)`; the proof uses only `ad - bc = 1`.
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
theorem polyRep_fixedPolynomialOfEven {k : ℕ} (hk : Even k) (γ : SL(2, ℤ)) :
    ModularSymbols.polyRep ℤ (k - 2) γ (ModularSymbols.fixedPolynomialOfEven hk γ) =
      ModularSymbols.fixedPolynomialOfEven hk γ := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hC : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0) : MvPolynomial (Fin 2) ℤ) = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, hdet, map_one]
  apply Subtype.ext
  change aeval _ ((ModularSymbols.fixedPolynomial k γ : MvPolynomial (Fin 2) ℤ)) =
    (ModularSymbols.fixedPolynomial k γ : MvPolynomial (Fin 2) ℤ)
  simp only [ModularSymbols.fixedPolynomial, map_pow]
  congr 1
  simp only [map_add, map_mul, map_pow, map_neg, map_sub, aeval_C, aeval_X, algebraMap_eq,
    Int.cast_id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (C (γ 1 0) * X 0 ^ 2 + (C (γ 1 1) - C (γ 0 0)) * X 0 * X 1 -
    C (γ 0 1) * X 1 ^ 2) * hC

/-- `Φ_f` of an integral cuspidal symbol is `0` in `A_f(ℂ)`.
Catalogue: nt-def-modular-abelian-variety-2. -/
theorem periodMap_cuspidal_eq_zero (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) k) (hf : ModularForm.PeriodLaws k Γ f)
    {x : SubgroupModularSymbols k Γ} (hx : x ∈ SubgroupModularSymbols.cuspidal k Γ) :
    (QuotientAddGroup.mk (ModularForm.periodMap k Γ f hf x) :
      ModularForm.ModularAbelianVariety k Γ f hf) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨x, hx, rfl⟩

/-- For `γ ∈ Γ` and `P` with `γ P = P`, the period `Φ_f(P {α, γ α})` is `0` in `A_f(ℂ)`:
`P {α, γ α}` is cuspidal (Stein's use of the polynomial fixed by `γ`).
Catalogue: nt-def-modular-abelian-variety-2. -/
theorem periodMap_fixed_symbol_eq_zero (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) k) (hf : ModularForm.PeriodLaws k Γ f) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) (P : homogeneousSubmodule (Fin 2) ℤ (k - 2))
    (hP : ModularSymbols.polyRep ℤ (k - 2) γ P = P) (α : OnePoint ℚ) :
    (QuotientAddGroup.mk (ModularForm.periodMap k Γ f hf
      (SubgroupModularSymbols.mk k Γ (P ⊗ₜ ModularSymbols.symbol α (γ • α)))) :
        ModularForm.ModularAbelianVariety k Γ f hf) = 0 := by
  refine periodMap_cuspidal_eq_zero k Γ f hf (LinearMap.mem_ker.2 ?_)
  have hb : ModularSymbols.toBoundary (ModularSymbols.symbol α (γ • α)) =
      Finsupp.single (γ • α) 1 - Finsupp.single α 1 := by
    show Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
      Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (α, γ • α) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hr : WeightBoundarySymbols.rep k γ (P ⊗ₜ Finsupp.single α 1) =
      P ⊗ₜ Finsupp.single (γ • α) 1 := by
    show ModularSymbols.polyRep ℤ (k - 2) γ P ⊗ₜ
      Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ γ • ·) (Finsupp.single α 1) = _
    rw [hP, Finsupp.mapDomain_single]
    rfl
  change Submodule.mkQ _ (Representation.Coinvariants.mk _
    (P ⊗ₜ ModularSymbols.toBoundary (ModularSymbols.symbol α (γ • α)))) = 0
  have h := Representation.Coinvariants.mk_self_apply
    ((WeightBoundarySymbols.rep k).comp Γ.subtype) ⟨γ, hγ⟩ (P ⊗ₜ Finsupp.single α 1)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at h
  rw [hb, TensorProduct.tmul_sub, map_sub, map_sub, ← hr, h, sub_self]

/-- `M_k(Γ)` is countable (a quotient of `ℤ[X,Y]_{k-2} ⊗ ℤ[ℙ¹(ℚ)²]`).
Catalogue: nt-def-modular-abelian-variety-2. -/
theorem countable_subgroupModularSymbols (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    Countable (SubgroupModularSymbols k Γ) := by
  have : Countable (OnePoint ℚ) := inferInstanceAs (Countable (Option ℚ))
  have : Countable ModularSymbols :=
    ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)).countable
  have : Countable (MvPolynomial (Fin 2) ℤ) :=
    Function.Surjective.countable (f := fun c : (Fin 2 →₀ ℕ) →₀ ℤ =>
      (AddMonoidAlgebra.ofCoeff c : MvPolynomial (Fin 2) ℤ)) fun p =>
        ⟨AddMonoidAlgebra.coeff p, rfl⟩
  have : Countable (WeightModularSymbols k) := by
    refine Function.Surjective.countable
      (f := fun l : List (homogeneousSubmodule (Fin 2) ℤ (k - 2) × ModularSymbols) =>
        (l.map fun p => p.1 ⊗ₜ[ℤ] p.2).sum) fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨[], rfl⟩
    | tmul P m => exact ⟨[(P, m)], by simp⟩
    | add x y hx hy =>
      obtain ⟨l₁, rfl⟩ := hx
      obtain ⟨l₂, rfl⟩ := hy
      exact ⟨l₁ ++ l₂, by simp only [List.map_append, List.sum_append]⟩
  exact ((Submodule.mkQ_surjective _).comp
    (Representation.Coinvariants.mk_surjective _)).countable

/-- Non-collapse: `A_f(ℂ) ≠ 0` whenever `V_f ≠ 0`, since `Φ_f(S_k(Γ))` is countable and a nonzero
`V_f* = Hom_ℂ(V_f, ℂ)` is not.
Catalogue: nt-def-modular-abelian-variety-2. -/
theorem nontrivial_modularAbelianVariety (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) k) (hf : ModularForm.PeriodLaws k Γ f)
    [Nontrivial (ModularForm.galoisConjugateSpan f)] :
    Nontrivial (ModularForm.ModularAbelianVariety k Γ f hf) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : ModularForm.galoisConjugateSpan f)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  have := countable_subgroupModularSymbols k Γ
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have hsurj : Function.Surjective (ModularForm.periodMap k Γ f hf) := fun ψ => by
    obtain ⟨x, -, hx⟩ := (QuotientAddGroup.eq_zero_iff ψ).1
      (Subsingleton.elim (QuotientAddGroup.mk ψ : ModularForm.ModularAbelianVariety k Γ f hf) 0)
    exact ⟨x, hx⟩
  have := hsurj.countable
  have hinj : Function.Injective fun c : ℂ => c • φ := fun c d h => by
    have h' := LinearMap.congr_fun h v
    simp only [LinearMap.smul_apply, smul_eq_mul] at h'
    exact mul_right_cancel₀ hφ h'
  have := hinj.countable
  exact not_countable_complex Set.countable_univ

/-- Degenerate case: for `f = 0`, `V_f = 0`, so `A_f(ℂ) = 0`.
Catalogue: nt-def-modular-abelian-variety-2. -/
theorem subsingleton_modularAbelianVariety_zero (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (hf : ModularForm.PeriodLaws k Γ (0 : ModularForm (Gamma1 N) k)) :
    Subsingleton (ModularForm.ModularAbelianVariety k Γ 0 hf) := by
  have : Subsingleton (Module.Dual ℂ
      (ModularForm.galoisConjugateSpan (0 : ModularForm (Gamma1 N) k))) :=
    ⟨fun φ ψ => LinearMap.ext fun g => by rw [galoisConjugateSpan_zero N k g, map_zero, map_zero]⟩
  exact (QuotientAddGroup.mk'_surjective _).subsingleton

end ModularSymbols.PeriodSanity
