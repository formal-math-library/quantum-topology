import Canon.Models.QuantumSl2H.Deform
import Canon.Models.QuantumSl2H.RTrunc
import Canon.Models.QuantumSl2H.Completed
import Canon.Models.QuantumSl2H.Topological

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RibbonAlg

/-- `R = exp(h H ⊗ H/16) Σₘ θₘ Fᵐ ⊗ Eᵐ ∈ 𝕌 ⊗̂ 𝕌`. -/
def rMat : UU ⊗̂[ℚ] UU := AdicCompletion.mk 𝔥 _ ⟨rTrunc Fq, rTrunc_isAdicCauchy Fq⟩

/-- `S` has the Drinfeld–Jimbo values on `E`, `F`, `H` and is anti-multiplicative. -/
structure AntipodeHyp (𝓗 : TopologicalHopfAlgebra ℚ UU) : Prop where
  gen : 𝓗.antipode H = -H ∧ 𝓗.antipode E = -(Kinv * E) ∧ 𝓗.antipode Fq = -(Fq * K)
  mul : ∀ x y : UU, 𝓗.antipode (x * y) = 𝓗.antipode y * 𝓗.antipode x

variable (𝓗 : TopologicalHopfAlgebra ℚ UU)

/-- The finite-level map `a ⊗ b ↦ S(a) K⁻¹ b` on `𝕌 ⊗ 𝕌`. -/
def ribbonMap : UU ⊗[ℚ⟦X⟧] UU →ₗ[ℚ⟦X⟧] UU :=
  LinearMap.mul' ℚ⟦X⟧ UU ∘ₗ
    TensorProduct.map (LinearMap.mulRight ℚ⟦X⟧ (balancedUnit : UU) ∘ₗ 𝓗.antipode) LinearMap.id

/-- The map `x ↦ μ((S(-) K⁻¹ ⊗̂ id) x)` of the library's `ribbonElement`. -/
def ribbonMapC : UU ⊗̂[ℚ] UU →ₗ[ℚ⟦X⟧] UU :=
  𝓗.mul ∘ₗ tensorMap (ιc UU ∘ₗ LinearMap.mulRight _ (balancedUnit : UU) ∘ₗ 𝓗.antipode) (ιc UU)

theorem ribbonElement_eq (R : UU ⊗̂[ℚ] UU) :
    𝓗.ribbonElement R balancedUnit = ribbonMapC 𝓗 R := rfl

theorem cmap_of {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] (f : M →ₗ[ℚ⟦X⟧] N) (x : M) :
    CompletedTensorProduct.map f (ιc M x) = ιc N (f x) :=
  AdicCompletion.map_of _ _ _

theorem extend_of {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] (f : M →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 N) (x : M) :
    extend f (ιc M x) = f x := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  simp only [extend, LinearMap.coe_comp, Function.comp_apply, cmap_of, LinearEquiv.coe_coe,
    AdicCompletion.ofLinearEquiv_symm_of]

theorem mul_of (t : UU ⊗[ℚ⟦X⟧] UU) : 𝓗.mul (ιc _ t) = LinearMap.mul' ℚ⟦X⟧ UU t := by
  have := 𝓗.isAdicComplete
  simp only [TopologicalHopfAlgebra.mul, LinearMap.coe_comp, Function.comp_apply, cmap_of,
    TopologicalHopfAlgebra.ofCompletion, LinearEquiv.coe_coe,
    AdicCompletion.ofLinearEquiv_symm_of]

theorem ribbonMapC_of (t : UU ⊗[ℚ⟦X⟧] UU) : ribbonMapC 𝓗 (ιc _ t) = ribbonMap 𝓗 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a b =>
    rw [ribbonMapC, LinearMap.comp_apply, tensorMap, extend_of, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
      Completed.tensor_of_tmul_of, mul_of]
    rfl

theorem rMat_sub_mem (N : ℕ) :
    rMat - ιc _ (rTrunc Fq N) ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗̂[ℚ] UU)) :=
  Completed.sub_of_mem rfl

/-- The coefficients of `ribbon` below `N` are those of `Σ S(α) K⁻¹ β` over the truncation
`R_N` of `R`. -/
theorem coeff_ribbonElement {k N : ℕ} (hk : k < N) :
    coeff k (𝓗.ribbonElement rMat balancedUnit) = coeff k (ribbonMap 𝓗 (rTrunc Fq N)) := by
  rw [ribbonElement_eq, ← ribbonMapC_of, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact (mem_pow_smul_top_iff N _).1
    (Completed.map_mem_pow_smul_top (ribbonMapC 𝓗) (rMat_sub_mem N)) k hk

/-- `S(1) = 1`, from anti-multiplicativity and surjectivity of `S`. -/
theorem AntipodeHyp.map_one {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) :
    𝓗.antipode 1 = 1 := by
  obtain ⟨y, hy⟩ := 𝓗.antipode_bijective.2 1
  have := hS.mul y 1
  rwa [mul_one, hy, mul_one, eq_comm] at this

theorem AntipodeHyp.map_pow {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) (x : UU)
    (n : ℕ) : 𝓗.antipode (x ^ n) = 𝓗.antipode x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hS.map_one]
  | succ n ih => rw [pow_succ, hS.mul, ih, pow_succ']

/-- The truncated ribbon element `Σ_{j, m ≤ N} (hʲ/(16ʲ j!)) θₘ (-F K)ᵐ (-H)ʲ K⁻¹ Hʲ Eᵐ`. -/
def ribbonTrunc (N : ℕ) : UU :=
  ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
    (X ^ j * C ((1 / 16 : ℚ) ^ j / j.factorial) * thetaCoeff m) •
      ((-(Fq * K)) ^ m * (-H) ^ j * Kinv * (H ^ j * E ^ m))

theorem ribbonMap_rTrunc {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) (N : ℕ) :
    ribbonMap 𝓗 (rTrunc Fq N) = ribbonTrunc N := by
  simp only [rTrunc, ribbonTrunc, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  congr 1
  simp only [ribbonMap, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.mulRight_apply, LinearMap.id_apply, hS.mul, hS.map_pow,
    hS.gen.1, hS.gen.2.2]
  rfl

/-- The coefficients of `Σ S(α) K⁻¹ β` below `N` are those of `ribbonTrunc N`. -/
theorem coeff_ribbonElement_eq {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗)
    {k N : ℕ} (hk : k < N) :
    coeff k (𝓗.ribbonElement rMat balancedUnit) = coeff k (ribbonTrunc N) := by
  rw [coeff_ribbonElement 𝓗 hk, ribbonMap_rTrunc hS]

/-- The substitution `h ↦ h a`: `Σₙ pₙ hⁿ ↦ Σₙ pₙ hⁿ aⁿ`, for `a ∈ U(sl₂)`. -/
def evalU (a : U) (p : ℚ⟦X⟧) : UU := mk fun n => coeff n p • a ^ n

theorem evalU_mul (a : U) (p q : ℚ⟦X⟧) : evalU a (p * q) = evalU a p * evalU a q := by
  ext n
  simp only [evalU, coeff_mk, coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [smul_mul_smul_comm, ← pow_add, hx]

theorem evalU_one (a : U) : evalU a 1 = 1 := by
  ext n
  rcases n with _ | n <;> simp [evalU, coeff_one]

theorem evalU_exp_mul_exp (a : U) (s t : ℚ) :
    evalU a (rescale s (exp ℚ)) * evalU a (rescale t (exp ℚ)) =
      evalU a (rescale (s + t) (exp ℚ)) := by
  rw [← evalU_mul, exp_mul_exp_eq_exp_add]

theorem evalU_exp_zero (a : U) : evalU a (rescale 0 (exp ℚ)) = 1 := by
  rw [← evalU_one]
  congr 1
  ext n
  rcases n with _ | n <;> simp [coeff_one]

/-- A series whose coefficients commute with those of `x` commutes with `x`. -/
theorem commute_of_coeff {s x : UU} (h : ∀ i j, Commute (coeff i s) (coeff j x)) :
    Commute s x := by
  show s * x = x * s
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact (h p.2 p.1).eq

theorem commute_evalU {a : U} (ha : ∀ u : U, Commute a u) (p : ℚ⟦X⟧) (x : UU) :
    Commute (evalU a p) x :=
  commute_of_coeff fun i j => by
    simp only [evalU, coeff_mk]
    exact ((ha _).pow_left i).smul_left _

end RibbonAlg

open RibbonAlg

/-- The classical Casimir `c = fe + H(H+2)/4 ∈ U(sl₂)`; it acts on `V_λ` by `λ(λ+2)/4`. -/
def casU : U := fU * eU + (1 / 4 : ℚ) • (hU * (hU + 2))

/-- `c = (μ - 1)/4` with `μ = 4fe + (H+1)²` (`Deform.muU`). -/
theorem casU_eq : casU = (1 / 4 : ℚ) • (Deform.muU - 1) := by
  rw [casU, Deform.four_fe, Deform.nu, Deform.hA, ← smul_add, map_one]
  congr 1
  noncomm_ring

/-- `c` is central in `U(sl₂)`. -/
theorem commute_casU (u : U) : Commute casU u := by
  rw [casU_eq]
  exact ((Deform.commute_muU u).sub_left (Commute.one_left u)).smul_left _

/-- `exp(-h c/4) = Σₙ (-1/4)ⁿ hⁿ cⁿ / n!`; the ribbon element equals it (`ribbon_eq_expCas`).
On `V_λ` it acts by `v^{-λ(λ+2)/2}`, `v = e^{h/8}`. -/
def expCas : UU := evalU casU (rescale (-1 / 4 : ℚ) (exp ℚ))

theorem coeff_expCas (n : ℕ) :
    coeff n expCas = ((-1 / 4 : ℚ) ^ n / n.factorial) • casU ^ n := by
  simp [expCas, evalU, coeff_rescale, coeff_exp, div_eq_mul_inv]

/-- `exp(-h c/4)` is central. -/
theorem commute_expCas (x : UU) : Commute expCas x :=
  commute_evalU commute_casU _ x

/-- `exp(-h c/4)` is a unit, with inverse `exp(h c/4)`. -/
theorem expCas_mul_inv : expCas * evalU casU (rescale (1 / 4 : ℚ) (exp ℚ)) = 1 := by
  rw [expCas, evalU_exp_mul_exp]
  norm_num [evalU_exp_zero, evalU_one]

theorem isUnit_expCas : IsUnit expCas :=
  ⟨⟨expCas, _, expCas_mul_inv, by rw [← (commute_expCas _).eq]; exact expCas_mul_inv⟩, rfl⟩

/-- `c ≠ 0`: in the adjoint representation `c · e = 2e`. -/
theorem casU_ne_zero : casU ≠ 0 := by
  intro h
  have h1 : ∀ x : L, UniversalEnvelopingAlgebra.lift ℚ (LieAlgebra.ad ℚ L)
      (UniversalEnvelopingAlgebra.ι ℚ x) = LieAlgebra.ad ℚ L x :=
    fun x => UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
  have h2 := congrArg (fun u => UniversalEnvelopingAlgebra.lift ℚ (LieAlgebra.ad ℚ L) u eL) h
  simp only [casU, map_add, map_mul, map_smul, h1, map_zero] at h2
  simp [LieAlgebra.ad_apply, lie_h_e, smul_smul, map_ofNat, Module.End.ofNat_apply] at h2
  have := congrArg (fun x : L => x.1 0 1) h2
  norm_num [eL] at this

/-- Separation: `exp(-h c/4) ≠ 1`, the ribbon element of the cocommutative model. -/
theorem expCas_ne_one : expCas ≠ 1 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [coeff_expCas, coeff_one] at h1
  norm_num at h1
  exact casU_ne_zero h1

end UhSl2
