/-
The deformed Drinfeld tensor product of two modules in terms of the pair of their representations.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopUnique
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModeIntegral
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepMap
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepLog

/-!
# The loop currents of a tensor product

`RepPair.loopTensorX π P K c s ε i k` is the current `x^ε_{i,k}` of the deformed Drinfeld tensor
product `ζ = exp (2πis)` of the loop modules of the two representations, as a sum of Taylor
coefficients: the contour integrals of the definition are sums over the poles of the Yangian
currents.

## Main results

* `QuantumGroup.GTL.isDrinfeldTensor_loopTensor`
-/

noncomputable section

open Filter Topology Finset
open scoped TensorProduct Matrix.Norms.Operator ModuleCat Pointwise

namespace QuantumGroup.GTL

open Yangian

universe u v w

section Value

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {L : M →ₗ[ℂ] N}

/-- An injective linear map keeps the generating polynomials. -/
theorem isGeneratingPoly_map_iff (hL : Function.Injective L) (g : Polynomial ℂ) (c : ℕ → M) :
    LinearRecurrence.IsGeneratingPoly g (fun r => L (c r)) ↔
      LinearRecurrence.IsGeneratingPoly g c := by
  simp only [isGeneratingPoly_iff, ← map_evalSeq, map_eq_zero_iff L hL]

/-- An injective linear map keeps the poles. -/
theorem poles_map (hL : Function.Injective L) (c : ℕ → M) :
    RationalSeries.poles (fun r => L (c r)) = RationalSeries.poles c := by
  simp only [RationalSeries.poles, isGeneratingPoly_map_iff hL]

/-- An injective linear map commutes with the values. -/
theorem value_map (hL : Function.Injective L) (c : ℕ → M) (z : ℂ) :
    RationalSeries.value (fun r => L (c r)) z = L (RationalSeries.value c z) := by
  have hp : (fun g : Polynomial ℂ =>
      LinearRecurrence.IsGeneratingPoly g (fun r => L (c r)) ∧ g.eval z ≠ 0) =
      fun g => LinearRecurrence.IsGeneratingPoly g c ∧ g.eval z ≠ 0 := by
    simp only [isGeneratingPoly_map_iff hL]
  have hc : ∀ {r t : Polynomial ℂ → Prop}, r = t → ∀ (h : ∃ g, r g) (h' : ∃ g, t g),
      h.choose = h'.choose := by rintro r _ rfl h h'; rfl
  unfold RationalSeries.value
  by_cases h : ∃ g : Polynomial ℂ, LinearRecurrence.IsGeneratingPoly g c ∧ g.eval z ≠ 0
  · have h' : ∃ g : Polynomial ℂ,
        LinearRecurrence.IsGeneratingPoly g (fun r => L (c r)) ∧ g.eval z ≠ 0 :=
      h.imp fun g hg => (congrFun hp g).mpr hg
    rw [dif_pos h, dif_pos h', hc hp h' h]
    simp [RationalSeries.numerator, Polynomial.sum, map_sum]
  · rw [dif_neg h, dif_neg fun h' => h (h'.imp fun g hg => (congrFun hp g).mp hg), map_zero]

/-- A rational series is analytic off the points of a bound. -/
theorem IsAdapted.analyticAt_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℕ → E} {Q : Finset ℂ} {K : ℕ} (hc : IsAdapted c Q K) {w : ℂ} (hw : w ∉ Q) :
    AnalyticAt ℂ (RationalSeries.value c) w := by
  have han : AnalyticAt ℂ (fun z => evalSeq c (resolvent Q K z)) w := by
    simp only [evalSeq_resolvent]
    exact Finset.analyticAt_fun_sum _ fun q hq => Finset.analyticAt_fun_sum _ fun l _ =>
      (((analyticAt_id.sub analyticAt_const).pow _).inv
        (pow_ne_zero _ (sub_ne_zero.2 fun (e : w = q) => hw (e ▸ hq)))).smul analyticAt_const
  refine han.congr ?_
  filter_upwards [(Q.finite_toSet.isClosed.isOpen_compl).mem_nhds (x := w) hw] with z hz
  exact (hc.value_eq hz).symm

end Value

section Current

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ}

variable (ρ P K) in
/-- The functions whose coefficients give the modes of a loop current. -/
def currentGen (c : Bool → I → ℂ) (ε : Bool) (i : I) (p : ℂ) (l : ℕ) (u : ℂ) : A :=
  (c ε i * ħ) • ((gCartan ρ P K (sgn ε) i u : A) * xPart ρ P K ε i p l)

/-- They are analytic at the poles. -/
theorem IsPoleBound.analyticAt_currentGen (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (c : Bool → I → ℂ) (ε : Bool) :
    ∀ p ∈ P i, ∀ l, AnalyticAt ℂ (currentGen ρ P K c ε i p l) p := fun _ hp _ =>
  ((analyticAt_incl ((h.isRegular_xiCartan i).analyticAt_regProd (sgn_eq_one_or ε)
    (mem_regSet_of_mem hP (sgn_eq_one_or ε) hp))).fun_mul analyticAt_const).fun_const_smul

/-- **The modes of a loop current.** -/
theorem IsPoleBound.loopX_natCast (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (c : Bool → I → ℂ) (ε : Bool) (r : ℕ) :
    loopX ρ P K c ε i r = modeSeq (P i) K (currentGen ρ P K c ε i) r := by
  simp only [loopX, applyFun, modeSeq, smul_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
  have hj : AnalyticAt ℂ (fun u => (current ρ P K ε i ((r : ℤ) : ℂ) u : A)) p :=
    analyticAt_incl (h.analyticAt_current hP ε _ hp)
  set R := (ContinuousLinearMap.mul ℂ A).flip (xPart ρ P K ε i p l)
  have e : (fun u => cycExp u ^ r • currentGen ρ P K c ε i p l u) = fun u =>
      (c ε i * ħ) • R (current ρ P K ε i ((r : ℤ) : ℂ) u : A) := by
    funext u
    simp only [currentGen, R, current, SetLike.val_smul, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', smul_mul_assoc, Int.cast_natCast]
    rw [smul_comm, show cycExp (r * u) = cycExp u ^ r by
      simp only [cycExp, ← Complex.exp_nat_mul]; ring_nf]
  rw [e, jet_smul (f := fun u => R (current ρ P K ε i ((r : ℤ) : ℂ) u : A))
    ((R.analyticAt _).comp hj), jet_clm R hj]
  rfl

end Current

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

section Pair

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  (π : RepPair C ħ R) (P : Bool → I → Finset ℂ) (K : ℕ)

/-- **The loop currents of the tensor product.** -/
def RepPair.loopTensorX (c : Bool → I → ℂ) (s : ℂ) : Bool → I → ℤ → R
  | true, i, k => cycExp (k * s) • loopX (π.rep true) (P true) K c true i k +
      (c true i * ħ) • applyFun (π.rep false) (P false) K true i fun u =>
        ((cycExp (k * u) • (π.incl false (gCartan (π.rep false) (P false) K 1 i u) *
          π.incl true (sCartan (π.rep true) (P true) K i (u - s))) : π.cartan) : R)
  | false, i, k => loopX (π.rep false) (P false) K c false i k +
      (c false i * ħ) • applyFun (π.rep true) (P true) K false i fun u =>
        ((cycExp (k * (u + s)) • (π.incl true (gCartan (π.rep true) (P true) K (-1) i u) *
          π.incl false (sCartan (π.rep false) (P false) K i (u + s))) : π.cartan) : R)

end Pair

section Coefficients

variable {R A₁ A₂ : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  [NormedRing A₁] [NormedAlgebra ℂ A₁] [FiniteDimensional ℂ A₁] [NormedRing A₂]
  [NormedAlgebra ℂ A₂] [FiniteDimensional ℂ A₂] {π : RepPair C ħ R} {P : Bool → I → Finset ℂ}
  {K : ℕ} {c : Bool → I → ℂ} {ρ₁ : Yangian C ħ →ₐ[ℂ] A₁} {ρ₂ : Yangian C ħ →ₐ[ℂ] A₂}
  {Φ₁ : A₁ →ₐ[ℂ] R} {Φ₂ : A₂ →ₐ[ℂ] R}
  (e₁ : π.rep true = Φ₁.comp ρ₁) (e₂ : π.rep false = Φ₂.comp ρ₂)
  (h₁ : IsPoleBound ρ₁ (P true) K) (h₂ : IsPoleBound ρ₂ (P false) K)
  (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ))
  (hcomm : ∀ a b, Commute (Φ₁ a) (Φ₂ b)) {Λ : R →ₗ[ℂ] ℂ} {L₁ : A₁ →ₗ[ℂ] ℂ} {L₂ : A₂ →ₗ[ℂ] ℂ}
  (hΛ : ∀ a b, Λ (Φ₁ a * Φ₂ b) = L₁ a * L₂ b) {s : ℂ} {i : I}

include e₁ e₂ h₁ h₂ hP hcomm hΛ

/-- **The raising operators**, by their coefficients. -/
theorem eventually_coeff_loopTensorX_true
    (hs : ∀ p ∈ P false i, p - s ∈ perSet (P true i)) (k : ℤ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Λ (π.loopTensorX P K c s true i k) =
      cycExp s ^ k * L₁ (loopX ρ₁ (P true) K c true i k) * L₂ 1 +
        ∑ᶠ p ∈ RationalSeries.poles (modeSeq (P false i) K (currentGen ρ₂ (P false) K c true i)),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
            z ^ k * L₁ ((loopPsi ρ₁ (P true) K true i 0 + RationalSeries.value
                (fun n => loopPsi ρ₁ (P true) K true i (n + 1)) (z / cycExp s) : cartan ρ₁) : A₁) *
              L₂ (RationalSeries.value
                (modeSeq (P false i) K (currentGen ρ₂ (P false) K c true i)) z) := by
  classical
  set l₁ : A₁ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap L₁
  set l₂ : A₂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap L₂
  set f : ℂ → ℂ := fun z => z ^ k * l₁ ((loopPsi ρ₁ (P true) K true i 0 + RationalSeries.value
    (fun n => loopPsi ρ₁ (P true) K true i (n + 1)) (z / cycExp s) : cartan ρ₁) : A₁) with hfdef
  have hdiv : ∀ u, cycExp u / cycExp s = cycExp (u - s) := fun u => by
    rw [sub_eq_add_neg, cycExp_add, cycExp_neg, div_eq_mul_inv]
  have hf : ∀ p ∈ P false i, AnalyticAt ℂ f (1 * cycExp p) := fun p hp => by
    rw [one_mul]
    exact (analyticAt_id.zpow (cycExp_ne_zero p)).fun_mul ((l₁.analyticAt _).comp
      (analyticAt_incl (analyticAt_const.fun_add (((h₁.isAdapted_loopPsi
        (hP true i)).analyticAt_value (cycExp_notMem_image (hs p hp))).comp_of_eq
          (f := fun z => z / cycExp s) (by fun_prop) (hdiv p)))))
  filter_upwards [eventually_finsum_circleIntegral_modeSeq (K := K) (hP false i)
    (h₂.analyticAt_currentGen (hP false i) c true)
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearComp (ContinuousLinearMap.id ℂ ℂ) l₂) one_ne_zero hf]
    with ε hε
  simp only [one_mul, div_one, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply] at hε
  refine Eq.trans ?_ (congrArg₂ (· + ·) rfl hε).symm
  rw [RepPair.loopTensorX, map_add, map_smul, map_smul]
  congr 1
  · rw [e₁, ← h₁.map_loopX Φ₁ c (hP true i), ← mul_one (Φ₁ _), ← map_one Φ₂, hΛ, smul_eq_mul,
      show cycExp (k * s) = cycExp s ^ k by
        simp only [cycExp, ← Complex.exp_int_mul]; ring_nf]
    exact (mul_assoc _ _ _).symm
  · simp only [applyFun, map_sum, smul_sum]
    refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
    have hη : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := .inl rfl
    set G : ℂ → R := fun u => cycExp (k * u) •
      ((gCartan (π.rep false) (P false) K 1 i u : R) *
        (sCartan (π.rep true) (P true) K i (u - s) : R)) with hG
    have hrep₁ : IsPoleBound (π.rep true) (P true) K := e₁ ▸ h₁.comp Φ₁
    have hrep₂ : IsPoleBound (π.rep false) (P false) K := e₂ ▸ h₂.comp Φ₂
    have hGa : AnalyticAt ℂ G p :=
      ((analyticAt_cycExp _).comp_of_eq (f := fun u => (k : ℂ) * u) (by fun_prop) rfl).fun_smul
        ((analyticAt_incl ((hrep₂.isRegular_xiCartan i).analyticAt_regProd hη
          (mem_regSet_of_mem (hP false i) hη hp))).fun_mul (analyticAt_incl
            (((hrep₁.isRegular_xiCartan i).analyticAt_monodromy (hs p hp)).comp_of_eq
              (f := fun u => u - s) (by fun_prop) rfl)))
    set x₂ := xPart (π.rep false) (P false) K true i p l with hx₂
    set L : R →L[ℂ] ℂ :=
      (LinearMap.toContinuousLinearMap Λ).comp ((ContinuousLinearMap.mul ℂ R).flip x₂) with hL
    rw [show (c true i * ħ) • Λ (jet (fun u => ((cycExp (k * u) •
        (π.incl false (gCartan (π.rep false) (P false) K 1 i u) *
          π.incl true (sCartan (π.rep true) (P true) K i (u - s))) : π.cartan) : R)) p l * x₂) =
      (c true i * ħ) • L (jet G p l) from rfl,
      ← jet_clm L hGa, ← jet_smul (f := fun u => L (G u)) ((L.analyticAt _).comp hGa)]
    refine jet_congr ?_ l
    filter_upwards [(isOpen_regSet hη (P false i)).mem_nhds
        (mem_regSet_of_mem (hP false i) hη hp),
      (show ContinuousAt (fun u => u - s) p by fun_prop).eventually
        ((isOpen_perSet (P true i)).eventually_mem (hs p hp))] with u hu hu'
    have hu2 : u - s ∈ perSet (P true i) := hu'
    rw [show f (cycExp u) = cycExp u ^ k * l₁ (sCartan ρ₁ (P true) K i (u - s) : A₁) by
      simp only [hfdef, hdiv, ← h₁.sCartan_eq_value (hP true i) hu2]]
    simp only [hL, hG, hx₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', LinearMap.coe_toContinuousLinearMap',
      map_smul, smul_eq_mul]
    rw [e₁, e₂, ← h₁.cartanMap_sCartan Φ₁ i hu2, ← h₂.cartanMap_gCartan Φ₂ hη i hu,
      coe_cartanMap, coe_cartanMap, ← map_xPart, ← (hcomm _ _).eq, mul_assoc (Φ₁ _), ← map_mul Φ₂, hΛ]
    simp only [currentGen, map_smul, smul_eq_mul, show sgn true = 1 from rfl, l₁, l₂,
      LinearMap.coe_toContinuousLinearMap']
    rw [show cycExp (k * u) = cycExp u ^ k by
      simp only [cycExp, ← Complex.exp_int_mul]; ring_nf]
    ring

/-- **The lowering operators**, by their coefficients. -/
theorem eventually_coeff_loopTensorX_false
    (hs : ∀ p ∈ P true i, p + s ∈ perSet (P false i)) (k : ℤ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Λ (π.loopTensorX P K c s false i k) =
      L₁ 1 * L₂ (loopX ρ₂ (P false) K c false i k) +
        ∑ᶠ p ∈ RationalSeries.poles (modeSeq (P true i) K (currentGen ρ₁ (P true) K c false i)),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(cycExp s * p, ε),
            z ^ k * (cycExp s)⁻¹ * L₂ ((loopPsi ρ₂ (P false) K true i 0 + RationalSeries.value
                (fun n => loopPsi ρ₂ (P false) K true i (n + 1)) z : cartan ρ₂) : A₂) *
              L₁ (RationalSeries.value
                (modeSeq (P true i) K (currentGen ρ₁ (P true) K c false i)) (z / cycExp s)) := by
  classical
  set l₁ : A₁ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap L₁
  set l₂ : A₂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap L₂
  set f : ℂ → ℂ := fun z => z ^ k * (cycExp s)⁻¹ * l₂ ((loopPsi ρ₂ (P false) K true i 0 +
    RationalSeries.value (fun n => loopPsi ρ₂ (P false) K true i (n + 1)) z : cartan ρ₂) : A₂)
    with hfdef
  have hmul : ∀ u, cycExp s * cycExp u = cycExp (u + s) := fun u => by
    rw [cycExp_add, mul_comm]
  have hf : ∀ p ∈ P true i, AnalyticAt ℂ f (cycExp s * cycExp p) := fun p hp => by
    rw [hmul]
    exact ((analyticAt_id.zpow (cycExp_ne_zero _)).fun_mul analyticAt_const).fun_mul
      ((l₂.analyticAt _).comp (analyticAt_incl (analyticAt_const.fun_add
        ((h₂.isAdapted_loopPsi (hP false i)).analyticAt_value
          (cycExp_notMem_image (hs p hp))))))
  filter_upwards [eventually_finsum_circleIntegral_modeSeq (K := K) (hP true i)
    (h₁.analyticAt_currentGen (hP true i) c false)
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearComp (ContinuousLinearMap.id ℂ ℂ) l₁)
    (cycExp_ne_zero s) hf] with ε hε
  simp only [smul_eq_mul, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply] at hε
  refine Eq.trans ?_ (congrArg₂ (· + ·) rfl hε).symm
  rw [RepPair.loopTensorX, map_add, map_smul]
  congr 1
  · rw [e₂, ← h₂.map_loopX Φ₂ c (hP false i), ← one_mul (Φ₂ _), ← map_one Φ₁, hΛ]
  · simp only [applyFun, map_sum, smul_sum, Finset.mul_sum]
    refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
    have hη : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1 := .inr rfl
    set G : ℂ → R := fun u => cycExp (k * (u + s)) •
      ((gCartan (π.rep true) (P true) K (-1) i u : R) *
        (sCartan (π.rep false) (P false) K i (u + s) : R)) with hG
    have hrep₁ : IsPoleBound (π.rep true) (P true) K := e₁ ▸ h₁.comp Φ₁
    have hrep₂ : IsPoleBound (π.rep false) (P false) K := e₂ ▸ h₂.comp Φ₂
    have hGa : AnalyticAt ℂ G p :=
      ((analyticAt_cycExp _).comp_of_eq (f := fun u => (k : ℂ) * (u + s)) (by fun_prop)
        rfl).fun_smul ((analyticAt_incl ((hrep₁.isRegular_xiCartan i).analyticAt_regProd hη
          (mem_regSet_of_mem (hP true i) hη hp))).fun_mul (analyticAt_incl
            (((hrep₂.isRegular_xiCartan i).analyticAt_monodromy (hs p hp)).comp_of_eq
              (f := fun u => u + s) (by fun_prop) rfl)))
    set x₁ := xPart (π.rep true) (P true) K false i p l with hx₁
    set L : R →L[ℂ] ℂ :=
      (LinearMap.toContinuousLinearMap Λ).comp ((ContinuousLinearMap.mul ℂ R).flip x₁) with hL
    have hfa : AnalyticAt ℂ (fun u => f (cycExp s * cycExp u) *
        l₁ (currentGen ρ₁ (P true) K c false i p l u)) p :=
      ((hf p hp).comp_of_eq (f := fun u => cycExp s * cycExp u)
        (analyticAt_const.mul (analyticAt_cycExp p)) rfl).fun_mul
        ((l₁.analyticAt _).comp (h₁.analyticAt_currentGen (hP true i) c false p hp l))
    rw [show (c false i * ħ) • Λ (jet (fun u => ((cycExp (k * (u + s)) •
        (π.incl true (gCartan (π.rep true) (P true) K (-1) i u) *
          π.incl false (sCartan (π.rep false) (P false) K i (u + s))) : π.cartan) : R)) p l * x₁) =
      (c false i * ħ) • L (jet G p l) from rfl,
      ← jet_clm L hGa, ← jet_smul (f := fun u => L (G u)) ((L.analyticAt _).comp hGa),
      ← smul_eq_mul (cycExp s), ← jet_smul hfa]
    refine jet_congr ?_ l
    filter_upwards [(isOpen_regSet hη (P true i)).mem_nhds
        (mem_regSet_of_mem (hP true i) hη hp),
      (show ContinuousAt (fun u => u + s) p by fun_prop).eventually
        ((isOpen_perSet (P false i)).eventually_mem (hs p hp))] with u hu hu'
    have hu2 : u + s ∈ perSet (P false i) := hu'
    rw [show f (cycExp s * cycExp u) =
        cycExp (u + s) ^ k * (cycExp s)⁻¹ * l₂ (sCartan ρ₂ (P false) K i (u + s) : A₂) by
      simp only [hfdef, hmul, ← h₂.sCartan_eq_value (hP false i) hu2]]
    simp only [hL, hG, hx₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', LinearMap.coe_toContinuousLinearMap',
      map_smul, smul_eq_mul]
    rw [e₁, e₂, ← h₁.cartanMap_gCartan Φ₁ hη i hu, ← h₂.cartanMap_sCartan Φ₂ i hu2,
      coe_cartanMap, coe_cartanMap, ← map_xPart, mul_assoc (Φ₁ _), ← (hcomm _ _).eq, ← mul_assoc (Φ₁ _),
      ← map_mul Φ₁, hΛ]
    simp only [currentGen, map_smul, smul_eq_mul, show sgn false = -1 from rfl, l₁, l₂,
      LinearMap.coe_toContinuousLinearMap']
    rw [show cycExp (k * (u + s)) = cycExp (u + s) ^ k by
      simp only [cycExp, ← Complex.exp_int_mul]; ring_nf]
    field_simp [cycExp_ne_zero]

end Coefficients

section Factor

variable {q : ℂˣ} (C ħ) (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- The representation of a module in matrices. -/
def moduleRep : Yangian C ħ →ₐ[ℂ]
    Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).toAlgHom.comp (Algebra.lsmul ℂ ℂ V)

variable {C ħ V}

omit [FiniteDimensional ℂ V] in
/-- A bound on a module is one on its matrices. -/
theorem isPoleBound_moduleRep [FiniteDimensional ℂ V] {P : I → Finset ℂ} {K : ℕ}
    (hb : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K) :
    IsPoleBound (moduleRep C ħ V) P K :=
  fun ε i => (hb ε i).map
    (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).toAlgHom.toLinearMap

variable {GV : Type*} [AddCommGroup GV] [Module ℂ GV]

/-- Matrices on a space identified with the module. -/
def moduleAct (gV : V ≃ₗ[ℂ] GV) :
    Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₐ[ℂ] Module.End ℂ GV :=
  ((gV.conjAlgEquiv ℂ).toAlgHom).comp (Matrix.toLinAlgEquiv (Module.finBasis ℂ V)).toAlgHom

/-- Its value. -/
theorem moduleAct_apply (gV : V ≃ₗ[ℂ] GV)
    (a : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) (v : GV) :
    moduleAct gV a v = gV (Matrix.toLinAlgEquiv (Module.finBasis ℂ V) a (gV.symm v)) :=
  rfl

/-- It is injective. -/
theorem injective_moduleAct (gV : V ≃ₗ[ℂ] GV) :
    Function.Injective (moduleAct gV).toLinearMap :=
  (gV.conjAlgEquiv ℂ).injective.comp (Matrix.toLinAlgEquiv (Module.finBasis ℂ V)).injective

variable [Module (QuantumAffine C q) GV] [IsScalarTower ℂ (QuantumAffine C q) GV]
  {P : I → Finset ℂ} {K : ℕ} {c : Bool → I → ℂ} {gV : V ≃ₗ[ℂ] GV}
  (hħ : ∀ r : ℚ, ħ ≠ r)
  (hb : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K)
  (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hg : IsGTLAction (q := q) C ħ c gV)

include hħ hb hP hg

/-- The loop algebra acts through the matrices. -/
theorem lsmul_eq_moduleAct (a : QuantumAffine C q) : Algebra.lsmul ℂ ℂ GV a =
    moduleAct gV (loopHom (isPoleBound_moduleRep hb) hP hg.q_eq hħ hg.const a) := by
  refine LinearMap.ext fun v => ?_
  set π' := (Matrix.toLinAlgEquiv (Module.finBasis ℂ V)).toAlgHom
  have hπ : ∀ y, π' (moduleRep C ħ V y) = Algebra.lsmul ℂ ℂ V y := fun y =>
    Matrix.toLinAlgEquiv_toMatrixAlgEquiv (Module.finBasis ℂ V) _
  have e := eq_loopHom_of_isGTLAction (isPoleBound_moduleRep hb) hP hg.q_eq hħ hg.const hπ hg a
    (gV.symm v)
  rw [gV.apply_symm_apply] at e
  rw [moduleAct_apply]
  exact gV.symm.injective (by rw [gV.symm_apply_apply]; exact e)

/-- The operators of the `φ^±`. -/
theorem phiOp_eq_moduleAct (σ : ℤˣ) (i : I) (n : ℕ) : QuantumAffine.phiOp C q GV σ i n =
    moduleAct gV (loopPsi (moduleRep C ħ V) P K (signBool σ) i n : _) := by
  rw [QuantumAffine.phiOp, lsmul_eq_moduleAct hħ hb hP hg, loopHom_phi]

/-- The operators of the currents. -/
theorem x_smul_eq_moduleAct (σ : ℤˣ) (i : I) (k : ℤ) (v : GV) :
    QuantumAffine.x C q σ i k • v =
      moduleAct gV (loopX (moduleRep C ħ V) P K c (signBool σ) i k) v := by
  rw [← loopHom_x (isPoleBound_moduleRep hb) hP hg.q_eq hħ hg.const,
    ← lsmul_eq_moduleAct hħ hb hP hg]
  rfl

/-- The modes of a current. -/
theorem xModeOp_eq_moduleAct (σ : ℤˣ) (i : I) : QuantumAffine.xModeOp C q GV σ i = fun r =>
    (moduleAct gV).toLinearMap
      (modeSeq (P i) K (currentGen (moduleRep C ħ V) P K c (signBool σ) i) r) := by
  funext r
  rw [QuantumAffine.xModeOp, lsmul_eq_moduleAct hħ hb hP hg, loopHom_x,
    (isPoleBound_moduleRep hb).loopX_natCast (hP i)]
  rfl

/-- The rational function `Ψ_i(z)`. -/
theorem psiField_eq_moduleAct (i : I) (z : ℂ) : QuantumAffine.psiField C q GV i z =
    moduleAct gV ((loopPsi (moduleRep C ħ V) P K true i 0 + RationalSeries.value
      (fun n => loopPsi (moduleRep C ħ V) P K true i (n + 1)) z :
        cartan (moduleRep C ħ V)) : _) := by
  have hinj : Function.Injective
      ((moduleAct gV).toLinearMap ∘ₗ (cartan (moduleRep C ħ V)).val.toLinearMap) :=
    (injective_moduleAct gV).comp Subtype.val_injective
  have e := value_map hinj (fun n => loopPsi (moduleRep C ħ V) P K true i (n + 1)) z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val] at e
  have h1 : ∀ n, QuantumAffine.phiOp C q GV 1 i n =
      moduleAct gV (loopPsi (moduleRep C ħ V) P K true i n : _) :=
    phiOp_eq_moduleAct hħ hb hP hg 1 i
  simp only [QuantumAffine.psiField, h1]
  rw [e, AddMemClass.coe_add, map_add]

end Factor

section Modules

variable {q : ℂˣ} {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]

/-- The operators of the first factor in matrices of the product. -/
def tensorLeft : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₐ[ℂ]
    Matrix (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) ℂ :=
  (tensorMatrix V W).toAlgHom.comp ((Module.End.rTensorAlgHom ℂ V W).comp
    (Matrix.toLinAlgEquiv (Module.finBasis ℂ V)).toAlgHom)

/-- The operators of the second factor in matrices of the product. -/
def tensorRight : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ →ₐ[ℂ]
    Matrix (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) ℂ :=
  (tensorMatrix V W).toAlgHom.comp ((Module.End.lTensorAlgHom ℂ W V).comp
    (Matrix.toLinAlgEquiv (Module.finBasis ℂ W)).toAlgHom)

/-- Operators of different factors. -/
theorem tensorMatrix_symm_mul_apply
    (a : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)
    (b : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ) (v : V) (w : W) :
    (tensorMatrix V W).symm (tensorLeft a * tensorRight b) (v ⊗ₜ w) =
      Matrix.toLinAlgEquiv (Module.finBasis ℂ V) a v ⊗ₜ
        Matrix.toLinAlgEquiv (Module.finBasis ℂ W) b w := by
  simp [tensorLeft, tensorRight]
  rfl

/-- Operators of different factors commute. -/
theorem commute_tensorLeft_tensorRight
    (a : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)
    (b : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ) :
    Commute (tensorLeft (W := W) a) (tensorRight b) := by
  refine Commute.map (x := Module.End.rTensorAlgHom ℂ V W
    (Matrix.toLinAlgEquiv (Module.finBasis ℂ V) a)) (y := Module.End.lTensorAlgHom ℂ W V
    (Matrix.toLinAlgEquiv (Module.finBasis ℂ W) b)) ?_ (tensorMatrix V W)
  exact (LinearMap.rTensor_comp_lTensor _ _ _).trans (LinearMap.lTensor_comp_rTensor _ _ _).symm

variable {GV : Type*} [AddCommGroup GV] [Module ℂ GV]
  {GW : Type*} [AddCommGroup GW] [Module ℂ GW]
  {P : Bool → I → Finset ℂ} {K : ℕ} {c : Bool → I → ℂ} {gV : V ≃ₗ[ℂ] GV} {gW : W ≃ₗ[ℂ] GW}

/-- The representation of the first factor. -/
theorem ofModules_rep_true :
    (RepPair.ofModules C ħ V W).rep true = (tensorLeft (W := W)).comp (moduleRep C ħ V) := by
  refine AlgHom.ext fun y => ?_
  simp [RepPair.ofModules, tensorLeft, moduleRep]

/-- The representation of the second factor. -/
theorem ofModules_rep_false :
    (RepPair.ofModules C ħ V W).rep false = (tensorRight (V := V)).comp (moduleRep C ħ W) := by
  refine AlgHom.ext fun y => ?_
  simp [RepPair.ofModules, tensorRight, moduleRep]

/-- Bounds on the modules give bounds on their pair. -/
theorem isPoleBound_ofModules
    (hbV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) (P true) K)
    (hbW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] Module.End ℂ W) (P false) K)
    (b : Bool) : IsPoleBound ((RepPair.ofModules C ħ V W).rep b) (P b) K := by
  cases b
  · rw [ofModules_rep_false]
    exact (isPoleBound_moduleRep hbW).comp _
  · rw [ofModules_rep_true]
    exact (isPoleBound_moduleRep hbV).comp _

section Formulas

variable [Module (QuantumAffine C q) GV] [IsScalarTower ℂ (QuantumAffine C q) GV]
  [Module (QuantumAffine C q) GW] [IsScalarTower ℂ (QuantumAffine C q) GW] {s : ℂ}

/-- **The formulas give the deformed Drinfeld tensor product.**  An algebra map into the matrices
with these values, moved to the product of the two loop modules, is `⊗_ζ`. -/
theorem isDrinfeldTensor_loopTensor (hħ : ∀ r : ℚ, ħ ≠ r)
    (hbV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) (P true) K)
    (hbW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] Module.End ℂ W) (P false) K)
    (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ))
    (hgV : IsGTLAction (q := q) C ħ c gV) (hgW : IsGTLAction (q := q) C ħ c gW)
    (hd : Disjoint (cycExp s • QuantumAffine.poleSet C q GV) (QuantumAffine.poleSet C q GW))
    (hs : ∀ i, ∀ p ∈ P true i, p + s ∈ perSet (P false i))
    (D : QuantumAffine C q →ₐ[ℂ]
      Matrix (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) ℂ)
    (hD : D (QuantumAffine.cHalf C q 1) = 1)
    (hphi : ∀ (σ : ℤˣ) (i : I) (m : ℕ), D (QuantumAffine.phi C q σ i ((σ : ℤ) * m)) =
      ∑ p ∈ range (m + 1), cycExp s ^ ((σ : ℤ) * p) •
        ((loopPsi ((RepPair.ofModules C ħ V W).rep true) (P true) K (signBool σ) i p :
            Matrix _ _ ℂ) *
          (loopPsi ((RepPair.ofModules C ħ V W).rep false) (P false) K (signBool σ) i (m - p) :
            Matrix _ _ ℂ)))
    (hx : ∀ (σ : ℤˣ) (i : I) (k : ℤ), D (QuantumAffine.x C q σ i k) =
      (RepPair.ofModules C ħ V W).loopTensorX P K c s (signBool σ) i k) :
    QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s))
      (twistEquiv (((TensorProduct.congr gV gW).conjAlgEquiv ℂ).toAlgHom.comp
        ((tensorMatrix V W).symm.toAlgHom.comp D))) := by
  set D' := ((TensorProduct.congr gV gW).conjAlgEquiv ℂ).toAlgHom.comp
    ((tensorMatrix V W).symm.toAlgHom.comp D)
  have hD' : ∀ a v w, D' a (v ⊗ₜ w) = TensorProduct.congr gV gW
      ((tensorMatrix V W).symm (D a) (gV.symm v ⊗ₜ gW.symm w)) := fun a v w => by
    simp [D']
  have hρV := isPoleBound_moduleRep hbV
  have hρW := isPoleBound_moduleRep hbW
  let L₁ (φ : Module.Dual ℂ GV) (v : GV) :
      Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₗ[ℂ] ℂ :=
    φ ∘ₗ LinearMap.applyₗ v ∘ₗ (moduleAct gV).toLinearMap
  let L₂ (ψ : Module.Dual ℂ GW) (w : GW) :
      Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ →ₗ[ℂ] ℂ :=
    ψ ∘ₗ LinearMap.applyₗ w ∘ₗ (moduleAct gW).toLinearMap
  let Λ (φ : Module.Dual ℂ GV) (ψ : Module.Dual ℂ GW) (v : GV) (w : GW) :
      Matrix (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) ℂ →ₗ[ℂ] ℂ :=
    (TensorProduct.dualDistrib ℂ GV GW (φ ⊗ₜ ψ)) ∘ₗ (TensorProduct.congr gV gW).toLinearMap ∘ₗ
      (LinearMap.applyₗ (gV.symm v ⊗ₜ gW.symm w)) ∘ₗ (tensorMatrix V W).symm.toLinearMap
  have hΛ : ∀ φ ψ v w a b,
      Λ φ ψ v w (tensorLeft a * tensorRight b) = L₁ φ v a * L₂ ψ w b := fun φ ψ v w a b => by
    simp only [Λ, L₁, L₂, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, tensorMatrix_symm_mul_apply]
    simp [moduleAct_apply]
  have := Module.Finite.equiv gV
  have := Module.Finite.equiv gW
  refine isDrinfeldTensor_twist hgV.cHalf_smul hgW.cHalf_smul hd D' ?_ (fun σ i m v w => ?_)
    (fun i k φ ψ v w => ?_)
    fun i k φ ψ v w => ?_
  · change (TensorProduct.congr gV gW).conjAlgEquiv ℂ
      ((tensorMatrix V W).symm (D (QuantumAffine.cHalf C q 1))) = 1
    rw [hD, map_one, map_one]
  · rw [hD', hphi, map_sum, LinearMap.sum_apply, map_sum, ofModules_rep_true, ofModules_rep_false]
    refine sum_congr rfl fun p _ => ?_
    rw [← hρV.map_loopPsi _ (hP true i), ← hρW.map_loopPsi _ (hP false i), coe_cartanMap,
      coe_cartanMap, map_smul, LinearMap.smul_apply, tensorMatrix_symm_mul_apply, map_smul,
      TensorProduct.congr_tmul, phiOp_eq_moduleAct hħ hbV (hP true) hgV,
      phiOp_eq_moduleAct hħ hbW (hP false) hgW]
    rfl
  · filter_upwards [eventually_coeff_loopTensorX_true (c := c) (k := k) ofModules_rep_true
      ofModules_rep_false hρV hρW hP commute_tensorLeft_tensorRight (hΛ φ ψ v w)
      (fun p hp b hb n e => hs i b hb p hp (-n) (by push_cast; linear_combination -e))] with ε hε
    rw [hD', hx, Units.val_mk0, x_smul_eq_moduleAct hħ hbV (hP true) hgV,
      xModeOp_eq_moduleAct hħ hbW (hP false) hgW, poles_map (injective_moduleAct gW)]
    simp only [psiField_eq_moduleAct hħ hbV (hP true) hgV, value_map (injective_moduleAct gW)]
    refine hε.trans ?_
    simp only [L₁, L₂, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, map_one, Module.End.one_apply]
    rfl
  · filter_upwards [eventually_coeff_loopTensorX_false (c := c) (k := k) ofModules_rep_true
      ofModules_rep_false hρV hρW hP commute_tensorLeft_tensorRight (hΛ φ ψ v w) (hs i)]
      with ε hε
    rw [hD', hx, Units.val_mk0, x_smul_eq_moduleAct hħ hbW (hP false) hgW,
      xModeOp_eq_moduleAct hħ hbV (hP true) hgV, poles_map (injective_moduleAct gV)]
    simp only [psiField_eq_moduleAct hħ hbW (hP false) hgW, value_map (injective_moduleAct gV),
      mul_right_comm _ (φ _)]
    refine hε.trans ?_
    simp only [L₁, L₂, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, map_one, Module.End.one_apply]
    rfl

end Formulas

end Modules

end QuantumGroup.GTL

end
