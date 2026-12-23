/-
The operator identity of a kernel whose differential extends smoothly across the diagonal.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Integral.ProdSwap
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.DiagonalValue

/-!
# The term at the diagonal is a multiple of the product

The term at the diagonal is `∫ β ∧ φ α` up to the sign `(-1) ^ (n q)`, where the function `φ` is
minus the integral of `D` over the slices.  For forms of top degree this is Fubini's theorem and
the passage of functions across the diagonal; lower degrees follow by moving differentials across.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.diagonalTerm_eq_smul_formPairing`: the value.
* `QuantisationTheory.BVBFV.RegularPrimitive.exists_diagonalFactor`: the operator identities.
-/

open Module Set Function Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n p q r : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

omit [IsManifold (𝓡 n) ∞ N] in
/-- The product with a function on the right. -/
theorem wedgeForms_functionForm_right (g : N → ℝ)
    (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    Manifold.wedgeForms β (functionForm (𝓡 n) g) = fun y => g y • β y :=
  funext fun _ => wedgeAt_degree_zero_right (E := EuclideanSpace ℝ (Fin n)) _ _

/-- The Leibniz rule with the differential of the function on the right. -/
theorem extDeriv_fun_smul_right {g : N → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β) :
    extDeriv (𝓡 n) (fun y => g y • β y) = (fun y => g y • extDeriv (𝓡 n) β y) +
      (-1 : ℝ) ^ p • Manifold.wedgeForms β (differential (𝓡 n) g) := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [← wedgeForms_functionForm_right g β]
  refine (WedgeAlgebra.extDeriv_wedgeForms_apply hβ (isSmoothForm_functionForm hg) y v).trans ?_
  rw [← wedgeForms_functionForm_right g (extDeriv (𝓡 n) β)]
  rfl

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)
  {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}

/-- Graded symmetry inside the pairing. -/
theorem formPairing_wedgeForms_comm
    (a : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (b : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ) :
    formPairing oN β (Manifold.wedgeForms a b) =
      (-1 : ℝ) ^ (q * r) * formPairing oN β (Manifold.wedgeForms b a) := by
  by_cases h : p + (q + r) = n
  · rw [formPairing, formPairing, LocalCohomology.wedgeForms_comm a b,
      LocalCohomology.wedgeForms_smul_right,
      LocalCohomology.integral_smul_form _ _ _ (h.trans finrank_euclideanSpace_fin.symm),
      LocalCohomology.wedgeForms_castForm_right, LocalCohomology.integral_castForm]
  · rw [formPairing_of_degree_ne oN h, formPairing_of_degree_ne oN (by omega), mul_zero]

section Codimension

variable {d : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N]
  [IsManifold (𝓡 (d + 1)) ∞ N] [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 (d + 1)) N)
  {η : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x [⋀^Fin d]→L[ℝ] ℝ}
  {D : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x [⋀^Fin (d + 1)]→L[ℝ] ℝ}

/-- **The pairing of one with a top form through a smooth kernel** is the pairing of the form with
a smooth function. -/
theorem exists_pairValue_one_eq (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D) :
    ∃ ψ : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin 0]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 (d + 1)) ψ ∧
      ∀ σ : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (d + 1)]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 (d + 1)) σ →
          pairValue oN (pairReading D) (functionForm (𝓡 (d + 1)) fun _ => 1) σ =
            formPairing oN ψ σ := by
  set one := functionForm (𝓡 (d + 1)) fun _ : N => (1 : ℝ)
  have hone : IsSmoothForm (𝓡 (d + 1)) one := isSmoothForm_functionForm contMDiff_const
  set D' := pullback ((𝓡 (d + 1)).prod (𝓡 (d + 1))) ((𝓡 (d + 1)).prod (𝓡 (d + 1)))
    (Prod.swap : N × N → N × N) D
  have hswap : ContMDiff ((𝓡 (d + 1)).prod (𝓡 (d + 1))) ((𝓡 (d + 1)).prod (𝓡 (d + 1))) ∞
      (Prod.swap : N × N → N × N) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hD' : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D' := hD.pullback hswap
  refine ⟨kernelValue oN (pairReading D') 0 one,
    isSmoothForm_kernelValue oN (isLogForm_pairReading hD') hone 0, fun σ hσ => ?_⟩
  have hn := Nat.succ_ne_zero d
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
  set A := pullback ((𝓡 (d + 1)).prod (𝓡 (d + 1))) (𝓡 (d + 1)) (Prod.snd : N × N → N) σ
  set B := pullback ((𝓡 (d + 1)).prod (𝓡 (d + 1))) (𝓡 (d + 1)) (Prod.fst : N × N → N) σ
  have hA : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) A := hσ.pullback contMDiff_snd
  have hB : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) B := hσ.pullback contMDiff_fst
  have hleft : Manifold.wedgeForms (pullback ((𝓡 (d + 1)).prod (𝓡 (d + 1))) (𝓡 (d + 1))
      (Prod.fst : N × N → N) one)
      (Manifold.wedgeForms D A) =
        LocalCohomology.castForm (Nat.zero_add _).symm (Manifold.wedgeForms D A) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [LocalCohomology.castForm_apply]
    refine (LocalCohomology.wedgeAt_degree_zero
      (E := EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) _ _ v).trans ?_
    exact one_mul _
  have hright : Manifold.wedgeForms D' (pullback ((𝓡 (d + 1)).prod (𝓡 (d + 1))) (𝓡 (d + 1))
      (Prod.snd : N × N → N) one) = D' :=
    funext fun x => (wedgeAt_degree_zero_right
      (E := EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) _ _).trans
        (one_smul _ _)
  have hpull : pullback ((𝓡 (d + 1)).prod (𝓡 (d + 1))) ((𝓡 (d + 1)).prod (𝓡 (d + 1)))
      (Prod.swap : N × N → N × N) (Manifold.wedgeForms D A) =
      Manifold.wedgeForms D' B := by
    rw [WedgeAlgebra.pullback_wedgeForms]
    refine congrArg (Manifold.wedgeForms D') ?_
    exact (pullback_comp ((contMDiff_snd (n := ∞)).mdifferentiable (by simp))
      (hswap.mdifferentiable (by simp)) σ).symm
  have h1 := pairValue_pairReading oN hn hD hone hσ
    (show 0 + (d + 1 + (d + 1)) = d + 1 + (d + 1) by omega)
  rw [hleft, LocalCohomology.integral_castForm] at h1
  have h2 := pairValue_pairReading oN hn hD' hσ hone
    (show d + 1 + (d + 1 + 0) = d + 1 + (d + 1) by omega)
  rw [hright, pairValue_eq_formPairing oN (show d + 1 + 0 - (d + 1) = 0 by omega)] at h2
  have h3 := integral_pullback_prod_swap oN oN (ModelWithCorners.range_eq_univ _)
    (ModelWithCorners.range_eq_univ _) (WedgeAlgebra.isSmoothForm_wedgeForms hD hA)
  rw [hpull, hfr, LocalCohomology.wedgeForms_comm D' B,
    LocalCohomology.integral_smul_form _ _ _ (by rw [finrank_prod, hfr]),
    LocalCohomology.integral_castForm, ← h2, ← h1] at h3
  rw [formPairing_comm oN (β := kernelValue oN (pairReading D') 0 one), Nat.zero_mul, pow_zero,
    one_mul]
  have hs : ((-1 : ℝ) ^ (d + 1)) * (-1) ^ (d + 1) = 1 := by rw [← mul_pow]; simp
  have hsq : (-1 : ℝ) ^ ((d + 1) * (d + 1)) = (-1) ^ (d + 1) := by
    rcases Nat.even_or_odd (d + 1) with h | h
    · rw [(h.mul_right _).neg_one_pow, h.neg_one_pow]
    · rw [(h.mul h).neg_one_pow, h.neg_one_pow]
  rw [hsq] at h3
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h3).symm

/-- **The term at the diagonal of one and a top form** is the pairing with a smooth function. -/
theorem exists_diagonalTerm_one_eq (hη : IsLogForm (pairReading η))
    (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D) :
    ∃ φ : N → ℝ, ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ φ ∧
      ∀ σ : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (d + 1)]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 (d + 1)) σ →
          diagonalTerm oN η D (functionForm (𝓡 (d + 1)) fun _ => 1) σ = (-1 : ℝ) ^ (d + 1) *
            formPairing oN (functionForm (𝓡 (d + 1)) fun _ => 1) (fun y => φ y • σ y) := by
  obtain ⟨ψ, hψ, hpair⟩ := exists_pairValue_one_eq oN hD
  set ψ₀ : N → ℝ := fun y => ψ y ![]
  have hψ' : ψ = functionForm (𝓡 (d + 1)) ψ₀ := funext fun y =>
    ContinuousAlternatingMap.ext fun v => congrArg (ψ y) (Subsingleton.elim _ _)
  have hψ₀ : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ ψ₀ := by
    have h := hψ
    rw [hψ'] at h
    exact (isSmoothForm_constOfIsEmpty_iff ψ₀).1 h
  refine ⟨fun y => -(-1 : ℝ) ^ (d + 1) * ψ₀ y, contMDiff_const.mul hψ₀, fun σ hσ => ?_⟩
  set one := functionForm (𝓡 (d + 1)) fun _ : N => (1 : ℝ)
  have hone : IsSmoothForm (𝓡 (d + 1)) one := isSmoothForm_functionForm contMDiff_const
  have hd1 : extDeriv (𝓡 (d + 1)) one = 0 := extDeriv_constOfIsEmpty_const (1 : ℝ)
  have hdσ : extDeriv (𝓡 (d + 1)) σ = 0 := form_eq_zero_of_gt (Nat.lt_succ_self _) _
  have he : formPairing oN ψ σ = formPairing oN one (fun y => ψ₀ y • σ y) := by
    rw [← formPairing_fun_smul_left oN (β := one)]
    refine congrArg (fun b => formPairing oN b σ) (hψ'.trans (funext fun y => ?_))
    exact ContinuousAlternatingMap.ext fun _ => (mul_one _).symm
  rw [diagonalTerm, hd1, hdσ, hpair σ hσ, he,
    show pairValue oN (pairReading η)
      (0 : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (0 + 1)]→L[ℝ] ℝ) σ = 0 from
      formPairing_zero_left oN _,
    show pairValue oN (pairReading η) one
      (0 : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (d + 1 + 1)]→L[ℝ] ℝ) = 0 by
      rw [pairValue, kernelValue_zero_form oN hη, formPairing_zero_right oN hone],
    show (fun y => (-(-1 : ℝ) ^ (d + 1) * ψ₀ y) • σ y) =
      (-(-1 : ℝ) ^ (d + 1)) • fun y => ψ₀ y • σ y from funext fun y => mul_smul _ _ _,
    formPairing_smul oN _ hone (hσ.fun_smul hψ₀)]
  have hs : ((-1 : ℝ) ^ (d + 1)) * (-1) ^ (d + 1) = 1 := by rw [← mul_pow]; simp
  linear_combination (formPairing oN one fun y => ψ₀ y • σ y) * hs

/-- **The term at the diagonal is a multiple of the product.** -/
theorem diagonalTerm_eq_smul_formPairing (hη : IsLogForm (pairReading η))
    (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D)
    (hdD : extDeriv ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D = 0)
    (hdη : ∀ x : N × N, x.1 ≠ x.2 →
      extDeriv ((𝓡 (d + 1)).prod (𝓡 (d + 1))) η x = D x)
    {φ : N → ℝ} (hφ : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (htop : ∀ σ : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (d + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 (d + 1)) σ →
        diagonalTerm oN η D (functionForm (𝓡 (d + 1)) fun _ => 1) σ = (-1 : ℝ) ^ (d + 1) *
          formPairing oN (functionForm (𝓡 (d + 1)) fun _ => 1) (fun y => φ y • σ y)) :
    ∀ (p q : ℕ), p + q = d + 1 →
      ∀ β : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin p]→L[ℝ] ℝ, IsSmoothForm (𝓡 (d + 1)) β →
      ∀ α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡 (d + 1)) α →
        diagonalTerm oN η D β α =
          (-1 : ℝ) ^ ((d + 1) * q) * formPairing oN β (fun y => φ y • α y) := by
  have hn := Nat.succ_ne_zero d
  intro p
  induction p with
  | zero =>
    intro q hq β hβ α hα
    obtain rfl : q = d + 1 := by omega
    set one := functionForm (𝓡 (d + 1)) fun _ : N => (1 : ℝ)
    have hone : IsSmoothForm (𝓡 (d + 1)) one := isSmoothForm_functionForm contMDiff_const
    set f : N → ℝ := fun y => β y ![]
    have hβ' : β = fun y => f y • one y := funext fun y =>
      ContinuousAlternatingMap.ext fun v =>
        (congrArg (β y) (Subsingleton.elim _ _)).trans (mul_one _).symm
    have hf : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ f := by
      have hff : β = functionForm (𝓡 (d + 1)) f := funext fun y =>
        ContinuousAlternatingMap.ext fun v => congrArg (β y) (Subsingleton.elim _ _)
      have h := hβ
      rw [hff] at h
      exact (isSmoothForm_constOfIsEmpty_iff f).1 h
    have hsq : (-1 : ℝ) ^ ((d + 1) * (d + 1)) = (-1) ^ (d + 1) := by
      rcases Nat.even_or_odd (d + 1) with h | h
      · rw [(h.mul_right _).neg_one_pow, h.neg_one_pow]
      · rw [(h.mul h).neg_one_pow, h.neg_one_pow]
    rw [hβ', diagonalTerm_fun_smul oN hn hη hD hdη hf hone hα (by omega),
      htop _ (hα.fun_smul hf), hsq, formPairing_fun_smul_left oN]
    refine congrArg (fun a => _ * formPairing oN one a) (funext fun y => ?_)
    exact smul_comm _ _ _
  | succ p ih =>
    intro q hq β hβ α hα
    obtain ⟨θ, hθ, hrep⟩ := exists_diagonalTerm_eq_formPairing oN hη hD hα
    set c : ℝ := (-1) ^ ((d + 1) * q)
    set X := fun y => φ y • α y
    have hX : IsSmoothForm (𝓡 (d + 1)) X := hα.fun_smul hφ
    suffices h0 : θ - c • X = 0 by
      rw [hrep β hβ hq, sub_eq_zero.1 h0, formPairing_smul oN _ hβ hX]
    refine eq_zero_of_forall_differential_wedge (by omega) fun g hg => ?_
    set dg := differential (𝓡 (d + 1)) g
    have hdg : IsSmoothForm (𝓡 (d + 1)) dg := isSmoothForm_differential hg
    refine eq_zero_of_forall_integral_wedge_eq_zero oN (show p + (1 + q) = d + 1 by omega)
      (WedgeAlgebra.isSmoothForm_wedgeForms hdg (hθ.sub (hX.const_smul c))) fun κ hκ => ?_
    show formPairing oN κ (Manifold.wedgeForms dg (θ - c • X)) = 0
    have hκg := WedgeAlgebra.isSmoothForm_wedgeForms hκ hdg
    rw [← formPairing_wedgeForms_left, formPairing_sub oN hκg hθ (hX.const_smul c),
      formPairing_smul oN _ hκg hX, sub_eq_zero]
    have hgκ := hκ.fun_smul hg
    have hgdκ := hκ.extDeriv.fun_smul hg
    have hL := congrArg (fun b => formPairing oN b θ) (extDeriv_fun_smul_right hg hκ)
    rw [formPairing_add_smul_left oN hgdκ hκg hθ] at hL
    have e1 : formPairing oN (extDeriv (𝓡 (d + 1)) fun y => g y • κ y) θ =
        (-1 : ℝ) ^ (p + d) * ((-1) ^ ((d + 1) * (q + 1)) *
          formPairing oN (fun y => g y • κ y) fun y => φ y • extDeriv (𝓡 (d + 1)) α y) := by
      rw [← hrep _ hgκ.extDeriv hq, diagonalTerm_extDeriv oN hη hD hdD hgκ hα (by omega),
        ih (q + 1) (by omega) _ hgκ _ hα.extDeriv]
    have hgα := hα.fun_smul hg
    have e2 : formPairing oN (fun y => g y • extDeriv (𝓡 (d + 1)) κ y) θ =
        (-1 : ℝ) ^ (p + d) * ((-1) ^ ((d + 1) * (q + 1)) *
          formPairing oN κ fun y => φ y • extDeriv (𝓡 (d + 1)) (fun z => g z • α z) y) := by
      rw [← hrep _ hgdκ hq, diagonalTerm_fun_smul oN hn hη hD hdη hg hκ.extDeriv hα (by omega),
        diagonalTerm_extDeriv oN hη hD hdD hκ hgα (by omega),
        ih (q + 1) (by omega) κ hκ _ hgα.extDeriv]
    set dα := extDeriv (𝓡 (d + 1)) α
    have e3 : (fun y => φ y • extDeriv (𝓡 (d + 1)) (fun z => g z • α z) y) =
        (fun y => g y • φ y • dα y) + (-1 : ℝ) ^ q • Manifold.wedgeForms X dg := by
      funext y
      rw [extDeriv_fun_smul_right hg hα]
      show φ y • (g y • dα y + (-1 : ℝ) ^ q • Manifold.wedgeForms α dg y) = _
      rw [smul_add, smul_comm (φ y) (g y), smul_comm (φ y) ((-1 : ℝ) ^ q)]
      refine congrArg₂ (fun a b => a + (-1 : ℝ) ^ q • b) rfl ?_
      exact (WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin (d + 1))) _ _ _).symm
    rw [e1, e2, e3, formPairing_add_smul oN hκ ((hα.extDeriv.fun_smul hφ).fun_smul hg)
      (WedgeAlgebra.isSmoothForm_wedgeForms hX hdg), formPairing_wedgeForms_comm oN X dg,
      ← formPairing_wedgeForms_left, ← formPairing_fun_smul_left oN (β := κ), Nat.mul_one] at hL
    have hq2 : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    have hp2 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    have hd2 : ((-1 : ℝ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
    rw [Nat.mul_succ, pow_add _ ((d + 1) * q), pow_succ _ d, pow_add _ p d] at hL
    linear_combination (-(-1 : ℝ) ^ p) * hL -
      (formPairing oN (Manifold.wedgeForms κ dg) θ) * hp2 +
      (c * formPairing oN (Manifold.wedgeForms κ dg) X) *
        (((-1 : ℝ) ^ d * (-1) ^ d) * ((-1) ^ q * (-1) ^ q) * hp2 +
          ((-1 : ℝ) ^ q * (-1) ^ q) * hd2 + hq2)

/-- **The operator identities.** Up to the operator of `D`, the operator of `η` is a homotopy
between zero and the multiplication by a locally constant function, minus the integral of `D`
over the slices. -/
theorem exists_diagonalFactor (hη : IsLogForm (pairReading η))
    (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D)
    (hdD : extDeriv ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D = 0)
    (hdη : ∀ x : N × N, x.1 ≠ x.2 →
      extDeriv ((𝓡 (d + 1)).prod (𝓡 (d + 1))) η x = D x) :
    ∃ φ : N → ℝ, ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ φ ∧ IsLocallyConstant φ ∧
      (∀ y, φ y = -(kernelValue oN (pairReading D) 0
        (functionForm (𝓡 (d + 1)) fun _ => 1) y ![])) ∧
      (∀ f : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin 0]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 (d + 1)) f →
          (-1 : ℝ) ^ (d + 1) • kernelValue oN (pairReading η) 0 (extDeriv (𝓡 (d + 1)) f) =
            (fun y => φ y • f y) + kernelValue oN (pairReading D) 0 f) ∧
      ∀ (q : ℕ) (α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ),
        IsSmoothForm (𝓡 (d + 1)) α →
          (-1 : ℝ) ^ ((d + 1) * (q + 1)) •
              (extDeriv (𝓡 (d + 1)) (kernelValue oN (pairReading η) q α) +
                (-1 : ℝ) ^ (d + 1) •
                  kernelValue oN (pairReading η) (q + 1) (extDeriv (𝓡 (d + 1)) α)) =
            (fun y => φ y • α y) +
              (-1 : ℝ) ^ ((d + 1) * (q + 1)) • kernelValue oN (pairReading D) (q + 1) α := by
  obtain ⟨φ, hφ, htop⟩ := exists_diagonalTerm_one_eq oN hη hD
  have hval := diagonalTerm_eq_smul_formPairing oN hη hD hdD hdη hφ htop
  have hzero : ∀ f : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin 0]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 (d + 1)) f →
        (-1 : ℝ) ^ (d + 1) • kernelValue oN (pairReading η) 0 (extDeriv (𝓡 (d + 1)) f) =
          (fun y => φ y • f y) + kernelValue oN (pairReading D) 0 f := fun f hf => by
    have h1 := isSmoothForm_kernelValue oN (isLogForm_pairReading hD) hf 0
    have h2 := isSmoothForm_kernelValue oN hη hf.extDeriv 0
    have hT := h1.neg.add (h2.const_smul ((-1 : ℝ) ^ (d + 1)))
    have h := eq_zero_of_forall_integral_wedge_eq_zero oN (Nat.add_zero (d + 1))
      (hT.sub (hf.fun_smul hφ)) fun κ hκ => by
        show formPairing oN κ _ = 0
        rw [formPairing_sub oN hκ hT (hf.fun_smul hφ),
          ← diagonalTerm_eq_formPairing_zero oN hη hD hκ hf rfl,
          hval (d + 1) 0 rfl κ hκ f hf, Nat.mul_zero, pow_zero, one_mul, sub_self]
    rw [← sub_eq_zero]
    refine Eq.trans ?_ h
    abel
  have hsucc : ∀ (q : ℕ) (α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ),
      IsSmoothForm (𝓡 (d + 1)) α →
        (-1 : ℝ) ^ ((d + 1) * (q + 1)) •
            (extDeriv (𝓡 (d + 1)) (kernelValue oN (pairReading η) q α) +
              (-1 : ℝ) ^ (d + 1) •
                kernelValue oN (pairReading η) (q + 1) (extDeriv (𝓡 (d + 1)) α)) =
          (fun y => φ y • α y) +
            (-1 : ℝ) ^ ((d + 1) * (q + 1)) • kernelValue oN (pairReading D) (q + 1) α := by
    intro q α hα
    rcases le_or_gt (q + 1) (d + 1) with hq | hq
    · have h1 := isSmoothForm_kernelValue oN hη hα q
      have h2 := isSmoothForm_kernelValue oN hη hα.extDeriv (q + 1)
      have h3 := isSmoothForm_kernelValue oN (isLogForm_pairReading hD) hα (q + 1)
      have hT := (h1.extDeriv.add (h2.const_smul ((-1 : ℝ) ^ (d + 1)))).sub h3
      set c : ℝ := (-1) ^ ((d + 1) * (q + 1)) with hc
      have h := eq_zero_of_forall_integral_wedge_eq_zero oN
        (show d - q + (q + 1) = d + 1 by omega) (hT.sub ((hα.fun_smul hφ).const_smul c))
        fun κ hκ => by
          show formPairing oN κ _ = 0
          rw [formPairing_sub oN hκ hT ((hα.fun_smul hφ).const_smul c),
            ← diagonalTerm_eq_formPairing_succ oN hη hD hκ hα,
            hval _ _ (by omega) κ hκ α hα, formPairing_smul oN _ hκ (hα.fun_smul hφ), ← hc,
            sub_self]
      have hcc : c * c = 1 := by rw [hc, ← mul_pow]; simp
      rw [sub_eq_zero, sub_eq_iff_eq_add] at h
      rw [h, smul_add, smul_smul, hcc, one_smul]
    · exact (form_eq_zero_of_gt hq _).trans (form_eq_zero_of_gt hq _).symm
  set one := functionForm (𝓡 (d + 1)) fun _ : N => (1 : ℝ)
  have hone : IsSmoothForm (𝓡 (d + 1)) one := isSmoothForm_functionForm contMDiff_const
  have hd1 : extDeriv (𝓡 (d + 1)) one = 0 := extDeriv_constOfIsEmpty_const (1 : ℝ)
  refine ⟨φ, hφ, ?_, fun y => ?_, hzero, hsucc⟩
  · have h0 : extDeriv (𝓡 (d + 1)) (functionForm (𝓡 (d + 1)) φ) = 0 := by
      refine eq_zero_of_forall_integral_wedge_eq_zero oN rfl
        (isSmoothForm_functionForm hφ).extDeriv fun κ hκ => ?_
      show formPairing oN κ _ = 0
      have e : (fun y => φ y • one y) = functionForm (𝓡 (d + 1)) φ := funext fun y =>
        ContinuousAlternatingMap.ext fun _ => mul_one _
      have hv := hval (d + 1) 0 rfl _ hκ.extDeriv one hone
      rw [diagonalTerm_extDeriv oN hη hD hdD hκ hone rfl,
        hval d 1 rfl κ hκ _ hone.extDeriv, hd1, e, Nat.mul_zero, pow_zero, one_mul,
        show (fun y => φ y • (0 : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin 1]→L[ℝ] ℝ) y) = 0
          from funext fun y => smul_zero _,
        formPairing_zero_right oN hκ, mul_zero, mul_zero] at hv
      rw [formPairing_extDeriv oN hκ (isSmoothForm_functionForm hφ), ← hv, mul_zero]
    exact (IsLocallyConstant.iff_eventually_eq φ).2 fun y =>
      eventually_eq_of_extDeriv_eq_zero (isSmoothForm_functionForm hφ) h0 y
  · have h := congrArg (fun F => F y ![]) (hzero one hone)
    have hz : kernelValue oN (pairReading η) 0 (extDeriv (𝓡 (d + 1)) one) = 0 := by
      rw [hd1]
      exact kernelValue_zero_form oN hη 0
    simp only [hz, smul_zero] at h
    have e : φ y * 1 + kernelValue oN (pairReading D) 0 one y ![] = 0 := h.symm
    linarith

end Codimension

end QuantisationTheory.BVBFV.RegularPrimitive

end
