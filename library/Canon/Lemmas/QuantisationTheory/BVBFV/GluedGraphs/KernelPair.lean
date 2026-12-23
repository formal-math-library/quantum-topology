/-
The kernels of the graphs of both pieces paired along the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrameSigns
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.KernelSigns
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.SeamMaps

/-!
# Kernels of both pieces paired

The sum over the degrees of the seam fields of the products of the kernels of both pieces, with
the signs of Wick's rule, is graph by graph a sign times the product of the fibre integrals.

## Main definitions

* `QuantisationTheory.BVBFV.frontPairIntegrand`: the product of two fibre integrals on the seam.
* `QuantisationTheory.BVBFV.pairKernelExponent`: the exponent of the sign of two graphs.

## Main results

* `QuantisationTheory.BVBFV.sum_signs_mul_kernelProduct`: **one pair of graphs.**
* `QuantisationTheory.BVBFV.configurationIntegral_signedKernelSum_front`: **all graphs.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P) {ι : Type}
  {gd₁ : GaugeData n P₁.M P₁.N} {gd₂ : GaugeData n P₂.M P₂.N} {V₁ : Interaction n P₁.M ι}
  {V₂ : Interaction n P₂.M ι} {k K₁ K₂ : ℕ} {i : Fin k → ι}
  {a : List (gd₁.variables ι).Point} {c : List (gd₂.variables ι).Point}
  {τ₁ : Fin K₁ → V₁.Monomial} {τ₂ : Fin K₂ → V₂.Monomial}
  (Γ₁ : HalfEdge V₁ gd₁ τ₁ (frontRef false i a) →
    HalfEdge V₁ gd₁ τ₁ (frontRef false i a) ⊕ Fin (frontRef false i a).length)
  (Γ₂ : HalfEdge V₂ gd₂ τ₂ (frontRef true i c) →
    HalfEdge V₂ gd₂ τ₂ (frontRef true i c) ⊕ Fin (frontRef true i c).length)

/-- The product of the parts of degrees `D₁`, `D₂` of the fibre integrals of two graphs, pulled
back to the seam. -/
def frontPairIntegrand (D₁ D₂ : ℕ) : (Fin 0 → P.M) → (Fin k → Gl.S) →
    (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ s w =>
  (wedgeValue
    [⟨D₁, (fibreForm P₁.orientation P₁.boundaryOrientation (frontFactors Γ₁) D₁
      (Gl.seam₁ ∘ s)).compContinuousLinearMap (powerDeriv Gl.seam₁ s)⟩,
      ⟨D₂, (fibreForm P₂.orientation P₂.boundaryOrientation (frontFactors Γ₂) D₂
        (Gl.seam₂ ∘ s)).compContinuousLinearMap (powerDeriv Gl.seam₂ s)⟩]
    (fun j => (w j).2) : ℂ)

/-- The exponent of the sign of two graphs paired, for outer variables of degree `d`. -/
def pairKernelExponent (d : ℤ) : ℤ :=
  kernelExponent n k K₁ K₂ d
    (degreeTotal (dataItems ((frontRest V₁ gd₁ τ₁ (frontRef false i a) k Γ₁).map (slotData Γ₁))))
    (degreeTotal (dataItems ((frontRest V₂ gd₂ τ₂ (frontRef true i c) k Γ₂).map (slotData Γ₂))))
    (configurationDimension n K₁ (k + boundaryCount gd₁ a) : ℕ)
    (configurationDimension n K₂ (k + boundaryCount gd₂ c) : ℕ)
    ((k : ℤ) * n - frontDegree Γ₁)

/-- **One pair of graphs**: the kernels of all degrees with Wick's signs. -/
theorem sum_signs_mul_kernelProduct (d : ℤ) (x : Fin 0 → P.M) (y : Fin k → Gl.S)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    ∑ q : Fin k → Fin (n + 1), contractionSign n q d * interleavingSign n q *
        ((((frontSign Γ₁ fun r => (q r : ℕ)) : ℤˣ) : ℤ) *
          (((frontSign Γ₂ fun r => n - (q r : ℕ)) : ℤˣ) : ℤ)) *
        kernelProduct Gl (frontKernel Gl Γ₁ Gl.seam₁ fun r => n - (q r : ℕ))
          (frontKernel Gl Γ₂ Gl.seam₂ fun r => (q r : ℕ)) x y w =
      (signValue ((pairKernelExponent Γ₁ Γ₂ d).negOnePow * frontRestSign k Γ₁ *
          frontRestSign k Γ₂) : ℂ) *
        frontPairIntegrand Gl Γ₁ Γ₂ (frontDegree Γ₁) (frontDegree Γ₂) x y w := by
  classical
  have hle : ∀ (q : Fin k → Fin (n + 1)) r, (q r : ℕ) ≤ n := fun q r => Nat.le_of_lt_succ (q r).2
  set D₁ := frontDegree Γ₁
  set D₂ := frontDegree Γ₂
  set A := (fibreForm P₁.orientation P₁.boundaryOrientation (frontFactors Γ₁) D₁
    (Gl.seam₁ ∘ y)).compContinuousLinearMap (powerDeriv Gl.seam₁ y)
  set B := (fibreForm P₂.orientation P₂.boundaryOrientation (frontFactors Γ₂) D₂
    (Gl.seam₂ ∘ y)).compContinuousLinearMap (powerDeriv Gl.seam₂ y)
  set W : (Fin k → Fin (n + 1)) → ℂ := fun q => (wedgeValue
    [(⟨D₁, blockPart (fun r => n - (q r : ℕ)) A⟩ : HomForm (PowerVector n k)),
      ⟨D₂, blockPart (fun r => (q r : ℕ)) B⟩] (fun j => (w j).2) : ℂ)
  have hW : ∀ q : Fin k → Fin (n + 1),
      kernelProduct Gl (frontKernel Gl Γ₁ Gl.seam₁ fun r => n - (q r : ℕ))
        (frontKernel Gl Γ₂ Gl.seam₂ fun r => (q r : ℕ)) x y w = W q := fun q => by
    simp only [kernelProduct, kernelIntegrand, frontKernel, Pi.zero_apply, List.cons_append,
      List.nil_append, W]
    rw [wedgeValue_eq_zero_of_mem (q := D₂) (l := [_, ⟨D₂, 0⟩]) (by simp [D₂]),
      wedgeValue_eq_zero_of_mem (q := D₁) (l := [⟨D₁, 0⟩, _]) (by simp [D₁]),
      wedgeValue_eq_zero_of_mem (q := D₁) (l := [⟨D₁, 0⟩, _]) (by simp [D₁])]
    simp [A, B, D₁, D₂]
  have hsign : ∀ q : Fin k → Fin (n + 1), contractionSign n q d * interleavingSign n q *
      ((((frontSign Γ₁ fun r => (q r : ℕ)) : ℤˣ) : ℤ) *
        (((frontSign Γ₂ fun r => n - (q r : ℕ)) : ℤˣ) : ℤ)) * W q =
      (signValue ((pairKernelExponent Γ₁ Γ₂ d).negOnePow * frontRestSign k Γ₁ *
          frontRestSign k Γ₂) : ℂ) * W q := by
    intro q
    by_cases hq : ∑ r, (n - (q r : ℕ)) = D₁
    · have hsum : (∑ r, ((q r : ℕ) : ℤ)) = (k : ℤ) * n - D₁ := by
        rw [← hq, Nat.cast_sum, Finset.sum_congr rfl fun r _ => Nat.cast_sub (hle q r),
          Finset.sum_sub_distrib]
        simp
      refine congrArg (· * W q) ?_
      rw [frontSign, frontSign, pairKernelExponent, ← hsum]
      have h := contractionSign_mul_frontExponents (n := n) K₁ K₂ d
        (degreeTotal (dataItems ((frontRest V₁ gd₁ τ₁ (frontRef false i a) k Γ₁).map
          (slotData Γ₁))))
        (degreeTotal (dataItems ((frontRest V₂ gd₂ τ₂ (frontRef true i c) k Γ₂).map
          (slotData Γ₂))))
        (configurationDimension n K₁ (k + boundaryCount gd₁ a) : ℕ)
        (configurationDimension n K₂ (k + boundaryCount gd₂ c) : ℕ) q
      simp only [signValue, Units.val_mul, Int.cast_mul, Complex.ofReal_mul,
        Complex.ofReal_intCast] at h ⊢
      rw [← h]
      ring
    · have hW0 : W q = 0 := by
        simp only [W, blockPart_eq_zero_of_sum_ne (Ne.symm hq)]
        rw [wedgeValue_eq_zero_of_mem (q := D₁) (by simp)]
        simp
      simp [hW0]
  simp only [hW, hsign]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, wedgeValue_pair_blockPart]
  rfl

/-- The product of two graphs is absolutely integrable. -/
theorem isConfigurationIntegrable_frontPairIntegrand (hi₁ : gd₁.incl = P₁.incl)
    (hη₁ : IsSmoothOnTwoPoints P₁ gd₁.eta) (hi₂ : gd₂.incl = P₂.incl)
    (hη₂ : IsSmoothOnTwoPoints P₂ gd₂.eta)
    (hchi₁ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₁.chi r))
    (hchiDual₁ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₁.chiDual r))
    (hchi₂ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₂.chi r))
    (hchiDual₂ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₂.chiDual r))
    (hΓ₁ : IsGraph V₁ gd₁ τ₁ (frontRef false i a) Γ₁)
    (hΓ₂ : IsGraph V₂ gd₂ τ₂ (frontRef true i c) Γ₂) (D₁ D₂ : ℕ) :
    IsConfigurationIntegrable P.orientation Gl.seamOrientation
      (frontPairIntegrand Gl Γ₁ Γ₂ D₁ D₂) := by
  obtain ⟨L₁, hL₁, e₁, -⟩ := exists_frontPointFactors Γ₁ hchi₁ hchiDual₁ hΓ₁
  obtain ⟨L₂, hL₂, e₂, -⟩ := exists_frontPointFactors Γ₂ hchi₂ hchiDual₂ hΓ₂
  have h := isConfigurationIntegrable_jointFibre P.orientation (isSeamMap_seam₁ Gl)
    (isSeamMap_seam₂ Gl) injective_id injective_id (G₁ := gd₁) (G₂ := gd₂) hi₁ hη₁ hi₂ hη₂
    (L₀ := []) (by simp) hL₁ hL₂ D₁ D₂
  have he : frontPairIntegrand Gl Γ₁ Γ₂ D₁ D₂ = fun (_ : Fin 0 → P.M) y w =>
      (wedgeValue (seamFormFactors [] y ++ [⟨D₁, pieceFibre Gl.seam₁ id gd₁ L₁ D₁ y⟩,
        ⟨D₂, pieceFibre Gl.seam₂ id gd₂ L₂ D₂ y⟩]) (fun j => (w j).2) : ℂ) := by
    funext x y w
    simp only [frontPairIntegrand, e₁, e₂, seamFormFactors, List.map_nil, List.nil_append,
      pieceFibre]
    rfl
  rw [he]
  exact h

open Classical in
/-- **The kernels of all graphs of given powers of `ħ` paired.** -/
theorem configurationIntegral_signedKernelSum_front (hi₁ : gd₁.incl = P₁.incl)
    (hη₁ : IsSmoothOnTwoPoints P₁ gd₁.eta) (hi₂ : gd₂.incl = P₂.incl)
    (hη₂ : IsSmoothOnTwoPoints P₂ gd₂.eta)
    (hchi₁ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₁.chi r))
    (hchiDual₁ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₁.chiDual r))
    (hchi₂ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₂.chi r))
    (hchiDual₂ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd₂.chiDual r))
    {κ μ : (Fin k → Fin (n + 1)) → SeamKernel Gl k} {e₁ e₂ : ℤ}
    (hκ : ∀ q ν x y w, kernelProduct Gl (κ q) ν x y w = ∑ τ : Fin K₁ → V₁.Monomial,
      ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V₁ gd₁ τ (frontRef false i a) Γ ∧
          graphExponent Γ = e₁),
        (K₁.factorial : ℂ)⁻¹ * graphConstant Γ *
            (((frontSign Γ fun r => (q r : ℕ) : ℤˣ) : ℤ) : ℂ) *
          ((frameConstant n k K₁ (boundaryCount gd₁ a) : ℂ) * ((1 : ℝ) : ℂ) ^ k) *
          kernelProduct Gl (frontKernel Gl Γ Gl.seam₁ fun r => n - (q r : ℕ)) ν x y w)
    (hμ : ∀ q ν x y w, kernelProduct Gl ν (μ q) x y w = ∑ τ : Fin K₂ → V₂.Monomial,
      ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V₂ gd₂ τ (frontRef true i c) Γ ∧
          graphExponent Γ = e₂),
        (K₂.factorial : ℂ)⁻¹ * graphConstant Γ *
            (((frontSign Γ fun r => n - (q r : ℕ) : ℤˣ) : ℤ) : ℂ) *
          ((frameConstant n k K₂ (boundaryCount gd₂ c) : ℂ) * ((-1 : ℝ) : ℂ) ^ k) *
          kernelProduct Gl ν (frontKernel Gl Γ Gl.seam₂ fun r => (q r : ℕ)) x y w)
    (d : ℤ) :
    IsConfigurationIntegrable P.orientation Gl.seamOrientation (signedKernelSum Gl d κ μ) ∧
      configurationIntegral P.orientation Gl.seamOrientation (signedKernelSum Gl d κ μ) =
        ∑ τ : Fin K₁ → V₁.Monomial,
          ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V₁ gd₁ τ (frontRef false i a) Γ ∧
              graphExponent Γ = e₁),
            ∑ τ' : Fin K₂ → V₂.Monomial,
              ∑ Γ' ∈ Finset.univ.filter (fun Γ => IsGraph V₂ gd₂ τ' (frontRef true i c) Γ ∧
                  graphExponent Γ = e₂),
                (K₁.factorial : ℂ)⁻¹ * graphConstant Γ *
                  ((K₂.factorial : ℂ)⁻¹ * graphConstant Γ') * (-1) ^ k *
                  (signValue ((pairKernelExponent Γ Γ' d).negOnePow * frontRestSign k Γ *
                    frontRestSign k Γ') : ℂ) *
                  configurationIntegral P.orientation Gl.seamOrientation
                    (frontPairIntegrand Gl Γ Γ' (frontDegree Γ) (frontDegree Γ')) := by
  let J₁ := Σ τ : Fin K₁ → V₁.Monomial, HalfEdge V₁ gd₁ τ (frontRef false i a) →
    HalfEdge V₁ gd₁ τ (frontRef false i a) ⊕ Fin (frontRef false i a).length
  let J₂ := Σ τ : Fin K₂ → V₂.Monomial, HalfEdge V₂ gd₂ τ (frontRef true i c) →
    HalfEdge V₂ gd₂ τ (frontRef true i c) ⊕ Fin (frontRef true i c).length
  let S : Finset (J₁ × J₂) := (Finset.univ.sigma fun τ => Finset.univ.filter fun Γ =>
      IsGraph V₁ gd₁ τ (frontRef false i a) Γ ∧ graphExponent Γ = e₁) ×ˢ
    Finset.univ.sigma fun τ => Finset.univ.filter fun Γ =>
      IsGraph V₂ gd₂ τ (frontRef true i c) Γ ∧ graphExponent Γ = e₂
  let H : J₁ × J₂ → (Fin 0 → P.M) → (Fin k → Gl.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun t x y w =>
    (K₁.factorial : ℂ)⁻¹ * graphConstant t.1.2 *
      ((K₂.factorial : ℂ)⁻¹ * graphConstant t.2.2) * (-1) ^ k *
      (signValue ((pairKernelExponent t.1.2 t.2.2 d).negOnePow * frontRestSign k t.1.2 *
        frontRestSign k t.2.2) : ℂ) *
      frontPairIntegrand Gl t.1.2 t.2.2 (frontDegree t.1.2) (frontDegree t.2.2) x y w
  have hS : ∀ t ∈ S, IsConfigurationIntegrable P.orientation Gl.seamOrientation (H t) := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 ht
    exact (isConfigurationIntegrable_frontPairIntegrand Gl t.1.2 t.2.2 hi₁ hη₁ hi₂ hη₂ hchi₁
      hchiDual₁ hchi₂ hchiDual₂ (Finset.mem_filter.1 (Finset.mem_sigma.1 h₁).2).2.1
      (Finset.mem_filter.1 (Finset.mem_sigma.1 h₂).2).2.1 _ _).const_mul _
  have hexp : ∀ F : J₁ × J₂ → ℂ, ∑ t ∈ S, F t = ∑ τ : Fin K₁ → V₁.Monomial,
      ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V₁ gd₁ τ (frontRef false i a) Γ ∧
          graphExponent Γ = e₁),
        ∑ τ' : Fin K₂ → V₂.Monomial,
          ∑ Γ' ∈ Finset.univ.filter (fun Γ => IsGraph V₂ gd₂ τ' (frontRef true i c) Γ ∧
              graphExponent Γ = e₂), F (⟨τ, Γ⟩, ⟨τ', Γ'⟩) := fun F =>
    (Finset.sum_product ..).trans ((Finset.sum_sigma ..).trans
      (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ _ => Finset.sum_sigma ..))
  have hsum : signedKernelSum Gl d κ μ = fun x y w => ∑ t ∈ S, H t x y w := by
    funext x y w
    rw [hexp]
    simp only [H]
    simp only [mul_assoc _ _ (frontPairIntegrand _ _ _ _ _ _ _ _)]
    simp only [← sum_signs_mul_kernelProduct]
    simp only [signedKernelSum, hκ, hμ, frameConstant_eq_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Γ' _ => Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring
  rw [hsum]
  obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum S H hS
  refine ⟨h1, h2.trans ?_⟩
  rw [hexp]
  simp only [H, configurationIntegral_mul_left]

end QuantisationTheory.BVBFV
