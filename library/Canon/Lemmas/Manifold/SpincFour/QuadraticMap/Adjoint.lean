/-
The adjoints of the order-zero terms of the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.Manifold.SpincFour.Operator.Connection
import Canon.Lemmas.Manifold.SpincFour.Operator.Forms
import Canon.Lemmas.Manifold.SpincFour.QuadraticMap.Field

/-!
# The adjoints of the order-zero terms

For a positive spinor `ψ` at a point the maps `a ↦ i γ(a) ψ` and `φ ↦ σ(ψ, φ)` have as adjoints,
in the inner products of the coefficients in a positive frame, `χ ↦ τ(ψ, χ)` with
`τ(ψ, χ)(v) = Re ⟨i γ(v) ψ, χ⟩`, and `β ↦ (i/2) ρ(β) ψ`.

## Main definitions

* `Manifold.SpincStructureFour.spinorOneForm S i x ψ χ`: the one-form `τ(ψ, χ)`.

## Main results

* `re_dotProduct_oneFormAction`: the first adjointness.
* `inner_selfDualCoeff_spinorTwoForm`: the second adjointness.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {x : M} {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficient of a one-form is its value on the frame. -/
theorem oneFormCoeff_apply (a : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (k : Fin 4) :
    oneFormCoeff L a k = a ![L (FormCoeff.stdBasis 4 k)] := by
  show pointCoeff L (singleDegree 1 a) {k} = _
  rw [pointCoeff_apply, FormCoeff.formCoeff_apply (Finset.card_singleton k)]
  simp only [singleDegree, LinearMap.coe_single, Pi.single_eq_same,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg a (funext fun t => by
    rw [Fin.eq_zero t]
    simp [Finset.orderEmbOfFin_singleton])

omit [IsManifold (𝓡 4) ∞ M] in
/-- The inner product of one-forms in a frame. -/
theorem inner_oneFormCoeff_eq_sum (a a' : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    ⟪oneFormCoeff L a, oneFormCoeff L a'⟫ =
      ∑ k, a ![L (FormCoeff.stdBasis 4 k)] * a' ![L (FormCoeff.stdBasis 4 k)] := by
  simp only [PiLp.inner_apply, Real.inner_apply, oneFormCoeff_apply]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficients of a two-form and a number. -/
theorem selfDualCoeff_apply (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (f : ℝ) :
    selfDualCoeff L (β, f) =
      !₂[f, β ![L (FormCoeff.stdBasis 4 0), L (FormCoeff.stdBasis 4 1)] +
          β ![L (FormCoeff.stdBasis 4 2), L (FormCoeff.stdBasis 4 3)],
        β ![L (FormCoeff.stdBasis 4 0), L (FormCoeff.stdBasis 4 2)] -
          β ![L (FormCoeff.stdBasis 4 1), L (FormCoeff.stdBasis 4 3)],
        β ![L (FormCoeff.stdBasis 4 0), L (FormCoeff.stdBasis 4 3)] +
          β ![L (FormCoeff.stdBasis 4 1), L (FormCoeff.stdBasis 4 2)]] := by
  have h2 : ∀ k l : Fin 4, k < l →
      pointCoeff L (singleDegree 2 β + singleDegree 0 (zeroFormOf f)) {k, l} =
        β ![L (FormCoeff.stdBasis 4 k), L (FormCoeff.stdBasis 4 l)] := fun k l hkl => by
    rw [pointCoeff_apply, FormCoeff.formCoeff_apply (Finset.card_pair hkl.ne)]
    simp only [singleDegree, LinearMap.coe_single, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (2 : ℕ) ≠ 0 by decide), add_zero,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg β (funext fun t => ?_)
    have e : ⇑(({k, l} : Finset (Fin 4)).orderEmbOfFin (Finset.card_pair hkl.ne)) = ![k, l] :=
      (Finset.orderEmbOfFin_unique _ (fun i => by fin_cases i <;> simp)
        (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all)).symm
    fin_cases t <;> simp [e]
  have h0 : pointCoeff L (singleDegree 2 β + singleDegree 0 (zeroFormOf f)) ∅ = f := by
    rw [pointCoeff_apply, FormCoeff.formCoeff_apply Finset.card_empty]
    simp [zeroFormOf]
  show FormCoeff.selfDualProj (pointCoeff L (singleDegree 2 β + singleDegree 0 (zeroFormOf f))) = _
  rw [FormCoeff.selfDualProj_apply, h0, h2 0 1 (by decide), h2 2 3 (by decide),
    h2 0 2 (by decide), h2 1 3 (by decide), h2 0 3 (by decide), h2 1 2 (by decide)]

/-- The inner product of self-dual forms and numbers in a positive frame. -/
theorem IsPosOrthoFrame.inner_selfDualCoeff_eq_sum (hL : IsPosOrthoFrame g o x L)
    {β β' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : hodgeStar g o 2 β x = β x)
    (hβ' : hodgeStar g o 2 β' x = β' x) (f f' : ℝ) :
    ⟪selfDualCoeff L (β x, f), selfDualCoeff L (β' x, f')⟫ =
      (∑ k, ∑ l, β x ![L (FormCoeff.stdBasis 4 k), L (FormCoeff.stdBasis 4 l)] *
        β' x ![L (FormCoeff.stdBasis 4 k), L (FormCoeff.stdBasis 4 l)]) + f * f' := by
  obtain ⟨B, hLB, hon, ho⟩ := hL
  obtain ⟨a1, a2, a3⟩ :=
    (hodgeStar_two_form_eq_self_iff g o finrank_euclideanSpace_fin B hon ho β).1 hβ
  obtain ⟨c1, c2, c3⟩ :=
    (hodgeStar_two_form_eq_self_iff g o finrank_euclideanSpace_fin B hon ho β').1 hβ'
  have self : ∀ (w : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) u, w ![u, u] = 0 := fun w u =>
    w.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  simp only [selfDualCoeff_apply, hLB, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_four,
    self, ContinuousAlternatingMap.apply_pair_swap _ (B 0) (B 1),
    ContinuousAlternatingMap.apply_pair_swap _ (B 0) (B 2),
    ContinuousAlternatingMap.apply_pair_swap _ (B 0) (B 3),
    ContinuousAlternatingMap.apply_pair_swap _ (B 1) (B 2),
    ContinuousAlternatingMap.apply_pair_swap _ (B 3) (B 1),
    ContinuousAlternatingMap.apply_pair_swap _ (B 2) (B 3), a1, a2, a3, c1, c2, c3]
  simp
  ring

namespace SpincStructureFour

/-- The one-form `v ↦ Re ⟨i γ(v) ψ, χ⟩` on the model space. -/
def modelOneForm (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (ψ χ : Fin 2 → ℂ) : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap
      { toFun := fun v => (star χ ⬝ᵥ (Complex.I • (γ v *ᵥ ψ))).re
        map_add' := fun v w => by simp [add_mulVec, smul_add, dotProduct_add]
        map_smul' := fun c v => by simp [smul_mulVec, smul_comm Complex.I, dotProduct_smul] })

/-- The values on the model space. -/
theorem modelOneForm_apply (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (ψ χ : Fin 2 → ℂ) (v : Fin 1 → EuclideanSpace ℝ (Fin 4)) :
    modelOneForm γ ψ χ v = (star χ ⬝ᵥ (Complex.I • (γ (v 0) *ᵥ ψ))).re := by
  simp [modelOneForm]

/-- `modelOneForm` as a bilinear map. -/
def modelOneFormBilin (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (modelOneForm γ)
    (fun ψ ψ' χ => ContinuousAlternatingMap.ext fun v => by
      simp [modelOneForm_apply, mulVec_add, smul_add, dotProduct_add])
    (fun c ψ χ => ContinuousAlternatingMap.ext fun v => by
      simp [modelOneForm_apply, mulVec_smul, smul_comm Complex.I, dotProduct_smul])
    (fun ψ χ χ' => ContinuousAlternatingMap.ext fun v => by
      simp [modelOneForm_apply, star_add, add_dotProduct]
      ring)
    (fun c ψ χ => ContinuousAlternatingMap.ext fun v => by
      simp [modelOneForm_apply, star_smul, smul_dotProduct]
      ring)

/-- The one-form `τ(ψ, χ)(v) = Re ⟨i γ(v) ψ, χ⟩` of a positive and a negative spinor. -/
def spinorOneForm (S : SpincStructureFour g o) (i : S.Index) (x : M) :
    (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) →ₗ[ℝ] TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ :=
  modelOneFormBilin (S.clifford i x)

variable {S : SpincStructureFour g o} {i j : S.Index}

/-- The values of the one-form. -/
theorem spinorOneForm_apply (ψ χ : Fin 2 → ℂ) (v : TangentSpace (𝓡 4) x) :
    S.spinorOneForm i x ψ χ ![v] =
      (star χ ⬝ᵥ (Complex.I • (S.clifford i x v *ᵥ ψ))).re :=
  modelOneForm_apply _ _ _ ![v]

/-- The one-form in another frame. -/
theorem spinorOneForm_coord (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j) (ψ χ : Fin 2 → ℂ) :
    S.spinorOneForm i x (S.coordPlus i j x *ᵥ ψ) (S.coordMinus i j x *ᵥ χ) =
      S.spinorOneForm j x ψ χ := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0] from funext fun t => by rw [Fin.eq_zero t]; rfl, spinorOneForm_apply,
    spinorOneForm_apply, mulVec_mulVec, S.clifford_coordChange i j x ⟨hi, hj⟩, ← mulVec_mulVec,
    ← mulVec_smul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show (S.coordMinus i j x)ᴴ * S.coordMinus i j x = 1 from
      Matrix.mem_unitaryGroup_iff'.1 (S.coordMinus_mem_unitaryGroup i j x ⟨hi, hj⟩), one_mulVec]

/-- **`χ ↦ τ(ψ, χ)` is adjoint to `a ↦ i γ(a) ψ`.** -/
theorem re_dotProduct_oneFormAction (hL : IsPosOrthoFrame g o x L)
    (a : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (ψ χ : Fin 2 → ℂ) :
    (star χ ⬝ᵥ (Complex.I • (S.oneFormAction i x a *ᵥ ψ))).re =
      ⟪oneFormCoeff L a, oneFormCoeff L (S.spinorOneForm i x ψ χ)⟫ := by
  obtain ⟨B, hLB, hon, -⟩ := hL
  rw [inner_oneFormCoeff_eq_sum, oneFormAction_eq_sum a hon]
  simp only [spinorOneForm_apply, hLB, sum_mulVec, smul_mulVec, Finset.smul_sum, dotProduct_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm Complex.I, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

/-- **`β ↦ (i/2) ρ(β) ψ` is adjoint to `φ ↦ σ(ψ, φ)`.** -/
theorem inner_selfDualCoeff_spinorTwoForm (hx : x ∈ S.baseSet i) (hL : IsPosOrthoFrame g o x L)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : hodgeStar g o 2 β x = β x)
    (f : ℝ) (ψ φ : Fin 2 → ℂ) :
    ⟪selfDualCoeff L (β x, f), selfDualCoeff L (S.spinorTwoForm i x ψ φ, 0)⟫ =
      (star φ ⬝ᵥ ((Complex.I / 2) • (S.cliffordTwoForm i x (β x) *ᵥ ψ))).re := by
  classical
  set σ : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ :=
    Function.update 0 x (S.spinorTwoForm i x ψ φ)
  have hσ : σ x = S.spinorTwoForm i x ψ φ := Function.update_self ..
  have hs : hodgeStar g o 2 σ x = σ x :=
    hodgeStar_twoFormOfMatrix hx (hσ.trans (spinorTwoForm_apply ψ φ))
  obtain ⟨B, hLB, hon, ho⟩ := id hL
  have h := re_dotProduct_cliffordTwoForm (S := S) (i := i) hon (β x) ψ φ
  rw [← hσ, hL.inner_selfDualCoeff_eq_sum hβ hs, hσ, mul_zero, add_zero]
  simp only [hLB]
  rw [smul_mulVec] at h
  rw [div_eq_mul_inv, mul_comm Complex.I, mul_smul, dotProduct_smul, smul_eq_mul,
    show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, h]
  ring

end SpincStructureFour

end Manifold
