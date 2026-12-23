/-
The forms of coefficient vectors of a space of residual fields.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# The complex of a space of residual fields

A vector of coefficients on the coordinates of a space of residual fields gives a form of each
degree on either side.  The matrix of the differential acts on such vectors as the de Rham
differential does on their forms, squares to zero, and the integral of a product of two of the
forms is the sum of the products of the coefficients.

## Main results

* `QuantisationTheory.BVBFV.differential_comp`: the differential squares to zero.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The vector `a` is supported on the coordinates of form degree `q`. -/
def IsHomogeneous (q : ℕ) (a : W.Res → ℝ) : Prop :=
  ∀ r, W.deg r ≠ q → a r = 0

/-- The differential on the coefficients of the forms of the `A`-fields. -/
def differentialA : (W.Res → ℝ) →ₗ[ℝ] W.Res → ℝ :=
  LinearMap.pi fun s => ∑ r, W.differential r s • LinearMap.proj r

/-- The differential on the coefficients of the forms of the `B`-fields, without its signs. -/
def differentialB : (W.Res → ℝ) →ₗ[ℝ] W.Res → ℝ :=
  LinearMap.pi fun r => ∑ s, W.differential r s • LinearMap.proj s

theorem differentialA_apply (a : W.Res → ℝ) (s : W.Res) :
    differentialA W a s = ∑ r, a r * W.differential r s := by
  simp [differentialA, mul_comm]

theorem differentialB_apply (b : W.Res → ℝ) (r : W.Res) :
    differentialB W b r = ∑ s, W.differential r s * b s := by
  simp [differentialB]

/-- The representative of a coordinate, read in degree `q`. -/
def chiTerm (q : ℕ) (r : W.Res) :
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q :=
  if h : W.deg r = q then h ▸ W.chi r else 0

/-- The dual representative of a coordinate, read in degree `q`. -/
def chiDualTerm (q : ℕ) (r : W.Res) :
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q :=
  if h : n + 1 - W.deg r = q then h ▸ W.chiDual r else 0

/-- The forms of degree `q` of the `A`-fields with given coefficients. -/
def formA (q : ℕ) : (W.Res → ℝ) →ₗ[ℝ]
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q :=
  ∑ r, (LinearMap.proj r).smulRight (chiTerm W q r)

/-- The forms of degree `q` of the `B`-fields with given coefficients. -/
def formB (q : ℕ) : (W.Res → ℝ) →ₗ[ℝ]
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q :=
  ∑ r, (LinearMap.proj r).smulRight (chiDualTerm W q r)

/-- A form of another degree has no values in degree `q`. -/
theorem wedgeValue_singleton_of_ne {m q : ℕ} (h : m ≠ q)
    (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : wedgeValue [⟨m, α⟩] w = 0 :=
  dif_neg (by simpa [degreeSum] using h)

/-- The value of a form with Dirichlet conditions at a point on given vectors. -/
def evaluation {t : Set P.N} {q : ℕ} (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q →ₗ[ℝ] ℝ where
  toFun η := η.1 x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of a form with coefficients. -/
theorem formA_apply (q : ℕ) (a : W.Res → ℝ) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (formA W q a).1 x w = ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w := by
  show evaluation x w (formA W q a) = _
  simp only [formA, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => congrArg (a r * ·) ?_
  show (chiTerm W q r).1 x w = _
  rw [chiTerm]
  split
  next h => subst h; exact (wedgeValue_singleton_apply ((W.chi r).1 x) w).symm
  next h => exact (wedgeValue_singleton_of_ne h _ w).symm

/-- The values of a dual form with coefficients. -/
theorem formB_apply (q : ℕ) (b : W.Res → ℝ) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (formB W q b).1 x w =
      ∑ r, b r * wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w := by
  show evaluation x w (formB W q b) = _
  simp only [formB, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => congrArg (b r * ·) ?_
  show (chiDualTerm W q r).1 x w = _
  rw [chiDualTerm]
  split
  next h => subst h; exact (wedgeValue_singleton_apply ((W.chiDual r).1 x) w).symm
  next h => exact (wedgeValue_singleton_of_ne h _ w).symm

/-- The de Rham differential of a representative. -/
theorem extDeriv_chiTerm (q : ℕ) (r : W.Res) (hr : W.deg r = q) (x : P.M)
    (w : Fin (q + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (chiTerm W q r).1 x w =
      (formA W (q + 1) (W.differential r)).1 x w := by
  subst hr
  rw [formA_apply, chiTerm, dif_pos rfl]
  exact W.extDeriv_chi r x w

/-- **The differential of the complex is the de Rham differential of the forms.** -/
theorem extDeriv_formA (q : ℕ) (a : W.Res → ℝ) (ha : IsHomogeneous W q a) :
    Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q (formA W q a) =
      (formA W (q + 1) (differentialA W a)).1 := by
  have h : differentialA W a = ∑ r, a r • W.differential r := by
    funext s
    simp [differentialA_apply]
  simp only [h, map_sum, map_smul, formA, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smulRight_apply, LinearMap.coe_proj, Function.eval]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : W.deg r = q
  · refine congrArg (a r • ·) (funext fun x => ContinuousAlternatingMap.ext fun w => ?_)
    refine (extDeriv_chiTerm W q r hr x w).trans ?_
    simp [formA]
  · simp [ha r hr]

/-- The forms of one product of coefficients. -/
theorem wedgeIntegral_chiTerm {p : ℕ} (hp : p ≤ n + 1) (r s : W.Res) :
    P.wedgeIntegral (chiDualTerm W (n + 1 - p) r).1 (chiTerm W p s).1 =
      if r = s ∧ W.deg s = p then 1 else 0 := by
  classical
  have hz : ∀ {m m' : ℕ}
      (γ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin m]→L[ℝ] ℝ)
      (γ' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin m']→L[ℝ] ℝ),
      γ = 0 ∨ γ' = 0 → P.wedgeIntegral γ γ' = 0 := fun γ γ' h => by
    rcases h with rfl | rfl
    · simpa [PolarisedManifold.wedgeIntegral] using
        integral_wedgeForms_smul_left P.orientation 0 0 γ'
    · simpa [PolarisedManifold.wedgeIntegral] using
        integral_wedgeForms_smul_right P.orientation 0 γ 0
  by_cases hs : W.deg s = p
  swap
  · rw [if_neg fun h => hs h.2, chiTerm, dif_neg hs]
    exact hz _ _ (Or.inr rfl)
  subst hs
  by_cases hr : n + 1 - W.deg r = n + 1 - W.deg s
  swap
  · rw [if_neg fun h => hr (by rw [h.1]), chiDualTerm, dif_neg hr]
    exact hz _ _ (Or.inl rfl)
  have hd : W.deg r = W.deg s := by have := W.deg_le r; omega
  have key : ∀ (q : ℕ) (h : n + 1 - W.deg r = q),
      P.wedgeIntegral (h ▸ W.chiDual r).1 (W.chi s).1 =
        P.wedgeIntegral (W.chiDual r).1 (W.chi s).1 := by
    intro q h; subst h; rfl
  rw [chiTerm, dif_pos rfl, chiDualTerm, dif_pos hr, key _ hr]
  by_cases h : r = s
  · rw [if_pos ⟨h, rfl⟩]; exact (W.duality r s hd).1 h
  · rw [if_neg fun h' => h h'.1]; exact (W.duality r s hd).2 h

/-- The integral of a product as a bilinear form on forms with Dirichlet conditions. -/
def integralForm (p q : ℕ) :
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q →ₗ[ℝ]
      Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun β α => P.wedgeIntegral β.1 α.1)
    (fun β β' α => integral_wedgeForms_add_left P.orientation β.2.1 β'.2.1 α.2.1)
    (fun c β α => integral_wedgeForms_smul_left P.orientation c β.1 α.1)
    (fun β α α' => integral_wedgeForms_add_right P.orientation β.2.1 α.2.1 α'.2.1)
    (fun c β α => integral_wedgeForms_smul_right P.orientation c β.1 α.1)

/-- **The integral of a product of two forms in coefficients.** -/
theorem wedgeIntegral_form {p : ℕ} (hp : p ≤ n + 1) (a b : W.Res → ℝ)
    (ha : IsHomogeneous W p a) :
    P.wedgeIntegral (formB W (n + 1 - p) b).1 (formA W p a).1 = ∑ r, b r * a r := by
  classical
  show integralForm p (n + 1 - p) (formB W (n + 1 - p) b) (formA W p a) = _
  simp only [formA, formB, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ r, integralForm p (n + 1 - p) (chiDualTerm W (n + 1 - p) r) (chiTerm W p s) =
      if r = s ∧ W.deg s = p then 1 else 0 := fun r => wedgeIntegral_chiTerm W hp r s
  simp only [h, Finset.mul_sum]
  by_cases hs : W.deg s = p
  · simp [hs, mul_comm]
  · simp [hs, ha s hs]

/-- A homogeneous vector whose form vanishes is zero. -/
theorem eq_zero_of_formA_eq_zero {q : ℕ} {a : W.Res → ℝ} (ha : IsHomogeneous W q a)
    (h : formA W q a = 0) : a = 0 := by
  classical
  funext r
  by_cases hr : W.deg r = q
  · have := wedgeIntegral_form W (hr ▸ W.deg_le r) a (Pi.single r 1) ha
    rw [h] at this
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    refine this.symm.trans ?_
    exact LinearMap.map_zero (integralForm q (n + 1 - q) (formB W (n + 1 - q) (Pi.single r 1)))
  · exact ha r hr

/-- The differential raises the degree. -/
theorem isHomogeneous_differentialA {q : ℕ} {a : W.Res → ℝ} (ha : IsHomogeneous W q a) :
    IsHomogeneous W (q + 1) (differentialA W a) := fun s hs => by
  rw [differentialA_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : W.deg r = q
  · rw [W.differential_eq_zero r s (by omega), mul_zero]
  · rw [ha r hr, zero_mul]

/-- The coefficients of a basis vector are homogeneous. -/
theorem isHomogeneous_differential (r : W.Res) :
    IsHomogeneous W (W.deg r + 1) (W.differential r) :=
  fun s hs => W.differential_eq_zero r s hs

/-- **The differential squares to zero.** -/
theorem differential_comp (r t : W.Res) :
    ∑ s, W.differential r s * W.differential s t = 0 := by
  classical
  have h : differentialA W (W.differential r) = 0 := by
    refine eq_zero_of_formA_eq_zero W
      (isHomogeneous_differentialA W (isHomogeneous_differential W r)) (Subtype.ext ?_)
    have hsingle : differentialA W (Pi.single r 1) = W.differential r := funext fun s => by
      simp [differentialA_apply, Pi.single_apply, Finset.sum_ite_eq']
    have h1 : IsHomogeneous W (W.deg r) (Pi.single r (1 : ℝ)) := fun s hs =>
      Pi.single_eq_of_ne (fun e : s = r => hs (e ▸ rfl)) _
    have e₁ := extDeriv_formA W (W.deg r) _ h1
    rw [hsingle] at e₁
    have e₂ := extDeriv_formA W _ _ (isHomogeneous_differential W r)
    refine e₂.symm.trans ?_
    show Manifold.extDeriv (𝓡∂ (n + 1)) (formA W (W.deg r + 1) (W.differential r)).1 = 0
    rw [← e₁]
    exact Manifold.extDeriv_extDeriv (formA W (W.deg r) (Pi.single r 1)).2.1
  simpa [differentialA_apply] using congrFun h t

theorem differentialA_differentialA (a : W.Res → ℝ) :
    differentialA W (differentialA W a) = 0 := by
  funext t
  simp only [differentialA_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, differential_comp, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

end QuantisationTheory.BVBFV
