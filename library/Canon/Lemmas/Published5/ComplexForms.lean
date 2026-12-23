/-
The complexified functions on the odd tangent bundle as complex differential forms.
-/
import Canon.Lemmas.Published5.Complexification
import Canon.Lemmas.Published5.OddTangentWedge
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz

/-!
# Complex forms as functions on the odd tangent bundle

The complexification of the algebra of functions on `ΠTX` is the algebra of complex differential
forms on `X` with the wedge product.

## Main definitions

* `Published5.ComplexForms.complexForms I X`: the smooth complex forms of all degrees.
* `Published5.ComplexForms.equiv I X`: the complexified functions on `ΠTX` as complex forms.

## Main results

* `Published5.ComplexForms.equiv_mul`: the product is the wedge product.
* `Published5.ComplexForms.exists_functions_equiv`: the functions on the complexification of `ΠTX`.
-/

open TopologicalSpace TensorProduct
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Published5.ComplexForms

open Complexification Supermanifold Supermanifold.OddTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The smooth complex differential forms on `X` of all degrees. -/
def complexForms : Submodule ℂ (∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ) where
  carrier := {η | ∀ q, Manifold.IsSmoothForm I (η q)}
  zero_mem' _ := Manifold.isSmoothForm_zero
  add_mem' h h' q := (h q).add (h' q)
  smul_mem' c η h q := by
    have := Manifold.IsSmoothForm.clm_comp (I := I) (L := fun _ : X =>
      c • ContinuousLinearMap.id ℝ ℂ) contMDiff_const (h q)
    exact this

variable {I X}

/-- A real form as a complex form. -/
def ofReal : allForms I X →ₗ[ℝ] complexForms I X where
  toFun η := ⟨fun q x => Complex.ofRealCLM.compContinuousAlternatingMap (η.1 q x), fun q =>
    Manifold.IsSmoothForm.clm_comp (L := fun _ : X => Complex.ofRealCLM) contMDiff_const (η.2 q)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ =>
    ContinuousAlternatingMap.ext fun _ => map_add Complex.ofRealCLM _ _)
  map_smul' r _ := Subtype.ext (funext fun _ => funext fun _ =>
    ContinuousAlternatingMap.ext fun _ => map_smul Complex.ofRealCLM r _)

/-- A real linear form applied to a complex form. -/
def apply (L : ℂ →L[ℝ] ℝ) (η : complexForms I X) : allForms I X :=
  ⟨fun q x => L.compContinuousAlternatingMap (η.1 q x), fun q =>
    Manifold.IsSmoothForm.clm_comp (L := fun _ : X => L) contMDiff_const (η.2 q)⟩

omit [IsManifold I ∞ X] in
/-- The wedge product of complex multiples of real forms. -/
theorem wedgeAt_smul_ofReal {p q : ℕ} (c d : ℂ) (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (p + q) → E) :
    Manifold.wedgeAt (c • Complex.ofRealCLM.compContinuousAlternatingMap a)
      (d • Complex.ofRealCLM.compContinuousAlternatingMap b) v =
        c * d * (Manifold.wedgeAt a b v : ℂ) := by
  rw [Manifold.WedgeAlgebra.wedgeAt_apply, Manifold.WedgeAlgebra.wedgeAt_apply]
  simp only [Manifold.WedgeAlgebra.altSum, smul_eq_mul, Complex.real_smul, Finset.mul_sum,
    ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp
  ring

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]

variable (I X) in
/-- The complexified functions on `ΠTX` as complex forms. -/
def toComplexForms : ℂ ⊗[ℝ] (base I X).functions ⊤ →ₗ[ℂ] complexForms I X :=
  LinearMap.liftBaseChange ℂ (ofReal ∘ₗ (formsLinearEquiv I X).toLinearMap)

theorem toComplexForms_tmul (c : ℂ) (a : (base I X).functions ⊤) (q : ℕ) (x : X)
    (v : Fin q → TangentSpace I x) : (toComplexForms I X (c ⊗ₜ a)).1 q x v =
      c * ((formsLinearEquiv I X a).1 q x v : ℂ) :=
  rfl

theorem toComplexForms_apply (z : ℂ ⊗[ℝ] (base I X).functions ⊤) (q : ℕ) (x : X)
    (v : Fin q → TangentSpace I x) : (toComplexForms I X z).1 q x v =
      ⟨(formsLinearEquiv I X (ComplexTensor.re z)).1 q x v,
        (formsLinearEquiv I X (ComplexTensor.im z)).1 q x v⟩ := by
  conv_lhs => rw [ComplexTensor.eq_re_add_im z, map_add]
  refine (congrArg₂ (· + ·) (toComplexForms_tmul 1 _ q x v)
    (toComplexForms_tmul Complex.I _ q x v)).trans ?_
  apply Complex.ext <;> simp

theorem toComplexForms_bijective : Function.Bijective (toComplexForms I X) := by
  refine ⟨fun z w h => ?_, fun η => ?_⟩
  · have key : ∀ q x v, _ := fun q x (v : Fin q → TangentSpace I x) =>
      (toComplexForms_apply z q x v).symm.trans
        ((congrArg (fun η : complexForms I X => η.1 q x v) h).trans (toComplexForms_apply w q x v))
    exact ComplexTensor.ext
      ((formsLinearEquiv I X).injective (Subtype.ext (funext fun q => funext fun x =>
        ContinuousAlternatingMap.ext fun v => congrArg Complex.re (key q x v))))
      ((formsLinearEquiv I X).injective (Subtype.ext (funext fun q => funext fun x =>
        ContinuousAlternatingMap.ext fun v => congrArg Complex.im (key q x v))))
  · let F := formsLinearEquiv I X
    refine ⟨1 ⊗ₜ F.symm (apply Complex.reCLM η) + Complex.I ⊗ₜ F.symm (apply Complex.imCLM η),
      Subtype.ext (funext fun q => funext fun x => ContinuousAlternatingMap.ext fun v =>
        (toComplexForms_apply _ q x v).trans ?_)⟩
    simp only [map_add, ComplexTensor.re_tmul, ComplexTensor.im_tmul, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add, F,
      LinearEquiv.apply_symm_apply]
    rfl

variable (I X) in
/-- **The complexified functions on `ΠTX` are the complex forms on `X`.** -/
def equiv : ℂ ⊗[ℝ] (base I X).functions ⊤ ≃ₗ[ℂ] complexForms I X :=
  LinearEquiv.ofBijective (toComplexForms I X) toComplexForms_bijective

/-- **The product of complexified functions on `ΠTX` is the wedge product of complex forms.** -/
theorem equiv_mul (z w : ℂ ⊗[ℝ] (base I X).functions ⊤) (n : ℕ) (x : X)
    (v : Fin n → TangentSpace I x) :
    (equiv I X (z * w)).1 n x v = ∑ i : Fin (n + 1),
      Manifold.wedgeForms ((equiv I X z).1 i) ((equiv I X w).1 (n - i)) x
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) := by
  let A : complexForms I X → ∀ q, E [⋀^Fin q]→L[ℝ] ℂ := fun η q => η.1 q x
  have hA : ∀ (η ζ : complexForms I X) q, A (η + ζ) q = A η q + A ζ q := fun _ _ _ => rfl
  have hA0 : ∀ q, A 0 q = 0 := fun _ => rfl
  have hl : ∀ {p q : ℕ} (b : E [⋀^Fin q]→L[ℝ] ℂ),
      Manifold.wedgeAt (0 : E [⋀^Fin p]→L[ℝ] ℂ) b = 0 := fun b => by
    simpa using Manifold.WedgeAlgebra.wedgeAt_smul_left (0 : ℝ) 0 b
  have hr : ∀ {p q : ℕ} (a : E [⋀^Fin p]→L[ℝ] ℂ),
      Manifold.wedgeAt a (0 : E [⋀^Fin q]→L[ℝ] ℂ) = 0 := fun a => by
    simpa using Manifold.WedgeAlgebra.wedgeAt_smul_right (0 : ℝ) a 0
  let u : Fin n → E := v
  change A (equiv I X (z * w)) n u = ∑ i : Fin (n + 1),
    Manifold.wedgeAt (A (equiv I X z) i) (A (equiv I X w) (n - i))
      (u ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)))
  induction z with
  | zero =>
    simp [hA0, hl]
  | add z z' hz hz' =>
    simp only [add_mul, map_add, hA, Manifold.WedgeAlgebra.wedgeAt_add_left,
      ContinuousAlternatingMap.add_apply, Finset.sum_add_distrib, hz, hz']
  | tmul c a =>
    induction w with
    | zero =>
      simp [hA0, hr]
    | add w w' hw hw' =>
      simp only [mul_add, map_add, hA, Manifold.WedgeAlgebra.wedgeAt_add_right,
        ContinuousAlternatingMap.add_apply, Finset.sum_add_distrib, hw, hw']
    | tmul d b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      refine (toComplexForms_tmul _ _ n x v).trans ?_
      rw [OddTangentWedge.formsLinearEquiv_mul, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (wedgeAt_smul_ofReal (E := E) c d
        ((formsLinearEquiv I X a).1 i x) ((formsLinearEquiv I X b).1 (n - i) x)
        (u ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)))).symm

variable (I X) in
/-- **The global functions on the complexification of `ΠTX` are the complex forms on `X`**, with the
wedge product and the constants as scalars. -/
theorem exists_functions_equiv :
    ∃ F : (complexification (base I X)).functions ⊤ ≃ₗ[ℝ] complexForms I X,
      (∀ c z, F ((complexification (base I X)).constants c * z) = c • F z) ∧
      ∀ z w n (x : X) (v : Fin n → TangentSpace I x), (F (z * w)).1 n x v = ∑ i : Fin (n + 1),
        Manifold.wedgeForms ((F z).1 i) ((F w).1 (n - i)) x
          (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) :=
  ⟨(equiv I X).restrictScalars ℝ, fun c z => by
    refine Eq.trans ?_ ((equiv I X).map_smul c z)
    exact congrArg (equiv I X)
      (Algebra.smul_def (A := ℂ ⊗[ℝ] (base I X).functions ⊤) c z).symm, equiv_mul⟩

end Published5.ComplexForms
