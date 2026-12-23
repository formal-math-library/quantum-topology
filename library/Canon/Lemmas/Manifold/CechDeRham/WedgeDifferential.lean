/-
The wedge with the differential of a function, as a bilinear operation on real forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# The wedge with a differential

`CechDeRham.diffWedge I f a` is `df ∧ a`.  It is additive in the function and in the form, local,
and closed when `a` is closed.  These are the rules used to compute with the forms
`ρ₀ dρ₁ ∧ … ∧ dρₖ` of a partition of unity.

## Main definitions

* `CechDeRham.diffWedge`: the form `df ∧ a`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ} {f g : M → ℝ} {a b : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

variable (I) in
/-- The form `df ∧ a`. -/
def diffWedge (f : M → ℝ) (a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I f) a

/-- The value of `df ∧ a`. -/
theorem diffWedge_apply (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    diffWedge I f a x v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        (differential I f x ![v i] * a x (i.removeNth v)) := by
  rw [diffWedge, wedgeOne_apply]
  simp

/-- A finite sum of smooth forms is smooth. -/
theorem isSmoothForm_sum {ι : Type*} (s : Finset ι)
    {F : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hF : ∀ i ∈ s, IsSmoothForm I (F i)) :
    IsSmoothForm I (∑ i ∈ s, F i) :=
  Finset.sum_induction F (IsSmoothForm I) (fun _ _ => IsSmoothForm.add) isSmoothForm_zero hF

/-- The exterior derivative of the zero form vanishes. -/
theorem extDeriv_zero :
    extDeriv I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  simpa using extDeriv_smul (0 : ℝ) (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)

/-- The exterior derivative of a finite sum of smooth forms. -/
theorem extDeriv_sum {ι : Type*} (s : Finset ι)
    {F : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hF : ∀ i ∈ s, IsSmoothForm I (F i)) :
    extDeriv I (∑ i ∈ s, F i) = ∑ i ∈ s, extDeriv I (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using extDeriv_zero
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsSmoothForm I (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      extDeriv_add (hF i (Finset.mem_insert_self _ _)) (isSmoothForm_sum s hs), ih hs]

/-- The differential of a finite sum of smooth functions. -/
theorem differential_sum {ι : Type*} (s : Finset ι) {F : ι → M → ℝ}
    (hF : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F i)) :
    differential I (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, differential I (F i) := by
  rw [differential, show functionForm I (fun x => ∑ i ∈ s, F i x) =
    ∑ i ∈ s, functionForm I (F i) from ?_, extDeriv_sum s fun i hi =>
      isSmoothForm_functionForm (hF i hi)]
  · rfl
  · funext x
    ext v
    simp [functionForm]

/-- The differential of a constant function vanishes. -/
theorem differential_const (c : ℝ) : differential I (fun _ : M => c) = 0 :=
  extDeriv_constOfIsEmpty_const c

/-- The differential at a point only depends on the function near it. -/
theorem differential_congr {x : M} (h : f =ᶠ[𝓝 x] g) :
    differential I f x = differential I g x :=
  extDeriv_congr_of_eventuallyEq (h.mono fun y hy => by simp [functionForm, hy])

/-- The differential vanishes off the topological support. -/
theorem differential_eq_zero {x : M} (h : x ∉ tsupport f) : differential I f x = 0 := by
  rw [differential_congr (g := fun _ => (0 : ℝ)) (notMem_tsupport_iff_eventuallyEq.1 h),
    differential_const]
  rfl

/-- The wedge with the differential is additive in the form. -/
theorem diffWedge_add (f : M → ℝ) : diffWedge I f (a + b) = diffWedge I f a + diffWedge I f b :=
  wedgeOne_add_right _ _ _ _

/-- The wedge with the differential commutes with multiples of the form. -/
theorem diffWedge_smul (f : M → ℝ) (c : ℝ) : diffWedge I f (c • a) = c • diffWedge I f a :=
  wedgeOne_smul_right _ _ _ _

/-- The wedge with the differential is subtractive in the form. -/
theorem diffWedge_sub (f : M → ℝ) : diffWedge I f (a - b) = diffWedge I f a - diffWedge I f b := by
  rw [eq_sub_iff_add_eq, ← diffWedge_add, sub_add_cancel]

/-- The wedge of a differential with zero. -/
theorem diffWedge_zero (f : M → ℝ) :
    diffWedge I f (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  simpa using diffWedge_smul (a := 0) f (0 : ℝ)

/-- The value of the wedge at a point only depends on the values there. -/
theorem diffWedge_congr {x : M} (hf : differential I f x = differential I g x) (h : a x = b x) :
    diffWedge I f a x = diffWedge I g b x :=
  wedgeOne_congr _ hf h

/-- The wedge vanishes where the differential vanishes. -/
theorem diffWedge_eq_zero_of_differential {x : M} (h : differential I f x = 0) :
    diffWedge I f a x = 0 := by
  have h' : diffWedge I f a x = diffWedge I (fun _ : M => (0 : ℝ)) a x :=
    diffWedge_congr (h.trans (congrFun (differential_const (0 : ℝ)) x).symm) rfl
  rw [h', diffWedge, differential_const, wedgeOne_zero_left]
  rfl

/-- The wedge vanishes where the form vanishes. -/
theorem diffWedge_eq_zero_of_form {x : M} (h : a x = 0) : diffWedge I f a x = 0 := by
  rw [diffWedge_congr (b := 0) rfl h, diffWedge_zero]
  rfl

/-- The wedge with the differential of a finite sum. -/
theorem diffWedge_sum_left {ι : Type*} (s : Finset ι) {F : ι → M → ℝ}
    (hF : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F i)) :
    diffWedge I (fun x => ∑ i ∈ s, F i x) a = ∑ i ∈ s, diffWedge I (F i) a := by
  funext x
  ext v
  simp only [diffWedge_apply, differential_sum s hF, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The wedge with the differential of a product. -/
theorem diffWedge_mul (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    (x : M) :
    diffWedge I (fun y => f y * g y) a x =
      f x • diffWedge I g a x + g x • diffWedge I f a x := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    diffWedge_apply, smul_eq_mul, differential_mul hf hg, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The wedge of smooth data is smooth. -/
theorem isSmoothForm_diffWedge (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (ha : IsSmoothForm I a) :
    IsSmoothForm I (diffWedge I f a) :=
  ha.differential_wedge hf

/-- The wedge of a differential with a closed form is closed. -/
theorem extDeriv_diffWedge_of_closed (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (ha : IsSmoothForm I a)
    (h : extDeriv I a = 0) : extDeriv I (diffWedge I f a) = 0 := by
  rw [diffWedge, extDeriv_differential_wedge hf ha, h]
  exact neg_eq_zero.2 (diffWedge_zero f)

end CechDeRham
