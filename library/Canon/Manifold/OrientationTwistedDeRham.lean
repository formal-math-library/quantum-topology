import Canon.Manifold.DifferentialForm
import Canon.Topology.VectorBundle.OrientationLineBundle
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Twisted de Rham cohomology

Let `V → M` be a real vector bundle of rank `r` over a smooth manifold.  A form of degree `k`
on `M` with values in the orientation line bundle `o(V)` is given pointwise, as a family of
continuous alternating maps `σ x : TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)`.  A
linear chart of `V` gives a frame of `V` over its base set, and evaluation at this frame turns
`σ` into a real form there; two linear charts give real forms that differ by a locally
constant sign.  So `σ` is smooth when its real form in every linear chart is, and its exterior
derivative is computed in any linear chart: this is the exterior derivative twisted by the flat
structure of `o(V)`.  The twisted de Rham cohomology is the cohomology of the resulting
complex, with the form of degree `r + q` placed in degree `q`.

## Main definitions

* `Manifold.orientationFormInChart I he σ`: the real form of `σ` in a linear chart.
* `Manifold.IsSmoothOrientationForm I F σ`: smoothness of a form with values in `o(V)`.
* `Manifold.orientationExtDeriv I F V σ`: the twisted exterior derivative.
* `Manifold.orientationFormCohomology I F V m`: closed modulo exact forms of degree `m`.
* `Manifold.orientationTwistedCohomology I F V q`: the twisted de Rham cohomology in degree
  `q` of a manifold whose components may have different dimensions.
-/

open Module Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Module.orientationLine

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluation at a basis, as a continuous linear isomorphism of the orientation line with the
real numbers. -/
def evalCLE (b : Basis (Fin (finrank ℝ V)) ℝ V) : orientationLine V ≃L[ℝ] ℝ :=
  { evalEquiv b with
    continuous_toFun := continuous_eval b
    continuous_invFun := continuous_ofValue b }

theorem evalCLE_apply (b : Basis (Fin (finrank ℝ V)) ℝ V) (f : orientationLine V) :
    evalCLE b f = f.1 b :=
  rfl

theorem evalCLE_symm_apply (b : Basis (Fin (finrank ℝ V)) ℝ V) (t : ℝ) :
    (evalCLE b).symm t = ofValue b t :=
  rfl

end Module.orientationLine

namespace Manifold

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] {k : ℕ}

variable {F} in
open Classical in
/-- The real form that a form `σ` with values in the orientation lines of the fibres of `V`
gives in a linear chart `e` of `V`: at a point `x` of the base set of `e` it is `σ x` evaluated
at the frame of `e` at `x`; outside the base set it is zero. -/
def orientationFormInChart {n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
  if hx : x ∈ e.baseSet then
    (orientationLine.evalCLE (he.frameAt hx) :
      orientationLine (V x) →L[ℝ] ℝ).compContinuousAlternatingMap (σ x)
  else 0

variable {F} in
theorem orientationFormInChart_of_mem {n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) {x : M}
    (hx : x ∈ e.baseSet) :
    orientationFormInChart I he σ x = (orientationLine.evalCLE (he.frameAt hx) :
      orientationLine (V x) →L[ℝ] ℝ).compContinuousAlternatingMap (σ x) :=
  dif_pos hx

variable {F} in
theorem orientationFormInChart_add {n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e)
    (σ τ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    orientationFormInChart I he (σ + τ) =
      orientationFormInChart I he σ + orientationFormInChart I he τ := by
  funext x
  by_cases hx : x ∈ e.baseSet
  · rw [Pi.add_apply, orientationFormInChart_of_mem I he _ hx,
      orientationFormInChart_of_mem I he _ hx, orientationFormInChart_of_mem I he _ hx]
    ext v
    simp
  · simp [orientationFormInChart, hx]

variable {F} in
theorem orientationFormInChart_smul {n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e) (c : ℝ)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    orientationFormInChart I he (c • σ) = c • orientationFormInChart I he σ := by
  funext x
  by_cases hx : x ∈ e.baseSet
  · rw [Pi.smul_apply, orientationFormInChart_of_mem I he _ hx,
      orientationFormInChart_of_mem I he _ hx]
    ext v
    simp
  · simp [orientationFormInChart, hx]

variable {F} in
theorem orientationFormInChart_zero {n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e) :
    orientationFormInChart I he
      (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) = 0 := by
  funext x
  by_cases hx : x ∈ e.baseSet
  · rw [orientationFormInChart_of_mem I he _ hx]
    ext v
    simp
  · simp [orientationFormInChart, hx]

variable [IsManifold I ∞ M]

/-- A form with values in the orientation lines of the fibres of `V` is smooth when the real
form that it gives in each linear chart of `V` is smooth at every point of the base set of the
chart. -/
def IsSmoothOrientationForm
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) : Prop :=
  ∀ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)) (he : IsLinearChart F V e),
    ∀ x ∈ e.baseSet, ContDiffWithinAt ℝ ∞
      (formInChartB I x (orientationFormInChart I he σ)) (range I) (extChartAt I x x)

variable (V) in
/-- The real vector space of the smooth forms of degree `k` with values in the orientation
lines of the fibres of `V`, with the sum and the multiples of forms taken pointwise. -/
def smoothOrientationForms (k : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) where
  carrier := {σ | IsSmoothOrientationForm I F σ}
  add_mem' {σ τ} hσ hτ n e he x hx := by
    rw [orientationFormInChart_add, formInChart_add]
    exact (hσ n e he x hx).add (hτ n e he x hx)
  zero_mem' n e he x hx := by
    rw [orientationFormInChart_zero, formInChart_zero]
    exact contDiffWithinAt_const
  smul_mem' c σ hσ n e he x hx := by
    rw [orientationFormInChart_smul, formInChart_smul]
    exact (hσ n e he x hx).const_smul c

end Chart

section VectorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- The exterior derivative of a form `σ` with values in the orientation lines of the fibres
of the vector bundle `V`, twisted by the flat structure of the orientation line bundle: at a
point `x` it is the exterior derivative of the real form that `σ` gives in the linear chart of
`V` around `x`, put back into the orientation line of `V x` by the frame of that chart. -/
def orientationExtDeriv {k : ℕ}
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] orientationLine (V x) := fun x =>
  ((orientationLine.evalCLE ((isLinearChart_transFiberHomeomorph
      (trivializationAt F V x)).frameAt (mem_baseSet_trivializationAt F V x))).symm :
        ℝ →L[ℝ] orientationLine (V x)).compContinuousAlternatingMap
    (extDeriv I (orientationFormInChart I
      (isLinearChart_transFiberHomeomorph (trivializationAt F V x)) σ) x)

/-- The twisted exterior derivative, as a linear map on the smooth forms of degree `k` with
values in the orientation lines. -/
def orientationExtDerivLinear (k : ℕ) : smoothOrientationForms I F V k →ₗ[ℝ]
    ((x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] orientationLine (V x)) where
  toFun σ := orientationExtDeriv I F V σ.1
  map_add' σ τ := by
    funext x
    have h₁ := (σ.2 _ _ (isLinearChart_transFiberHomeomorph (trivializationAt F V x)) x
      (mem_baseSet_trivializationAt F V x)).differentiableWithinAt (by simp)
    have h₂ := (τ.2 _ _ (isLinearChart_transFiberHomeomorph (trivializationAt F V x)) x
      (mem_baseSet_trivializationAt F V x)).differentiableWithinAt (by simp)
    show orientationExtDeriv I F V (σ.1 + τ.1) x =
      orientationExtDeriv I F V σ.1 x + orientationExtDeriv I F V τ.1 x
    unfold orientationExtDeriv
    rw [orientationFormInChart_add, extDeriv_add_apply h₁ h₂]
    exact map_add (ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ _ ℝ _ _) _ _
  map_smul' c σ := by
    funext x
    show orientationExtDeriv I F V (c • σ.1) x = c • orientationExtDeriv I F V σ.1 x
    unfold orientationExtDeriv
    rw [orientationFormInChart_smul, extDeriv_smul]
    exact map_smul (ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ _ ℝ _ _) c _

/-- The exact forms of degree `k` with values in the orientation lines: the twisted exterior
derivatives of the smooth forms of degree `k - 1`; in degree zero only the zero form. -/
def exactOrientationForms :
    (k : ℕ) → Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x))
  | 0 => ⊥
  | k + 1 => LinearMap.range (orientationExtDerivLinear I F V k)

/-- The closed forms of integer degree `m` with values in the orientation lines: the smooth
forms of degree `m` whose twisted exterior derivative vanishes; for negative `m` only zero. -/
def closedOrientationForms (m : ℤ) : Submodule ℝ
    ((x : M) → TangentSpace I x [⋀^Fin m.toNat]→L[ℝ] orientationLine (V x)) :=
  if 0 ≤ m then (LinearMap.ker (orientationExtDerivLinear I F V m.toNat)).map
    (smoothOrientationForms I F V m.toNat).subtype
  else ⊥

set_option backward.inferInstanceAs.wrap false in
/-- The cohomology in form degree `m` of the complex of the smooth forms on `M` with values in
the orientation line bundle of `V`: closed forms modulo exact forms; zero for negative `m`. -/
def orientationFormCohomology (m : ℤ) : Type _ :=
  closedOrientationForms I F V m ⧸
    (exactOrientationForms I F V m.toNat).comap (closedOrientationForms I F V m).subtype
deriving AddCommGroup, Module ℝ

end VectorBundle

section Family

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] (I : ∀ i, ModelWithCorners ℝ (E i) (H i))
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, IsManifold (I i) ∞ (M i)]
  (F : ι → Type*) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]
  (V : ∀ i, M i → Type*) [∀ i x, AddCommGroup (V i x)] [∀ i x, Module ℝ (V i x)]
  [∀ i, TopologicalSpace (TotalSpace (F i) (V i))] [∀ i x, TopologicalSpace (V i x)]
  [∀ i, FiberBundle (F i) (V i)] [∀ i, VectorBundle ℝ (F i) (V i)]

/-- The twisted de Rham cohomology `H_dR^{o(V)+q}(M)` of a real vector bundle `V → M` over a
smooth manifold, in the integer degree `q`: the cohomology of the twisted de Rham complex,
whose term of degree `q` consists of the smooth forms of degree `r + q` on `M` with values in
the orientation line bundle `o(V)`, for `r` the rank of `V`, and whose differential is the
exterior derivative twisted by the flat structure of `o(V)`.

See more: fht-consistent-orientation-moduli p.7
Convention: a manifold whose components differ in dimension is given as a family `M i` of manifolds with models `I i`, standing for their disjoint union, and the bundle as the family `V i` with fibres `F i`; the factor of `i` is zero where `rank (F i) + q < 0`. -/
def orientationTwistedCohomology (q : ℤ) : Type _ :=
  ∀ i, orientationFormCohomology (I i) (F i) (V i) (finrank ℝ (F i) + q)

instance (q : ℤ) : AddCommGroup (orientationTwistedCohomology I F V q) :=
  inferInstanceAs (AddCommGroup (∀ i, orientationFormCohomology (I i) (F i) (V i) _))

instance (q : ℤ) : Module ℝ (orientationTwistedCohomology I F V q) :=
  inferInstanceAs (Module ℝ (∀ i, orientationFormCohomology (I i) (F i) (V i) _))

end Family

end Manifold
