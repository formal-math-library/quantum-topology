import Canon.Manifold.AtiyahClass
import Canon.Models.FurtherTheory.AtiyahClass.HigherCurvature
import Canon.Lemmas.Manifold.Dolbeault.RankZero
import Canon.Lemmas.Manifold.Dolbeault.TensorNaturality
import Canon.Lemmas.RozanskyWitten.ConnectionExistence
import Canon.Lemmas.RozanskyWitten.Representatives
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Manifold.Antilinear
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Tests for connections of type `(1, 0)`, their (1,1)-curvature and tensor valued forms

On a vector space a connection is a smooth family of symbols and an indicator is none; the
(1,1)-part of the curvature of `Γ = z̄ • μ` is `u ↦ ū • μ`, that of `z • μ` is zero.  On the line
with the exponential as the preferred chart at `0` and the identity elsewhere, symbols that vanish
away from `0` are those of a connection exactly when their value at `0` is `-(u v)`: the second
derivative of the change of coordinates enters with the sign `+`.  When a coordinate is doubled
the symbols are halved, both arguments and the value being transformed.  Tensor valued forms on a vector
space are smooth exactly when they are smooth maps, their `∂̄` is the `(0, q + 1)`-part of the
derivative, which is `ū` for `z̄ • S` and zero for `z • S`, and in rank zero it is the scalar
operator.  Forms with values in `Hom (T^{⊗r}, T)`, for `r = 0` the tangent vectors, are read on any
complex manifold with no two-form, and a covector field contracts them to tensor valued forms,
commuting with `∂̄` when it is holomorphic.  The covariant derivatives `R_n` of the curvature are
such forms, totally symmetric if torsion and `(2, 0)`-curvature vanish, `∂̄R_n` obeys the recursion
of the commutation relation, and on `ℂ²` a connection of that kind has `∂̄R_3 ≠ 0`.
-/

namespace Manifold.AtiyahClassSanity

open scoped Manifold ContDiff Topology ComplexConjugate
open Complex (I)
open Set

set_option maxSynthPendingDepth 3

noncomputable section

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The changes of coordinates of a vector space are trivial. -/
theorem tangentCoordChange_self_space (x y z : E) :
    tangentCoordChange 𝓘(ℂ, E) x y z = ContinuousLinearMap.id ℂ E := by
  rw [tangentCoordChange_def]
  simp [chartAt_self_eq]

/-- On a vector space the symbols in every chart are the symbols. -/
theorem christoffelInChart_self (Γ : E → E →L[ℂ] E →L[ℂ] E) (x₀ : E) :
    christoffelInChart Γ x₀ = Γ := by
  funext z
  ext u v
  have h2 : fderiv ℂ (fderiv ℂ (id : E → E)) z = 0 := by
    rw [show fderiv ℂ (id : E → E) = fun _ => ContinuousLinearMap.id ℂ E from funext fun _ => fderiv_id]
    simp
  simp [christoffelInChart, chartAt_self_eq, h2]

/-- On a vector space the connections are the smooth families of symbols. -/
theorem isConnectionOneZero_self_iff (Γ : E → E →L[ℂ] E →L[ℂ] E) :
    IsConnectionOneZero Γ ↔ ContDiff ℝ ∞ Γ := by
  simp [IsConnectionOneZero, christoffelInChart_self, chartAt_self_eq, contDiffOn_univ]

/-- On a vector space the (1,1)-part of the curvature is `(∂_u Γ + i ∂_{i u} Γ) / 2`. -/
theorem atiyahForm_self (Γ : E → E →L[ℂ] E →L[ℂ] E) (z u : E) :
    atiyahForm Γ z (fun _ => u) =
      (2 : ℂ)⁻¹ • (fderiv ℝ Γ z u + I • fderiv ℝ Γ z (I • u)) := by
  change antilinearPart (E := E) (V := E →L[ℂ] E →L[ℂ] E) (ContinuousAlternatingMap.ofSubsingleton
    ℝ E (E →L[ℂ] E →L[ℂ] E) (0 : Fin 1)
      (fderiv ℝ (christoffelInChart Γ z) (extChartAt 𝓘(ℂ, E) z z))) _ = _
  rw [christoffelInChart_self, antilinearPart_apply]
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp [chartAt_self_eq]

/-- The covariant derivative of the vector field `Y` along the constant field `u` on a vector
space. -/
def covariantDeriv (Γ : E → E →L[ℂ] E →L[ℂ] E) (u : E) (Y : E → E) (z : E) : E :=
  fderiv ℝ Y z u + Γ z u (Y z)

/-- The curvature of the connection on constant fields: `∇_u ∇_v w - ∇_v ∇_u w`. -/
def curvature (Γ : E → E →L[ℂ] E →L[ℂ] E) (z u v w : E) : E :=
  covariantDeriv Γ u (covariantDeriv Γ v fun _ => w) z -
    covariantDeriv Γ v (covariantDeriv Γ u fun _ => w) z

/-- On a vector space the values are the part of the curvature `∇_u ∇_v - ∇_v ∇_u` that is
conjugate linear in `u` and complex linear in `v`. -/
theorem atiyahForm_curvature {Γ : E → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ)
    (z u v w : E) :
    atiyahForm Γ z (fun _ => u) v w =
      (4 : ℂ)⁻¹ • (curvature Γ z u v w + I • curvature Γ z (I • u) v w -
        I • curvature Γ z u (I • v) w + curvature Γ z (I • u) (I • v) w) := by
  have hd : DifferentiableAt ℝ Γ z :=
    ((isConnectionOneZero_self_iff Γ).1 hΓ).differentiable (by simp) z
  have hcov : ∀ a b c : E, covariantDeriv Γ a (covariantDeriv Γ b fun _ => c) z =
      fderiv ℝ Γ z a b c + Γ z a (Γ z b c) := fun a b c => by
    let A : (E →L[ℂ] E →L[ℂ] E) →L[ℂ] E :=
      (ContinuousLinearMap.apply ℂ E c).comp (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) b)
    have e : covariantDeriv Γ b (fun _ => c) = fun y => A.restrictScalars ℝ (Γ y) :=
      funext fun y => by simp [covariantDeriv, A]
    have h : HasFDerivAt (fun y => A.restrictScalars ℝ (Γ y))
        ((A.restrictScalars ℝ).comp (fderiv ℝ Γ z)) z :=
      (A.restrictScalars ℝ).hasFDerivAt.comp z hd.hasFDerivAt
    show fderiv ℝ (covariantDeriv Γ b fun _ => c) z a + Γ z a (covariantDeriv Γ b (fun _ => c) z) = _
    rw [e, h.fderiv]
    rfl
  rw [atiyahForm_self]
  simp only [curvature, hcov, smul_apply, add_apply, map_smul]
  match_scalars <;> (ring_nf; try simp [Complex.I_sq]; try ring)

/-- On a vector space a tensor valued form in any chart is the form. -/
theorem tensorFormInChart_self {q r : ℕ}
    (Φ : E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r) (x₀ : E) :
    tensorFormInChart (X := E) x₀ Φ = Φ := by
  funext z
  ext v a
  simp [tensorFormInChart, chartAt_self_eq, formInChart_modelSpace 𝓘(ℝ, E) x₀ Φ]

/-- On a vector space a tensor valued form is smooth of type `(0, q)` exactly when it is a smooth
map with conjugate linear values. -/
theorem isSmoothTensorForm_self_iff {q r : ℕ} (Φ : E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r) :
    IsSmoothTensorForm (X := E) Φ ↔ (∀ x, IsAntilinearForm (Φ x)) ∧ ContDiff ℝ ∞ Φ := by
  simp only [IsSmoothTensorForm, tensorFormInChart_self, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target, contDiffOn_univ, forall_const]

/-- On a vector space `∂̄` of a tensor valued form is the `(0, q + 1)`-part of its derivative. -/
theorem tensorDolbeault_self {q r : ℕ} (Φ : E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    (hΦ : IsSmoothTensorForm (X := E) Φ) (z : E) :
    tensorDolbeault (X := E) Φ hΦ z = antilinearPart (_root_.extDeriv Φ z) := by
  change antilinearPart (E := E) (_root_.extDeriv (tensorFormInChart (X := E) z Φ)
    (extChartAt 𝓘(ℂ, E) z z)) = _
  rw [tensorFormInChart_self]
  simp [chartAt_self_eq]

/-- A tensor of rank zero is a number, and one of rank two has a first and a second slot. -/
theorem covariantTensor_values (T : CovariantTensor ℂ 0) (S : CovariantTensor ℂ 2) (a b : ℂ) :
    (∃ c : ℂ, ∀ v, T v = c) ∧ S ![a, b] = a * b * S ![1, 1] := by
  refine ⟨⟨T 0, fun v => congrArg T (Subsingleton.elim v 0)⟩, ?_⟩
  have h := S.map_smul_univ ![a, b] ![1, 1]
  rw [show (fun i => ![a, b] i • ![(1 : ℂ), 1] i) = ![a, b] from
    funext fun i => by fin_cases i <;> simp] at h
  simpa [Fin.prod_univ_two] using h

/-- In rank zero there are tensors other than zero, as the constants. -/
theorem covariantTensor_zero_nontrivial : Nontrivial (CovariantTensor ℂ 0) :=
  ⟨⟨ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 => ℂ) (1 : ℂ), 0, fun h => by
    simpa using DFunLike.congr_fun h 0⟩⟩

/-- In every rank the product of the entries is a tensor of the line; it takes the value `1` on
equal unit entries, so from rank two on it is not alternating. -/
theorem covariantTensor_product (r : ℕ) :
    ∃ T : CovariantTensor ℂ r, (∀ v, T v = ∏ i, v i) ∧ T (fun _ => 1) = 1 :=
  ⟨ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ, fun _ => rfl, by simp⟩

/-- In the plane the first coordinate of the first slot times the second coordinate of the second
is a tensor of rank two, neither symmetric nor alternating. -/
theorem covariantTensor_two_slots :
    ∃ T : CovariantTensor (Fin 2 → ℂ) 2, T ![![1, 0], ![0, 1]] = 1 ∧
      T ![![0, 1], ![1, 0]] = 0 ∧ T ![![1, 1], ![1, 1]] = 1 :=
  ⟨(ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compContinuousLinearMap
      fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i,
    by simp [Fin.prod_univ_two], by simp [Fin.prod_univ_two], by simp [Fin.prod_univ_two]⟩

/-- The line has tensors of rank two other than zero, so they are not only the alternating ones. -/
theorem covariantTensor_two_nontrivial : Nontrivial (CovariantTensor ℂ 2) :=
  ⟨⟨ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ, 0, fun h => by
    simpa using DFunLike.congr_fun h (fun _ => (1 : ℂ))⟩⟩

end Model

section Line

/-- Multiplication as symbols on the line. -/
def mu : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ

/-- The curvature of `z̄ • μ` is `u ↦ ū • μ`, that of `z • μ` is zero. -/
theorem atiyahForm_values (z u : ℂ) :
    atiyahForm (fun w : ℂ => conj w • mu) z (fun _ => u) = conj u • mu ∧
    atiyahForm (fun w : ℂ => w • mu) z (fun _ => u) = 0 := by
  constructor
  · rw [atiyahForm_self, show (fun w : ℂ => conj w • mu) =
      ⇑(Complex.conjCLE.toContinuousLinearMap.smulRight mu) from rfl, ContinuousLinearMap.fderiv]
    ext
    simp [← mul_assoc]
    ring
  · rw [atiyahForm_self, show (fun w : ℂ => w • mu) =
      ⇑((ContinuousLinearMap.id ℝ ℂ).smulRight mu) from rfl, ContinuousLinearMap.fderiv]
    ext
    simp [← mul_assoc]

/-- Symbols that jump are no connection on the line. -/
theorem not_isConnectionOneZero_jump :
    ¬ IsConnectionOneZero (fun w : ℂ => if w = 0 then mu else 0) := by
  rw [isConnectionOneZero_self_iff]
  intro h
  have hc := h.continuous.continuousAt (x := (0 : ℂ))
  have h0 : Filter.Tendsto (fun w : ℂ => if w = 0 then mu else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun w hw => (if_neg hw).symm
  have h1 : mu = 0 := by
    simpa using tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h0
  simpa [mu] using DFunLike.congr_fun (DFunLike.congr_fun h1 1) 1

/-- `∂̄ (z̄ • S) = ū • S` and `∂̄ (z • S) = 0` for a constant tensor `S`. -/
theorem tensorDolbeault_values (S : CovariantTensor ℂ 3) (z u : ℂ) :
    (∃ h, tensorDolbeault (X := ℂ) (fun w : ℂ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ
      (Fin 0) (conj w • S)) h z (fun _ => u) = conj u • S) ∧
    ∃ h, tensorDolbeault (X := ℂ) (fun w : ℂ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ
      (Fin 0) (w • S)) h z (fun _ => u) = 0 := by
  have hs : ∀ L : ℂ →L[ℝ] CovariantTensor ℂ 3, IsSmoothTensorForm (X := ℂ)
      fun w : ℂ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (L w) := fun L =>
    (isSmoothTensorForm_self_iff _).2 ⟨fun _ _ j => j.elim0,
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ (CovariantTensor ℂ 3) (Fin 0)).contDiff.comp
        L.contDiff⟩
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  refine ⟨⟨hs (Complex.conjCLE.toContinuousLinearMap.smulRight S), ?_⟩,
    ⟨hs ((ContinuousLinearMap.id ℝ ℂ).smulRight S), ?_⟩⟩
  · refine (DFunLike.congr_fun (tensorDolbeault_self _ _ z) _).trans ?_
    rw [_root_.extDeriv_constOfIsEmpty, show (fun w : ℂ => conj w • S) =
      ⇑(Complex.conjCLE.toContinuousLinearMap.smulRight S) from rfl, ContinuousLinearMap.fderiv]
    refine (antilinearPart_apply (E := ℂ) _ _).trans ?_
    rw [hu, Finset.sum_pair (by decide)]
    ext
    simp [← mul_assoc]
    ring
  · refine (DFunLike.congr_fun (tensorDolbeault_self _ _ z) _).trans ?_
    rw [_root_.extDeriv_constOfIsEmpty, show (fun w : ℂ => w • S) =
      ⇑((ContinuousLinearMap.id ℝ ℂ).smulRight S) from rfl, ContinuousLinearMap.fderiv]
    refine (antilinearPart_apply (E := ℂ) _ _).trans ?_
    rw [hu, Finset.sum_pair (by decide)]
    ext
    simp [← mul_assoc]

/-- The constant tensor field `S` is smooth and a jumping one is not. -/
theorem isSmoothTensorForm_values (S : CovariantTensor ℂ 3) (hS : S ≠ 0) :
    IsSmoothTensorForm (X := ℂ) (fun _ : ℂ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) S) ∧
    ¬ IsSmoothTensorForm (X := ℂ) (fun w : ℂ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (if w = 0 then S else 0)) := by
  rw [isSmoothTensorForm_self_iff, isSmoothTensorForm_self_iff]
  refine ⟨⟨fun _ _ j => j.elim0, contDiff_const⟩, fun ⟨_, h⟩ => hS ?_⟩
  have hc := h.continuous.continuousAt (x := (0 : ℂ))
  have h0 : Filter.Tendsto (fun w : ℂ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0)
      (if w = 0 then S else 0)) (𝓝[≠] 0)
      (𝓝 (ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (0 : CovariantTensor ℂ 3))) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) => by
      simp only [if_neg hw]
  have h1 := DFunLike.congr_fun
    (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h0) (0 : Fin 0 → ℂ)
  simpa using h1

/-- For a tensor `S ≠ 0` the smooth form `dz̄ ⊗ S` is of type `(0, 1)`; the smooth form `dz ⊗ S`,
of type `(1, 0)`, is not in the space. -/
theorem isSmoothTensorForm_type (S : CovariantTensor ℂ 3) (hS : S ≠ 0) :
    IsSmoothTensorForm (X := ℂ) (fun _ : ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ
      (CovariantTensor ℂ 3) (0 : Fin 1) (Complex.conjCLE.toContinuousLinearMap.smulRight S)) ∧
    ¬ IsSmoothTensorForm (X := ℂ) (fun _ : ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ
      (CovariantTensor ℂ 3) (0 : Fin 1) ((ContinuousLinearMap.id ℝ ℂ).smulRight S)) := by
  rw [isSmoothTensorForm_self_iff, isSmoothTensorForm_self_iff]
  refine ⟨⟨fun _ v j => ?_, contDiff_const⟩, fun ⟨h, _⟩ => hS ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [Function.update_self, mul_smul]
  · have h1 := h 0 (fun _ => 1) 0
    simp [Function.update_self] at h1
    have h2 : (2 * I) • S = 0 := by rw [two_mul, add_smul]; exact add_eq_zero_iff_eq_neg.2 h1
    exact (smul_eq_zero.1 h2).resolve_left (by simp)

end Line

section Twisted

/-- The complex line, to carry the exponential as its preferred chart at `0`. -/
def Twisted : Type := ℂ

/-- The topology of the twisted line. -/
local instance : TopologicalSpace Twisted := inferInstanceAs (TopologicalSpace ℂ)

/-- A number as a point of the twisted line. -/
def pt (z : ℂ) : Twisted := z

/-- The number of a point of the twisted line. -/
def val (x : Twisted) : ℂ := x

/-- The identity as a chart of the twisted line. -/
def idChart : OpenPartialHomeomorph Twisted ℂ := OpenPartialHomeomorph.refl ℂ

/-- The exponential as a chart of the twisted line. -/
def expChart : OpenPartialHomeomorph Twisted ℂ := Complex.expOpenPartialHomeomorph

/-- The value of the identity chart. -/
theorem idChart_apply (x : Twisted) : idChart x = val x := rfl

/-- The value of the inverse of the identity chart. -/
theorem idChart_symm_apply (z : ℂ) : idChart.symm z = pt z := rfl

/-- The value of the exponential chart. -/
theorem expChart_apply (x : Twisted) : expChart x = Complex.exp (val x) := rfl

/-- The value of the inverse of the exponential chart. -/
theorem expChart_symm_apply (z : ℂ) : expChart.symm z = pt (Complex.log z) := rfl

/-- A point given by a number has that number. -/
theorem val_pt (z : ℂ) : val (pt z) = z := rfl

/-- The change from the identity to itself. -/
theorem idChart_comp_idChart : (idChart ∘ idChart.symm : ℂ → ℂ) = id := rfl

/-- The change from the identity to the exponential. -/
theorem expChart_comp_idChart : (expChart ∘ idChart.symm : ℂ → ℂ) = Complex.exp := rfl

/-- The change from the exponential to the identity. -/
theorem idChart_comp_expChart : (idChart ∘ expChart.symm : ℂ → ℂ) = Complex.log := rfl

/-- The change from the exponential to itself. -/
theorem expChart_comp_expChart :
    (expChart ∘ expChart.symm : ℂ → ℂ) = Complex.exp ∘ Complex.log := rfl

/-- The identity and the exponential are the charts; at `0` the second is preferred. -/
local instance : ChartedSpace ℂ Twisted where
  atlas := {idChart, expChart}
  chartAt x := if val x = 0 then expChart else idChart
  mem_chart_source x := by
    split_ifs with h
    · change (val x).im ∈ Ioo (-Real.pi) Real.pi
      rw [h]
      simp [Real.pi_pos]
    · trivial
  chart_mem_atlas x := by split_ifs <;> simp

/-- The preferred chart at `0` is the exponential. -/
theorem chartAt_zero : chartAt ℂ (pt 0) = expChart := if_pos rfl

/-- Away from `0` the preferred chart is the identity. -/
theorem chartAt_of_ne {x : Twisted} (h : val x ≠ 0) : chartAt ℂ x = idChart := if_neg h

/-- The twisted line is a complex manifold. -/
local instance : IsManifold 𝓘(ℂ, ℂ) ω Twisted := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have hexp : ContDiffOn ℂ ω Complex.exp univ := Complex.contDiff_exp.contDiffOn
  have hlog : ContDiffOn ℂ ω Complex.log Complex.slitPlane := fun w hw =>
    (analyticAt_clog hw).contDiffAt.contDiffWithinAt
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id
  · exact hexp.mono (subset_univ _)
  · refine (hlog.mono fun w hw => ?_).congr fun w _ => rfl
    exact hw.1.1
  · refine contDiffOn_id.congr fun w hw => ?_
    exact Complex.expOpenPartialHomeomorph.right_inv hw.1.1

/-- Symbols that vanish away from `0` and are `c` times the product at `0`. -/
def symbolsAtZero (c : ℂ) : Twisted → ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
  fun x => if val x = 0 then c • mu else 0

/-- In the identity chart the symbols at `0` are shifted by the second derivative of the
exponential, and nowhere else. -/
theorem christoffelInChart_symbolsAtZero (c z : ℂ) :
    christoffelInChart (symbolsAtZero c) (pt 1) z = if z = 0 then (1 + c) • mu else 0 := by
  have h1 : chartAt ℂ (pt 1) = idChart := chartAt_of_ne one_ne_zero
  by_cases hz : z = 0
  · subst hz
    have hd : fderiv ℂ Complex.log 1 = ContinuousLinearMap.id ℂ ℂ := by
      refine ContinuousLinearMap.ext_ring ?_
      simp [(Complex.hasDerivAt_log Complex.one_mem_slitPlane).hasFDerivAt.fderiv]
    have hd2 : fderiv ℂ (fderiv ℂ Complex.exp) 0 = mu := by
      have he : fderiv ℂ Complex.exp = fun w => Complex.exp w • ContinuousLinearMap.id ℂ ℂ :=
        funext fun w => ContinuousLinearMap.ext_ring <| by
          simp [(Complex.hasDerivAt_exp w).hasFDerivAt.fderiv]
      rw [he, ((Complex.hasDerivAt_exp 0).smul_const _).hasFDerivAt.fderiv]
      refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
      simp [mu]
    have hd1 : fderiv ℂ Complex.exp 0 = ContinuousLinearMap.id ℂ ℂ :=
      ContinuousLinearMap.ext_ring <| by
        simp [(Complex.hasDerivAt_exp 0).hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
    simp [christoffelInChart, h1, chartAt_zero, symbolsAtZero, hd1, hd2,
      hd, idChart_apply, idChart_symm_apply, expChart_apply, val_pt, idChart_comp_expChart,
      expChart_comp_idChart, mu]
  · have hx : chartAt ℂ (pt z) = idChart := chartAt_of_ne hz
    have h2 : fderiv ℂ (fderiv ℂ (id : ℂ → ℂ)) z = 0 := by
      rw [show fderiv ℂ (id : ℂ → ℂ) = fun _ => ContinuousLinearMap.id ℂ ℂ from
        funext fun _ => fderiv_id]
      simp
    simp [christoffelInChart, h1, hx, symbolsAtZero, hz, h2, idChart_apply,
      idChart_symm_apply, val_pt, idChart_comp_idChart]

/-- If the symbols at `0` are not minus the product, they are no connection on the twisted
line. -/
theorem not_isConnectionOneZero_symbolsAtZero (c : ℂ) (hc : c ≠ -1) :
    ¬ IsConnectionOneZero (symbolsAtZero c) := by
  intro h
  have h1 : chartAt ℂ (pt 1) = idChart := chartAt_of_ne one_ne_zero
  have hcont : Continuous fun z : ℂ => if z = 0 then (1 + c) • mu else 0 := by
    have h2 := (h (pt 1)).continuousOn
    rw [show (extChartAt 𝓘(ℝ, ℂ) (pt 1)).target = univ by
      rw [extChartAt_target, h1]; simp [idChart],
      continuousOn_univ] at h2
    rw [show (fun z : ℂ => if z = 0 then (1 + c) • mu else 0) =
      christoffelInChart (symbolsAtZero c) (pt 1) from
        funext fun z => (christoffelInChart_symbolsAtZero c z).symm]
    exact h2
  have h0 : Filter.Tendsto (fun w : ℂ => if w = 0 then (1 + c) • mu else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun w hw => (if_neg hw).symm
  have h3 : (1 + c) • mu = 0 := by
    simpa using tendsto_nhds_unique
      ((hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds) h0
  have h4 := DFunLike.congr_fun (DFunLike.congr_fun h3 1) 1
  simp [mu] at h4
  exact hc (eq_neg_of_add_eq_zero_right h4)

/-- Minus the product at `0` and zero elsewhere are the symbols of a connection on the twisted
line: in the exponential chart they are `-1 / z` times the product. -/
theorem isConnectionOneZero_symbolsAtZero : IsConnectionOneZero (symbolsAtZero (-1)) := by
  intro x₀
  by_cases hx₀ : val x₀ = 0
  · obtain rfl : x₀ = pt 0 := hx₀
    have ht : (extChartAt 𝓘(ℝ, ℂ) (pt 0)).target = Complex.slitPlane := by
      rw [extChartAt_target, chartAt_zero]
      simp [expChart, Complex.expOpenPartialHomeomorph]
    rw [ht]
    refine ContDiffOn.congr (f := fun z : ℂ => (-z⁻¹) • mu)
      (((contDiffOn_inv ℝ).mono fun z hz => Complex.slitPlane_ne_zero hz).neg.smul
        contDiffOn_const) fun z hz => ?_
    by_cases hl : Complex.log z = 0
    · have hz1 : z = 1 := by
        rw [← Complex.exp_log (Complex.slitPlane_ne_zero hz), hl, Complex.exp_zero]
      subst hz1
      have hid : (Complex.exp ∘ Complex.log) =ᶠ[𝓝 1] id :=
        (Complex.isOpen_slitPlane.eventually_mem Complex.one_mem_slitPlane).mono fun w hw =>
          Complex.exp_log (Complex.slitPlane_ne_zero hw)
      have h2 : fderiv ℂ (fderiv ℂ (Complex.exp ∘ Complex.log)) 1 = 0 := by
        rw [hid.fderiv.fderiv_eq, show fderiv ℂ (id : ℂ → ℂ) = fun _ =>
          ContinuousLinearMap.id ℂ ℂ from funext fun _ => fderiv_id]
        simp
      have hd : fderiv ℂ (Complex.exp ∘ Complex.log) 1 = ContinuousLinearMap.id ℂ ℂ := by
        rw [hid.fderiv_eq, fderiv_id]
      refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
      simp [christoffelInChart, chartAt_zero, symbolsAtZero, h2, hd,
        expChart_apply, expChart_symm_apply, val_pt, Complex.log_one, expChart_comp_expChart, mu]
    · have hx : chartAt ℂ (pt (Complex.log z)) = idChart := chartAt_of_ne hl
      have hd : fderiv ℂ Complex.log z = z⁻¹ • ContinuousLinearMap.id ℂ ℂ :=
        ContinuousLinearMap.ext_ring <| by
          simp [(Complex.hasDerivAt_log hz).hasFDerivAt.fderiv]
      have hd2 : fderiv ℂ (fderiv ℂ Complex.log) z = (-(z ^ 2)⁻¹) • mu := by
        have he : fderiv ℂ Complex.log =ᶠ[𝓝 z] fun w => w⁻¹ • ContinuousLinearMap.id ℂ ℂ :=
          (Complex.isOpen_slitPlane.eventually_mem hz).mono fun w hw =>
            ContinuousLinearMap.ext_ring <| by
              simp [(Complex.hasDerivAt_log hw).hasFDerivAt.fderiv]
        rw [he.fderiv_eq,
          ((hasDerivAt_inv (Complex.slitPlane_ne_zero hz)).smul_const _).hasFDerivAt.fderiv]
        refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
        simp [mu]
      have hde : fderiv ℂ Complex.exp (Complex.log z) = z • ContinuousLinearMap.id ℂ ℂ :=
        ContinuousLinearMap.ext_ring <| by
          simp [(Complex.hasDerivAt_exp _).hasFDerivAt.fderiv,
            Complex.exp_log (Complex.slitPlane_ne_zero hz)]
      refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
      simp [christoffelInChart, chartAt_zero, hx, symbolsAtZero, hl, hd,
        hd2, hde, expChart_apply, expChart_symm_apply, idChart_apply, val_pt,
        Complex.exp_log (Complex.slitPlane_ne_zero hz), idChart_comp_expChart,
        expChart_comp_idChart, mu]
      field_simp
  · have hc : chartAt ℂ x₀ = idChart := chartAt_of_ne hx₀
    refine ContDiffOn.congr (f := fun _ : ℂ => (0 : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)) contDiffOn_const
      fun z _ => ?_
    have h1 : chartAt ℂ (pt 1) = idChart := chartAt_of_ne one_ne_zero
    have e : christoffelInChart (symbolsAtZero (-1)) x₀ z =
        christoffelInChart (symbolsAtZero (-1)) (pt 1) z := by
      simp [christoffelInChart, hc, h1]
    rw [e]
    refine (christoffelInChart_symbolsAtZero (-1) z).trans ?_
    split_ifs <;> simp

/-- The slots of a tensor are read in the chart too: in the exponential chart, at `z = e`, the
tensor field `S` of the identity chart is `a ↦ S (a / e)`. -/
theorem tensorFormInChart_twisted (S : CovariantTensor ℂ 1) :
    tensorFormInChart (X := Twisted) (pt 0)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) S) (Complex.exp 1)
      (fun i => i.elim0) (fun _ => 1) = S (fun _ => (Complex.exp 1)⁻¹) := by
  have hl : Complex.log (Complex.exp 1) = 1 :=
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
  have hs : Complex.exp 1 ∈ Complex.slitPlane := Or.inl <| by
    simp [Complex.exp_re, Real.exp_pos]
  have hx : chartAt ℂ (pt 1) = idChart := chartAt_of_ne one_ne_zero
  have hd : fderiv ℂ Complex.log (Complex.exp 1) 1 = (Complex.exp 1)⁻¹ := by
    simp [(Complex.hasDerivAt_log hs).hasFDerivAt.fderiv]
  change S (fun _ => tangentCoordChange 𝓘(ℂ, ℂ) (pt 0) ((extChartAt 𝓘(ℂ, ℂ) (pt 0)).symm
    (Complex.exp 1)) ((extChartAt 𝓘(ℂ, ℂ) (pt 0)).symm (Complex.exp 1)) 1) = _
  congr 1
  funext i
  simpa [tangentCoordChange_def, chartAt_zero, expChart_symm_apply, hl, hx, expChart_apply,
    val_pt, idChart_comp_expChart] using hd

/-- Both slots and the value of the symbols are read in the chart: in the exponential chart, at
`z = e`, constant symbols `2 • μ` of the identity chart are `(1 / e) • μ`. -/
theorem christoffelInChart_twisted_const :
    christoffelInChart (fun _ : Twisted => (2 : ℂ) • mu) (pt 0) (Complex.exp 1) 1 1 =
      (Complex.exp 1)⁻¹ := by
  have hl : Complex.log (Complex.exp 1) = 1 :=
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
  have hs : Complex.exp 1 ∈ Complex.slitPlane := Or.inl <| by
    simp [Complex.exp_re, Real.exp_pos]
  have hx : chartAt ℂ (pt 1) = idChart := chartAt_of_ne one_ne_zero
  have hd : fderiv ℂ Complex.log (Complex.exp 1) =
      (Complex.exp 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ :=
    ContinuousLinearMap.ext_ring <| by
      simp [(Complex.hasDerivAt_log hs).hasFDerivAt.fderiv]
  have hd2 : fderiv ℂ (fderiv ℂ Complex.log) (Complex.exp 1) =
      (-(Complex.exp 1 ^ 2)⁻¹) • mu := by
    have he : fderiv ℂ Complex.log =ᶠ[𝓝 (Complex.exp 1)]
        fun w => w⁻¹ • ContinuousLinearMap.id ℂ ℂ :=
      (Complex.isOpen_slitPlane.eventually_mem hs).mono fun w hw =>
        ContinuousLinearMap.ext_ring <| by
          simp [(Complex.hasDerivAt_log hw).hasFDerivAt.fderiv]
    rw [he.fderiv_eq,
      ((hasDerivAt_inv (Complex.exp_ne_zero 1)).smul_const _).hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
    simp [mu]
  have hde : fderiv ℂ Complex.exp 1 = Complex.exp 1 • ContinuousLinearMap.id ℂ ℂ :=
    ContinuousLinearMap.ext_ring <| by
      simp [(Complex.hasDerivAt_exp 1).hasFDerivAt.fderiv]
  simp [christoffelInChart, chartAt_zero, expChart_symm_apply, hl, hx, hd, hd2, hde,
    expChart_apply, idChart_apply, val_pt, idChart_comp_expChart, expChart_comp_idChart, mu]
  field_simp
  ring

end Twisted

section Doubled

/-- The complex line whose preferred coordinate at the origin is twice the usual one. -/
def Doubled : Type := ℂ

/-- The topology of the doubled line. -/
local instance : TopologicalSpace Doubled := inferInstanceAs (TopologicalSpace ℂ)

/-- The usual coordinate of the doubled line. -/
def usual : OpenPartialHomeomorph Doubled ℂ := OpenPartialHomeomorph.refl ℂ

/-- Twice the usual coordinate. -/
def twice : OpenPartialHomeomorph Doubled ℂ :=
  (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

open Classical in
/-- At the origin the doubled coordinate is preferred, elsewhere the usual one. -/
local instance : ChartedSpace ℂ Doubled where
  atlas := {usual, twice}
  chartAt x := if usual x = 0 then twice else usual
  mem_chart_source x := by split_ifs <;> trivial
  chart_mem_atlas x := by split_ifs <;> simp

/-- The changes of coordinates are linear, so the doubled line is a complex manifold. -/
local instance : IsManifold 𝓘(ℂ, ℂ) ω Doubled := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have hlin : ∀ a : ℂ, ∀ t : Set ℂ, ContDiffOn ℂ ω (fun w => a * w) t := fun a t =>
    (contDiff_const.mul contDiff_id).contDiffOn
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id
  · exact (hlin 2 _).congr fun w _ => rfl
  · exact (hlin 2⁻¹ _).congr fun w _ => rfl
  · exact contDiffOn_id.congr fun w _ => mul_inv_cancel_left₀ two_ne_zero w

/-- A linear change `w = 2 z` divides bilinear symbols by two: the constant `c` read in `w` is
`2 c` in `z`, as both arguments are doubled and the value is halved. -/
theorem christoffelInChart_doubled (c : ℂ) :
    christoffelInChart (X := Doubled) (fun _ => c • mu) (usual.symm 1) 0 1 1 = 2 * c := by
  have h1 : chartAt ℂ (usual.symm 1) = usual := if_neg (one_ne_zero (α := ℂ))
  have h0 : chartAt ℂ (usual.symm 0) = twice := if_pos rfl
  have ht : (twice ∘ usual.symm : ℂ → ℂ) = fun w => 2 * w := rfl
  have hu : (usual ∘ twice.symm : ℂ → ℂ) = fun w => (2 : ℂ)⁻¹ * w := rfl
  have hd : ∀ a z : ℂ, fderiv ℂ (fun w => a * w) z = a • ContinuousLinearMap.id ℂ ℂ := fun a z =>
    ContinuousLinearMap.ext_ring <| by simp
  have hd2 : fderiv ℂ (fun w : ℂ => (2 : ℂ) * w) = fun _ => (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
    funext (hd 2)
  simp [christoffelInChart, h1, h0, ht, hu, mu, hd2]

/-- The factor of the preferred coordinate at a point. -/
def slope (x : Doubled) : ℂ := if usual x = 0 then 2 else 1

/-- The factor is not zero. -/
theorem slope_ne_zero (x : Doubled) : slope x ≠ 0 := by
  unfold slope
  split_ifs <;> norm_num

/-- The preferred coordinate at `x` is the usual one times the factor. -/
theorem chartAt_doubled_apply (x y : Doubled) : chartAt ℂ x y = slope x * usual y := by
  show (if usual x = 0 then twice else usual) y = _
  unfold slope
  split_ifs
  · rfl
  · exact (one_mul _).symm

/-- The inverse of the preferred coordinate divides by the factor. -/
theorem chartAt_doubled_symm (x : Doubled) (z : ℂ) :
    (chartAt ℂ x).symm z = usual.symm ((slope x)⁻¹ * z) := by
  show (if usual x = 0 then twice else usual).symm z = _
  unfold slope
  split_ifs
  · rfl
  · rw [inv_one, one_mul]

/-- Symbols of the doubled line in the coordinate at `a`. -/
theorem christoffelInChart_slope (Γ : Doubled → ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a : Doubled) (z : ℂ) :
    christoffelInChart Γ a z 1 1 = slope (usual.symm ((slope a)⁻¹ * z)) / slope a *
      Γ (usual.symm ((slope a)⁻¹ * z)) 1 1 := by
  set x : Doubled := usual.symm ((slope a)⁻¹ * z)
  have hsa := slope_ne_zero a
  have hsx := slope_ne_zero x
  have hchange : ∀ p q : Doubled, (chartAt ℂ q ∘ (chartAt ℂ p).symm : ℂ → ℂ) =
      fun w => (slope q * (slope p)⁻¹) * w := fun p q => funext fun w => by
    show chartAt ℂ q ((chartAt ℂ p).symm w) = _
    rw [chartAt_doubled_symm, chartAt_doubled_apply, mul_assoc]
    rfl
  have hd : ∀ k : ℂ, fderiv ℂ (fun w => k * w) = fun _ => k • ContinuousLinearMap.id ℂ ℂ :=
    fun k => funext fun _ => ContinuousLinearMap.ext_ring <| by simp
  simp [christoffelInChart, hchange, hd, chartAt_doubled_symm, x]
  field_simp

/-- Both slots and the value of the symbols follow the coordinate: `c / 2` in the doubled
coordinate at the origin and `c` in the usual one elsewhere are the symbols of a connection, and
`c` everywhere is none unless `c = 0`. -/
theorem isConnectionOneZero_doubled (c : ℂ) :
    IsConnectionOneZero (X := Doubled) (fun x => (c / slope x) • mu) ∧
      (c ≠ 0 → ¬ IsConnectionOneZero (X := Doubled) fun _ => c • mu) := by
  refine ⟨fun a => ?_, fun hc h => ?_⟩
  · rw [show christoffelInChart (X := Doubled) (fun x => (c / slope x) • mu) a =
        fun _ => (c / slope a) • mu from funext fun z =>
          ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring (by
            rw [christoffelInChart_slope]
            have := slope_ne_zero (usual.symm ((slope a)⁻¹ * z))
            simp [mu]
            field_simp at this ⊢))]
    exact contDiffOn_const
  · have h1 : slope (usual.symm 1) = 1 := if_neg (one_ne_zero (α := ℂ))
    have hval : ∀ z, christoffelInChart (X := Doubled) (fun _ => c • mu) (usual.symm 1) z 1 1 =
        (if z = 0 then 2 * c else c) := fun z => by
      rw [christoffelInChart_slope, h1, inv_one, one_mul, div_one]
      show slope (usual.symm z) * (c * (1 * 1)) = _
      unfold slope
      rw [show usual (usual.symm z) = z from rfl]
      split_ifs <;> ring
    have htarget : (0 : ℂ) ∈ (extChartAt 𝓘(ℝ, ℂ) (usual.symm 1)).target := by
      rw [extChartAt_target, show chartAt ℂ (usual.symm 1) = usual from if_neg (one_ne_zero (α := ℂ))]
      simp [usual]
    have hcont := (((h (usual.symm 1)).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds htarget)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℂ)))).clm_apply (continuousAt_const (y := (1 : ℂ)))
    simp only [hval] at hcont
    have hl := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    have hl' := hl.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => if_neg hz)
    have : (𝓝[{(0 : ℂ)}ᶜ] (0 : ℂ)).NeBot := (inferInstance : (𝓝[≠] (0 : ℂ)).NeBot)
    have he := @tendsto_nhds_unique _ _ _ _ _ _ _ _ this hl' tendsto_const_nhds
    rw [if_pos rfl, two_mul, add_eq_left] at he
    exact hc he

end Doubled

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {Γ Γ' : X → E →L[ℂ] E →L[ℂ] E}

/-- The (1,1)-part of the curvature is `∂̄` of the symbols in the chart. -/
theorem atiyahForm_apply (Γ : X → E →L[ℂ] E →L[ℂ] E) (x : X) (v : Fin 1 → E) :
    atiyahForm Γ x v =
      dbarAt (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, E) x x) (v 0) := by
  show antilinearPart (E := E) _ v = _
  rw [antilinearPart_ofSubsingleton]
  rfl

/-- `∂̄R = 0`: in every chart the `(0, 2)` part of the derivative of the curvature vanishes. -/
theorem atiyahForm_closed (hΓ : IsConnectionOneZero Γ) (a : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    antilinearPart (_root_.extDeriv (fun y => antilinearPart
      (ContinuousAlternatingMap.ofSubsingleton ℝ E (E →L[ℂ] E →L[ℂ] E) (0 : Fin 1)
        (fderiv ℝ (christoffelInChart Γ a) y))) z) = 0 := by
  have hd := (hΓ a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)
  have h := antilinearPart_extDeriv_antilinearPart_extDeriv
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E (E →L[ℂ] E →L[ℂ] E)
      (Fin 0)).contDiff.contDiffAt.comp z hd)
  simpa [Function.comp_def, _root_.extDeriv_constOfIsEmpty] using h

/-- The difference of two connections is a tensor: no second derivative enters. -/
theorem christoffelInChart_difference (Γ Γ' : X → E →L[ℂ] E →L[ℂ] E) (a : X) (z u v : E) :
    christoffelInChart Γ' a z u v - christoffelInChart Γ a z u v =
      tangentCoordChange 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) a).symm z) a
          ((extChartAt 𝓘(ℂ, E) a).symm z)
        ((Γ' ((extChartAt 𝓘(ℂ, E) a).symm z) - Γ ((extChartAt 𝓘(ℂ, E) a).symm z))
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z u)
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z v)) := by
  rw [christoffelInChart_apply, christoffelInChart_apply, ← map_sub, sub_apply, sub_apply]
  congr 1
  abel

/-- The curvatures of two connections differ by `∂̄` of their difference, so the class does not
depend on the connection. -/
theorem atiyahForm_difference (hΓ : IsConnectionOneZero Γ) (hΓ' : IsConnectionOneZero Γ') (x : X)
    (v : Fin 1 → E) :
    atiyahForm Γ' x v - atiyahForm Γ x v =
      dbarAt (fun z => christoffelInChart Γ' x z - christoffelInChart Γ x z)
        (extChartAt 𝓘(ℂ, E) x x) (v 0) := by
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
    (mem_extChartAt_target (I := 𝓘(ℂ, E)) x)
  have h := ((hΓ x).contDiffAt hn).differentiableAt (by simp)
  have h' := ((hΓ' x).contDiffAt hn).differentiableAt (by simp)
  rw [atiyahForm_apply, atiyahForm_apply]
  simp only [dbarAt_apply, fderiv_fun_sub h' h, sub_apply]
  module

/-- Exchanging the last two slots changes the values by `∂̄` of the torsion, which is a tensor, so
the Atiyah class is symmetric in them. -/
theorem atiyahForm_flip (hΓ : IsConnectionOneZero Γ) (x : X) (s : Fin 1 → E) (u v : E) :
    atiyahForm Γ x s u v - atiyahForm Γ x s v u =
        dbarAt (fun z => christoffelInChart Γ x z u v - christoffelInChart Γ x z v u)
          (extChartAt 𝓘(ℂ, E) x x) (s 0) ∧
      ∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ p q : E,
        christoffelInChart Γ a z p q - christoffelInChart Γ a z q p =
          tangentCoordChange 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) a).symm z) a
              ((extChartAt 𝓘(ℂ, E) a).symm z)
            (Γ ((extChartAt 𝓘(ℂ, E) a).symm z)
                (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z p)
                (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z q) -
              Γ ((extChartAt 𝓘(ℂ, E) a).symm z)
                (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z q)
                (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z p)) := by
  refine ⟨?_, fun a z hz p q => ?_⟩
  · have hd := ((hΓ x).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℂ, E)) x))).differentiableAt (by simp)
    let A : E → E → (E →L[ℂ] E →L[ℂ] E) →L[ℂ] E := fun p q =>
      (ContinuousLinearMap.apply ℂ E q).comp (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) p)
    rw [atiyahForm_apply]
    exact (dbarAt_clm (A u v - A v u) hd (s 0)).symm
  · rw [christoffelInChart_apply, christoffelInChart_apply, ← map_sub,
      fderiv_fderiv_chartChange_symm (mem_chartOverlap_self hz) p q]
    congr 1
    abel

/-- A compact complex manifold has a connection. -/
theorem exists_connection [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] :
    ∃ Γ : X → E →L[ℂ] E →L[ℂ] E, IsConnectionOneZero Γ :=
  exists_isConnectionOneZero

/-- The average of a connection with its transpose is a connection without torsion, and the
curvature of that is symmetric in the last two slots. -/
theorem symmetrised_connection (hΓ : IsConnectionOneZero Γ) :
    IsConnectionOneZero (fun x => (2 : ℂ)⁻¹ • (Γ x + (Γ x).flip)) ∧
      ∀ x (w : Fin 1 → E) u v,
        atiyahForm (fun x => (2 : ℂ)⁻¹ • (Γ x + (Γ x).flip)) x w u v =
          atiyahForm (fun x => (2 : ℂ)⁻¹ • (Γ x + (Γ x).flip)) x w v u := by
  set Δ := fun x => (2 : ℂ)⁻¹ • (Γ x + (Γ x).flip) with hΔ
  have e : ∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, christoffelInChart Δ a z =
      (2 : ℂ)⁻¹ • (christoffelInChart Γ a z + (christoffelInChart Γ a z).flip) := fun a z hz => by
    ext u v
    simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, christoffelInChart_apply,
      hΔ, ← map_add, ← map_smul]
    rw [fderiv_fderiv_chartChange_symm (mem_chartOverlap_self hz) v u]
    congr 1
    module
  have hcon : IsConnectionOneZero Δ := fun a => by
    have hf : ContDiffOn ℝ ∞ (fun z => (2 : ℂ)⁻¹ •
        (christoffelInChart Γ a z + (christoffelInChart Γ a z).flip))
        (extChartAt 𝓘(ℝ, E) a).target :=
      ((hΓ a).add ((((ContinuousLinearMap.flipₗᵢ ℂ E E E).toContinuousLinearEquiv :
        (E →L[ℂ] E →L[ℂ] E) →L[ℂ] E →L[ℂ] E →L[ℂ] E).restrictScalars ℝ).contDiff.comp_contDiffOn
          (hΓ a))).const_smul (2 : ℂ)⁻¹
    exact hf.congr fun z hz => e a z hz
  refine ⟨hcon, fun x w u v => ?_⟩
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
    (mem_extChartAt_target (I := 𝓘(ℂ, E)) x)
  have hd := ((hcon x).contDiffAt hn).differentiableAt (by simp)
  rw [atiyahForm_apply]
  let A := fun p q : E => (ContinuousLinearMap.apply ℂ E q).comp
    (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) p)
  rw [show dbarAt (christoffelInChart Δ x) (extChartAt 𝓘(ℂ, E) x x) (w 0) u v =
      A u v (dbarAt (christoffelInChart Δ x) (extChartAt 𝓘(ℂ, E) x x) (w 0)) from rfl,
    show dbarAt (christoffelInChart Δ x) (extChartAt 𝓘(ℂ, E) x x) (w 0) v u =
      A v u (dbarAt (christoffelInChart Δ x) (extChartAt 𝓘(ℂ, E) x x) (w 0)) from rfl,
    ← dbarAt_clm (A u v) hd, ← dbarAt_clm (A v u) hd]
  refine DFunLike.congr_fun (Filter.EventuallyEq.dbarAt_eq
    (Filter.eventually_of_mem hn fun z hz => ?_)) _
  show christoffelInChart Δ x z u v = christoffelInChart Δ x z v u
  simp [e x z hz, add_comm]

/-- `∂̄` of a tensor valued form can be computed in every chart, gives a smooth form of the next
degree, and squares to zero. -/
theorem tensorDolbeault_laws {q r : ℕ}
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r}
    (hΦ : IsSmoothTensorForm Φ) :
    (∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target,
      tensorFormInChart a (tensorDolbeault Φ hΦ) z =
        antilinearPart (_root_.extDeriv (tensorFormInChart a Φ) z)) ∧
      ∃ h : IsSmoothTensorForm (tensorDolbeault Φ hΦ),
        tensorDolbeault (tensorDolbeault Φ hΦ) h = 0 :=
  ⟨fun _ _ hz => tensorFormInChart_tensorDolbeault hΦ hz,
    isSmoothTensorForm_tensorDolbeault hΦ, tensorDolbeault_tensorDolbeault hΦ⟩

/-- In rank zero the forms and their `∂̄` are the scalar ones. -/
theorem tensorDolbeault_rank_zero {q : ℕ}
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : η ∈ antilinearForms E X q) :
    ∃ hΦ : IsSmoothTensorForm (rankZeroForm η),
      tensorDolbeault (rankZeroForm η) hΦ = rankZeroForm (dolbeault η) :=
  exists_tensorDolbeault_rankZeroForm h

end General

section Sphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- The coefficient of the connection of the round metric in the coordinate `z`. -/
def roundSymbol (z : ℂ) : ℂ := -(2 * conj z) / (1 + z * conj z)

/-- The connection of the round metric on the sphere; at `∞` its symbols vanish. -/
def roundConnection : OnePoint ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
  fun x => x.elim 0 fun z => roundSymbol z • mu

/-- Symbols on the sphere read in the coordinate `z` are themselves. -/
theorem christoffelInChart_zero (Γ : OnePoint ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a z : ℂ) :
    christoffelInChart Γ (a : OnePoint ℂ) z = Γ z := by
  have hc : ∀ b : ℂ, chartAt ℂ (b : OnePoint ℂ) = chartZero := fun b => rfl
  have h1 : (chartZero ∘ chartZero.symm : ℂ → ℂ) = id := funext fun w => by simp
  have h2 : fderiv ℂ (fderiv ℂ (id : ℂ → ℂ)) z = 0 := by
    rw [show fderiv ℂ (id : ℂ → ℂ) = fun _ => ContinuousLinearMap.id ℂ ℂ from
      funext fun _ => fderiv_id]
    simp
  refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
  simp [christoffelInChart, hc, h1, h2]

/-- Symbols on the sphere read in the coordinate `w = 1 / z`: with `g` the symbol in `z`, the
symbol is `-2 / w - g (1 / w) / w²`. -/
theorem christoffelInChart_infty (Γ : OnePoint ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ) {w : ℂ} (hw : w ≠ 0) :
    christoffelInChart Γ (OnePoint.infty : OnePoint ℂ) w 1 1 = -2 / w - Γ (w⁻¹ : ℂ) 1 1 / w ^ 2 := by
  have hc : chartAt ℂ (OnePoint.infty : OnePoint ℂ) = chartInfty := rfl
  have hsymm : chartInfty.symm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
    rw [chartInfty_symm_apply, sphereInv_coe_of_ne hw]
  have hc' : chartAt ℂ ((w⁻¹ : ℂ) : OnePoint ℂ) = chartZero := rfl
  have hev : (chartZero ∘ chartInfty.symm : ℂ → ℂ) =ᶠ[𝓝 w] fun y => y⁻¹ :=
    (isOpen_ne.eventually_mem hw).mono fun y hy => by
      simp [chartInfty_symm_apply, sphereInv_coe_of_ne hy]
  have hev' : (chartInfty ∘ chartZero.symm : ℂ → ℂ) =ᶠ[𝓝 w⁻¹] fun y => y⁻¹ :=
    (isOpen_ne.eventually_mem (inv_ne_zero hw)).mono fun y hy => by
      simp [chartInfty_apply, sphereInv_coe_of_ne hy]
  have hd : ∀ {y : ℂ}, y ≠ 0 → fderiv ℂ (fun y : ℂ => y⁻¹) y =
      (-(y ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ := fun {y} hy =>
    ContinuousLinearMap.ext_ring <| by simp [(hasDerivAt_inv hy).hasFDerivAt.fderiv]
  have hd2 : fderiv ℂ (fderiv ℂ (chartZero ∘ chartInfty.symm)) w =
      (2 / w ^ 3) • mu := by
    have he : fderiv ℂ (chartZero ∘ chartInfty.symm) =ᶠ[𝓝 w]
        fun y => (-(y ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ :=
      (hev.fderiv).trans ((isOpen_ne.eventually_mem hw).mono fun y hy => hd hy)
    have hh : HasDerivAt (fun y : ℂ => -(y ^ 2)⁻¹) (2 / w ^ 3) w := by
      refine (((hasDerivAt_pow 2 w).inv (pow_ne_zero 2 hw)).neg).congr_deriv ?_
      field_simp
      ring
    rw [he.fderiv_eq, (hh.smul_const _).hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
    simp [mu]
  simp [christoffelInChart, hc, hc', hsymm, hd2, hev.fderiv_eq, hev'.fderiv_eq, hd hw,
    hd (inv_ne_zero hw), chartInfty_apply, sphereInv_coe_of_ne (inv_ne_zero hw), mu]
  field_simp
  ring

/-- The symbols at `∞` are read there as given. -/
theorem christoffelInChart_infty_zero (Γ : OnePoint ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ) :
    christoffelInChart Γ (OnePoint.infty : OnePoint ℂ) 0 = Γ OnePoint.infty := by
  have h := Manifold.christoffelInChart_self (E := ℂ) Γ (OnePoint.infty : OnePoint ℂ)
  rwa [show extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ) OnePoint.infty = (0 : ℂ) by
    simp [show chartAt ℂ (OnePoint.infty : OnePoint ℂ) = chartInfty from rfl, chartInfty_apply]] at h

/-- The round coefficient is smooth. -/
theorem contDiff_roundSymbol : ContDiff ℝ ∞ roundSymbol := by
  have hd : ContDiff ℝ ∞ fun z : ℂ => (1 : ℂ) + z * Complex.conjCLE z :=
    contDiff_const.add (contDiff_id.mul Complex.conjCLE.contDiff)
  have hne : ∀ z : ℂ, (1 : ℂ) + z * Complex.conjCLE z ≠ 0 := fun z h => by
    rw [show Complex.conjCLE z = conj z from rfl, Complex.mul_conj] at h
    have := congrArg Complex.re h
    simp at this
    linarith [Complex.normSq_nonneg z]
  have hnum : ContDiff ℝ ∞ fun z : ℂ => -(2 * Complex.conjCLE z) :=
    (contDiff_const.mul Complex.conjCLE.contDiff).neg
  show ContDiff ℝ ∞ fun z : ℂ => -(2 * Complex.conjCLE z) / (1 + z * Complex.conjCLE z)
  simp only [div_eq_mul_inv]
  exact hnum.mul (hd.inv hne)

/-- Read in the coordinate `1 / z` the round symbols are given by the same formula, so they are
those of a connection. -/
theorem isConnectionOneZero_round : IsConnectionOneZero roundConnection := by
  have hz : ∀ x₀ : OnePoint ℂ, christoffelInChart roundConnection x₀ =
      fun w => roundSymbol w • mu := by
    intro x₀
    funext w
    induction x₀ using OnePoint.rec with
    | coe a => exact christoffelInChart_zero _ a w
    | infty =>
      refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
      by_cases hw : w = 0
      · subst hw
        rw [christoffelInChart_infty_zero]
        simp [roundConnection, roundSymbol]
      rw [christoffelInChart_infty _ hw]
      have hn : ∀ y : ℂ, 1 + y * conj y ≠ 0 := fun y h => by
        rw [Complex.mul_conj] at h
        have := congrArg Complex.re h
        simp at this
        linarith [Complex.normSq_nonneg y]
      have hb : conj w ≠ 0 := by simpa using hw
      have h1 := hn w
      have h2 := hn w⁻¹
      rw [map_inv₀] at h2
      simp [roundConnection, roundSymbol, mu, map_inv₀]
      rw [show 1 + w⁻¹ * (conj w)⁻¹ = (1 + w * conj w) / (w * conj w) by field_simp; ring]
      field_simp
      ring
  intro x₀
  rw [hz]
  exact (contDiff_roundSymbol.smul contDiff_const).contDiffOn

/-- The curvature of the round connection in the coordinate `z` is
`-2 dz̄ / (1 + |z|²)²`. -/
theorem atiyahForm_round (z u : ℂ) :
    atiyahForm roundConnection (z : OnePoint ℂ) (fun _ => u) =
      (-2 / (1 + z * conj z) ^ 2 * conj u) • mu := by
  have hc : extChartAt 𝓘(ℂ, ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z := by
    simp [show chartAt ℂ (z : OnePoint ℂ) = chartZero from rfl]
  rw [atiyahForm_apply, hc, show christoffelInChart roundConnection (z : OnePoint ℂ) =
    fun w => roundSymbol w • mu from funext (christoffelInChart_zero _ z)]
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ →L[ℂ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight mu
  have hdiff := contDiff_roundSymbol.differentiable (by simp) z
  rw [show (fun w => roundSymbol w • mu) = fun w => L (roundSymbol w) from rfl,
    dbarAt_clm L hdiff]
  have hn : (1 : ℂ) + z * conj z ≠ 0 := fun h => by
    rw [Complex.mul_conj] at h
    have := congrArg Complex.re h
    simp at this
    linarith [Complex.normSq_nonneg z]
  have h1 : HasFDerivAt (fun w : ℂ => -(2 * conj w))
      (-((2 : ℂ) • Complex.conjCLE.toContinuousLinearMap)) z :=
    (Complex.conjCLE.hasFDerivAt.const_mul 2).neg
  have h2 : HasFDerivAt (fun w : ℂ => 1 + w * conj w)
      (z • Complex.conjCLE.toContinuousLinearMap + conj z • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).mul Complex.conjCLE.hasFDerivAt).const_add 1
  have h3 : HasFDerivAt roundSymbol _ z := h1.mul ((hasFDerivAt_inv hn).restrictScalars ℝ |>.comp z h2)
  show (dbarAt roundSymbol z u) • mu = _
  congr 1
  rw [dbarAt_apply, h3.fderiv]
  simp
  field_simp
  simp [Complex.I_sq]
  ring

/-- No connection on the sphere has curvature zero on the coordinate line `z`: the Atiyah class
of the sphere is not zero. -/
theorem atiyahForm_sphere_ne_zero (Γ : OnePoint ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
    (hΓ : IsConnectionOneZero Γ) : ∃ z : ℂ, atiyahForm Γ (z : OnePoint ℂ) ≠ 0 := by
  by_contra h
  push Not at h
  set f : ℂ → ℂ := fun z => Γ z 1 1
  set g : ℂ → ℂ := fun w => christoffelInChart Γ (OnePoint.infty : OnePoint ℂ) w 1 1
  let ev : (ℂ →L[ℂ] ℂ →L[ℂ] ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ 1).comp (ContinuousLinearMap.apply ℂ (ℂ →L[ℂ] ℂ) 1)
  have hfd : Differentiable ℂ f := fun z => by
    have hd : DifferentiableAt ℝ (christoffelInChart Γ (z : OnePoint ℂ)) z :=
      ((hΓ z).contDiffAt (by
        rw [extChartAt_target]
        simp [show chartAt ℂ (z : OnePoint ℂ) = chartZero from rfl, chartZero_target])
        ).differentiableAt (by simp)
    have h0 : dbarAt (christoffelInChart Γ (z : OnePoint ℂ)) z = 0 := by
      ext1 u
      have := atiyahForm_apply Γ (z : OnePoint ℂ) fun _ => u
      rw [h, show extChartAt 𝓘(ℂ, ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z by
        simp [show chartAt ℂ (z : OnePoint ℂ) = chartZero from rfl]] at this
      exact this.symm
    have ef : f = fun y => ev (christoffelInChart Γ (z : OnePoint ℂ) y) := funext fun y => by
      simp [f, ev, christoffelInChart_zero]
    have h1 : dbarAt f z = 0 := by
      ext1 u
      rw [ef, dbarAt_clm ev hd, h0]
      simp
    have hfR : DifferentiableAt ℝ f z := by
      rw [ef]
      exact (ev.restrictScalars ℝ).differentiableAt.comp z hd
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hfR, ?_⟩
    have h2 := DFunLike.congr_fun h1 (1 : ℂ)
    simp [dbarAt_apply] at h2
    rw [smul_eq_mul]
    linear_combination (-I) * h2 + fderiv ℝ f z I * Complex.I_sq
  have hg : ContinuousAt g 0 :=
    ((ev.continuous.comp_continuousOn (hΓ (OnePoint.infty : OnePoint ℂ)).continuousOn).continuousAt (by
      rw [extChartAt_target]
      simp [show chartAt ℂ (OnePoint.infty : OnePoint ℂ) = chartInfty from rfl, chartInfty_target]))
  have hrel : ∀ z : ℂ, z ≠ 0 → f z = -2 * z⁻¹ - g z⁻¹ * (z⁻¹) ^ 2 := fun z hz => by
    have := christoffelInChart_infty Γ (inv_ne_zero hz)
    rw [inv_inv] at this
    show Γ z 1 1 = _ - christoffelInChart Γ (OnePoint.infty : OnePoint ℂ) z⁻¹ 1 1 * _
    rw [this]
    field_simp
    ring
  have hlim : Filter.Tendsto f (Filter.cocompact ℂ) (𝓝 0) := by
    have hi : Filter.Tendsto (fun z : ℂ => z⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Filter.tendsto_inv₀_cobounded
    have := (hi.const_mul (-2)).sub ((hg.tendsto.comp hi).mul (hi.pow 2))
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Function.comp_apply] at this
    refine this.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact (hrel z hz).symm
  have hf0 : ∀ z, f z = 0 := fun z => hfd.apply_eq_of_tendsto_cocompact z hlim
  have hg1 : ∀ w : ℂ, w ≠ 0 → g w * w = -2 := fun w hw => by
    have := hrel w⁻¹ (inv_ne_zero hw)
    rw [hf0, inv_inv] at this
    refine mul_right_cancel₀ hw ?_
    linear_combination this
  have h1 : Filter.Tendsto (fun w => g w * w) (𝓝[≠] (0 : ℂ)) (𝓝 (g 0 * 0)) :=
    (hg.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun _ : ℂ => (-2 : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 (g 0 * 0)) :=
    h1.congr' (eventually_nhdsWithin_of_forall fun w hw => hg1 w hw)
  simpa using tendsto_nhds_unique h2 tendsto_const_nhds

/-- The tensor valued form `c (z) dz̄ ⊗ dz` on the sphere, zero at `∞` unless stated. -/
def sphereForm (c : ℂ → ℂ) (c' : ℂ) :
    (x : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1 := fun x =>
  show ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1 from
    ContinuousAlternatingMap.ofSubsingleton ℝ ℂ (CovariantTensor ℂ 1) (0 : Fin 1)
      (Complex.conjCLE.toContinuousLinearMap.smulRight
        (x.elim c' c • ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ))

/-- In the coordinate `w = 1 / z` the coefficient of `dw̄ ⊗ dw` is `c (1 / w) / |w|⁴`. -/
theorem sphereForm_infty (c : ℂ → ℂ) (c' : ℂ) {w : ℂ} (hw : w ≠ 0) :
    tensorFormInChart (OnePoint.infty : OnePoint ℂ) (sphereForm c c') w (fun _ => 1) (fun _ => 1) =
      c w⁻¹ / (w * conj w) ^ 2 := by
  have hc : chartAt ℂ (OnePoint.infty : OnePoint ℂ) = chartInfty := rfl
  have hc' : chartAt ℂ ((w⁻¹ : ℂ) : OnePoint ℂ) = chartZero := rfl
  have hmem : w ∈ (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).target := by
    rw [extChartAt_target, hc]
    simp [chartInfty_target]
  have hsymm : (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
    simp [hc, chartInfty_symm_apply, sphereInv_coe_of_ne hw]
  have hJ : chartChangeDeriv (OnePoint.infty : OnePoint ℂ) ((w⁻¹ : ℂ) : OnePoint ℂ) w 1 = -(w ^ 2)⁻¹ := by
    have hov : w ∈ chartOverlap (E := ℂ) (OnePoint.infty : OnePoint ℂ) ((w⁻¹ : ℂ) : OnePoint ℂ) :=
      hsymm ▸ mem_chartOverlap_self hmem
    rw [← fderiv_chartChange hov]
    have hev : chartChange (OnePoint.infty : OnePoint ℂ) ((w⁻¹ : ℂ) : OnePoint ℂ) =ᶠ[𝓝 w] fun y : ℂ => y⁻¹ :=
      (isOpen_ne.eventually_mem hw).mono fun y hy => by
        simp [chartChange, hc, hc', chartInfty_symm_apply, sphereInv_coe_of_ne hy]
    rw [hev.fderiv_eq]
    simp [(hasDerivAt_inv hw).hasFDerivAt.fderiv]
  rw [tensorFormInChart_apply _ hmem, hsymm]
  simp [sphereForm, hJ]
  ring

/-- The form `dz̄ ⊗ dz / (1 + |z|²)²` extends smoothly over `∞` with the value `dw̄ ⊗ dw`; the
constant form `dz̄ ⊗ dz` does not extend, with any value. -/
theorem isSmoothTensorForm_sphere :
    IsSmoothTensorForm (sphereForm (fun z => ((1 + z * conj z) ^ 2)⁻¹) 1) ∧
      ∀ c' : ℂ, ¬ IsSmoothTensorForm (sphereForm (fun _ => 1) c') := by
  set c : ℂ → ℂ := fun z => ((1 + z * conj z) ^ 2)⁻¹ with hc
  let T : ℂ → ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1 := fun k =>
    ContinuousAlternatingMap.ofSubsingleton ℝ ℂ (CovariantTensor ℂ 1) (0 : Fin 1)
      (Complex.conjCLE.toContinuousLinearMap.smulRight
        (k • ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ))
  have hn : ∀ y : ℂ, 1 + y * conj y ≠ 0 := fun y h => by
    rw [Complex.mul_conj] at h
    have := congrArg Complex.re h
    simp at this
    linarith [Complex.normSq_nonneg y]
  have hext : ∀ A B : ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1, IsAntilinearForm A →
      IsAntilinearForm B → A (fun _ => 1) (fun _ => 1) = B (fun _ => 1) (fun _ => 1) → A = B := by
    intro A B hA hB hAB
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun a => ?_
    have key : ∀ C : ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1, IsAntilinearForm C →
        C v a = conj (v 0) * a 0 * C (fun _ => 1) (fun _ => 1) := by
      intro C hC
      have e : v = fun _ => (v 0).re • (1 : ℂ) + (v 0).im • (I • (1 : ℂ)) := funext fun i => by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simp [Complex.re_add_im]
      have hI : C (fun _ => I • (1 : ℂ)) = -(I • C fun _ => 1) := by
        rw [← hC (fun _ => 1) 0]
        congr 1
        funext i
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simp
      let L := (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ (CovariantTensor ℂ 1) (0 : Fin 1)).symm C
      have hL : ∀ u, L u = C fun _ => u := fun u => rfl
      have h1 : C v = (v 0).re • (C fun _ => 1) + (v 0).im • (C fun _ => I • (1 : ℂ)) := by
        conv_lhs => rw [e]
        rw [← hL, map_add, map_smul, map_smul, hL, hL]
      have h2 := (C fun _ => (1 : ℂ)).map_smul_univ a fun _ => 1
      rw [show (fun i => a i • (1 : ℂ)) = a from funext fun i => by simp, Fin.prod_univ_one] at h2
      rw [h1, hI]
      show (v 0).re • (C (fun _ => 1) a) + (v 0).im • -(I • C (fun _ => 1) a) = _
      rw [h2, smul_eq_mul, smul_eq_mul]
      have hc : conj (v 0) = (v 0).re - (v 0).im * I := Complex.ext (by simp) (by simp)
      rw [hc]
      simp
      ring
    rw [key A hA, key B hB, hAB]
  have hT : ∀ k, IsAntilinearForm (T k) := fun k v j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    ext
    simp [T, mul_assoc]
  have hanti : ∀ (c : ℂ → ℂ) (c' : ℂ) (x : OnePoint ℂ),
      IsAntilinearForm (E := ℂ) (sphereForm c c' x) := fun c c' x => hT (x.elim c' c)
  have hread : ∀ x₀ : OnePoint ℂ, ∀ z ∈ (extChartAt 𝓘(ℂ, ℂ) x₀).target,
      tensorFormInChart x₀ (sphereForm c 1) z = T (c z) := by
    intro x₀ z hz
    refine hext _ _ (fun v j => ?_) (hT _) ?_
    · refine ContinuousMultilinearMap.ext fun a => ?_
      show tensorFormInChart x₀ (sphereForm c 1) z _ a = -(I * tensorFormInChart x₀ (sphereForm c 1) z v a)
      rw [tensorFormInChart_apply _ hz, tensorFormInChart_apply _ hz]
      have := hanti c 1 ((extChartAt 𝓘(ℂ, ℂ) x₀).symm z)
        (fun l => chartChangeDeriv x₀ ((extChartAt 𝓘(ℂ, ℂ) x₀).symm z) z (v l)) j
      refine Eq.trans ?_ (congrArg (fun t : CovariantTensor ℂ 1 => t _) this)
      congr 2
      funext l
      rcases eq_or_ne l j with rfl | h
      · simp only [Function.update_self]
        exact map_smul _ I (v l)
      · simp [h]
    induction x₀ using OnePoint.rec with
    | coe a =>
      have hs : (extChartAt 𝓘(ℂ, ℂ) (a : OnePoint ℂ)).symm z = (z : OnePoint ℂ) := by
        simp [show chartAt ℂ (a : OnePoint ℂ) = chartZero from rfl]
      have hJ : chartChangeDeriv (a : OnePoint ℂ) (z : OnePoint ℂ) z 1 = 1 := by
        have h := chartDeriv_self (a := (a : OnePoint ℂ)) hz (1 : ℂ)
        exact h
      rw [tensorFormInChart_apply _ hz, hs]
      simp [sphereForm, T, hJ]
    | infty =>
      by_cases hw : z = 0
      · subst hw
        have hs : (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm 0 = (OnePoint.infty : OnePoint ℂ) := by
          simp [show chartAt ℂ (OnePoint.infty : OnePoint ℂ) = chartInfty from rfl, chartInfty_symm_apply]
        rw [tensorFormInChart_apply _ hz, hs]
        simp [sphereForm, T, c, chartDeriv_self hz]
      rw [sphereForm_infty c 1 hw]
      have hb : conj z ≠ 0 := by simpa using hw
      have h1 := hn z
      have h2 := hn z⁻¹
      rw [map_inv₀] at h2
      simp [T, c, map_inv₀]
      rw [show 1 + z⁻¹ * (conj z)⁻¹ = (1 + z * conj z) / (z * conj z) by field_simp; ring]
      field_simp
  refine ⟨⟨hanti c 1, fun x₀ => ?_⟩, fun c' hsm => ?_⟩
  · have hs : ContDiff ℝ ∞ c := ((contDiff_const.add
      (contDiff_id.mul Complex.conjCLE.contDiff)).pow 2).inv fun y => pow_ne_zero 2 (hn y)
    refine ContDiffOn.congr (f := fun z => T (c z)) (ContDiff.contDiffOn ?_) (hread x₀)
    rw [show (fun z => T (c z)) = fun z => c z • T 1 from funext fun z => by
      ext v
      simp [T]
      ring]
    exact hs.smul contDiff_const
  · let ev : (ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1) → ℂ := fun A => A (fun _ => 1) (fun _ => 1)
    have hev : Continuous ev := by fun_prop
    have hcont : ContinuousAt (fun w => ev (tensorFormInChart (OnePoint.infty : OnePoint ℂ)
        (sphereForm (fun _ => 1) c') w)) 0 :=
      (hev.comp_continuousOn (hsm.2 (OnePoint.infty : OnePoint ℂ)).continuousOn).continuousAt (by
        rw [extChartAt_target]
        simp [show chartAt ℂ (OnePoint.infty : OnePoint ℂ) = chartInfty from rfl, chartInfty_target])
    have h1 := (hcont.mul ((continuousAt_id.mul Complex.continuous_conj.continuousAt).pow 2)
      ).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    have h2 := h1.congr' (eventually_nhdsWithin_of_forall fun w hw =>
      show _ = (fun _ : ℂ => (1 : ℂ)) w by
        have hw : w ≠ 0 := hw
        have hb : conj w ≠ 0 := by simpa using hw
        simp [ev, sphereForm_infty _ c' hw]
        field_simp)
    simpa using tendsto_nhds_unique h2 tendsto_const_nhds

end Sphere

section HigherDerivatives

open FurtherTheory.AtiyahClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {Γ : X → E →L[ℂ] E →L[ℂ] E}

/-- Forms with values in `Hom (T^{⊗r}, T)`, for `r = 0` the Dolbeault complex of the tangent bundle:
`∂̄` is computed in every chart, preserves the forms and squares to zero, and a smooth covector field
contracts them to smooth tensor valued forms, commuting with `∂̄` when it is holomorphic. -/
theorem tangentValued_complex {q r : ℕ}
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] HomTensor E r}
    (hΦ : IsSmoothHomForm Φ) :
    IsSmoothHomForm (homDolbeault Φ) ∧ homDolbeault (homDolbeault Φ) = 0 ∧
      (∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target,
        FurtherTheory.AtiyahClass.homFormInChart a (homDolbeault Φ) z =
          antilinearPart (_root_.extDeriv (FurtherTheory.AtiyahClass.homFormInChart a Φ) z)) ∧
      ∀ ξ : X → E →L[ℂ] ℂ,
        (∀ a : X, ContDiffOn ℝ ∞ (covectorInChart a ξ) (extChartAt 𝓘(ℂ, E) a).target) →
        ∃ h : IsSmoothTensorForm (contractForm ξ Φ),
          (∀ a : X, DifferentiableOn ℂ (covectorInChart a ξ) (extChartAt 𝓘(ℂ, E) a).target) →
            tensorDolbeault (contractForm ξ Φ) h = contractForm ξ (homDolbeault Φ) :=
  ⟨isSmoothHomForm_homDolbeault hΦ, homDolbeault_homDolbeault hΦ,
    fun _ _ hz => homFormInChart_homDolbeault hΦ hz,
    fun _ hξ => ⟨isSmoothTensorForm_contractForm hξ hΦ,
      fun h => tensorDolbeault_contractForm h hΦ _⟩⟩

/-- `R_2` is the curvature, a `∂̄`-closed form with values in `Hom (T ⊗ T, T)`, and every `R_n` is a
smooth form of type `(0, 1)`, in every chart the covariant derivative of the one before. -/
theorem higherCurvature_forms (hΓ : IsConnectionOneZero Γ) :
    (∀ x (u : E) (v : Fin 2 → E),
      (show E [⋀^Fin 1]→L[ℝ] HomTensor E 2 from curvatureForm Γ 0 x) (fun _ => u) v =
        atiyahForm Γ x (fun _ => u) (v 0) (v 1)) ∧
      homDolbeault (curvatureForm Γ 0) = 0 ∧
      ∀ n, IsSmoothHomForm (curvatureForm Γ n) ∧
        ∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u,
          FurtherTheory.AtiyahClass.homFormInChart a (curvatureForm Γ (n + 1)) z (fun _ => u) =
            nabla (christoffelInChart Γ a) (fun y =>
              FurtherTheory.AtiyahClass.homFormInChart a (curvatureForm Γ n) y fun _ => u) z := by
  refine ⟨curvatureForm_zero Γ, ?_, fun n => ⟨isSmoothHomForm_curvatureForm hΓ n,
    fun a z hz u => ?_⟩⟩
  · funext x
    refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
    rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
    exact (homDolbeault_curvatureForm hΓ 0 x (v 0) (v 1)).trans
      (dbarCurvature_zero hΓ (mem_extChartAt_target x) _ _)
  · have e : (fun y => FurtherTheory.AtiyahClass.homFormInChart a (curvatureForm Γ n) y fun _ => u)
        =ᶠ[𝓝 z] fun y => curvatureInChart Γ a n y u :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz)
        fun y hy => by
          show FurtherTheory.AtiyahClass.homFormInChart a (curvatureForm Γ n) y (fun _ => u) = _
          rw [homFormInChart_curvatureForm hΓ n hy]
          rfl
    rw [homFormInChart_curvatureForm hΓ _ hz, nabla, e.dholAt_eq]
    have e0 := e.self_of_nhds
    simp only at e0
    rw [e0]
    exact curvatureInChart_succ_apply hΓ hz n u

/-- Without torsion and with `[∇, ∇] = 0` every `R_n` takes values in `Hom (S^n T, T)`. -/
theorem higherCurvature_symmetric (hΓ : IsConnectionOneZero Γ) (ht : IsTorsionFree Γ)
    (hf : IsFlatTwoZero Γ) (n : ℕ) (x : X) (u : Fin 1 → E) (p : Equiv.Perm (Fin (n + 2)))
    (v : Fin (n + 2) → E) :
    (show E [⋀^Fin 1]→L[ℝ] HomTensor E (n + 2) from curvatureForm Γ n x) u (v ∘ p) =
      (show E [⋀^Fin 1]→L[ℝ] HomTensor E (n + 2) from curvatureForm Γ n x) u v :=
  isSymmetric_curvatureForm hΓ ht hf n x u p v

/-- `∂̄R_{n+1} = ∇(∂̄R_n) + R_* R_n`. -/
theorem dbar_higherCurvature (hΓ : IsConnectionOneZero Γ) (n : ℕ) :
    (∀ x (u v : E),
      (show E [⋀^Fin 2]→L[ℝ] HomTensor E (n + 2) from homDolbeault (curvatureForm Γ n) x) ![u, v] =
        dbarCurvature Γ x n u v (extChartAt 𝓘(ℂ, E) x x)) ∧
      ∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u v,
        dbarCurvature Γ a (n + 1) u v z =
          nabla (christoffelInChart Γ a) (dbarCurvature Γ a n u v) z +
            (curvatureAct Γ a z u (curvatureInChart Γ a n z v) -
              curvatureAct Γ a z v (curvatureInChart Γ a n z u)) :=
  ⟨homDolbeault_curvatureForm hΓ n, fun _ _ hz => dbarCurvature_succ hΓ hz n⟩

/-- For a connection without torsion `∂̄R_3` is the sum over the three shuffles of `R (1 ⊗ R)`,
antisymmetrised in the arguments of the form: `R_3` cobounds the Jacobi identity of the curvature. -/
theorem dbar_thirdCurvature (hΓ : IsConnectionOneZero Γ) (ht : IsTorsionFree Γ) (x : X)
    (u v p q s : E) :
    (show E [⋀^Fin 2]→L[ℝ] HomTensor E 3 from homDolbeault (curvatureForm Γ 1) x) ![u, v] ![p, q, s] =
      atiyahForm Γ x (fun _ => u) p (atiyahForm Γ x (fun _ => v) q s) +
        atiyahForm Γ x (fun _ => u) q (atiyahForm Γ x (fun _ => v) p s) +
        atiyahForm Γ x (fun _ => u) s (atiyahForm Γ x (fun _ => v) p q) -
      (atiyahForm Γ x (fun _ => v) p (atiyahForm Γ x (fun _ => u) q s) +
        atiyahForm Γ x (fun _ => v) q (atiyahForm Γ x (fun _ => u) p s) +
        atiyahForm Γ x (fun _ => v) s (atiyahForm Γ x (fun _ => u) p q)) := by
  have hz := mem_extChartAt_target (I := 𝓘(ℂ, E)) x
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds hz
  rw [homDolbeault_curvatureForm hΓ, dbarCurvature_succ hΓ hz 0, nabla,
    Filter.EventuallyEq.dholAt_eq (g := fun _ => (0 : HomTensor E 2))
      (Filter.eventually_of_mem hn fun y hy => dbarCurvature_zero hΓ hy u v),
    dbarCurvature_zero hΓ hz, map_zero, add_zero, dholAt_const, map_zero, zero_add]
  have hR : ∀ (u : E) (w : Fin 2 → E),
      curvatureInChart Γ x 0 (extChartAt 𝓘(ℂ, E) x x) u w =
        atiyahForm Γ x (fun _ => u) (w 0) (w 1) := fun u w => curvatureForm_zero Γ x u w
  have hd : ∀ u a b : E, dbarAt (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, E) x x) u a b =
      atiyahForm Γ x (fun _ => u) a b := fun u a b => hR u ![a, b]
  have hsym : ∀ u a b : E,
      atiyahForm Γ x (fun _ => u) a b = atiyahForm Γ x (fun _ => u) b a := fun u a b => by
    have h := isSymmetric_curvatureInChart_zero hΓ ht hz u (Equiv.swap 0 1) ![a, b]
    rw [hR, hR] at h
    simpa using h.symm
  have key : ∀ u v : E, curvatureAct Γ x (extChartAt 𝓘(ℂ, E) x x) u
      (curvatureInChart Γ x 0 (extChartAt 𝓘(ℂ, E) x x) v) ![p, q, s] =
        atiyahForm Γ x (fun _ => u) p (atiyahForm Γ x (fun _ => v) q s) -
          (atiyahForm Γ x (fun _ => v) (atiyahForm Γ x (fun _ => u) p q) s +
            atiyahForm Γ x (fun _ => v) q (atiyahForm Γ x (fun _ => u) p s)) := fun u v => by
    show uncurryCLM E 2 (symbolAct E 2 (dbarAt (christoffelInChart Γ x) _ u) _) ![p, q, s] = _
    rw [uncurryCLM_apply, symbolAct_apply, actHom_apply, Fin.sum_univ_two,
      show Fin.tail ![p, q, s] = ![q, s] from rfl]
    simp only [hR, hd]
    simp
  rw [sub_apply, key, key, hsym u (atiyahForm Γ x (fun _ => v) p q) s,
    hsym v (atiyahForm Γ x (fun _ => u) p q) s]
  abel

/-- On `ℂ^m` a form with values in `Hom (T^{⊗r}, T)` is smooth exactly when its contraction with
every constant covector is a smooth tensor valued form. -/
theorem isSmoothHomForm_self_iff_contract {m q r : ℕ}
    (Φ : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin q]→L[ℝ] HomTensor (Fin m → ℂ) r) :
    IsSmoothHomForm (X := Fin m → ℂ) Φ ↔
      ∀ ξ : (Fin m → ℂ) →L[ℂ] ℂ, IsSmoothTensorForm (X := Fin m → ℂ) (contractForm (fun _ => ξ) Φ) := by
  have hΦ : ∀ a, FurtherTheory.AtiyahClass.homFormInChart (X := Fin m → ℂ) a Φ = Φ := fun a => by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
    rw [homFormInChart_apply Φ (by simp [chartAt_self_eq])]
    simp [chartChangeDeriv, chartAt_self_eq]
  constructor
  · intro h ξ
    refine isSmoothTensorForm_contractForm (fun a => ?_) h
    rw [show covectorInChart (X := Fin m → ℂ) a (fun _ => ξ) = fun _ => ξ from funext fun z =>
      ContinuousLinearMap.ext fun v => by
        simp [covectorInChart, chartChangeDeriv]]
    exact contDiffOn_const
  · intro h
    refine ⟨fun x v j => ContinuousMultilinearMap.ext fun w => funext fun i => ?_, fun a => ?_⟩
    · exact DFunLike.congr_fun ((h (ContinuousLinearMap.proj i)).1 x v j) w
    · rw [hΦ a]
      let K : Fin m → ((Fin m → ℂ) [⋀^Fin q]→L[ℝ] CovariantTensor (Fin m → ℂ) r) →L[ℝ]
          (Fin m → ℂ) [⋀^Fin q]→L[ℝ] HomTensor (Fin m → ℂ) r := fun i =>
        ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (Fin m → ℂ)
          (CovariantTensor (Fin m → ℂ) r) (HomTensor (Fin m → ℂ) r) (Fin q)
          ((ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin r => Fin m → ℂ) ℂ
            (Fin m → ℂ) ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1))).restrictScalars ℝ)
      have e : Φ = fun z => ∑ i, K i (contractForm (X := Fin m → ℂ)
          (fun _ => ContinuousLinearMap.proj i) Φ z) := funext fun z => by
        refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
        rw [ContinuousAlternatingMap.sum_apply, sum_apply]
        exact pi_eq_sum_univ' (Φ z v w)
      rw [e]
      refine ContDiffOn.sum fun i _ => (K i).contDiff.comp_contDiffOn ?_
      exact ((isSmoothTensorForm_self_iff _).1 (h (ContinuousLinearMap.proj i))).2.contDiffOn

end HigherDerivatives

section Plane

open FurtherTheory.AtiyahClass

/-- The plane. -/
abbrev C2 : Type := Fin 2 → ℂ

/-- A vector `k` as the symbols `(a, b) ↦ a₀ b₀ k`. -/
def planeSymbol : C2 →L[ℂ] C2 →L[ℂ] C2 →L[ℂ] C2 :=
  (ContinuousLinearMap.smulRightL ℂ C2 (C2 →L[ℂ] C2) (ContinuousLinearMap.proj 0)).comp
    (ContinuousLinearMap.smulRightL ℂ C2 C2 (ContinuousLinearMap.proj 0))

/-- The connection of the plane with `∇_a b = db (a) + a₀ b₀ z̄`. -/
def planeConnection (z : C2) : C2 →L[ℂ] C2 →L[ℂ] C2 := planeSymbol fun i => conj (z i)

/-- The symbols of the plane. -/
theorem planeSymbol_apply (k a b : C2) : planeSymbol k a b = a 0 • b 0 • k := rfl

/-- The symbols are linear over `ℝ` in the point. -/
theorem hasFDerivAt_planeConnection (z : C2) :
    HasFDerivAt planeConnection ((planeSymbol.restrictScalars ℝ).comp
      (ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj i))) z :=
  ((planeSymbol.restrictScalars ℝ).comp (ContinuousLinearMap.pi fun i =>
    Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))).hasFDerivAt

/-- The connection of the plane is one of type `(1, 0)`, without torsion and with `[∇, ∇] = 0`. -/
theorem planeConnection_properties :
    IsConnectionOneZero (X := C2) planeConnection ∧ IsTorsionFree (X := C2) planeConnection ∧
      IsFlatTwoZero (X := C2) planeConnection := by
  refine ⟨(isConnectionOneZero_self_iff _).2 ((planeSymbol.restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj i))).contDiff, fun a z _ u v => ?_, fun a z _ u v w => ?_⟩
  · rw [christoffelInChart_self]
    simp only [planeConnection, planeSymbol_apply, smul_smul, mul_comm]
  · rw [christoffelInChart_self]
    have h : dholAt planeConnection z = 0 := by
      ext1 p
      rw [dholAt_apply, (hasFDerivAt_planeConnection z).fderiv]
      ext a b i
      simp [planeSymbol_apply, smul_smul]
      ring_nf
      simp [Complex.I_sq]
    simp only [h, zero_apply, zero_add, planeConnection, planeSymbol_apply, Pi.smul_apply,
      smul_eq_mul, smul_smul]
    ring_nf

/-- The curvature of the plane is `u ↦ ((a, b) ↦ a₀ b₀ ū)`. -/
theorem atiyahForm_plane (z u a b : C2) :
    atiyahForm (X := C2) planeConnection z (fun _ => u) a b =
      a 0 • b 0 • fun i => conj (u i) := by
  rw [atiyahForm_self, (hasFDerivAt_planeConnection z).fderiv]
  funext i
  simp [planeSymbol_apply]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- On the plane `∂̄R_3` takes the value `(0, 3)`, so `R_3` is not closed; its component along the
second coordinate is a smooth form with values in `(T*)^{⊗3}` whose `∂̄` takes the value `3`. -/
theorem thirdCurvature_not_closed :
    (show C2 [⋀^Fin 2]→L[ℝ] HomTensor C2 3 from homDolbeault (curvatureForm (X := C2) planeConnection 1) 0)
        ![![0, 1], ![1, 0]] (fun _ => ![1, 0]) = ![0, 3] ∧
      homDolbeault (curvatureForm (X := C2) planeConnection 1) ≠ 0 ∧
      ∃ h : IsSmoothTensorForm (X := C2) (contractForm (fun _ => ContinuousLinearMap.proj 1)
          (curvatureForm (X := C2) planeConnection 1)),
        (show C2 [⋀^Fin 2]→L[ℝ] CovariantTensor C2 3 from tensorDolbeault (X := C2) _ h 0)
          ![![0, 1], ![1, 0]] (fun _ => ![1, 0]) = 3 := by
  obtain ⟨hc, ht, -⟩ := planeConnection_properties
  have hv : (show C2 [⋀^Fin 2]→L[ℝ] HomTensor C2 3 from
      homDolbeault (curvatureForm (X := C2) planeConnection 1) 0)
        ![![0, 1], ![1, 0]] (fun _ => ![1, 0]) = ![0, 3] := by
    rw [show (fun _ : Fin 3 => (![1, 0] : C2)) = ![![1, 0], ![1, 0], ![1, 0]] from
        funext fun i => by fin_cases i <;> rfl,
      dbar_thirdCurvature hc ht]
    simp only [atiyahForm_plane]
    funext i
    fin_cases i <;> (simp; try norm_num)
  have hξ : ∀ a, covectorInChart (X := C2) a (fun _ => ContinuousLinearMap.proj 1) =
      fun _ => (ContinuousLinearMap.proj 1 : C2 →L[ℂ] ℂ) := fun a => funext fun z =>
    ContinuousLinearMap.ext fun v => by
      simp [covectorInChart, chartChangeDeriv]
  have hR := isSmoothHomForm_curvatureForm hc 1
  have h := isSmoothTensorForm_contractForm (ξ := fun _ : C2 => ContinuousLinearMap.proj 1)
    (fun a => by rw [hξ a]; exact contDiffOn_const) hR
  refine ⟨hv, fun h0 => ?_, h, ?_⟩
  · rw [h0] at hv
    have h3 : (0 : C2) = ![0, 3] := hv
    simpa using congrFun h3 1
  · rw [tensorDolbeault_contractForm (fun a => by rw [hξ a]; exact differentiableOn_const _) hR]
    exact congrFun hv 1

end Plane

section VectorValued

open RozanskyWitten

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- A one-form with values in `Hom (T ⊗ T, T)` read in the chart at `a`: the arguments of the form
and of the values go to the chart of the point, the vector comes back. -/
def homFormInChart (R : X → Coord m →L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m)) (a : X)
    (z : Coord m) : Coord m →L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) :=
  let x := (extChartAt 𝓘(ℂ, Coord m) a).symm z
  let J : Coord m →L[ℂ] Coord m := chartChangeDeriv a x z
  ((((ContinuousLinearMap.compL ℂ (Coord m) (Coord m →L[ℂ] Coord m) (Coord m →L[ℂ] Coord m))
    (((ContinuousLinearMap.compL ℂ (Coord m) (Coord m) (Coord m)).flip J).comp
      (ContinuousLinearMap.compL ℂ (Coord m) (Coord m) (Coord m)
        (chartChangeDeriv x a (chartChange a x z))))).comp
    ((ContinuousLinearMap.compL ℂ (Coord m) (Coord m) (Coord m →L[ℂ] Coord m)).flip J)).restrictScalars
      ℝ).comp ((R x).comp (J.restrictScalars ℝ))

/-- The values of a one-form with values in `Hom (T ⊗ T, T)` in a chart. -/
theorem homFormInChart_apply (R : X → Coord m →L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m))
    (a : X) (z u v w : Coord m) :
    homFormInChart R a z u v w =
      chartChangeDeriv ((extChartAt 𝓘(ℂ, Coord m) a).symm z) a
          (chartChange a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z)
        (R ((extChartAt 𝓘(ℂ, Coord m) a).symm z)
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z u)
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z v)
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z w)) := rfl

/-- Lowering the vector index with a nondegenerate holomorphic two-form identifies the smooth forms
of type `(0, 1)` with values in `Hom (T ⊗ T, T)` with those with values in `(T*)^{⊗3}`. -/
theorem isSmoothTensorForm_lowered_iff (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (R : X → Coord m →L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m)) :
    IsSmoothTensorForm (oneTensorForm fun x =>
        ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp (R x)) ↔
      (∀ x u, R x (I • u) = -(I • R x u)) ∧
        ∀ a : X, ContDiffOn ℝ ∞ (homFormInChart R a) (extChartAt 𝓘(ℂ, Coord m) a).target := by
  set φ := fun x =>
    ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp (R x) with hφ
  have key : ∀ (a : X), ∀ z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target, ∀ u,
      slotFormInChart a φ z u = lowerIndex (twoFormInChart a σ z) (homFormInChart R a z u) := by
    intro a z hz u
    refine ContinuousMultilinearMap.ext fun t => ?_
    rw [slotFormInChart_apply, lowerIndex_apply, twoFormInChart_apply, homFormInChart_apply]
    show (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ _) ![_, _] = _
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact (chartDeriv_inv' (mem_chartOverlap_self hz) _).symm
  constructor
  · intro h
    have hI : ∀ x u, R x (I • u) = -(I • R x u) := fun x u => by
      have hinj := isUnit_det_twoFormInChart hσ (mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x)
      rw [twoFormInChart_center] at hinj
      refine lowerIndex_injective hinj ?_
      have := h.1 x (fun _ => u) 0
      refine Eq.trans ?_ (this.trans ?_)
      · show _ = φ x (Function.update (fun _ : Fin 1 => u) 0 (I • u) 0)
        rw [Function.update_self]
        rfl
      · rw [map_neg, map_smul]
        rfl
    refine ⟨hI, fun a => contDiffOn_clm_apply.2 fun u => ?_⟩
    intro z hz
    have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) a).mem_nhds hz
    have hs : ContDiffAt ℝ ∞ (fun y => slotFormInChart a φ y u) z := by
      have h1 : ContDiffAt ℝ ∞ (tensorFormInChart a (oneTensorForm φ)) z :=
        (h.2 a).contDiffAt hn
      refine (((ContinuousAlternatingMap.apply ℝ (Coord m) (CovariantTensor (Coord m) 3)
        (fun _ : Fin 1 => u)).contDiff.contDiffAt).comp z h1).congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy
      show _ = tensorFormInChart a (oneTensorForm φ) y fun _ => u
      rw [tensorFormInChart_oneTensorForm φ hy]
      rfl
    refine (((contDiffAt_raiseIndex (((contDiffAt_bivectorInChart hσ hz).restrict_scalars
      ℝ).of_le le_top) hs)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hn] with y hy
    have hu := isUnit_det_twoFormInChart hσ hy
    refine lowerIndex_injective hu ?_
    rw [← key a y hy u]
    exact (lowerIndex_raiseIndex hu _).symm
  · rintro ⟨hI, hs⟩
    refine isSmoothTensorForm_oneTensorForm (fun x u => ?_) fun a => ?_
    · show lowerIndex _ (R x (I • u)) = -(I • lowerIndex _ (R x u))
      rw [hI, map_neg, map_smul]
    · refine contDiffOn_clm_apply.2 fun u => ContDiffOn.congr (fun z hz => ?_)
        fun z hz => key a z hz u
      have h1 : ContDiffAt ℝ ∞ (fun y => twoFormInChart a σ y) z :=
        ((contDiffAt_twoFormInChart hσ hz).restrict_scalars ℝ).of_le le_top
      have h2 : ContDiffAt ℝ ∞ (fun y => homFormInChart R a y u) z :=
        ((hs a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)).clm_apply contDiffAt_const
      exact ((lowerIndexHom.bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.contDiffAt.comp
        z (h1.prodMk h2)).contDiffWithinAt

variable {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- The (1,1)-part of the curvature as a map linear over `ℝ` in the antiholomorphic direction. -/
def curvatureMap (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (x : X) :
    Coord m →L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord m) (Coord m →L[ℂ] Coord m →L[ℂ] Coord m)
    (0 : Fin 1)).symm
    (show Coord m [⋀^Fin 1]→L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) from atiyahForm Γ x)

/-- The values of the curvature as a map. -/
theorem curvatureMap_apply (x : X) (u : Coord m) :
    curvatureMap Γ x u = atiyahForm Γ x (fun _ => u) := rfl

/-- The values, each in the chart at its point, are those of a tensor: carried to any chart they
are `∂̄` of the symbols of that chart. -/
theorem atiyahForm_tensorial (hΓ : IsConnectionOneZero Γ) (a : X) {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    homFormInChart (curvatureMap Γ) a z = dbarAt (christoffelInChart Γ a) z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext fun w => ?_
  rw [homFormInChart_apply, curvatureMap_apply, atiyahForm_apply,
    dbarAt_christoffel_eq_chartChange hΓ (mem_chartOverlap_self hz)]
  rfl

/-- So `R` is a smooth form of type `(0, 1)` with values in `Hom (T ⊗ T, T)` with `∂̄R = 0` in
every chart. -/
theorem atiyahForm_closed_inChart (hΓ : IsConnectionOneZero Γ) :
    (∀ x u, curvatureMap Γ x (I • u) = -(I • curvatureMap Γ x u)) ∧
    ∀ a : X, ContDiffOn ℝ ∞ (homFormInChart (curvatureMap Γ) a)
        (extChartAt 𝓘(ℂ, Coord m) a).target ∧
      ∀ z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target,
        antilinearPart (_root_.extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ
          (Coord m) (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (0 : Fin 1)
          (homFormInChart (curvatureMap Γ) a y)) z) = 0 := by
  refine ⟨fun x u => ?_, fun a => ⟨?_, fun z hz => ?_⟩⟩
  · rw [curvatureMap_apply, curvatureMap_apply, atiyahForm_apply, atiyahForm_apply]
    exact conjLinearPart_I_smul _ u
  · exact (contDiffOn_dbarAt (isOpen_extChartAt_target a) (hΓ a)).congr
      fun z hz => atiyahForm_tensorial hΓ a hz
  · refine Eq.trans (congrArg antilinearPart (Filter.EventuallyEq.extDeriv_eq ?_))
      (atiyahForm_closed hΓ a hz)
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz] with y hy
    rw [atiyahForm_tensorial hΓ a hy, antilinearPart_ofSubsingleton]
    rfl

set_option maxHeartbeats 1000000 in
/-- Lowering the vector index with `σ` commutes with `∂̄`: in every chart `∂̄` of the lowered form
is the lowered `(0, 2)` part of the derivative of the form with values in `Hom (T ⊗ T, T)`. -/
theorem tensorDolbeault_lowered (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (R : X → Coord m →L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m))
    (h : IsSmoothTensorForm (oneTensorForm fun x =>
      ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp (R x)))
    (a : X) {z : Coord m} (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    tensorFormInChart a (tensorDolbeault (oneTensorForm fun x =>
        ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp (R x)) h) z =
      ((lowerIndex (twoFormInChart a σ z)).restrictScalars ℝ).compContinuousAlternatingMap
        (antilinearPart (_root_.extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ
          (Coord m) (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (0 : Fin 1) (homFormInChart R a y))
          z)) := by
  obtain ⟨hI, hs⟩ := (isSmoothTensorForm_lowered_iff hσ R).1 h
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) a).mem_nhds hz
  set P := fun y => ContinuousAlternatingMap.ofSubsingleton ℝ
    (Coord m) (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (0 : Fin 1) (homFormInChart R a y) with hP
  have e : tensorFormInChart a (oneTensorForm fun x =>
      ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp (R x)) =ᶠ[𝓝 z]
      fun y => ((lowerIndexHom (twoFormInChart a σ y)).restrictScalars
        ℝ).compContinuousAlternatingMap (P y) := by
    filter_upwards [hn] with y hy
    rw [tensorFormInChart_oneTensorForm _ hy]
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun t => ?_
    show slotFormInChart a _ y (v 0) t = lowerIndex (twoFormInChart a σ y) (homFormInChart R a y (v 0)) t
    rw [slotFormInChart_apply, lowerIndex_apply, twoFormInChart_apply, homFormInChart_apply]
    show (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ _) ![_, _] = _
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact (chartDeriv_inv' (mem_chartOverlap_self hy) _).symm
  rw [tensorFormInChart_tensorDolbeault h hz, e.extDeriv_eq]
  have hS : DifferentiableAt ℂ (fun y => lowerIndexHom (twoFormInChart a σ y)) z :=
    lowerIndexHom.differentiableAt.comp z
      ((contDiffAt_twoFormInChart hσ hz).differentiableAt (by simp))
  have h1 : ∀ᶠ y in 𝓝 z, IsAntilinearForm (P y) := by
    filter_upwards [hn] with y hy v j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => ?_
    show homFormInChart R a y (Function.update v 0 (I • v 0) 0) p q =
      -(I • homFormInChart R a y (v 0) p q)
    rw [Function.update_self, homFormInChart_apply, homFormInChart_apply, map_smul, hI]
    simp
  have h2 : DifferentiableAt ℝ P z := by
    have hh : DifferentiableAt ℝ (homFormInChart R a) z :=
      ((hs a).contDiffAt hn).differentiableAt (by simp)
    have hL := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord m)
      (F := Coord m →L[ℂ] Coord m →L[ℂ] Coord m)
      (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap.differentiableAt (x := homFormInChart R a z)
    exact DifferentiableAt.comp z hL hh
  have key := antilinearPart_extDeriv_clm hS h1 h2
  beta_reduce at key
  rw [lowerIndexHom_apply (twoFormInChart a σ z)] at key
  exact key

/-- `∂̄R = 0` for the curvature with its vector index lowered by `σ`. -/
theorem tensorDolbeault_atiyahForm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) :
    ∃ h, tensorDolbeault (oneTensorForm fun x =>
      ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp
        (curvatureMap Γ x)) h = 0 := by
  have e : (oneTensorForm fun x =>
      ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp
        (curvatureMap Γ x)) = thetaForm σ Γ := funext fun x =>
    ContinuousAlternatingMap.ext (M := Coord m) fun v => by
      show lowerIndex _ (atiyahForm Γ x fun _ => v 0) = lowerIndex _ (atiyahForm Γ x v)
      rw [show (fun _ => v 0) = v from funext fun i => congrArg v (Subsingleton.elim _ _)]
  rw [e]
  exact ⟨isSmoothTensorForm_thetaForm hσ hΓ, tensorDolbeault_thetaForm hσ hΓ⟩

end VectorValued

end

end Manifold.AtiyahClassSanity
