import Canon.Manifold.AlgebraConnection
import Canon.Manifold.DifferentialForm.Sanity
import Canon.Gauge.Connection
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Manifold.ConnectionHolonomy
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Quaternion

/-!
# Tests for connections with values in a topological algebra

Continuous differentiability by iterated Fréchet derivatives (`Manifold.ContDiffOnTVS`) is that of
Mathlib when the space of values is normed; the absolute value is continuous and not once
continuously differentiable; with values in a product of normed spaces it holds exactly when it
holds for the components.

For any topological algebra: a connection is determined by its form; zero, sums, real multiples,
products with a fixed element and images under continuous homomorphisms of algebras are
connections; the image of a smooth form with values in a normed space under a continuous linear
map to the algebra is a connection, so for smooth real one-forms `θ`, `η` and elements `a`, `b`
the form `θ ⊗ a + η ⊗ b` is a connection, and on any manifold `a df` is one.  After a continuous
linear map `L` to a normed space the form of a connection is a smooth form, and its curvature is
`d(L ∘ Ω) + L ∘ (Ω ∧ Ω)`.  Read in a chart, the form of a connection has a derivative in the
linear forms with values in the algebra, and on a normed space its coefficients `y ↦ Ω y w` are
differentiable functions with values in the algebra.  On the line every connection has curvature
zero.

For a Hausdorff topological algebra the curvature is
`(∂ᵤ Ω) v - (∂ᵥ Ω) u + Ω u * Ω v - Ω v * Ω u` for the derivative `∂Ω` of the connection read in
the chart.  The image `L ∘ η` of a smooth form `η` with values in a normed space under a
continuous linear map `L` to the algebra has the curvature `L ∘ dη + Ω ∧ Ω`.  So `θ ⊗ a + η ⊗ b`
has curvature `dθ ⊗ a + dη ⊗ b + (θ ∧ η) ⊗ (a b - b a)`, `a df` has curvature zero, on the plane
`a dx + b dy` has curvature `(a b - b a) dx ∧ dy`, which is zero when `a` and `b` commute, and
`x a dy` has curvature `a dx ∧ dy`.  For the real numbers with the indiscrete topology, which
are not Hausdorff, zero is a derivative of every function and the curvature of every connection
is zero.  For an element `a` of the algebra on which some continuous linear functional does not
vanish, `|t| dt · a` is not a connection on the line.

For a normed algebra: the connections are the smooth one-forms with values in the algebra, that
is, the connections of `Gauge.Connection` for the whole algebra as structure group; the curvature
is `dΩ + Ω ∧ Ω` with the exterior derivative and wedge product of forms with values in a normed
space, it is a smooth two-form, it is `Gauge.Connection.curvature`, and on a normed space it is
`∂ᵤ (Ω v) - ∂ᵥ (Ω u) + Ω u * Ω v - Ω v * Ω u`.  The forms `|t| dt` and `t |t| dt` on the line
are not connections.  With quaternion values, `i dx + j dy` has curvature `2 k dx ∧ dy` and is
not flat; with real values, `x dy` has curvature `dx ∧ dy`.

Complex algebras are real algebras, complex multiples of connections are connections, and `i dt`
is a connection with complex values.

When the algebra is a product of normed spaces as a topological vector space, as is the
completion of a graded algebra with homogeneous components of finite dimension, a form is a
connection exactly when its components are smooth, and in each factor the curvature is
`dΩᵢ + (Ω ∧ Ω)ᵢ`.  With values in the sequences of real numbers, the form on the line with
components `tⁿ dt` is a connection, and no connection has `|t| dt` as a component.
-/

namespace Manifold.AlgebraValuedConnectionSanity

open scoped Manifold ContDiff Quaternion

noncomputable section

universe u v w

/-! ### Continuous differentiability with values in a topological vector space -/

section ContDiffOnTVS

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a normed space of values and a set with unique derivatives, for instance an open set or
the image of a chart of a manifold with corners, the continuous differentiability by iterated
Fréchet derivatives is that of Mathlib. -/
theorem contDiffOnTVS_iff_contDiffOn {V : Type (max u v)} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) (f : E → V) {s : Set E} (hs : UniqueDiffOn ℝ s) :
    ContDiffOnTVS.{u, v} n f s ↔ ContDiffOn ℝ n f s :=
  Manifold.contDiffOnTVS_iff_contDiffOn hs

/-- The absolute value on the line is continuous and not once continuously differentiable. -/
theorem contDiffOnTVS_abs_iff (n : ℕ) :
    ContDiffOnTVS.{0, 0} n (fun t : ℝ => |t|) Set.univ ↔ n = 0 := by
  rw [contDiffOnTVS_iff_contDiffOn n _ uniqueDiffOn_univ, contDiffOn_univ]
  constructor
  · intro h
    by_contra hn
    exact not_differentiableAt_abs_zero
      (h.differentiable (by exact_mod_cast hn)).differentiableAt
  · rintro rfl
    exact contDiff_zero.2 continuous_abs

/-- A function with values in a product of normed spaces, which is not normed when there are
infinitely many factors, is `n` times continuously differentiable exactly when its components
are. -/
theorem contDiffOnTVS_pi_iff {ι : Type w} {B : ι → Type (max u v)}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)] (n : ℕ) (f : E → ∀ i, B i)
    (s : Set E) :
    ContDiffOnTVS.{u, max v w} n f s ↔ ∀ i, ContDiffOnTVS.{u, v} n (fun x => f x i) s :=
  ⟨fun h i => h.continuousLinearMap_comp (ContinuousLinearMap.proj i), contDiffOnTVS_pi⟩

end ContDiffOnTVS

/-! ### Connections with values in a topological algebra -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type u} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousSMul ℝ A]

/-- A connection is determined by its form. -/
theorem connection_ext (Ω Ω' : AlgebraValuedConnection I X A) (h : ∀ x : X, Ω x = Ω' x) :
    Ω = Ω' := by
  cases Ω
  cases Ω'
  congr
  exact funext h

omit [IsManifold I ∞ X] in
/-- For values in a normed space, a one-form read in a chart is the form read in the chart by
`Manifold.formInChartB`. -/
theorem oneFormInChart_eq_formInChartB [IsManifold I ∞ X] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) (x₀ : X) :
    oneFormInChart I η x₀ = formInChartB I x₀ η :=
  rfl

/-- The zero form is a connection. -/
theorem exists_connection_zero :
    ∃ Ω : AlgebraValuedConnection I X A, ∀ x : X, Ω x = 0 :=
  ⟨⟨0, contDiffOnTVS_oneFormInChart_zero⟩, fun _ => rfl⟩

/-- The sum of two connections is a connection. -/
theorem exists_connection_add (Ω Ω' : AlgebraValuedConnection I X A) :
    ∃ Ω'' : AlgebraValuedConnection I X A, ∀ x : X, Ω'' x = Ω x + Ω' x :=
  ⟨⟨fun x => Ω x + Ω' x, contDiffOnTVS_oneFormInChart_add Ω.smooth' Ω'.smooth'⟩, fun _ => rfl⟩

/-- A real multiple of a connection is a connection. -/
theorem exists_connection_smul (c : ℝ) (Ω : AlgebraValuedConnection I X A) :
    ∃ Ω' : AlgebraValuedConnection I X A, ∀ x : X, Ω' x = c • Ω x :=
  ⟨⟨fun x => c • Ω x, contDiffOnTVS_oneFormInChart_smul Ω.smooth' c⟩, fun _ => rfl⟩

/-- The image of a connection under a continuous homomorphism of topological algebras is a
connection. -/
theorem exists_connection_map {B : Type v} [Ring B] [Algebra ℝ B] [TopologicalSpace B]
    [IsTopologicalRing B] [ContinuousSMul ℝ B] (f : A →A[ℝ] B)
    (Ω : AlgebraValuedConnection I X A) :
    ∃ Ω' : AlgebraValuedConnection I X B,
      ∀ (x : X) (v : Fin 1 → TangentSpace I x), Ω' x v = f (Ω x v) :=
  ⟨⟨fun x => f.toContinuousLinearMap.compContinuousAlternatingMap (Ω x),
    contDiffOnTVS_oneFormInChart_comp Ω.smooth' _⟩, fun _ _ => rfl⟩

/-- The product of a fixed element of the algebra and a connection is a connection. -/
theorem exists_connection_mul_left (a : A) (Ω : AlgebraValuedConnection I X A) :
    ∃ Ω' : AlgebraValuedConnection I X A,
      ∀ (x : X) (v : Fin 1 → TangentSpace I x), Ω' x v = a * Ω x v :=
  ⟨⟨fun x => (⟨LinearMap.mulLeft ℝ a, continuous_const.mul continuous_id⟩ :
      A →L[ℝ] A).compContinuousAlternatingMap (Ω x),
    contDiffOnTVS_oneFormInChart_comp Ω.smooth' _⟩, fun _ _ => rfl⟩

/-- The image of a smooth one-form with values in a normed space under a continuous linear map
to the algebra is a connection, whatever the topological algebra. -/
theorem exists_connection_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V} (hη : IsSmoothForm I η) (L : V →L[ℝ] A) :
    ∃ Ω : AlgebraValuedConnection I X A, ∀ x : X, Ω x = L.compContinuousAlternatingMap (η x) :=
  ⟨⟨fun x => L.compContinuousAlternatingMap (η x), contDiffOnTVS_oneFormInChart_comp
    ((contDiffOnTVS_oneFormInChart_iff_isSmoothForm η).2 hη) L⟩, fun _ => rfl⟩

/-- For a smooth one-form `θ` with real values and an element `a` of the algebra, `θ ⊗ a` is a
connection, whatever the topological algebra. -/
theorem exists_connection_smulRight {θ : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : IsSmoothForm I θ) (a : A) :
    ∃ Ω : AlgebraValuedConnection I X A,
      ∀ (x : X) (v : Fin 1 → TangentSpace I x), Ω x v = θ x v • a := by
  obtain ⟨Ω, hΩ⟩ := exists_connection_comp hθ (ContinuousLinearMap.toSpanSingleton ℝ a)
  exact ⟨Ω, fun x v => by simp [hΩ]⟩

/-- After every continuous linear map from the algebra to a normed space, the form of a
connection is a smooth form with values in that space. -/
theorem isSmoothForm_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : AlgebraValuedConnection I X A) (L : A →L[ℝ] V) :
    IsSmoothForm I fun x => L.compContinuousAlternatingMap (Ω x) :=
  (contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).1
    (contDiffOnTVS_oneFormInChart_comp Ω.smooth' L)

/-- The form of a connection, read in the chart at a point, has a derivative in the space of
linear forms with values in the algebra, at the coordinates of the point. -/
theorem differentiableWithinAt_oneFormInChart (Ω : AlgebraValuedConnection I X A) (x : X) :
    DifferentiableWithinAt ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x) :=
  Ω.differentiableWithinAt_oneFormInChart x

omit [IsManifold I ∞ X] [IsTopologicalRing A] [ContinuousSMul ℝ A] in
/-- An alternating map in two variables is determined by its values on pairs. -/
theorem ext_pair {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    {W W' : E' [⋀^Fin 2]→L[ℝ] A} (h : ∀ u v : E', W ![u, v] = W' ![u, v]) : W = W' := by
  refine ContinuousAlternatingMap.ext fun w : Fin 2 → E' => ?_
  have hw : w = ![w 0, w 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  exact h (w 0) (w 1)

/-- The curvature of a connection with values in a Hausdorff topological algebra: if `D` is the
derivative, at the coordinates of the point, of the connection read in the chart at the point,
then `F (u, v) = D u v - D v u + Ω u * Ω v - Ω v * Ω u`. -/
theorem curvature_apply_of_hasFDerivWithinAt [T2Space A] (Ω : AlgebraValuedConnection I X A)
    (x : X) {D : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] A}
    (hD : HasFDerivWithinAt (oneFormInChart I Ω.toFun x) D (Set.range I) (extChartAt I x x))
    (u v : TangentSpace I x) :
    Ω.curvature x ![u, v] =
      D u ![v] - D v ![u] + (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) := by
  have huniq : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) := by
    rw [extChartAt_coe]
    exact ModelWithCorners.uniqueDiffWithinAt_image I
  rw [Ω.curvature_apply_fderivWithin x u v, hD.fderivWithin huniq]

/-- In an algebra that is not Hausdorff the form of a connection has several derivatives, and the
definition takes one of them.  The choice cannot be seen: for any derivative `D` of the form read
in the chart, `D u v - D v u + Ω u * Ω v - Ω v * Ω u` and the curvature on `u`, `v` lie in the same
open sets of the algebra. -/
theorem curvature_inseparable_of_hasFDerivWithinAt (Ω : AlgebraValuedConnection I X A)
    (x : X) {D : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] A}
    (hD : HasFDerivWithinAt (oneFormInChart I Ω.toFun x) D (Set.range I) (extChartAt I x x))
    (u v : TangentSpace I x) :
    Inseparable (Ω.curvature x ![u, v])
      (D u ![v] - D v ![u] + (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u])) := by
  have huniq : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) := by
    rw [extChartAt_coe]
    exact ModelWithCorners.uniqueDiffWithinAt_image I
  have h0 := (Ω.differentiableWithinAt_oneFormInChart x).hasFDerivWithinAt
  have key : ∀ w w' : E, Inseparable
      (fderivWithin ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x) w ![w'])
      (D w ![w']) := fun w w' =>
    Inseparable.map (inseparable_apply_of_hasFDerivWithinAt huniq h0 hD w)
      (f := fun a : E [⋀^Fin 1]→L[ℝ] A => a ![w']) (by fun_prop)
  rw [Ω.curvature_apply_fderivWithin x u v, sub_eq_add_neg, sub_eq_add_neg (D u ![v])]
  exact (Inseparable.add (key u v) (Inseparable.neg (key v u))).add (Inseparable.refl _)

/-- After a continuous linear map `L` from the algebra to a normed space, the curvature of a
connection is `d(L ∘ Ω) + L ∘ (Ω ∧ Ω)`, with the exterior derivative of forms with values in a
normed space, whatever the topological algebra. -/
theorem map_curvature_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : A →L[ℝ] V)
    (Ω : AlgebraValuedConnection I X A) (x : X) (u v : TangentSpace I x) :
    L (Ω.curvature x ![u, v]) =
      extDeriv I (fun y => L.compContinuousAlternatingMap (Ω y)) x ![u, v] +
        L (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) := by
  have huniq : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) := by
    rw [extChartAt_coe]
    exact ModelWithCorners.uniqueDiffWithinAt_image I
  have hL : HasFDerivWithinAt (formInChartB I x fun y => L.compContinuousAlternatingMap (Ω y))
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E A V (Fin 1) L).comp
        (fderivWithin ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x)))
      (Set.range I) (extChartAt I x x) :=
    hasFDerivWithinAt_continuousLinearMap_comp
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E A V (Fin 1) L)
      (Ω.differentiableWithinAt_oneFormInChart x).hasFDerivWithinAt
  rw [Ω.curvature_apply_fderivWithin x u v, map_add, map_sub,
    extDeriv_apply_eq_fderivWithin (isSmoothForm_comp Ω L) x u v, hL.fderivWithin huniq]
  rfl

/-- The curvature of the image `L ∘ η` of a smooth one-form `η` with values in a normed space
under a continuous linear map `L` to a Hausdorff topological algebra is `L ∘ dη + Ω ∧ Ω`. -/
theorem curvature_apply_of_eq_comp [T2Space A] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V} (hη : IsSmoothForm I η)
    (L : V →L[ℝ] A) (Ω : AlgebraValuedConnection I X A)
    (hΩ : ∀ x : X, Ω x = L.compContinuousAlternatingMap (η x)) (x : X)
    (u v : TangentSpace I x) :
    Ω.curvature x ![u, v] =
      L (extDeriv I η x ![u, v]) + (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) := by
  have hΩ' : Ω.toFun = fun y => L.compContinuousAlternatingMap (η y) := funext hΩ
  have hD : HasFDerivWithinAt (oneFormInChart I Ω.toFun x)
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V A (Fin 1) L).comp
        (fderivWithin ℝ (formInChartB I x η) (Set.range I) (extChartAt I x x)))
      (Set.range I) (extChartAt I x x) := by
    rw [hΩ']
    exact hasFDerivWithinAt_continuousLinearMap_comp
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V A (Fin 1) L)
      (hη.differentiableWithinAt x).hasFDerivWithinAt
  rw [curvature_apply_of_hasFDerivWithinAt Ω x hD u v, extDeriv_apply_eq_fderivWithin hη x u v,
    map_sub]
  rfl

/-- The curvature of `θ ⊗ a + η ⊗ b`, for smooth one-forms `θ`, `η` with real values and elements
`a`, `b` of a Hausdorff topological algebra, is `dθ ⊗ a + dη ⊗ b + (θ ∧ η) ⊗ (a b - b a)`. -/
theorem curvature_apply_of_apply_eq_smul_add_smul [T2Space A]
    {θ η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ)
    (hη : IsSmoothForm I η) (a b : A) (Ω : AlgebraValuedConnection I X A)
    (hΩ : ∀ (x : X) (v : Fin 1 → TangentSpace I x), Ω x v = θ x v • a + η x v • b)
    (x : X) (u v : TangentSpace I x) :
    Ω.curvature x ![u, v] =
      extDeriv I θ x ![u, v] • a + extDeriv I η x ![u, v] • b +
        (θ x ![u] * η x ![v] - θ x ![v] * η x ![u]) • (a * b - b * a) := by
  have hs1 : IsSmoothForm I (fun y : X =>
      (ContinuousLinearMap.inl ℝ ℝ ℝ).compContinuousAlternatingMap (θ y)) :=
    IsSmoothForm.clm_comp (L := fun _ : X => ContinuousLinearMap.inl ℝ ℝ ℝ) contMDiff_const hθ
  have hs2 : IsSmoothForm I (fun y : X =>
      (ContinuousLinearMap.inr ℝ ℝ ℝ).compContinuousAlternatingMap (η y)) :=
    IsSmoothForm.clm_comp (L := fun _ : X => ContinuousLinearMap.inr ℝ ℝ ℝ) contMDiff_const hη
  have hΩ' : ∀ y : X, Ω y =
      ((ContinuousLinearMap.toSpanSingleton ℝ a).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ b)).compContinuousAlternatingMap
        (((fun y : X => (ContinuousLinearMap.inl ℝ ℝ ℝ).compContinuousAlternatingMap (θ y)) +
          fun y : X => (ContinuousLinearMap.inr ℝ ℝ ℝ).compContinuousAlternatingMap (η y)) y) := by
    intro y
    ext w
    simp [hΩ]
  rw [curvature_apply_of_eq_comp (hs1.add hs2) _ Ω hΩ' x u v, extDeriv_add hs1 hs2, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, extDeriv_comp_continuousLinearMap _ hθ,
    extDeriv_comp_continuousLinearMap _ hη, hΩ, hΩ]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- On any manifold, for a smooth real function `f` and an element `a` of any topological
algebra, `a df` is a connection; its curvature is zero when the algebra is Hausdorff. -/
theorem exists_connection_mfderiv_smul {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : A) :
    ∃ Ω : AlgebraValuedConnection I X A,
      (∀ (x : X) (v : TangentSpace I x), Ω x ![v] = (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v) • a) ∧
        (T2Space A → Ω.curvature = 0) := by
  have h0 : IsSmoothForm I (fun y : X =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) :=
    (isSmoothForm_constOfIsEmpty_iff f).2 hf
  obtain ⟨Ω, hΩ⟩ := exists_connection_smulRight h0.extDeriv a
  have hΩ' : ∀ (x : X) (v : Fin 1 → TangentSpace I x),
      Ω x v = extDeriv I (fun y : X =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x v • a +
        (0 : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) x v • (0 : A) := fun x v => by
    rw [hΩ, smul_zero, add_zero]
  refine ⟨Ω, fun x v => ?_, fun _ => ?_⟩
  · rw [hΩ, extDeriv_constOfIsEmpty_apply f x ((hf x).mdifferentiableAt (by simp)) v]
  · funext x
    refine ext_pair fun u v => ?_
    rw [curvature_apply_of_apply_eq_smul_add_smul h0.extDeriv isSmoothForm_zero a 0 Ω hΩ' x u v,
      extDeriv_extDeriv h0]
    simp

/-- On a normed space, for one-forms `θ₁`, `θ₂` with affine real coefficients,
`θᵢ x v = Lᵢ v + Tᵢ x v`, and elements `a`, `b` of any topological algebra, `θ₁ ⊗ a + θ₂ ⊗ b` is
a connection, and its curvature is `dθ₁ ⊗ a + dθ₂ ⊗ b + (θ₁ ∧ θ₂) ⊗ (a b - b a)` when the algebra
is Hausdorff. -/
theorem exists_connection_affine {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L₁ L₂ : E' →L[ℝ] ℝ) (T₁ T₂ : E' →L[ℝ] E' →L[ℝ] ℝ) (a b : A) :
    ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, E') E' A,
      (∀ x v : E', Ω x ![v] = (L₁ v + T₁ x v) • a + (L₂ v + T₂ x v) • b) ∧
      (T2Space A → ∀ x u v : E',
        Ω.curvature x ![u, v] = (T₁ u v - T₁ v u) • a + (T₂ u v - T₂ v u) • b +
          ((L₁ u + T₁ x u) * (L₂ v + T₂ x v) - (L₁ v + T₁ x v) * (L₂ u + T₂ x u)) •
            (a * b - b * a)) := by
  let θ : (x : E') → TangentSpace 𝓘(ℝ, E') x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    ContinuousAlternatingMap.ofSubsingleton ℝ E' ℝ (0 : Fin 1) (L₁ + T₁ x)
  let η : (x : E') → TangentSpace 𝓘(ℝ, E') x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    ContinuousAlternatingMap.ofSubsingleton ℝ E' ℝ (0 : Fin 1) (L₂ + T₂ x)
  have hθ : IsSmoothForm 𝓘(ℝ, E') θ :=
    (isSmoothForm_self_iff _).2 (ContinuousAlternatingMap.contDiff_ofSubsingleton_add_apply L₁ T₁)
  have hη : IsSmoothForm 𝓘(ℝ, E') η :=
    (isSmoothForm_self_iff _).2 (ContinuousAlternatingMap.contDiff_ofSubsingleton_add_apply L₂ T₂)
  have hdθ : ∀ x u v : E', extDeriv 𝓘(ℝ, E') θ x ![u, v] = T₁ u v - T₁ v u :=
    extDeriv_apply_of_forall_apply_eq_add (η := θ) (fun _ _ => rfl)
  have hdη : ∀ x u v : E', extDeriv 𝓘(ℝ, E') η x ![u, v] = T₂ u v - T₂ v u :=
    extDeriv_apply_of_forall_apply_eq_add (η := η) (fun _ _ => rfl)
  obtain ⟨Ω₁, h₁⟩ := exists_connection_smulRight hθ a
  obtain ⟨Ω₂, h₂⟩ := exists_connection_smulRight hη b
  obtain ⟨Ω, hΩ⟩ := exists_connection_add Ω₁ Ω₂
  have hΩ' : ∀ (x : E') (v : Fin 1 → TangentSpace 𝓘(ℝ, E') x),
      Ω x v = θ x v • a + η x v • b := fun x v => by
    rw [hΩ, ContinuousAlternatingMap.add_apply, h₁, h₂]
  refine ⟨Ω, fun x v => hΩ' x ![v], fun _ x u v => ?_⟩
  refine (curvature_apply_of_apply_eq_smul_add_smul hθ hη a b Ω hΩ' x u v).trans ?_
  rw [hdθ, hdη]
  rfl

/-- On the plane, `a dx + b dy` is a connection for all elements `a`, `b` of any topological
algebra, and `(a b - b a) dx ∧ dy` is its curvature when the algebra is Hausdorff. -/
theorem exists_connection_plane_const (a b : A) :
    ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) A,
      (∀ p w : ℝ × ℝ, Ω p ![w] = w.1 • a + w.2 • b) ∧
        (T2Space A → ∀ p u v : ℝ × ℝ,
          Ω.curvature p ![u, v] = (u.1 * v.2 - v.1 * u.2) • (a * b - b * a)) := by
  obtain ⟨Ω, hΩ, hF⟩ := exists_connection_affine (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 0 a b
  refine ⟨Ω, fun p w => ?_, fun h p u v => ?_⟩
  · rw [hΩ]
    simp
  · rw [hF h]
    simp

/-- On the plane, `x a dy` is a connection for every element `a` of any topological algebra,
and `a dx ∧ dy` is its curvature when the algebra is Hausdorff. -/
theorem exists_connection_plane_fst_smul (a : A) :
    ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) A,
      (∀ p w : ℝ × ℝ, Ω p ![w] = (p.1 * w.2) • a) ∧
        (T2Space A → ∀ p u v : ℝ × ℝ,
          Ω.curvature p ![u, v] = (u.1 * v.2 - v.1 * u.2) • a) := by
  obtain ⟨Ω, hΩ, hF⟩ := exists_connection_affine (0 : ℝ × ℝ →L[ℝ] ℝ) 0
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 a (0 : A)
  refine ⟨Ω, fun p w => ?_, fun h p u v => ?_⟩
  · rw [hΩ]
    simp
  · rw [hF h]
    simp

/-- On the line every connection has curvature zero, whatever the topological algebra. -/
theorem curvature_line (Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ) ℝ A) : Ω.curvature = 0 := by
  funext t
  have hz : ∀ W : ℝ [⋀^Fin 2]→L[ℝ] A, W = 0 := fun W =>
    ContinuousAlternatingMap.ext fun w =>
      W.toAlternatingMap.map_linearDependent w fun hli => by
        have h := hli.fintype_card_le_finrank
        simp at h
  exact hz (show ℝ [⋀^Fin 2]→L[ℝ] A from Ω.curvature t)

/-- On a normed space, viewed as a manifold over itself, a connection read in a chart is the
connection itself, a map from the space to the linear forms with values in the algebra. -/
theorem oneFormInChart_self {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (Ω : AlgebraValuedConnection 𝓘(ℝ, E') E' A) (x : E') :
    oneFormInChart 𝓘(ℝ, E') Ω.toFun x = fun y : E' => Ω y := by
  funext y
  have hy : (extChartAt 𝓘(ℝ, E') x).symm y = y := by simp [chartAt_self_eq]
  simp only [oneFormInChart, tangentCoordChange_modelSpace_eq_id, hy]
  rfl

/-- On a normed space the curvature of a connection with values in a Hausdorff topological
algebra is given by the classical formula in coordinates,
`F (u, v) = (∂ᵤ Ω) v - (∂ᵥ Ω) u + Ω u * Ω v - Ω v * Ω u`, with `D` the derivative of the
connection as a map from the space to the linear forms with values in the algebra. -/
theorem curvature_apply_of_hasFDerivAt [T2Space A] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (Ω : AlgebraValuedConnection 𝓘(ℝ, E') E' A) (x : E')
    {D : E' →L[ℝ] E' [⋀^Fin 1]→L[ℝ] A}
    (hD : HasFDerivAt (fun y : E' => (show E' [⋀^Fin 1]→L[ℝ] A from Ω y)) D x) (u v : E') :
    Ω.curvature x ![u, v] =
      D u ![v] - D v ![u] + (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) := by
  refine curvature_apply_of_hasFDerivWithinAt Ω x ?_ u v
  rw [oneFormInChart_self]
  exact hD.hasFDerivWithinAt

/-- On a normed space the coefficients `y ↦ Ω y w` of a connection are differentiable functions
with values in the algebra itself, whatever the topological algebra. -/
theorem differentiableAt_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (Ω : AlgebraValuedConnection 𝓘(ℝ, E') E' A) (w x : E') :
    DifferentiableAt ℝ (fun y : E' => Ω y ![w]) x := by
  have h := (Ω.differentiableWithinAt_oneFormInChart x).hasFDerivWithinAt
  rw [oneFormInChart_self] at h
  simp only [modelWithCornersSelf_coe, Set.range_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq] at h
  exact (hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_continuousLinearMap_comp
    (ContinuousAlternatingMap.apply ℝ E' A ![w]) h)).differentiableAt

/-- On the plane, the curvature of `a dx + b dy` is zero when `a` and `b` commute, for a
Hausdorff topological algebra. -/
theorem curvature_eq_zero_of_commute [T2Space A] (a b : A) (hab : a * b = b * a)
    (Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) A)
    (hΩ : ∀ p w : ℝ × ℝ, Ω p ![w] = w.1 • a + w.2 • b) : Ω.curvature = 0 := by
  funext p
  refine ext_pair fun (u v : ℝ × ℝ) => ?_
  have hc : (fun y : ℝ × ℝ => (show (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] A from Ω y)) = fun _ => Ω 0 := by
    funext y
    refine ContinuousAlternatingMap.ext fun m => ?_
    have hm : m = ![m 0] := by
      funext j
      fin_cases j
      rfl
    rw [hm]
    exact (hΩ y (m 0)).trans (hΩ 0 (m 0)).symm
  have hD : HasFDerivAt (fun y : ℝ × ℝ => (show (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] A from Ω y))
      (0 : ℝ × ℝ →L[ℝ] (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] A) p := by
    rw [hc]
    exact hasFDerivAt_const _ _
  rw [curvature_apply_of_hasFDerivAt Ω p hD u v, hΩ, hΩ]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hab]
  simp
  module

omit [IsManifold I ∞ X] in
/-- For the indiscrete topology on the real numbers, every continuous linear map is a derivative
of every map to the linear forms with values in them. -/
theorem hasFDerivWithinAt_indiscreteReal {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E' → E [⋀^Fin 1]→L[ℝ] IndiscreteReal) (f' : E' →L[ℝ] E [⋀^Fin 1]→L[ℝ] IndiscreteReal)
    (s : Set E') (z : E') : HasFDerivWithinAt f f' s z := by
  refine .of_isLittleOTVS ⟨fun U hU => ⟨Set.univ, Filter.univ_mem, fun ε _ =>
    Filter.Eventually.of_forall fun y => ?_⟩⟩
  obtain ⟨SV, ⟨-, hV⟩, hsub⟩ := ContinuousAlternatingMap.hasBasis_nhds_zero.mem_iff.1 hU
  rw [nhds_top] at hV
  have hU' : U = Set.univ := Set.eq_univ_of_forall fun g => hsub fun m _ => by
    rw [Filter.mem_top.1 hV]
    trivial
  have h0 : egauge ℝ U (f y - f z - f' (y - z)) = 0 := by
    rw [hU']
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_)
    rw [zero_add]
    have hδ' : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
    refine (egauge_le_of_mem_smul (𝕜 := ℝ) (c := (δ : ℝ))
      ⟨(δ : ℝ)⁻¹ • (f y - f z - f' (y - z)), Set.mem_univ _, ?_⟩).trans ?_
    · simp only
      rw [smul_smul, mul_inv_cancel₀ hδ', one_smul]
    · simp [enorm_eq_nnnorm]
  exact h0.trans_le zero_le

/-- The real numbers with the indiscrete topology are a topological algebra that is not
Hausdorff: zero is a derivative of every function with values in the linear forms with values in
it, the derivative in the definition is zero, and the curvature of every connection is zero. -/
theorem curvature_indiscreteReal (Ω : AlgebraValuedConnection I X IndiscreteReal) :
    Ω.curvature = 0 := by
  funext x
  refine ext_pair fun (u v : E) => ?_
  have hz : fderivWithin ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x) = 0 := by
    simp [fderivWithin, hasFDerivWithinAt_indiscreteReal]
  rw [Ω.curvature_apply_fderivWithin x u v, hz, mul_comm (Ω x ![v]) (Ω x ![u])]
  simp

/-- For an element `a` of a topological algebra on which some continuous linear functional does
not vanish, no connection on the line has the form `|t| dt · a`, which is not smooth.  There is
such a functional for every nonzero `a` when the algebra is normed, or a product of normed
spaces, or Hausdorff and locally convex. -/
theorem not_exists_connection_abs_smul (f : A →L[ℝ] ℝ) (a : A) (ha : f a ≠ 0) :
    ¬ ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ) ℝ A, ∀ t : ℝ, Ω t ![(1 : ℝ)] = |t| • a := by
  rintro ⟨Ω, hΩ⟩
  have h1 := (isSmoothForm_comp Ω f).contDiff_apply_one
  have h2 : (fun s : ℝ => (f.compContinuousAlternatingMap (Ω s)) ![(1 : ℝ)]) =
      fun t : ℝ => |t| * f a := by
    funext t
    rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, hΩ t, map_smul,
      smul_eq_mul]
  rw [h2] at h1
  have h5 : DifferentiableAt ℝ (fun t : ℝ => |t| * f a * (f a)⁻¹) 0 :=
    ((h1.differentiable (by simp)).differentiableAt).mul_const _
  have h6 : (fun t : ℝ => |t| * f a * (f a)⁻¹) = fun t : ℝ => |t| := by
    funext t
    field_simp
  rw [h6] at h5
  exact not_differentiableAt_abs_zero h5

end General

/-! ### Normed algebras: smooth forms and the formula `dΩ + Ω ∧ Ω` -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The form of a connection with values in a normed algebra is a smooth form. -/
theorem isSmoothForm (Ω : AlgebraValuedConnection I X 𝔸) : IsSmoothForm I Ω.toFun :=
  (contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).1 Ω.smooth'

/-- When the algebra is normed, the connections are exactly the smooth one-forms with values in
the algebra. -/
theorem exists_connection_iff_isSmoothForm (η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) :
    (∃ Ω : AlgebraValuedConnection I X 𝔸, Ω.toFun = η) ↔ IsSmoothForm I η := by
  constructor
  · rintro ⟨Ω, rfl⟩
    exact isSmoothForm Ω
  · intro h
    exact ⟨⟨η, (contDiffOnTVS_oneFormInChart_iff_isSmoothForm η).2 h⟩, rfl⟩

/-- The form of a connection on the trivial bundle (`Gauge.Connection`), for any structure group
inside a normed algebra, is a connection with values in the algebra. -/
theorem exists_connection_of_gauge {G : Submonoid 𝔸} (B : Gauge.Connection I X G) :
    ∃ Ω : AlgebraValuedConnection I X 𝔸, Ω.toFun = B.toFun :=
  (exists_connection_iff_isSmoothForm B.toFun).2 B.smooth'

/-- When the algebra is normed, the connections are the connections on the trivial bundle
(`Gauge.Connection`) whose structure group is the whole algebra. -/
theorem exists_connection_iff_exists_gauge
    (η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) :
    (∃ Ω : AlgebraValuedConnection I X 𝔸, Ω.toFun = η) ↔
      ∃ B : Gauge.Connection I X (⊤ : Submonoid 𝔸), B.toFun = η := by
  rw [exists_connection_iff_isSmoothForm]
  constructor
  · intro h
    exact ⟨⟨η, h, fun _ _ _ => Submonoid.mem_top _⟩, rfl⟩
  · rintro ⟨B, rfl⟩
    exact B.smooth'

/-- The curvature of a connection with values in a normed algebra, on two tangent vectors. -/
theorem curvature_apply (Ω : AlgebraValuedConnection I X 𝔸) (x : X) (u v : TangentSpace I x) :
    Ω.curvature x ![u, v] =
      extDeriv I Ω.toFun x ![u, v] + (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) :=
  curvature_apply_of_eq_comp (isSmoothForm Ω) (ContinuousLinearMap.id ℝ 𝔸) Ω (fun _ => rfl) x u v

/-- When the algebra is normed, the curvature is the two-form `dΩ + Ω ∧ Ω`, with the exterior
derivative and the wedge product of forms with values in a normed space. -/
theorem curvature_eq (Ω : AlgebraValuedConnection I X 𝔸) :
    Ω.curvature =
      extDeriv I Ω.toFun + wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) Ω.toFun Ω.toFun := by
  funext x
  refine ext_pair fun u v => ?_
  refine (curvature_apply Ω x u v).trans ?_
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, wedgeOne_apply_one]
  rfl

/-- The curvature of a connection with values in a normed algebra is a smooth two-form. -/
theorem isSmoothForm_curvature (Ω : AlgebraValuedConnection I X 𝔸) :
    IsSmoothForm I Ω.curvature := by
  rw [curvature_eq]
  exact (isSmoothForm Ω).extDeriv.add
    (DifferentialFormSanity.isSmoothForm_wedgeOne _ (isSmoothForm Ω) (isSmoothForm Ω))

/-- For a connection on the trivial bundle with a group of matrices, or a submonoid of a normed
algebra, as structure group, the curvature in the sense of `Gauge.Connection.curvature` is the
curvature of the same form as a connection with values in the algebra. -/
theorem curvature_eq_gauge_curvature {G : Submonoid 𝔸} (B : Gauge.Connection I X G)
    (Ω : AlgebraValuedConnection I X 𝔸) (h : Ω.toFun = B.toFun) :
    Ω.curvature = B.curvature := by
  rw [curvature_eq, h]
  rfl

/-- A connection on the trivial bundle is flat exactly when the curvature of its form, as a
connection with values in the algebra, is zero. -/
theorem curvature_eq_zero_iff_isFlat {G : Submonoid 𝔸} (B : Gauge.Connection I X G)
    (Ω : AlgebraValuedConnection I X 𝔸) (h : Ω.toFun = B.toFun) :
    Ω.curvature = 0 ↔ B.IsFlat := by
  rw [curvature_eq_gauge_curvature B Ω h]
  constructor
  · intro h0 x
    rw [h0]
    rfl
  · intro h0
    funext x
    exact h0 x

/-- No connection on the line with real values has the form `|t| dt`, which is not smooth. -/
theorem not_exists_connection_abs :
    ¬ ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ) ℝ ℝ, ∀ t : ℝ, Ω t ![(1 : ℝ)] = |t| := by
  rintro ⟨Ω, hΩ⟩
  have h2 := (isSmoothForm Ω).contDiff_apply_one
  have h3 : (fun t : ℝ => Ω t ![(1 : ℝ)]) = fun t : ℝ => |t| := funext hΩ
  rw [h3] at h2
  exact not_differentiableAt_abs_zero ((h2.differentiable (by simp)).differentiableAt)

/-- No connection on the line with real values has the form `t |t| dt`, which is once continuously
differentiable and not twice. -/
theorem not_exists_connection_mul_abs :
    ¬ ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ) ℝ ℝ, ∀ t : ℝ, Ω t ![(1 : ℝ)] = t * |t| := by
  rintro ⟨Ω, hΩ⟩
  have h2 := (isSmoothForm Ω).contDiff_apply_one
  have h3 : (fun t : ℝ => Ω t ![(1 : ℝ)]) = fun t : ℝ => t * |t| := funext hΩ
  rw [h3] at h2
  exact Real.not_contDiff_two_mul_abs (mod_cast contDiff_infty.1 h2 2)

/-- On the plane, the curvature of the connection `a dx + b dy` with constant coefficients in a
normed algebra takes the value `a b - b a` on the standard basis. -/
theorem curvature_apply_of_const (Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝔸) (a b : 𝔸)
    (hΩ : ∀ p w : ℝ × ℝ, Ω p ![w] = w.1 • a + w.2 • b) (p : ℝ × ℝ) :
    Ω.curvature p ![(1, 0), (0, 1)] = a * b - b * a := by
  have hd := extDeriv_apply_of_forall_apply_eq_add (η := Ω.toFun)
    (L := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)
    (T := 0) (fun x v => by simp [hΩ]) p (1, 0) (0, 1)
  refine (curvature_apply Ω p (1, 0) (0, 1)).trans ((congrArg₂ (· + ·) hd rfl).trans ?_)
  rw [hΩ, hΩ]
  simp

/-- On the plane, the curvature of the connection `x a dy` with values in a normed algebra takes
the value `a` on the standard basis: here `Ω ∧ Ω` vanishes and `dΩ` does not. -/
theorem curvature_apply_of_fst_smul (Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝔸) (a : 𝔸)
    (hΩ : ∀ p w : ℝ × ℝ, Ω p ![w] = (p.1 * w.2) • a) (p : ℝ × ℝ) :
    Ω.curvature p ![(1, 0), (0, 1)] = a := by
  have hd := extDeriv_apply_of_forall_apply_eq_add (η := Ω.toFun) (L := 0)
    (T := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a))
    (fun x v => by simp [hΩ, smul_smul]) p (1, 0) (0, 1)
  refine (curvature_apply Ω p (1, 0) (0, 1)).trans ((congrArg₂ (· + ·) hd rfl).trans ?_)
  rw [hΩ, hΩ]
  simp

/-- The curvature of the connection `i dx + j dy` on the plane, with values in the quaternions,
is `2 k dx ∧ dy`. -/
theorem curvature_quaternion_apply (Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℍ[ℝ])
    (hΩ : ∀ p w : ℝ × ℝ, Ω p ![w] = w.1 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + w.2 • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]))
    (p : ℝ × ℝ) : Ω.curvature p ![(1, 0), (0, 1)] = ⟨0, 0, 0, 2⟩ := by
  have hij : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ - ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 2⟩ := by
    ext <;> simp
    norm_num
  exact (curvature_apply_of_const Ω _ _ hΩ p).trans hij

/-- The connection `i dx + j dy` on the plane, with values in the quaternions, exists and is not
flat: its curvature is not zero. -/
theorem exists_connection_quaternion_curvature_ne_zero :
    ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℍ[ℝ],
      (∀ p w : ℝ × ℝ, Ω p ![w] = w.1 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + w.2 • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) ∧
        Ω.curvature ≠ 0 := by
  obtain ⟨Ω, hΩ, -⟩ := exists_connection_plane_const (A := ℍ[ℝ]) ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
  refine ⟨Ω, hΩ, fun h => ?_⟩
  have h0 := curvature_quaternion_apply Ω hΩ 0
  rw [h] at h0
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imK) h0
  simp at h1

/-- The curvature of the connection `x dy` on the plane, with real values, is `dx ∧ dy`. -/
theorem curvature_real_apply (Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ)
    (hΩ : ∀ p w : ℝ × ℝ, Ω p ![w] = p.1 * w.2) (p : ℝ × ℝ) :
    Ω.curvature p ![(1, 0), (0, 1)] = 1 :=
  curvature_apply_of_fst_smul Ω 1 (fun p w => by rw [hΩ, smul_eq_mul, mul_one]) p

/-- On a normed space the curvature is given by the classical formula in coordinates,
`F (u, v) = ∂ᵤ (Ω v) - ∂ᵥ (Ω u) + Ω u * Ω v - Ω v * Ω u`. -/
theorem curvature_apply_normedSpace {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (Ω : AlgebraValuedConnection 𝓘(ℝ, E') E' 𝔸) (x u v : E') :
    Ω.curvature x ![u, v] =
      fderiv ℝ (fun y : E' => Ω y ![v]) x u - fderiv ℝ (fun y : E' => Ω y ![u]) x v +
        (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) := by
  refine (curvature_apply Ω x u v).trans ?_
  have hsm : ContDiff ℝ ∞ (fun y : E' => (show E' [⋀^Fin 1]→L[ℝ] 𝔸 from Ω y)) :=
    (isSmoothForm_self_iff (E := E') (V := 𝔸) (k := 1) Ω.toFun).1 (isSmoothForm Ω)
  have hd : DifferentiableAt ℝ (fun y : E' => (show E' [⋀^Fin 1]→L[ℝ] 𝔸 from Ω y)) x :=
    (hsm.differentiable (by simp)).differentiableAt
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  have hext : extDeriv 𝓘(ℝ, E') Ω.toFun x ![u, v] =
      fderiv ℝ (fun y : E' => Ω y ![v]) x u - fderiv ℝ (fun y : E' => Ω y ![u]) x v := by
    refine (congrArg (fun ζ : E' [⋀^Fin 2]→L[ℝ] 𝔸 => ζ ![u, v])
      (congrFun (extDeriv_self (E := E') (V := 𝔸) (k := 1) Ω.toFun) x)).trans ?_
    rw [_root_.extDeriv_apply hd, Fin.sum_univ_two, h0, h1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
    rfl
  exact congrArg (· + (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u])) hext

end Normed

/-! ### Algebras over the complex numbers -/

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]

omit [IsTopologicalRing A] in
/-- A topological algebra over the complex numbers is a topological algebra over the real
numbers, by restriction of scalars. -/
theorem continuousSMul_real_of_complex [ContinuousSMul ℂ A] : ContinuousSMul ℝ A := by
  refine ⟨?_⟩
  have h : (fun p : ℝ × A => p.1 • p.2) = fun p : ℝ × A => (p.1 : ℂ) • p.2 := by
    funext p
    exact (Complex.coe_smul p.1 p.2).symm
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- For an algebra over the complex numbers, a complex multiple of a connection is a
connection. -/
theorem exists_connection_complex_smul [ContinuousSMul ℝ A] (c : ℂ)
    (Ω : AlgebraValuedConnection I X A) :
    ∃ Ω' : AlgebraValuedConnection I X A,
      ∀ (x : X) (v : Fin 1 → TangentSpace I x), Ω' x v = c • Ω x v := by
  obtain ⟨Ω', h⟩ := exists_connection_mul_left (algebraMap ℂ A c) Ω
  exact ⟨Ω', fun x v => by rw [h, Algebra.smul_def]⟩

/-- On the line, `i dt` is a connection with values in the complex numbers. -/
theorem exists_connection_line_complex :
    ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ) ℝ ℂ, ∀ t v : ℝ, Ω t ![v] = v • Complex.I := by
  obtain ⟨Ω, hΩ, -⟩ := exists_connection_affine (ContinuousLinearMap.id ℝ ℝ) 0 0 0 Complex.I 0
  exact ⟨Ω, fun t v => by
    rw [hΩ]
    simp⟩

end Complex

/-! ### Algebras that are products of normed spaces -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type u} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousSMul ℝ A]
  {ι : Type u} {B : ι → Type u} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]

/-- When the algebra is, as a topological vector space, a product of normed spaces, a one-form
with values in it is a connection exactly when each of its components is a smooth form.  This
is the case of the completion of a graded algebra whose homogeneous components have finite
dimension. -/
theorem exists_connection_iff_of_equiv_pi (e : A ≃L[ℝ] (∀ i, B i))
    (η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A) :
    (∃ Ω : AlgebraValuedConnection I X A, Ω.toFun = η) ↔
      ∀ i : ι, IsSmoothForm I fun x =>
        ((ContinuousLinearMap.proj i).comp (e : A →L[ℝ] ∀ i, B i)).compContinuousAlternatingMap
          (η x) := by
  constructor
  · rintro ⟨Ω, rfl⟩ i
    exact isSmoothForm_comp Ω _
  · intro h
    exact ⟨⟨η, fun x₀ n => contDiffOnTVS_of_equiv_pi e fun i =>
      (contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).2 (h i) x₀ n⟩, rfl⟩

/-- When the algebra is, as a topological vector space, a product of normed spaces, as is the
completion of a graded algebra with homogeneous components of finite dimension, the component of
the curvature of a connection in each factor is `dΩᵢ + (Ω ∧ Ω)ᵢ`, where the component `Ωᵢ` of the
connection is a form with values in a normed space. -/
theorem curvature_apply_of_equiv_pi (e : A ≃L[ℝ] (∀ i, B i))
    (Ω : AlgebraValuedConnection I X A) (x : X) (u v : TangentSpace I x) (i : ι) :
    e (Ω.curvature x ![u, v]) i =
      extDeriv I (fun y : X =>
        ((ContinuousLinearMap.proj i).comp (e : A →L[ℝ] ∀ i, B i)).compContinuousAlternatingMap
          (Ω y)) x ![u, v] +
        e (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) i :=
  map_curvature_apply ((ContinuousLinearMap.proj i).comp (e : A →L[ℝ] ∀ i, B i)) Ω x u v

/-- With values in the algebra of all sequences of real numbers, a product of lines that is not
a normed algebra, the form on the line whose `n`-th component is `tⁿ dt` is a connection. -/
theorem exists_connection_sequence_pow :
    ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ) ℝ (ℕ → ℝ),
      ∀ (t v : ℝ) (n : ℕ), Ω t ![v] n = t ^ n * v := by
  obtain ⟨Ω, hΩ⟩ := (exists_connection_iff_of_equiv_pi (I := 𝓘(ℝ, ℝ)) (X := ℝ)
    (B := fun _ : ℕ => ℝ) (ContinuousLinearEquiv.refl ℝ (ℕ → ℝ))
    (fun t : ℝ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ (ℕ → ℝ) (0 : Fin 1)
      (ContinuousLinearMap.pi fun n : ℕ => t ^ n • ContinuousLinearMap.id ℝ ℝ))).2 (fun n => by
    refine (isSmoothForm_self_iff (E := ℝ) (V := ℝ) (k := 1) _).2 ?_
    have h : ContDiff ℝ ∞ fun t : ℝ =>
        t ^ n • ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
          (ContinuousLinearMap.id ℝ ℝ) := (contDiff_id.pow n).smul contDiff_const
    exact h)
  refine ⟨Ω, fun t v n => ?_⟩
  rw [hΩ]
  change (t ^ n • ContinuousLinearMap.id ℝ ℝ) v = _
  simp

/-- With values in the algebra of all sequences of real numbers, no connection on the line has
`|t| dt` as one of its components. -/
theorem not_exists_connection_abs_sequence (n : ℕ) :
    ¬ ∃ Ω : AlgebraValuedConnection 𝓘(ℝ, ℝ) ℝ (ℕ → ℝ), ∀ t : ℝ, Ω t ![(1 : ℝ)] n = |t| := by
  rintro ⟨Ω, hΩ⟩
  have h2 := (isSmoothForm_comp Ω (ContinuousLinearMap.proj n)).contDiff_apply_one
  have h3 : (fun t : ℝ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ)
      n).compContinuousAlternatingMap (Ω.toFun t)) ![(1 : ℝ)]) = fun t : ℝ => |t| := funext hΩ
  rw [h3] at h2
  exact not_differentiableAt_abs_zero ((h2.differentiable (by simp)).differentiableAt)

end Product

end

end Manifold.AlgebraValuedConnectionSanity
