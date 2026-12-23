import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.DerivativeAlongField
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Smoothness of a torsion-free metric connection on a Kähler manifold

Let `K` be a Kähler structure on a manifold `M`, with metric `g(v, w) = Ω(v, J w)`, and let `∇` be
a covariant derivative on the tangent bundle that is torsion-free and compatible with `g` on
smooth vector fields. The Koszul formula

`2 g(∇_X Y, Z) = X g(Y, Z) + Y g(Z, X) - Z g(X, Y) - g(Y, [X, Z]) - g(X, [Y, Z]) + g(Z, [X, Y])`

expresses `g(∇_X Y, Z)` through smooth functions. On a Hausdorff manifold a local frame extends to
global smooth vector fields `Z₁, …, Zₙ` by a bump function, the Gram matrix `g(Zⱼ, Zᵢ)` is smooth
and invertible near the point, and Cramer's rule gives the coefficients of `∇_X Y` in the frame as
quotients of smooth functions. Hence `∇_X Y` is smooth for all smooth `X` and `Y`.

## Main results

* `SymplecticForm.contMDiffAt_apply`: a symplectic form evaluated on two vector fields that are
  smooth at a point is smooth at that point.
* `Manifold.KahlerStructure.two_mul_metric_cov`: the Koszul formula.
* `Manifold.KahlerStructure.contMDiff_cov_of_torsion_eq_zero`: on a Hausdorff manifold a
  torsion-free covariant derivative compatible with the Kähler metric sends smooth vector fields
  to smooth vector fields.
-/

open Bundle Set VectorField
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace SymplecticForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The coordinate expression of a symplectic form in the chart at `x₀`, as a function of the
point of the manifold, is smooth at `x₀`. -/
theorem contMDiffAt_localTwoForm_extChartAt (σ : SymplecticForm I M) (x₀ : M) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun y => Manifold.localTwoForm I M σ.toFun x₀ (extChartAt I x₀ y)) x₀ := by
  have h1 := (σ.contDiffWithinAt x₀).contMDiffWithinAt
  have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x₀) x₀ := contMDiffAt_extChartAt
  have h3 := ContMDiffWithinAt.comp (s := univ) x₀ h1 h2.contMDiffWithinAt
    (fun y _ => by simp [extChartAt, OpenPartialHomeomorph.extend])
  exact contMDiffWithinAt_univ.mp h3

/-- A symplectic form on two tangent vectors is its coordinate expression in the chart at `x₀` on
the coordinates of the two vectors. -/
theorem apply_eq_localTwoForm (σ : SymplecticForm I M) (x₀ : M) {y : M}
    (hy : y ∈ (chartAt H x₀).source) (v w : TangentSpace I y) :
    σ.toFun y ![v, w] = Manifold.localTwoForm I M σ.toFun x₀ (extChartAt I x₀ y)
      ![(trivializationAt E (TangentSpace I) x₀ ⟨y, v⟩).2,
        (trivializationAt E (TangentSpace I) x₀ ⟨y, w⟩).2] := by
  have hy' : y ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hinv : (extChartAt I x₀).symm (extChartAt I x₀ y) = y := (extChartAt I x₀).left_inv hy'
  have hA := TangentBundle.symmL_trivializationAt (I := I) hy
  unfold Manifold.localTwoForm
  rw [← hA, hinv]
  change _ = σ.toFun y (_ ∘ _)
  congr 1
  funext i
  fin_cases i
  · exact (TangentBundle.symmL_trivializationAt_apply_snd x₀ hy v).symm
  · exact (TangentBundle.symmL_trivializationAt_apply_snd x₀ hy w).symm

omit [IsManifold I ∞ M] in
/-- A smooth family of alternating 2-forms on a normed space, evaluated on two smooth families of
vectors, is a smooth function. -/
theorem contMDiffAt_alternating_apply {f : M → E [⋀^Fin 2]→L[ℝ] ℝ} {u v : M → E} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ) ∞ f x₀) (hu : ContMDiffAt I 𝓘(ℝ, E) ∞ u x₀)
    (hv : ContMDiffAt I 𝓘(ℝ, E) ∞ v x₀) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun p => f p ![u p, v p]) x₀ := by
  let L1 : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap
  let L0 : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [⋀^Fin 0]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 0)).toContinuousLinearMap
  have h1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) ∞ (fun p => L1 (f p)) x₀ :=
    ContMDiffAt.comp (g := L1) x₀ (ContinuousLinearMap.contMDiffAt (𝕜 := ℝ)
      (E := E [⋀^Fin 2]→L[ℝ] ℝ) (F := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) L1) hf
  have h2 : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) ∞ (fun p => L1 (f p) (u p)) x₀ :=
    h1.clm_apply hu
  have h3 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E [⋀^Fin 0]→L[ℝ] ℝ) ∞
      (fun p => L0 (L1 (f p) (u p))) x₀ :=
    ContMDiffAt.comp (g := L0) x₀ (ContinuousLinearMap.contMDiffAt (𝕜 := ℝ)
      (E := E [⋀^Fin 1]→L[ℝ] ℝ) (F := E →L[ℝ] E [⋀^Fin 0]→L[ℝ] ℝ) L0) h2
  have h4 : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ) ∞ (fun p => L0 (L1 (f p) (u p)) (v p)) x₀ :=
    h3.clm_apply hv
  exact ContMDiffAt.comp (g := ContinuousAlternatingMap.apply ℝ E ℝ ![]) x₀
    (ContinuousLinearMap.contMDiffAt (𝕜 := ℝ) (E := E [⋀^Fin 0]→L[ℝ] ℝ) (F := ℝ)
      (ContinuousAlternatingMap.apply ℝ E ℝ ![])) h4

/-- A symplectic form evaluated on two vector fields that are smooth at `x₀` is a function that
is smooth at `x₀`. -/
theorem contMDiffAt_apply (σ : SymplecticForm I M) {Y Z : Π x : M, TangentSpace I x} {x₀ : M}
    (hY : CMDiffAt ∞ (T% Y) x₀) (hZ : CMDiffAt ∞ (T% Z) x₀) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => σ.toFun y ![Y y, Z y]) x₀ := by
  have h := contMDiffAt_alternating_apply (σ.contMDiffAt_localTwoForm_extChartAt x₀)
    ((contMDiffAt_section x₀).mp hY) ((contMDiffAt_section x₀).mp hZ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with y hy
  exact σ.apply_eq_localTwoForm x₀ hy (Y y) (Z y)

end SymplecticForm

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The determinant of a matrix of functions that are smooth at a point is smooth at that
point. -/
theorem contMDiffAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : M → Matrix ι ι ℝ} {x₀ : M}
    (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y i j) x₀) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (A y).det) x₀ := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hA (σ i) i)

end Manifold

namespace Manifold.KahlerStructure

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  (K : KahlerStructure I Ω)

include K in
/-- The form of a Kähler structure is antisymmetric. -/
theorem form_swap (x : M) (v w : TangentSpace I x) : Ω x v w = -Ω x w v := by
  rw [← K.symplecticForm_apply, ← K.symplecticForm_apply]
  have hs : ![v, w] ∘ Equiv.swap 0 1 = ![w, v] := by
    ext i; fin_cases i <;> rfl
  have hsw : K.symplecticForm.toFun x (![v, w] ∘ Equiv.swap 0 1) =
      -K.symplecticForm.toFun x ![v, w] :=
    (K.symplecticForm.toFun x).toAlternatingMap.map_swap _ (by decide)
  rw [← hs, hsw, neg_neg]

/-- The metric `g(v, w) = Ω(v, J w)` of a Kähler structure is symmetric. -/
theorem metric_symm (x : M) (v w : TangentSpace I x) :
    Ω x v (K.J x w) = Ω x w (K.J x v) := by
  have h1 := K.Ω_J x v (K.J x w)
  rw [K.J_J, map_neg] at h1
  have h2 := K.form_swap x (K.J x v) w
  linarith

/-- The metric of a Kähler structure on two smooth vector fields is a smooth function. -/
theorem contMDiff_metric {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) : ContMDiff I 𝓘(ℝ) ∞ fun y => Ω y (Y y) (K.J y (Z y)) := fun x₀ =>
  (K.symplecticForm.contMDiffAt_apply (hY x₀) (K.contMDiff_J Z hZ x₀)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (K.symplecticForm_apply y _ _).symm)

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (hmet : ∀ Y Z : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x v,
    (mfderiv I 𝓘(ℝ) (fun y => Ω y (Y y) (K.J y (Z y))) x : TangentSpace I x →L[ℝ] ℝ) v =
      Ω x (cov Y x v) (K.J x (Z x)) + Ω x (Y x) (K.J x (cov Z x v)))
  {X Y Z : Π x : M, TangentSpace I x}

include hmet in
/-- For a covariant derivative compatible with the metric, `g(∇_X Y, Z) + g(Y, ∇_X Z)` is a smooth
function of the point: it is the derivative of `g(Y, Z)` along `X`. -/
theorem contMDiff_metric_cov_add (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) : ContMDiff I 𝓘(ℝ) ∞ fun y =>
      Ω y (cov Y y (X y)) (K.J y (Z y)) + Ω y (Y y) (K.J y (cov Z y (X y))) := by
  have e : (fun y => Ω y (cov Y y (X y)) (K.J y (Z y)) + Ω y (Y y) (K.J y (cov Z y (X y)))) =
      fun y => mfderiv I 𝓘(ℝ) (fun y => Ω y (Y y) (K.J y (Z y))) y (X y) :=
    funext fun y => (hmet Y Z hY hZ y (X y)).symm
  rw [e]
  exact fun x₀ => contMDiffAt_mfderiv_apply (K.contMDiff_metric hY hZ x₀) (hX x₀)

variable [FiniteDimensional ℝ E]

/-- The Koszul formula for a torsion-free covariant derivative, with the three derivatives of the
metric written out by compatibility. -/
theorem two_mul_metric_cov (htor : cov.torsion = 0) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * Ω x (cov Y x (X x)) (K.J x (Z x)) =
      (Ω x (cov Y x (X x)) (K.J x (Z x)) + Ω x (Y x) (K.J x (cov Z x (X x)))) +
      (Ω x (cov Z x (Y x)) (K.J x (X x)) + Ω x (Z x) (K.J x (cov X x (Y x)))) -
      (Ω x (cov X x (Z x)) (K.J x (Y x)) + Ω x (X x) (K.J x (cov Y x (Z x)))) -
      Ω x (Y x) (K.J x (mlieBracket I X Z x)) - Ω x (X x) (K.J x (mlieBracket I Y Z x)) +
      Ω x (Z x) (K.J x (mlieBracket I X Y x)) := by
  have dX := hX.mdifferentiableAt (by simp) (x := x)
  have dY := hY.mdifferentiableAt (by simp) (x := x)
  have dZ := hZ.mdifferentiableAt (by simp) (x := x)
  rw [← cov.torsion_eq_zero_iff.mp htor dX dZ, ← cov.torsion_eq_zero_iff.mp htor dY dZ,
    ← cov.torsion_eq_zero_iff.mp htor dX dY]
  simp only [map_sub]
  have s1 := K.metric_symm x (cov Z x (Y x)) (X x)
  have s2 := K.metric_symm x (cov X x (Z x)) (Y x)
  have s3 := K.metric_symm x (cov Y x (X x)) (Z x)
  linarith

include hmet in
/-- For a torsion-free covariant derivative compatible with the metric and smooth vector fields
`X`, `Y`, `Z`, the function `g(∇_X Y, Z)` is smooth. -/
theorem contMDiff_metric_cov (htor : cov.torsion = 0) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ fun y => Ω y (cov Y y (X y)) (K.J y (Z y)) := by
  have h := (((((K.contMDiff_metric_cov_add cov hmet hX hY hZ).add
    (K.contMDiff_metric_cov_add cov hmet hY hZ hX)).sub
    (K.contMDiff_metric_cov_add cov hmet hZ hX hY)).sub
    (K.contMDiff_metric hY (contMDiff_mlieBracket hX hZ))).sub
    (K.contMDiff_metric hX (contMDiff_mlieBracket hY hZ))).add
    (K.contMDiff_metric hZ (contMDiff_mlieBracket hX hY))
  have e : (fun y => Ω y (cov Y y (X y)) (K.J y (Z y))) = fun y => (2 : ℝ)⁻¹ *
      ((Ω y (cov Y y (X y)) (K.J y (Z y)) + Ω y (Y y) (K.J y (cov Z y (X y)))) +
      (Ω y (cov Z y (Y y)) (K.J y (X y)) + Ω y (Z y) (K.J y (cov X y (Y y)))) -
      (Ω y (cov X y (Z y)) (K.J y (Y y)) + Ω y (X y) (K.J y (cov Y y (Z y)))) -
      Ω y (Y y) (K.J y (mlieBracket I X Z y)) - Ω y (X y) (K.J y (mlieBracket I Y Z y)) +
      Ω y (Z y) (K.J y (mlieBracket I X Y y))) := funext fun y => by
    rw [← K.two_mul_metric_cov cov htor hX hY hZ y]
    ring
  rw [e]
  exact contMDiff_const.mul h

include hmet in
/-- On a Hausdorff manifold a torsion-free covariant derivative compatible with the metric of a
Kähler structure sends smooth vector fields `X`, `Y` to a smooth vector field `∇_X Y`. -/
theorem contMDiff_cov_of_torsion_eq_zero [T2Space M] (htor : cov.torsion = 0)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) : CMDiff ∞ (T% fun y => cov Y y (X y)) := by
  classical
  intro x₀
  set t := trivializationAt E (TangentSpace I) x₀ with ht
  have hx₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set b := Module.finBasis ℝ E with hb
  obtain ⟨ψ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  set Zf : Fin (Module.finrank ℝ E) → Π x : M, TangentSpace I x :=
    fun i => (ψ : M → ℝ) • t.localFrame b i with hZf
  have hZ : ∀ i, CMDiff ∞ (T% (Zf i)) := fun i =>
    ContMDiffOn.smul_section_of_tsupport ψ.contMDiff.contMDiffOn t.open_baseSet
      (by rw [ht, TangentBundle.trivializationAt_baseSet]; exact ψ.tsupport_subset_chartAt_source)
      (t.contMDiffOn_localFrame_baseSet ∞ b i)
  have hZeq : ∀ᶠ y in 𝓝 x₀, ∀ i, Zf i y = t.localFrame b i y := by
    filter_upwards [ψ.eventuallyEq_one] with y hy i
    have hy' : ψ y = 1 := hy
    simp [hZf, hy']
  set W : Π x : M, TangentSpace I x := fun y => cov Y y (X y) with hW
  rw [contMDiffAt_iff_localFrameCoeff b hx₀]
  intro i
  set A : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y => Matrix.of fun k l => Ω y (Zf l y) (K.J y (Zf k y)) with hAdef
  set h : M → Fin (Module.finrank ℝ E) → ℝ := fun y k => Ω y (W y) (K.J y (Zf k y)) with hh
  have hA : ∀ k l, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y k l) x₀ := fun k l =>
    K.contMDiff_metric (hZ l) (hZ k) x₀
  have hhs : ∀ k, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => h y k) x₀ := fun k =>
    K.contMDiff_metric_cov cov hmet htor hX hY (hZ k) x₀
  have hdet : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (A y).det) x₀ := contMDiffAt_det hA
  have hnum : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ((A y).updateCol i (h y)).det) x₀ :=
    contMDiffAt_det fun k l => by
      by_cases hl : l = i
      · subst hl
        simpa only [Matrix.updateCol_self] using hhs k
      · simpa only [Matrix.updateCol_ne hl] using hA k l
  have hdet0 : (A x₀).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : ∀ k, Ω x₀ (∑ j, v j • Zf j x₀) (K.J x₀ (Zf k x₀)) = 0 := fun k => by
      have h2 : (A x₀ *ᵥ v) k = 0 := by rw [hAv]; rfl
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
      rw [← h2]
      simp [Matrix.mulVec, dotProduct, hAdef, mul_comm]
    have h2 : Ω x₀ (∑ j, v j • Zf j x₀) (K.J x₀ (∑ j, v j • Zf j x₀)) = 0 := by
      rw [map_sum (K.J x₀), map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, map_smul, h1 k, smul_zero]
    have hw : ∑ j, v j • Zf j x₀ = 0 := by
      by_contra hne
      exact (K.Ω_pos x₀ _ hne).ne' h2
    have hli : LinearIndependent ℝ fun j => Zf j x₀ := by
      have h3 := (t.isLocalFrameOn_localFrame_baseSet I 1 b).linearIndependent hx₀
      have h4 : (fun j => Zf j x₀) = fun j => t.localFrame b j x₀ := funext fun j => by
        simp [hZf]
      rw [h4]
      exact h3
    exact hv (funext fun j => Fintype.linearIndependent_iff.mp hli v hw j)
  have hrel : ∀ᶠ y in 𝓝 x₀,
      A y *ᵥ (fun j => t.localFrameCoeff I b j y (W y)) = h y := by
    filter_upwards [t.eventually_eq_localFrame_sum_coeff_smul (I := I) b hx₀ (s := W), hZeq]
      with y hy hZy
    funext k
    obtain ⟨c, hc⟩ : ∃ c : Fin (Module.finrank ℝ E) → ℝ,
        c = fun j => t.localFrameCoeff I b j y (W y) := ⟨_, rfl⟩
    have hWy : W y = ∑ j, c j • Zf j y := by
      rw [hc]
      exact hy.trans (Finset.sum_congr rfl fun j _ => by rw [hZy j])
    rw [← hc]
    change ∑ j, A y k j * c j = Ω y (W y) (K.J y (Zf k y))
    rw [hWy]
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by simp [hAdef, mul_comm]
  refine (hnum.div₀ hdet hdet0).congr_of_eventuallyEq ?_
  filter_upwards [hrel, hdet.continuousAt.eventually_ne hdet0] with y hy hne
  change t.localFrameCoeff I b i y (W y) = ((A y).updateCol i (h y)).det / (A y).det
  rw [← hy, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hne]

end Manifold.KahlerStructure
