import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Module

/-!
# A field of complex structures on `ℂ × ℂ` with no holomorphic coordinates

On `ℂ × ℂ`, viewed as a real vector space, consider the field of real endomorphisms
`J_y (v₁, v₂) = (i v₁, i v₂ + conj y₂ * conj v₁)`.  Each `J_y` squares to `-1`, and the field is
smooth, but a `C²` map `f` on an open set whose derivative intertwines `J` with multiplication by
`i` has vanishing derivative along the second factor.  Hence no such `f` is a local diffeomorphism:
the field comes from no complex coordinates, although at each single point a real-linear change of
coordinates brings `J_y` to multiplication by `i`.

The proof differentiates the two identities `Df_y (0, i v) = i Df_y (0, v)` and
`Df_y (i v, conj y₂ * conj v) = i Df_y (v, 0)` once more along the second factor and uses the
symmetry of the second derivative.

The file also records general facts used with it: a real vector space with an endomorphism
squaring to `-1` has even dimension; sections of the endomorphism bundle of the tangent bundle of
a model space are `C^n` exactly when they are `C^n` as operator-valued maps; the derivative of a
chart of the maximal atlas is injective; a continuous linear automorphism of the model space is a
chart of its smooth structure.

## Main results

* `LinearMap.even_finrank_of_comp_self_eq_neg_id`: even dimension.
* `contMDiffAt_endSection_model_iff`: smoothness of sections of the endomorphism bundle.
* `mfderiv_injective_of_mem_maximalAtlas`: charts of the maximal atlas are immersions.
* `ContinuousLinearEquiv.toOpenPartialHomeomorph_mem_maximalAtlas`,
  `ContinuousLinearEquiv.mfderiv_toOpenPartialHomeomorph`: linear charts.
* `Complex.shearOp`: the endomorphism `(v₁, v₂) ↦ (i v₁, i v₂ + c * conj v₁)`, which squares to
  `-1` for every `c`; `Complex.continuous_shearOp_norm`, `Complex.not_differentiableAt_shearOp_norm`:
  the field `y ↦ shearOp ‖y‖` is continuous and not differentiable at the origin.
* `Complex.shearJ`: the field `J`; `Complex.shearJ_comp_self`, `Complex.contDiff_shearJ`.
* `Complex.fderiv_apply_zero_eq_zero_of_shearJ`: the derivative of a `J`-holomorphic `C²` map
  kills the second factor.
* `Complex.not_mfderiv_shearJ_eq_smul`: no chart of the smooth structure of `ℂ × ℂ` intertwines
  `J` with `i` on its domain.
* `Complex.shearStraighten`, `Complex.shearStraighten_shearJ`: the linear coordinates adapted to
  `J` at one point.
-/

open scoped ContDiff Topology Manifold
open Bundle

/-- A finite-dimensional real vector space with an endomorphism squaring to `-1` has even
dimension: `det A ^ 2 = (-1) ^ dim`. -/
theorem LinearMap.even_finrank_of_comp_self_eq_neg_id {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (h : A ∘ₗ A = -LinearMap.id) :
    Even (Module.finrank ℝ V) := by
  have hdet : LinearMap.det A * LinearMap.det A = (-1) ^ Module.finrank ℝ V := by
    rw [← LinearMap.det_comp, h, ← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hdet
  nlinarith [mul_self_nonneg (LinearMap.det A)]

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a model space `E`, a field of endomorphisms of the tangent spaces is a `C^n` section of
the endomorphism bundle at `x₀` iff it is `C^n` at `x₀` as a map `E → (E →L[ℝ] E)`. -/
theorem contMDiffAt_endSection_model_iff {n : ℕ∞ω}
    (J : ∀ x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : E) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) n (fun x =>
      TotalSpace.mk' (E := fun x : E => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) x (J x)) x₀ ↔
      ContDiffAt ℝ n (fun x ↦ show E →L[ℝ] E from J x) x₀ := by
  rw [contMDiffAt_section, contMDiffAt_iff_contDiffAt]
  apply Iff.of_eq
  congr! 2 with x
  ext v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
  rfl

/-- The derivative of a chart of the smooth maximal atlas is injective at each point of the
chart's domain. -/
theorem mfderiv_injective_of_mem_maximalAtlas {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M} (hx : x ∈ e.source) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x) :=
  OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩ hx

/-- A continuous linear automorphism of a model space is a chart of its smooth structure. -/
theorem ContinuousLinearEquiv.toOpenPartialHomeomorph_mem_maximalAtlas (A : E ≃L[ℝ] E) :
    A.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E :=
  StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
    ⟨A.contDiff.contDiffOn, A.symm.contDiff.contDiffOn⟩

/-- The derivative of a linear chart is the linear map. -/
theorem ContinuousLinearEquiv.mfderiv_toOpenPartialHomeomorph (A : E ≃L[ℝ] E) (y : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) A.toHomeomorph.toOpenPartialHomeomorph y = (A : E →L[ℝ] E) := by
  rw [mfderiv_eq_fderiv]
  exact A.fderiv

end Model

namespace Complex

/-- The real endomorphism `(v₁, v₂) ↦ (i v₁, i v₂ + c * conj v₁)` of `ℂ × ℂ`. -/
noncomputable def shearOp (c : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (I • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ +
    (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
      ((c • (conjCLE : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

/-- The operator `shearOp c` sends `(v₁, v₂)` to `(i * v₁, i * v₂ + c * conj v₁)`. -/
theorem shearOp_apply (c : ℂ) (v : ℂ × ℂ) :
    shearOp c v = (I * v.1, I * v.2 + c * (starRingEnd ℂ) v.1) := by
  ext <;> simp [shearOp]

/-- Every `shearOp c` squares to `-1`. -/
theorem shearOp_comp_self (c : ℂ) :
    (shearOp c).comp (shearOp c) = -ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, shearOp_apply, neg_apply,
      ContinuousLinearMap.id_apply, Prod.fst_neg]
    linear_combination (exp := 1) v.1 * I_mul_I
  · simp only [ContinuousLinearMap.comp_apply, shearOp_apply, neg_apply,
      ContinuousLinearMap.id_apply, Prod.snd_neg, map_mul, conj_I]
    linear_combination (exp := 1) v.2 * I_mul_I

/-- The operator `shearOp c` depends smoothly on `c`. -/
theorem contDiff_shearOp : ContDiff ℝ ∞ shearOp := by
  unfold shearOp
  fun_prop

/-- The field `y ↦ shearOp ‖y‖` is continuous. -/
theorem continuous_shearOp_norm : Continuous fun y : ℂ × ℂ ↦ shearOp (‖y‖ : ℂ) :=
  contDiff_shearOp.continuous.comp (continuous_ofReal.comp continuous_norm)

/-- The field `y ↦ shearOp ‖y‖` is not differentiable at the origin: its value on `(1, 0)` has
second component `‖y‖`. -/
theorem not_differentiableAt_shearOp_norm :
    ¬ DifferentiableAt ℝ (fun y : ℂ × ℂ ↦ shearOp (‖y‖ : ℂ)) 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun y : ℂ × ℂ ↦ reCLM (shearOp (‖y‖ : ℂ) (1, 0)).2) 0 :=
    reCLM.differentiableAt.comp 0 ((ContinuousLinearMap.snd ℝ ℂ ℂ).differentiableAt.comp 0
      ((ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((1 : ℂ), (0 : ℂ))).differentiableAt.comp 0 h))
  have h2 : (fun y : ℂ × ℂ ↦ reCLM (shearOp (‖y‖ : ℂ) (1, 0)).2) = fun y ↦ ‖y‖ := by
    funext y
    simp [shearOp_apply]
  rw [h2] at h1
  exact not_differentiableAt_norm_zero (ℂ × ℂ) h1

/-- The real endomorphism `J_y (v₁, v₂) = (i v₁, i v₂ + conj y₂ * conj v₁)` of `ℂ × ℂ`. -/
noncomputable def shearJ (y : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  shearOp (conjCLE y.2)

/-- The operator `shearJ y` sends `(v₁, v₂)` to `(i * v₁, i * v₂ + conj y₂ * conj v₁)`. -/
theorem shearJ_apply (y v : ℂ × ℂ) :
    shearJ y v = (I * v.1, I * v.2 + (starRingEnd ℂ) y.2 * (starRingEnd ℂ) v.1) :=
  shearOp_apply _ v

/-- Every `shearJ y` squares to `-1`. -/
theorem shearJ_comp_self (y : ℂ × ℂ) :
    (shearJ y).comp (shearJ y) = -ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
  shearOp_comp_self _

/-- The operator `shearJ y` depends smoothly on the point `y` of `ℂ × ℂ`. -/
theorem contDiff_shearJ : ContDiff ℝ ∞ shearJ :=
  contDiff_shearOp.comp (conjCLE.contDiff.comp contDiff_snd)

/-- A `C²` map on an open set of `ℂ × ℂ` whose derivative intertwines `shearJ` with
multiplication by `i` has zero derivative along the second factor. -/
theorem fderiv_apply_zero_eq_zero_of_shearJ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × ℂ → F} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (h : ∀ y ∈ U, ∀ v, fderiv ℝ f y (shearJ y v) = I • fderiv ℝ f y v)
    {y : ℂ × ℂ} (hy : y ∈ U) (w : ℂ) : fderiv ℝ f y (0, w) = 0 := by
  have hfy : ContDiffAt ℝ 2 f y := hf.contDiffAt (hU.mem_nhds hy)
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hfy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ f) y a b = fderiv ℝ (fderiv ℝ f) y b a :=
    hfy.isSymmSndFDerivAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ f) y with hD2
  -- the first identity and its derivative
  have h0 : ∀ z ∈ U, ∀ v : ℂ, fderiv ℝ f z (0, I * v) = I • fderiv ℝ f z (0, v) := by
    intro z hz v
    have := h z hz (0, v)
    rwa [shearJ_apply, map_zero, mul_zero, mul_zero, add_zero] at this
  have happ : ∀ u : ℂ × ℂ, HasFDerivAt (fun z ↦ fderiv ℝ f z u)
      ((ContinuousLinearMap.apply ℝ F u).comp D2) y := fun u ↦
    (ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp y hD
  have h1 : ∀ (a : ℂ × ℂ) (v : ℂ), D2 a (0, I * v) = I • D2 a (0, v) := by
    intro a v
    have hd := (happ (0, I * v)).sub ((happ (0, v)).const_smul I)
    have hz : (fun z ↦ fderiv ℝ f z (0, I * v) - I • fderiv ℝ f z (0, v)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hy] with z hz
      rw [h0 z hz v, sub_self]
    have := congrArg (fun L : ℂ × ℂ →L[ℝ] F ↦ L a)
      (hd.unique ((hasFDerivAt_const (0 : F) y).congr_of_eventuallyEq hz))
    simpa [sub_eq_zero] using this
  have h1' : ∀ (u : ℂ × ℂ) (v : ℂ), D2 (0, I * v) u = I • D2 (0, v) u := fun u v ↦ by
    rw [hsymm, h1, hsymm]
  -- the second identity and its derivative along the second factor
  have h2 : ∀ a v : ℂ, fderiv ℝ f y (0, (starRingEnd ℂ) v * (starRingEnd ℂ) a) +
      D2 (0, a) (shearJ y (v, 0)) - I • D2 (0, a) (v, 0) = 0 := by
    intro a v
    let G : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
      (((starRingEnd ℂ) v • (conjCLE : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    have hg : HasFDerivAt (fun z ↦ shearJ z (v, 0)) G y := by
      have : (fun z ↦ shearJ z (v, 0)) = fun z ↦ (I * v, 0) + G z := by
        funext z
        ext <;> simp [shearJ_apply, G, mul_comm]
      rw [this]
      exact G.hasFDerivAt.const_add _
    have hd := (hD.clm_apply hg).sub ((happ (v, 0)).const_smul I)
    have hz : (fun z ↦ fderiv ℝ f z (shearJ z (v, 0)) - I • fderiv ℝ f z (v, 0)) =ᶠ[𝓝 y]
        fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hy] with z hz
      rw [h z hz (v, 0), sub_self]
    have := congrArg (fun L : ℂ × ℂ →L[ℝ] F ↦ L (0, a))
      (hd.unique ((hasFDerivAt_const (0 : F) y).congr_of_eventuallyEq hz))
    simpa [G] using this
  have e1 := h2 ((starRingEnd ℂ) w) 1
  have e2 := h2 (I * (starRingEnd ℂ) w) 1
  have hw : (0, -(I * w)) = ((0, I * -w) : ℂ × ℂ) := by rw [mul_neg]
  have hw' : ((0, -w) : ℂ × ℂ) = -(0, w) := by simp
  simp only [map_one, one_mul, Complex.conj_conj] at e1
  simp only [map_one, one_mul, map_mul, Complex.conj_conj, conj_I, neg_mul, hw, h0 y hy, hw',
    map_neg, smul_neg, h1'] at e2
  have h3 : (2 * I) • fderiv ℝ f y (0, w) = 0 := by
    linear_combination (norm := module) I • e1 - e2
  exact (smul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

/-- No chart of the smooth structure of `ℂ × ℂ` intertwines `shearJ` with multiplication by `i`
at every point of its domain. -/
theorem not_mfderiv_shearJ_eq_smul {e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ)) {x : ℂ × ℂ} (hx : x ∈ e.source) :
    ¬ ∀ y ∈ e.source, ∀ v : ℂ × ℂ,
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e y (shearJ y v)) =
        I • (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e y v) := by
  intro h
  have hf : ContDiffOn ℝ 2 e e.source :=
    (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas he)).of_le ENat.LEInfty.out
  have h0 : fderiv ℝ e x (0, 1) = 0 :=
    fderiv_apply_zero_eq_zero_of_shearJ e.open_source hf
      (fun y hy v ↦ by
        have := h y hy v
        rw [mfderiv_eq_fderiv] at this
        exact this) hx 1
  rw [← mfderiv_eq_fderiv] at h0
  have h1 := mfderiv_injective_of_mem_maximalAtlas he hx (h0.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h1)

/-- The real-linear map `(v₁, v₂) ↦ (v₁, v₂ + c * conj v₁)` of `ℂ × ℂ`. -/
noncomputable def conjShear (c : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  ContinuousLinearMap.id ℝ (ℂ × ℂ) +
    (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
      ((c • (conjCLE : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

/-- The map `conjShear c` sends `(v₁, v₂)` to `(v₁, v₂ + c * conj v₁)`. -/
theorem conjShear_apply (c : ℂ) (v : ℂ × ℂ) :
    conjShear c v = (v.1, v.2 + c * (starRingEnd ℂ) v.1) := by
  ext <;> simp [conjShear]

/-- The real-linear automorphism `(v₁, v₂) ↦ (v₁, v₂ - (i / 2) * conj y₂ * conj v₁)` of `ℂ × ℂ`,
which conjugates `shearJ y` to multiplication by `i`. -/
noncomputable def shearStraighten (y : ℂ × ℂ) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (conjShear (-(I / 2 * (starRingEnd ℂ) y.2)))
    (conjShear (I / 2 * (starRingEnd ℂ) y.2))
    (fun v ↦ by simp [conjShear_apply]) (fun v ↦ by simp [conjShear_apply])

/-- The map `shearStraighten y` sends `(v₁, v₂)` to `(v₁, v₂ - (i / 2) * conj y₂ * conj v₁)`. -/
theorem shearStraighten_apply (y v : ℂ × ℂ) :
    shearStraighten y v = (v.1, v.2 - I / 2 * (starRingEnd ℂ) y.2 * (starRingEnd ℂ) v.1) := by
  change conjShear _ v = _
  rw [conjShear_apply, neg_mul, sub_eq_add_neg]

/-- The automorphism `shearStraighten y` carries `shearJ y` to multiplication by `i`. -/
theorem shearStraighten_shearJ (y v : ℂ × ℂ) :
    shearStraighten y (shearJ y v) = I • shearStraighten y v := by
  rw [shearStraighten_apply, shearStraighten_apply, shearJ_apply]
  refine Prod.ext rfl ?_
  simp only [Prod.smul_snd, smul_eq_mul, map_mul, conj_I]
  linear_combination (exp := 1) (starRingEnd ℂ) y.2 * (starRingEnd ℂ) v.1 * I_mul_I

/-- At each single point, a linear chart of `ℂ × ℂ` intertwines `shearJ` with multiplication by
`i`. -/
theorem exists_chart_mfderiv_shearJ_eq_smul (x : ℂ × ℂ) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ), x ∈ e.source ∧ ∀ v : ℂ × ℂ,
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e x (shearJ x v)) =
        I • (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e x v) := by
  refine ⟨(shearStraighten x).toHomeomorph.toOpenPartialHomeomorph,
    (shearStraighten x).toOpenPartialHomeomorph_mem_maximalAtlas, Set.mem_univ _, fun v ↦ ?_⟩
  rw [(shearStraighten x).mfderiv_toOpenPartialHomeomorph]
  exact shearStraighten_shearJ x v

end Complex
