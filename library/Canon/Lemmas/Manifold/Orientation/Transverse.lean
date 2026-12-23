/-
Orientation of a manifold immersed with codimension one and a transverse vector field.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.Frame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Orientation from a transverse vector field

Let `ι : M → F` be a `C¹` immersion of a manifold of dimension `n` into a real vector space of
dimension `n + 1`, and let `N : M → F` be a continuous map such that `N x` is never tangent to
the immersed manifold at `ι x`.  Fix a basis `b` of `F`.  Then the tangent vectors `v₁, …, vₙ` at
`x` for which `(N x, dι v₁, …, dι vₙ)` is a positive family of `F` (with respect to `b`) define
an orientation of `M` (`Manifold.Orientation.ofTransverse`).  For a surface in `ℝ³` cut out by
an equation this is the orientation given by the gradient.

## Main definitions and statements

* `Manifold.transverseForm b ι N x`: the form `(v₁, …, vₙ) ↦ det_b (N x, dι v₁, …, dι vₙ)` on the
  tangent space at `x`.
* `Manifold.transverseForm_ne_zero`: it is not zero when `dι` is injective at `x` and `N x` is
  not in its range.
* `Manifold.Orientation.ofTransverse`: the orientation of `M` whose value at `x` is the ray of
  this form.
* `Manifold.Orientation.preservesAt_ofTransverse_of_det_pos`,
  `Manifold.Orientation.preservesAt_neg_ofTransverse_of_det_neg`: a map between two such
  manifolds which is induced by a linear map `R` of `F` carrying the transverse field to the
  transverse field preserves the orientations when `det R > 0` and reverses them when
  `det R < 0`.
-/

open scoped Manifold Topology ContDiff
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The form `(v₁, …, vₙ) ↦ det_b (N x, dι v₁, …, dι vₙ)` on the tangent space of `M` at `x`,
for a map `ι : M → F` into a vector space with a basis `b` of `n + 1` vectors, `n` the dimension
of the model space of `M`, and a map `N : M → F`. -/
def transverseForm (b : Basis (Fin (finrank ℝ E + 1)) ℝ F) (ι : M → F) (N : M → F) (x : M) :
    TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ :=
  (b.det.curryLeft (N x)).compLinearMap
    (ContinuousLinearMap.toLinearMap
      (show TangentSpace I x →L[ℝ] F from mfderiv I 𝓘(ℝ, F) ι x))

/-- The value of the form on a family of tangent vectors. -/
theorem transverseForm_apply (b : Basis (Fin (finrank ℝ E + 1)) ℝ F) (ι : M → F) (N : M → F)
    (x : M) (v : Fin (finrank ℝ E) → TangentSpace I x) :
    transverseForm (I := I) b ι N x v =
      b.det (Fin.cons (N x) fun i => (mfderiv I 𝓘(ℝ, F) ι x (v i) : F)) := rfl

/-- A nonzero alternating form of top degree does not vanish on a basis. -/
theorem alternatingMap_apply_basis_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (e : Basis (Fin n) ℝ V) {θ : V [⋀^Fin n]→ₗ[ℝ] ℝ} (hθ : θ ≠ 0) : θ e ≠ 0 := by
  intro h
  apply hθ
  rw [AlternatingMap.eq_smul_basis_det e θ, h, zero_smul]

/-- Two alternating forms of top degree whose values on a basis have a positive product span the
same ray. -/
theorem rayOfNeZero_eq_of_mul_pos {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (e : Basis (Fin n) ℝ V) {θ η : V [⋀^Fin n]→ₗ[ℝ] ℝ} (hθ : θ ≠ 0) (hη : η ≠ 0)
    (h : 0 < θ e * η e) : rayOfNeZero ℝ θ hθ = rayOfNeZero ℝ η hη := by
  rw [ray_eq_iff]
  have h1 : θ e ≠ 0 := alternatingMap_apply_basis_ne_zero e hθ
  have h2 : η = (η e / θ e) • θ := by
    have hη' := AlternatingMap.eq_smul_basis_det e η
    have hθ' := AlternatingMap.eq_smul_basis_det e θ
    calc η = η e • e.det := hη'
      _ = (η e / θ e) • (θ e • e.det) := by rw [smul_smul, div_mul_cancel₀ _ h1]
      _ = (η e / θ e) • θ := by rw [← hθ']
  rw [h2]
  refine SameRay.sameRay_pos_smul_right θ ?_
  have h3 : 0 < θ e * η e / (θ e) ^ 2 := div_pos h (by positivity)
  have h4 : θ e * η e / (θ e) ^ 2 = η e / θ e := by
    field_simp
  rwa [h4] at h3

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The form is not zero at a point where the differential of `ι` is injective and `N x` is not
in its range. -/
theorem transverseForm_ne_zero (b : Basis (Fin (finrank ℝ E + 1)) ℝ F) {ι : M → F} {N : M → F}
    {x : M} (hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) ι x))
    (hN : N x ∉ Set.range (mfderiv I 𝓘(ℝ, F) ι x)) : transverseForm (I := I) b ι N x ≠ 0 := by
  set e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  set L : TangentSpace I x →ₗ[ℝ] F := ContinuousLinearMap.toLinearMap
    (show TangentSpace I x →L[ℝ] F from mfderiv I 𝓘(ℝ, F) ι x)
  have hli : LinearIndependent ℝ (Fin.cons (N x) fun i => L (e i) : Fin (finrank ℝ E + 1) → F) := by
    rw [linearIndependent_finCons]
    refine ⟨e.linearIndependent.map' L (LinearMap.ker_eq_bot.2 hinj), ?_⟩
    have hspan : Submodule.span ℝ (Set.range fun i => L (e i)) = LinearMap.range L := by
      have : (Set.range fun i => L (e i)) = L '' Set.range e := by
        rw [← Set.range_comp]
        rfl
      rw [this, Submodule.span_image, e.span_eq, Submodule.map_top]
    rw [hspan]
    rintro ⟨v, hv⟩
    exact hN ⟨v, hv⟩
  have hdet : b.det (Fin.cons (N x) fun i => L (e i)) ≠ 0 := by
    have hcard : Fintype.card (Fin (finrank ℝ E + 1)) = finrank ℝ F := by
      rw [Fintype.card_fin, finrank_eq_card_basis b, Fintype.card_fin]
    have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
    exact (b.is_basis_iff_det.1 ⟨hli, hspan⟩).ne_zero
  intro h0
  apply hdet
  have := congrArg (fun θ : TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ => θ e) h0
  exact this

variable [IsManifold I 1 M]

omit [FiniteDimensional ℝ F] in
/-- The rays of the forms `transverseForm b ι N x` are locally constant in charts: this is the
continuity condition of an orientation of `M`. -/
theorem eventually_map_transverseForm (b : Basis (Fin (finrank ℝ E + 1)) ℝ F) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) {N : M → F} (hNc : Continuous N)
    (hne : ∀ x, transverseForm (I := I) b ι N x ≠ 0) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A
          (rayOfNeZero ℝ (transverseForm (I := I) b ι N x) (hne x)) =
          rayOfNeZero ℝ (transverseForm (I := I) b ι N x₀) (hne x₀) := by
  set e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) := finBasis ℝ E
  set L : M → E →L[ℝ] F :=
    inTangentCoordinates I 𝓘(ℝ, F) id ι (fun x => mfderiv I 𝓘(ℝ, F) ι x) x₀ with hL
  have hLc : ContinuousAt L x₀ :=
    ((hι x₀).mfderiv_const (m := 0) le_rfl).continuousAt
  have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have hLeq : ∀ x ∈ (chartAt H x₀).source, ∀ v : E,
      L x v = mfderiv I 𝓘(ℝ, F) ι x (tangentCoordChange I x₀ x x v) := by
    intro x hx v
    have h := inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, F)) id ι
      (fun x => mfderiv I 𝓘(ℝ, F) ι x) (x₀ := x₀) (x := x) hx (Set.mem_univ _)
    rw [hL, h, tangentBundleCore_coordChange_model_space]
    rfl
  set φ : M → ℝ := fun x => b.det (Fin.cons (N x) fun i => L x (e i)) with hφ
  have hφc : ContinuousAt φ x₀ := by
    have h1 : ContinuousAt (fun x => (Fin.cons (N x) fun i => L x (e i) :
        Fin (finrank ℝ E + 1) → F)) x₀ := by
      refine continuousAt_pi.2 fun j => ?_
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hNc.continuousAt
      · exact hLc.clm_apply continuousAt_const
    exact (continuous_basis_det b).continuousAt.comp h1
  have hφ0 : φ x₀ = transverseForm (I := I) b ι N x₀ e := by
    show b.det (Fin.cons (N x₀) fun i => L x₀ (e i)) =
      b.det (Fin.cons (N x₀) fun i => (mfderiv I 𝓘(ℝ, F) ι x₀ (e i) : F))
    congr 2
    funext i
    refine (hLeq x₀ (mem_chart_source H x₀) (e i)).trans ?_
    exact congrArg (mfderiv I 𝓘(ℝ, F) ι x₀)
      (tangentCoordChange_self (I := I) (mem_extChartAt_source x₀))
  have hφne : φ x₀ ≠ 0 := by
    rw [hφ0]
    exact alternatingMap_apply_basis_ne_zero e (hne x₀)
  have hpos : ∀ᶠ x in 𝓝 x₀, 0 < φ x * φ x₀ := by
    have h1 : ContinuousAt (fun x => φ x * φ x₀) x₀ := hφc.mul continuousAt_const
    have h2 : 0 < φ x₀ * φ x₀ := mul_self_pos.2 hφne
    exact h1.eventually (lt_mem_nhds h2)
  filter_upwards [hsrc, hpos] with x hx hxpos
  refine ⟨tangentCoordChangeEquiv hx, fun v => rfl, ?_⟩
  rw [_root_.Orientation.map_apply]
  refine rayOfNeZero_eq_of_mul_pos e _ _ ?_
  have hval : ((transverseForm (I := I) b ι N x).compLinearMap
      ((tangentCoordChangeEquiv (I := I) hx).symm : TangentSpace I x₀ →ₗ[ℝ] TangentSpace I x)) e
      = φ x := by
    rw [hφ]
    show b.det (Fin.cons (N x) fun i => (mfderiv I 𝓘(ℝ, F) ι x
      ((tangentCoordChangeEquiv (I := I) hx).symm (e i)) : F)) = _
    congr 2
    funext i
    exact (hLeq x hx (e i)).symm
  have hgoal : 0 < φ x * φ x₀ := hxpos
  rw [hφ0, ← hval] at hgoal
  exact hgoal

/-- **Orientation from a transverse vector field.**  Let `ι : M → F` be a `C¹` map of a manifold
of dimension `n` into a vector space with a basis `b` of `n + 1` vectors, with injective
differential at every point, and let `N : M → F` be a continuous map such that `N x` is never in
the range of the differential of `ι` at `x`.  The orientation of `M` at `x` is the ray of the
form `(v₁, …, vₙ) ↦ det_b (N x, dι v₁, …, dι vₙ)`. -/
def Orientation.ofTransverse (b : Basis (Fin (finrank ℝ E + 1)) ℝ F) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) {N : M → F} (hNc : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) ι x))
    (hN : ∀ x, N x ∉ Set.range (mfderiv I 𝓘(ℝ, F) ι x)) : Orientation I M where
  toFun x := rayOfNeZero ℝ (transverseForm (I := I) b ι N x)
    (transverseForm_ne_zero b (hinj x) (hN x))
  locally_const x₀ := eventually_map_transverseForm b hι hNc
    (fun x => transverseForm_ne_zero b (hinj x) (hN x)) x₀

/-- The value of the orientation from a transverse vector field. -/
theorem Orientation.ofTransverse_toFun (b : Basis (Fin (finrank ℝ E + 1)) ℝ F) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) {N : M → F} (hNc : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) ι x))
    (hN : ∀ x, N x ∉ Set.range (mfderiv I 𝓘(ℝ, F) ι x)) (x : M) :
    (Orientation.ofTransverse b hι hNc hinj hN).toFun x =
      rayOfNeZero ℝ (transverseForm (I := I) b ι N x)
        (transverseForm_ne_zero b (hinj x) (hN x)) := rfl

/-- Transport of the ray of a top-degree form along a linear equivalence `A`: if the form `η`
pulls back under `A` to a positive multiple of the form `θ`, then `A` carries the ray of `θ` to
the ray of `η`. -/
theorem reindex_map_rayOfNeZero_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {n : ℕ} (h : n = n) (A : V ≃ₗ[ℝ] W) {θ : V [⋀^Fin n]→ₗ[ℝ] ℝ}
    {η : W [⋀^Fin n]→ₗ[ℝ] ℝ} (hθ : θ ≠ 0) (hη : η ≠ 0) {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ v : Fin n → V, η (fun i => A (v i)) = c * θ v) :
    _root_.Orientation.reindex ℝ W (finCongr h)
        (_root_.Orientation.map (Fin n) A (rayOfNeZero ℝ θ hθ)) = rayOfNeZero ℝ η hη := by
  simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply]
  rw [_root_.Orientation.map_apply, ray_eq_iff]
  have h1 : η = c • θ.compLinearMap (A.symm : W →ₗ[ℝ] V) := by
    ext w
    have h2 := hcomp fun i => A.symm (w i)
    simp only [LinearEquiv.apply_symm_apply] at h2
    rw [h2]
    rfl
  rw [h1]
  exact SameRay.sameRay_pos_smul_right _ hc

section Symmetry

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I 1 M'] (b : Basis (Fin (finrank ℝ E + 1)) ℝ F)
  {ι : M → F} (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) {N : M → F} (hNc : Continuous N)
  (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) ι x))
  (hN : ∀ x, N x ∉ Set.range (mfderiv I 𝓘(ℝ, F) ι x))
  {ι' : M' → F} (hι' : ContMDiff I 𝓘(ℝ, F) 1 ι') {N' : M' → F} (hNc' : Continuous N')
  (hinj' : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) ι' x))
  (hN' : ∀ x, N' x ∉ Set.range (mfderiv I 𝓘(ℝ, F) ι' x))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold I 1 M'] in
include hι hι' in
/-- If a map `f : M → M'` between two manifolds immersed in `F` is induced by a linear map `R`
of `F`, then the differentials of the immersions intertwine the differential of `f` and `R`. -/
theorem mfderiv_comp_of_linear {f : M → M'} {x : M} (hf : MDifferentiableAt I I f x)
    (R : F →L[ℝ] F) (hR : ∀ y, ι' (f y) = R (ι y)) (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, F) ι' (f x) (mfderiv I I f x v) : F) = R (mfderiv I 𝓘(ℝ, F) ι x v) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, F) ι' (f x) := (hι' (f x)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt I 𝓘(ℝ, F) ι x := (hι x).mdifferentiableAt one_ne_zero
  have h3 : ι' ∘ f = R ∘ ι := funext hR
  have h4 := mfderiv_comp x h1 hf
  have h5 := mfderiv_comp x (R.mdifferentiableAt (x := ι x)) h2
  rw [h3, h5, R.mfderiv_eq] at h4
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] F => L v) h4).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold I 1 M'] in
include hι hι' in
/-- If a map `f : M → M'` between two manifolds immersed in `F` with transverse vector fields
is induced by a linear map `R` of `F` which carries the transverse vector at `x` to the
transverse vector at `f x`, then the form of `M'` at `f x` pulls back to the form of `M` at `x`
multiplied by the determinant of `R`. -/
theorem transverseForm_map_of_linear {f : M → M'} {x : M} (hf : MDifferentiableAt I I f x)
    (R : F →L[ℝ] F) (hR : ∀ y, ι' (f y) = R (ι y)) (hRN : N' (f x) = R (N x))
    (v : Fin (finrank ℝ E) → TangentSpace I x) :
    transverseForm (I := I) b ι' N' (f x) (fun i => mfderiv I I f x (v i)) =
      LinearMap.det (R : F →ₗ[ℝ] F) * transverseForm (I := I) b ι N x v := by
  rw [transverseForm_apply, transverseForm_apply, ← Basis.det_comp]
  congr 1
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hRN
  · exact mfderiv_comp_of_linear hι hι' hf R hR (v i)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I 1 M'] in
include hι hι' hinj in
/-- A map between two manifolds immersed in `F` which is induced by an invertible linear map of
`F` has injective differential. -/
theorem injective_mfderiv_of_linear {f : M → M'} {x : M} (hf : MDifferentiableAt I I f x)
    (R : F →L[ℝ] F) (hR : ∀ y, ι' (f y) = R (ι y))
    (hdet : LinearMap.det (R : F →ₗ[ℝ] F) ≠ 0) :
    Function.Injective (mfderiv I I f x) := by
  have hRinj : Function.Injective R := by
    have h1 := (LinearMap.equivOfDetNeZero (R : F →ₗ[ℝ] F) hdet).injective
    have h2 : ⇑(LinearMap.equivOfDetNeZero (R : F →ₗ[ℝ] F) hdet) = R := by
      funext w
      exact congrArg (fun L : F →ₗ[ℝ] F => L w) (LinearEquiv.coe_ofIsUnitDet _)
    rwa [h2] at h1
  intro v w hvw
  apply hinj x
  apply hRinj
  rw [← mfderiv_comp_of_linear hι hι' hf R hR v, ← mfderiv_comp_of_linear hι hι' hf R hR w,
    hvw]

/-- **Linear symmetries of positive determinant preserve the transverse orientation.**  Let `M`
and `M'` be immersed in `F` with transverse vector fields `N` and `N'`, and let `f : M → M'` be
induced by a linear map `R` of `F` of positive determinant with `N' (f x) = R (N x)`.  Then `f`
preserves the orientations given by the transverse fields at `x`. -/
theorem Orientation.preservesAt_ofTransverse_of_det_pos {f : M → M'} {x : M}
    (hf : MDifferentiableAt I I f x) (R : F →L[ℝ] F) (hR : ∀ y, ι' (f y) = R (ι y))
    (hRN : N' (f x) = R (N x)) (hdet : 0 < LinearMap.det (R : F →ₗ[ℝ] F)) :
    (Orientation.ofTransverse b hι hNc hinj hN).PreservesAt
      (Orientation.ofTransverse b hι' hNc' hinj' hN') f x := by
  have hfinj := injective_mfderiv_of_linear hι hinj hι' hf R hR hdet.ne'
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I (f x)) := inferInstanceAs (FiniteDimensional ℝ E)
  let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x) :=
    LinearMap.linearEquivOfInjective
      (ContinuousLinearMap.toLinearMap (mfderiv I I f x)) hfinj rfl
  refine ⟨A, fun v => LinearMap.linearEquivOfInjective_apply hfinj rfl v, ?_⟩
  exact reindex_map_rayOfNeZero_eq _ A _ _ hdet
    (fun v => transverseForm_map_of_linear b hι hι' hf R hR hRN v)

/-- **Linear symmetries of negative determinant reverse the transverse orientation.**  As
`Manifold.Orientation.preservesAt_ofTransverse_of_det_pos`, for a linear map of negative
determinant: `f` carries the orientation of `M` at `x` to the opposite of the orientation of
`M'` at `f x`. -/
theorem Orientation.preservesAt_neg_ofTransverse_of_det_neg {f : M → M'} {x : M}
    (hf : MDifferentiableAt I I f x) (R : F →L[ℝ] F) (hR : ∀ y, ι' (f y) = R (ι y))
    (hRN : N' (f x) = R (N x)) (hdet : LinearMap.det (R : F →ₗ[ℝ] F) < 0) :
    (Orientation.ofTransverse b hι hNc hinj hN).PreservesAt
      (-Orientation.ofTransverse b hι' hNc' hinj' hN') f x := by
  have hfinj := injective_mfderiv_of_linear hι hinj hι' hf R hR hdet.ne
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I (f x)) := inferInstanceAs (FiniteDimensional ℝ E)
  let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x) :=
    LinearMap.linearEquivOfInjective
      (ContinuousLinearMap.toLinearMap (mfderiv I I f x)) hfinj rfl
  refine ⟨A, fun v => LinearMap.linearEquivOfInjective_apply hfinj rfl v, ?_⟩
  have hne := transverseForm_ne_zero (I := I) b (hinj' (f x)) (hN' (f x))
  show _ = -rayOfNeZero ℝ (transverseForm (I := I) b ι' N' (f x)) hne
  rw [neg_rayOfNeZero]
  refine reindex_map_rayOfNeZero_eq _ A _ _ (neg_pos.2 hdet) (fun v => ?_)
  have h1 := transverseForm_map_of_linear b hι hι' hf R hR hRN v
  show -(transverseForm (I := I) b ι' N' (f x) fun i => mfderiv I I f x (v i)) = _
  rw [h1]
  exact (neg_mul _ _).symm

end Symmetry

end Manifold
