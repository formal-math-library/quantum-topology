/-
Tangent bundles as images of smooth families of projections.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Pontryagin.Transform
import Canon.Lemmas.Manifold.Pontryagin.UniversalForm
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Trace

/-!
# The tangent bundle as a smooth family of projections

A smooth injection of the tangent bundle of a manifold into a trivial bundle with a smooth left
inverse gives a smooth family `Π` of projections, and `-tr (Π (dΠ)⁴) / 8π²` is a closed four-form,
the Pontryagin form of the connection which the projection induces.  Two such data give forms
which differ by an exact one.

## Main definitions

* `Manifold.TangentData I M F`: the injection and its left inverse.
* `Manifold.TangentData.form`: the four-form.

## Main results

* `Manifold.TangentData.extDeriv_form`: the form is closed.
* `Manifold.TangentData.exists_form_sub_eq_extDeriv`: comparison of two data.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth injection of the tangent bundle into the trivial bundle with fibre `F`, with a smooth
left inverse.  Smoothness is that of the coordinates in the chart at each point. -/
structure TangentData where
  /-- The injection at a point. -/
  incl : M → E →L[ℝ] F
  /-- The left inverse at a point. -/
  proj : M → F →L[ℝ] E
  proj_incl : ∀ x v, proj x (incl x v) = v
  smooth_incl : ∀ x₀, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
    (fun x => (incl x).comp (tangentCoordChange I x₀ x x)) x₀
  smooth_proj : ∀ x₀, ContMDiffAt I 𝓘(ℝ, F →L[ℝ] E) ∞
    (fun x => (tangentCoordChange I x x₀ x).comp (proj x)) x₀

variable {I M F}

omit [IsManifold I ∞ M] in
/-- The differential of a map into a normed space, read in the chart at the point. -/
theorem mfderiv_apply_eq_fderivWithin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (u : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, V) f x u =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) u := by
  rw [hf.mfderiv]
  rfl

omit [IsManifold I ∞ M] in
/-- A differentiable map read in the chart at the point is differentiable within the range of the
model. -/
theorem differentiableWithinAt_comp_extChartAt_symm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    DifferentiableWithinAt ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) :=
  ((mdifferentiableAt_iff f x).1 hf).2

omit [IsManifold I ∞ M] in
/-- The differential of a family of idempotents is tangent to the idempotents. -/
theorem tangent_mfderiv_of_isIdempotent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f : M → A} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, A) f x) (h : ∀ y, f y * f y = f y)
    (u : TangentSpace I x) :
    f x * (show A from mfderiv I 𝓘(ℝ, A) f x u) + (show A from mfderiv I 𝓘(ℝ, A) f x u) * f x =
      (show A from mfderiv I 𝓘(ℝ, A) f x u) := by
  set e := extChartAt I x
  set D := fderivWithin ℝ (f ∘ e.symm) (range I) (e x)
  have hD : (show A from mfderiv I 𝓘(ℝ, A) f x u) = D u := mfderiv_apply_eq_fderivWithin hf u
  have hd : HasFDerivWithinAt (f ∘ e.symm) D (range I) (e x) :=
    (differentiableWithinAt_comp_extChartAt_symm hf).hasFDerivWithinAt
  have h2 : ((f ∘ e.symm) * (f ∘ e.symm) : E → A) = f ∘ e.symm := funext fun z => h _
  have h3 := (hd.mul' hd).fderivWithin (I.uniqueDiffOn _ (mem_range_self _))
  rw [h2] at h3
  have h4 := congrArg (fun L : E →L[ℝ] A => L u) h3
  simp only [Function.comp_apply, e, extChartAt_to_inv] at h4
  rw [hD]
  exact h4.symm

omit [IsManifold I ∞ M] in
/-- A map out of a product assembled from two smooth families of maps depends smoothly on the
point. -/
theorem contMDiff_comp_coprod {F' G K : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (i : G →L[ℝ] K) {P : M → F →L[ℝ] G} {Q : M → F' →L[ℝ] G}
    (hP : ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ P) (hQ : ContMDiff I 𝓘(ℝ, F' →L[ℝ] G) ∞ Q) :
    ContMDiff I 𝓘(ℝ, F × F' →L[ℝ] K) ∞ fun x => i.comp ((P x).coprod (Q x)) := by
  have heq : (fun x => i.comp ((P x).coprod (Q x))) = fun x =>
      i.comp ((P x).comp (ContinuousLinearMap.fst ℝ F F') +
        (Q x).comp (ContinuousLinearMap.snd ℝ F F')) :=
    funext fun x => ContinuousLinearMap.ext fun w => by simp
  rw [heq]
  exact contMDiff_const.clm_comp
    (ContMDiff.add (hP.clm_comp contMDiff_const) (hQ.clm_comp contMDiff_const))

omit [IsManifold I ∞ M] in
/-- A pull-back of positive degree vanishes where the differential of the map does. -/
theorem pullback_eq_zero_of_mfderiv_eq_zero {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (τ : (p : P) → TangentSpace 𝓘(ℝ, P) p [⋀^Fin (k + 1)]→L[ℝ] V) {g : M → P} {x : M}
    (h : mfderiv I 𝓘(ℝ, P) g x = 0) : pullback I 𝓘(ℝ, P) g τ x = 0 := by
  ext v
  refine (τ (g x)).map_coord_zero (m := fun i => mfderiv I 𝓘(ℝ, P) g x (v i)) (0 : Fin (k + 1)) ?_
  rw [h]
  rfl

namespace TangentData

variable (D : TangentData I M F)

/-- The family of projections. -/
def projector (x : M) : F →L[ℝ] F := (D.incl x).comp (D.proj x)

/-- The projections are idempotent. -/
theorem projector_mul_self (x : M) : D.projector x * D.projector x = D.projector x :=
  ContinuousLinearMap.ext fun w => congrArg (D.incl x) (D.proj_incl x (D.proj x w))

/-- A composite of the injection of one datum and the left inverse of another is smooth. -/
theorem contMDiff_incl_comp_proj {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (D' : TangentData I M F') :
    ContMDiff I 𝓘(ℝ, F →L[ℝ] F') ∞ fun x => (D'.incl x).comp (D.proj x) := fun x₀ => by
  refine ((D'.smooth_incl x₀).clm_comp (D.smooth_proj x₀)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source x₀)]
    with x hx
  ext w
  show D'.incl x (D.proj x w) =
    D'.incl x (tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x (D.proj x w)))
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩,
    tangentCoordChange_self (mem_extChartAt_source x)]

/-- The projections depend smoothly on the point. -/
theorem contMDiff_projector : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ D.projector :=
  D.contMDiff_incl_comp_proj D


variable [FiniteDimensional ℝ F]

/-- The pull-back of the universal form by the projections. -/
def traceForm (x : M) : TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ :=
  pullback I 𝓘(ℝ, F →L[ℝ] F) D.projector
    (fun a => (show (F →L[ℝ] F) [⋀^Fin 4]→L[ℝ] ℝ from idemForm (clmTrace F) a)) x

/-- **The Pontryagin form** `-tr (Π (dΠ)⁴) / 8π²` of the data. -/
def form : (x : M) → TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (8 * Real.pi ^ 2)) : ℝ) • D.traceForm

/-- The universal form is smooth. -/
theorem isSmoothForm_idemForm :
    IsSmoothForm 𝓘(ℝ, F →L[ℝ] F) (M := F →L[ℝ] F) fun a =>
      (show (F →L[ℝ] F) [⋀^Fin 4]→L[ℝ] ℝ from idemForm (clmTrace F) a) :=
  (isSmoothForm_self_iff _).2 (idemForm (clmTrace F)).contDiff

/-- The pull-back of the universal form is smooth. -/
theorem isSmoothForm_traceForm : IsSmoothForm I D.traceForm :=
  isSmoothForm_idemForm.pullback D.contMDiff_projector

/-- The Pontryagin form is smooth. -/
theorem isSmoothForm_form : IsSmoothForm I D.form :=
  D.isSmoothForm_traceForm.const_smul _

/-- The pull-back of the universal form is closed. -/
theorem extDeriv_traceForm : extDeriv I D.traceForm = 0 := by
  rw [show D.traceForm = pullback I 𝓘(ℝ, F →L[ℝ] F) D.projector _ from rfl,
    extDeriv_pullback isSmoothForm_idemForm D.contMDiff_projector, extDeriv_self]
  funext x
  ext v
  exact extDeriv_idemForm_eq_zero (clmTrace F) clmTrace_mul_comm (D.projector_mul_self x)
    fun i => tangent_mfderiv_of_isIdempotent
      ((D.contMDiff_projector x).mdifferentiableAt (by simp)) D.projector_mul_self (v i)

/-- **The Pontryagin form is closed.** -/
theorem extDeriv_form : extDeriv I D.form = 0 := by
  rw [form, extDeriv_smul, extDeriv_traceForm, smul_zero]

/-- The form vanishes where the differential of the projections does. -/
theorem form_eq_zero_of_mfderiv_eq_zero {x : M}
    (h : mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x = 0) : D.form x = 0 := by
  ext v
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector x)
    (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x (v i)) = 0
  have h0 : (fun i => (show F →L[ℝ] F from mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x (v i))) =
      fun _ => 0 := funext fun i => by rw [h]; rfl
  erw [h0]
  rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 4) rfl, mul_zero]

/-- The form vanishes where the projections are locally constant. -/
theorem form_eq_zero_of_eventually_eq {x : M} (h : ∀ᶠ y in 𝓝 x, D.projector y = D.projector x) :
    D.form x = 0 := by
  refine D.form_eq_zero_of_mfderiv_eq_zero ?_
  have h' : D.projector =ᶠ[𝓝 x] fun _ => D.projector x := h
  rw [h'.mfderiv_eq]
  exact mfderiv_const

section Block

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- An endomorphism with values in a subspace is compressed to it with the same universal form. -/
theorem idemForm_compress (i : F →L[ℝ] G) (p : G →L[ℝ] F) {a : G →L[ℝ] G}
    {h : Fin 4 → G →L[ℝ] G} (ha : i.comp (p.comp a) = a) (hh : ∀ k, i.comp (p.comp (h k)) = h k) :
    idemForm (clmTrace G) a h =
      idemForm (clmTrace F) (p.comp (a.comp i)) fun k => p.comp ((h k).comp i) := by
  refine idemForm_eq_of_map (clmTrace G) (clmTrace F) (fun X => p.comp (X.comp i))
    (fun X => i.comp (p.comp X) = X) (fun X Y hX _ => ?_) (fun X Y _ hY => ?_) (fun X hX => ?_)
    ha hh
  · ext w
    exact congrArg (fun L : G →L[ℝ] G => L (Y w)) hX
  · ext w
    show p (X (Y (i w))) = p (X (i (p (Y (i w)))))
    rw [show i (p (Y (i w))) = Y (i w) from congrArg (fun L : G →L[ℝ] G => L (i w)) hY]
  · rw [clmTrace_apply, clmTrace_apply]
    conv_lhs => rw [← hX]
    exact LinearMap.trace_comp_comm' ((p.comp X : G →L[ℝ] F) : G →ₗ[ℝ] F) (i : F →ₗ[ℝ] G)

omit [IsManifold I ∞ M] in
/-- The universal form pulled back by a family with values in a subspace is that of the compressed
family. -/
theorem pullback_idemForm_compress (i : F →L[ℝ] G) (p : G →L[ℝ] F) {q : M → G →L[ℝ] G} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, G →L[ℝ] G) q x) (h : ∀ y, i.comp (p.comp (q y)) = q y)
    {f : M → F →L[ℝ] F} (hf : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) f x)
    (hfq : ∀ y, p.comp ((q y).comp i) = f y) (v : Fin 4 → TangentSpace I x) :
    idemForm (clmTrace G) (q x) (fun k => mfderiv I 𝓘(ℝ, G →L[ℝ] G) q x (v k)) =
      idemForm (clmTrace F) (f x) (fun k => mfderiv I 𝓘(ℝ, F →L[ℝ] F) f x (v k)) := by
  set e := extChartAt I x
  have hu := I.uniqueDiffOn (e x) (mem_range_self _)
  have hd := differentiableWithinAt_comp_extChartAt_symm hq
  let C : (G →L[ℝ] G) →L[ℝ] (G →L[ℝ] G) :=
    ContinuousLinearMap.compL ℝ G G G (i.comp p)
  let K : (G →L[ℝ] G) →L[ℝ] (F →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ F G F p).comp ((ContinuousLinearMap.compL ℝ F G G).flip i)
  have hC : ∀ u, C (fderivWithin ℝ (q ∘ e.symm) (range I) (e x) u) =
      fderivWithin ℝ (q ∘ e.symm) (range I) (e x) u := fun u => by
    have h1 := (C.hasFDerivAt.comp_hasFDerivWithinAt (e x) hd.hasFDerivWithinAt).fderivWithin hu
    rw [show C ∘ (q ∘ e.symm) = q ∘ e.symm from funext fun z => h (e.symm z)] at h1
    exact (congrArg (fun L : E →L[ℝ] G →L[ℝ] G => L u) h1).symm
  have hK : ∀ u, K (fderivWithin ℝ (q ∘ e.symm) (range I) (e x) u) =
      fderivWithin ℝ (f ∘ e.symm) (range I) (e x) u := fun u => by
    have h1 := (K.hasFDerivAt.comp_hasFDerivWithinAt (e x) hd.hasFDerivWithinAt).fderivWithin hu
    rw [show K ∘ (q ∘ e.symm) = f ∘ e.symm from funext fun z => hfq (e.symm z)] at h1
    exact (congrArg (fun L : E →L[ℝ] F →L[ℝ] F => L u) h1).symm
  simp only [mfderiv_apply_eq_fderivWithin hq, mfderiv_apply_eq_fderivWithin hf]
  refine (idemForm_compress i p (h x) fun k => hC (v k)).trans ?_
  rw [hfq x]
  congr 1
  exact funext fun k => hK (v k)

/-- The two projections of the homotopy between two data, side by side in the sum of the fibres. -/
def pair (D' : TangentData I M F') (x : M) :
    (F × F' →L[ℝ] F × F') × (F × F' →L[ℝ] F × F') :=
  (((ContinuousLinearMap.inl ℝ F F').comp (D.incl x)).comp
      ((D.proj x).coprod (D'.proj x)),
    ((ContinuousLinearMap.inr ℝ F F').comp (D'.incl x)).comp
      ((D.proj x).coprod (D'.proj x)))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] in
/-- The pair in terms of the four composites. -/
theorem pair_eq (D' : TangentData I M F') (x : M) :
    D.pair D' x =
      ((ContinuousLinearMap.inl ℝ F F').comp ((D.projector x).coprod
          ((D.incl x).comp (D'.proj x))),
        (ContinuousLinearMap.inr ℝ F F').comp (((D'.incl x).comp (D.proj x)).coprod
          (D'.projector x))) := by
  refine Prod.ext ?_ ?_ <;> refine ContinuousLinearMap.ext fun w => ?_ <;>
    simp [pair, projector, map_add]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] in
/-- The pair depends smoothly on the point. -/
theorem contMDiff_pair (D' : TangentData I M F') :
    ContMDiff I 𝓘(ℝ, (F × F' →L[ℝ] F × F') × (F × F' →L[ℝ] F × F')) ∞ (D.pair D') := by
  rw [funext (D.pair_eq D')]
  exact (contMDiff_comp_coprod _ D.contMDiff_projector
      (D'.contMDiff_incl_comp_proj D)).prodMk_space
    (contMDiff_comp_coprod _ (D.contMDiff_incl_comp_proj D') D'.contMDiff_projector)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] in
/-- The segment between the two projections consists of idempotents. -/
theorem isIdemSegment_pair (D' : TangentData I M F') (x : M) : IsIdemSegment (D.pair D' x) := by
  intro s
  refine ContinuousLinearMap.ext fun w => ?_
  have hL : ∀ v : E, (D.proj x).coprod (D'.proj x)
      ((1 - s) • ((D.incl x v, (0 : F'))) + s • (((0 : F), D'.incl x v))) = v := fun v => by
    simp [D.proj_incl, D'.proj_incl, ← add_smul]
  have heq : ∀ w, segmentAt s (D.pair D' x) w =
      (1 - s) • ((D.incl x ((D.proj x).coprod (D'.proj x) w), (0 : F'))) +
        s • (((0 : F), D'.incl x ((D.proj x).coprod (D'.proj x) w))) := fun w => by
    simp [segmentAt_apply, pair, sub_smul]
    module
  show segmentAt s (D.pair D' x) (segmentAt s (D.pair D' x) w) = segmentAt s (D.pair D' x) w
  simp only [heq, hL]

/-- **Comparison of two data**: the two forms differ by the exterior derivative of a smooth form,
which vanishes where the two projections and the two mixed composites are locally constant. -/
theorem exists_form_sub_eq_extDeriv (D' : TangentData I M F') :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ,
      IsSmoothForm I η ∧ D'.form - D.form = extDeriv I η ∧
      ∀ x, (∀ᶠ y in 𝓝 x, D.projector y = D.projector x ∧ D'.projector y = D'.projector x ∧
        (D.incl y).comp (D'.proj y) = (D.incl x).comp (D'.proj x) ∧
        (D'.incl y).comp (D.proj y) = (D'.incl x).comp (D.proj x)) → η x = 0 := by
  set P := (F × F' →L[ℝ] F × F') × (F × F' →L[ℝ] F × F')
  set g := D.pair D'
  have hg := D.contMDiff_pair D'
  let τ : (p : P) → TangentSpace 𝓘(ℝ, P) p [⋀^Fin 3]→L[ℝ] ℝ := fun p =>
    (show P [⋀^Fin 3]→L[ℝ] ℝ from transgression (clmTrace (F × F')) p)
  have hτ : IsSmoothForm 𝓘(ℝ, P) τ := (isSmoothForm_self_iff _).2 (contDiff_transgression _)
  refine ⟨(-(1 / (8 * Real.pi ^ 2)) : ℝ) • pullback I 𝓘(ℝ, P) g τ, fun x₀ => ?_, ?_,
    fun x hx => ?_⟩
  · exact (hτ.pullback hg).const_smul (-(1 / (8 * Real.pi ^ 2)) : ℝ) x₀
  · rw [extDeriv_smul, extDeriv_pullback hτ hg, extDeriv_self, form, form]
    funext x
    ext v
    show -(1 / (8 * Real.pi ^ 2)) * D'.traceForm x v - -(1 / (8 * Real.pi ^ 2)) * D.traceForm x v =
      -(1 / (8 * Real.pi ^ 2)) * _
    rw [← mul_sub]
    congr 1
    have hgd : MDifferentiableAt I 𝓘(ℝ, P) g x := (hg x).mdifferentiableAt (by simp)
    have hs : ∀ (s : ℝ) (u : TangentSpace I x), mfderiv I 𝓘(ℝ, F × F' →L[ℝ] F × F')
        (fun y => segmentAt s (g y)) x u = segmentAt s (mfderiv I 𝓘(ℝ, P) g x u) := fun s u => by
      have h1 := (segmentAt s (A := F × F' →L[ℝ] F × F')).hasFDerivAt.comp_hasFDerivWithinAt
        (extChartAt I x x) (differentiableWithinAt_comp_extChartAt_symm hgd).hasFDerivWithinAt
      rw [mfderiv_apply_eq_fderivWithin hgd, mfderiv_apply_eq_fderivWithin
        (f := fun y => segmentAt s (g y))
        ((segmentAt s (A := F × F' →L[ℝ] F × F')).contMDiff.comp hg x |>.mdifferentiableAt
          (by simp : (∞ : ℕ∞ω) ≠ 0))]
      exact congrArg (fun L : E →L[ℝ] _ => L u)
        (h1.fderivWithin (I.uniqueDiffOn _ (mem_range_self _)))
    have key := extDeriv_transgression (clmTrace (F × F')) clmTrace_mul_comm
      (D.isIdemSegment_pair D' x) (v := fun i => mfderiv I 𝓘(ℝ, P) g x (v i))
      fun s i => by
        rw [← hs]
        exact tangent_mfderiv_of_isIdempotent
          ((((segmentAt s (A := F × F' →L[ℝ] F × F')).contMDiff).comp hg x).mdifferentiableAt
            (by simp)) (fun y => D.isIdemSegment_pair D' y s) (v i)
    refine Eq.trans ?_ key.symm
    have h0 : ∀ u, (mfderiv I 𝓘(ℝ, P) g x u).1 =
        mfderiv I 𝓘(ℝ, F × F' →L[ℝ] F × F') (fun y => (g y).1) x u := fun u => by
      have e : (fun y => segmentAt 0 (g y)) = fun y => (g y).1 := funext fun y => by simp
      have e2 : ∀ q : P, segmentAt 0 q = q.1 := fun q => by simp
      exact (e2 _).symm.trans ((hs 0 u).symm.trans (by rw [e]; rfl))
    have h1 : ∀ u, (mfderiv I 𝓘(ℝ, P) g x u).2 =
        mfderiv I 𝓘(ℝ, F × F' →L[ℝ] F × F') (fun y => (g y).2) x u := fun u => by
      have e : (fun y => segmentAt 1 (g y)) = fun y => (g y).2 := funext fun y => by simp
      have e2 : ∀ q : P, segmentAt 1 q = q.2 := fun q => by simp
      exact (e2 _).symm.trans ((hs 1 u).symm.trans (by rw [e]; rfl))
    have hp₁ : MDifferentiableAt I 𝓘(ℝ, F × F' →L[ℝ] F × F') (fun y => (g y).1) x :=
      ((ContinuousLinearMap.fst ℝ _ _).contMDiff.comp hg x).mdifferentiableAt (by simp)
    have hp₂ : MDifferentiableAt I 𝓘(ℝ, F × F' →L[ℝ] F × F') (fun y => (g y).2) x :=
      ((ContinuousLinearMap.snd ℝ _ _).contMDiff.comp hg x).mdifferentiableAt (by simp)
    show (D'.traceForm x v - D.traceForm x v : ℝ) = _
    simp only [h0, h1]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact (pullback_idemForm_compress (ContinuousLinearMap.inr ℝ F F')
        (ContinuousLinearMap.snd ℝ F F') hp₂
        (fun y => ContinuousLinearMap.ext fun w => by simp [g, pair])
        ((D'.contMDiff_projector x).mdifferentiableAt (by simp))
        (fun y => ContinuousLinearMap.ext fun w => by simp [g, pair, projector]) v).symm
    · exact (pullback_idemForm_compress (ContinuousLinearMap.inl ℝ F F')
        (ContinuousLinearMap.fst ℝ F F') hp₁
        (fun y => ContinuousLinearMap.ext fun w => by simp [g, pair])
        ((D.contMDiff_projector x).mdifferentiableAt (by simp))
        (fun y => ContinuousLinearMap.ext fun w => by simp [g, pair, projector]) v).symm
  · have hc : ∀ᶠ y in 𝓝 x, g y = g x := hx.mono fun y hy => by
      simp only [g, D.pair_eq D', hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    have hm : mfderiv I 𝓘(ℝ, P) g x = 0 := by
      have hc' : g =ᶠ[𝓝 x] fun _ => g x := hc
      rw [hc'.mfderiv_eq]
      exact mfderiv_const
    rw [Pi.smul_apply, pullback_eq_zero_of_mfderiv_eq_zero τ hm, smul_zero]

end Block

end TangentData

end Manifold

end
