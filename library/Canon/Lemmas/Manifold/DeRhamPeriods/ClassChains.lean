/-
Chains of simplices of class `C^r` and integrals over them.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Naturality

/-!
# Integrals over simplices of class `C¹`

The integral of a form over any simplex is that of the form on the derivatives within the affine
simplex; on smooth
chains it is the integral over smooth chains, it only depends on the values of the simplex, and
for simplices of class `C¹` it is natural in differentiable maps.

## Main definitions

* `Manifold.DeRhamPeriods.readAffine σ`: a simplex in affine coordinates.
* `Manifold.DeRhamPeriods.formIntegral I η`: the integral of a form over chains.

## Main results

* `Manifold.DeRhamPeriods.formIntegral_eq_schainIntegral`
* `Manifold.DeRhamPeriods.formIntegral_push`
-/

open Set Finsupp SingularSubdivision MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {r : WithTop ℕ∞} {k : ℕ}

open Classical in
/-- A simplex read in affine coordinates, with the value at a vertex off the affine simplex. -/
def readAffine (σ : C(Splx k, M)) (x : Fin k → ℝ) : M :=
  if h : x ∈ affineSimplex k then σ (affineSimplex.toStdSimplex ⟨x, h⟩)
  else σ (stdSimplex.vertex 0)

omit [ChartedSpace H M] in
/-- The reading on the affine simplex. -/
theorem readAffine_of_mem (σ : C(Splx k, M)) {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) :
    readAffine σ x = σ (affineSimplex.toStdSimplex ⟨x, hx⟩) :=
  dif_pos hx

variable (I) in
/-- The integral of a form over chains of simplices, with derivatives within the affine simplex. -/
def formIntegral (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : SChain M k →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun σ => ∫ x in affineSimplex k, η (readAffine σ x) fun j =>
    mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (readAffine σ) (affineSimplex k) x (Pi.single j (1 : ℝ))

/-- The integral over a single simplex, read by any map which agrees with it. -/
theorem formIntegral_single (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) {σ : C(Splx k, M)}
    (a : ℤ) {f : (Fin k → ℝ) → M}
    (hf : ∀ x (hx : x ∈ affineSimplex k), f x = σ (affineSimplex.toStdSimplex ⟨x, hx⟩)) :
    formIntegral I η (single σ a) = a • ∫ x in affineSimplex k, η (f x) fun j =>
      mfderivWithin 𝓘(ℝ, Fin k → ℝ) I f (affineSimplex k) x (Pi.single j (1 : ℝ)) := by
  rw [formIntegral, linearCombination_single]
  refine congrArg (a • ·) (setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet
    fun x hx => ?_)
  have he : ∀ y ∈ affineSimplex k, readAffine σ y = f y := fun y hy =>
    (readAffine_of_mem σ hy).trans (hf y hy).symm
  refine Eq.trans ?_ (form_apply_congr_point η (he x hx) _)
  refine congrArg (η (readAffine σ x)) (funext fun j => ?_)
  exact congrArg (fun L : (Fin k → ℝ) →L[ℝ] E => L (Pi.single j 1))
    (mfderivWithin_congr he (he x hx))

/-- The integral over smooth chains. -/
theorem formIntegral_eq_schainIntegral (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    {c : SChain M k} (hc : c ∈ smoothChains I M k) :
    formIntegral I η c = schainIntegral I η c := by
  simp only [formIntegral, schainIntegral, linearCombination_apply]
  refine Finset.sum_congr rfl fun σ hσ => congrArg (c σ • ·) ?_
  refine Eq.trans ?_ (dif_pos (hc hσ)).symm
  rfl

/-- The reading of a simplex of class `C¹` is differentiable within the affine simplex. -/
theorem mdifferentiableWithinAt_readAffine (hr : r ≠ 0) {σ : C(Splx k, M)}
    (hσ : σ ∈ smoothMapsOfClass I M r k) {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) :
    MDifferentiableWithinAt 𝓘(ℝ, Fin k → ℝ) I (readAffine σ) (affineSimplex k) x := by
  obtain ⟨U, g, hU, hsub, hg, hσg⟩ := hσ
  have h : ∀ y ∈ affineSimplex k, readAffine σ y =
      (g ∘ fun y => (Fin.cons (1 - ∑ j, y j) y : Fin (k + 1) → ℝ)) y := fun y hy =>
    (readAffine_of_mem σ hy).trans (hσg (affineSimplex.toStdSimplex ⟨y, hy⟩)).symm
  exact (((hg.mdifferentiableOn hr).comp ((AffineSimplex.contDiff_cons k).contMDiff.mdifferentiable
    (by simp)).mdifferentiableOn fun y hy =>
      hsub (affineSimplex.toStdSimplex ⟨y, hy⟩).2) x hx).congr h (h x hx)

/-- **The integral is natural**: over the image of a chain of class `C¹` it is the integral of the
pull-back. -/
theorem formIntegral_push (hr : r ≠ 0) {φ : C(M, N)} (hφ : MDifferentiable I J φ)
    (η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ) {c : SChain M k}
    (hc : c ∈ supported ℤ ℤ (smoothMapsOfClass I M r k)) :
    formIntegral J η (push φ k c) = formIntegral I (pullback I J φ η) c := by
  rw [supported_eq_span_single] at hc
  refine LinearMap.eqOn_span (f := formIntegral J η ∘ₗ push φ k)
    (g := formIntegral I (pullback I J φ η)) ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  show formIntegral J η (push φ k (single σ 1)) = formIntegral I _ (single σ 1)
  rw [push_single, formIntegral_single η (σ := φ.comp σ) 1 (f := φ ∘ readAffine σ)
    fun x hx => congrArg φ (readAffine_of_mem σ hx)]
  refine Eq.trans ?_ (formIntegral_single (pullback I J φ η) 1 (f := readAffine σ)
    fun x hx => readAffine_of_mem σ hx).symm
  refine congrArg ((1 : ℤ) • ·) (setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet
    fun x hx => ?_)
  show _ = pullback I J φ η (readAffine σ x) _
  rw [pullback_apply]
  refine congrArg (η (φ (readAffine σ x))) (funext fun j => ?_)
  exact congrArg (fun L : (Fin k → ℝ) →L[ℝ] E' => L (Pi.single j 1))
    (mfderiv_comp_mfderivWithin x (hφ _) (mdifferentiableWithinAt_readAffine hr hσ hx)
      (AffineSimplex.uniqueMDiffWithinAt hx))

end Manifold.DeRhamPeriods
