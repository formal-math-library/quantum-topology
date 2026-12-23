/-
A Riemann surface with boundary and the opposite complex structure.
-/
import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The opposite of a Riemann surface with boundary

The charts of a Riemann surface with boundary followed by the reflection `z ↦ -z̄` of the half-plane
make the same space into a Riemann surface with boundary, with the opposite complex structure.

## Main definitions

* `BorderedRiemannSurface.OppositeSurface S`: the opposite surface.
* `BorderedRiemannSurface.toOpposite S`: the identity, as a diffeomorphism to it.
-/

open EuclideanHalfSpace Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BorderedRiemannSurface

/-- The reflection of the plane in the first axis. -/
def reflection : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
    ![EuclideanSpace.proj 0, -EuclideanSpace.proj 1])

theorem reflection_apply (v : EuclideanSpace ℝ (Fin 2)) : reflection v = !₂[v 0, -v 1] := by
  ext i
  fin_cases i <;> simp [reflection]

theorem reflection_reflection (v : EuclideanSpace ℝ (Fin 2)) : reflection (reflection v) = v := by
  ext i
  fin_cases i <;> simp [reflection_apply]

theorem reflection_nonneg (v : EuclideanHalfSpace 2) : 0 ≤ reflection v.val 0 := by
  rw [reflection_apply]
  exact v.2

theorem continuous_reflection : Continuous fun v : EuclideanHalfSpace 2 =>
    (⟨reflection v.val, reflection_nonneg v⟩ : EuclideanHalfSpace 2) :=
  continuous_induced_rng.2 (reflection.continuous.comp continuous_subtype_val)

/-- The reflection of the half-plane. -/
def halfReflection : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun v := ⟨reflection v.val, reflection_nonneg v⟩
  invFun v := ⟨reflection v.val, reflection_nonneg v⟩
  left_inv v := Subtype.ext (reflection_reflection v.val)
  right_inv v := Subtype.ext (reflection_reflection v.val)
  continuous_toFun := continuous_reflection
  continuous_invFun := continuous_reflection

theorem toComplex_halfReflection (v : EuclideanHalfSpace 2) :
    toComplex (halfReflection v) = -conj (toComplex v) := by
  have h : (halfReflection v).val = !₂[v.val 0, -v.val 1] := reflection_apply v.val
  apply Complex.ext <;> simp [toComplex, h]

/-- In the model plane the reflection is linear. -/
theorem model_halfReflection {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (halfReflection ((𝓡∂ 2).symm v)) = reflection v :=
  congrArg reflection ((𝓡∂ 2).right_inv hv)

/-- The reflection of the half-plane is smooth. -/
theorem halfReflection_mem_contDiffGroupoid :
    halfReflection.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡∂ 2) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have h : ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ halfReflection ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) :=
    reflection.contDiff.contDiffOn.congr fun v hv => model_halfReflection hv
  exact ⟨h.mono inter_subset_right, h.mono inter_subset_right⟩

variable (S : Type*)

/-- **The opposite surface**: the same points, to carry the opposite complex structure. -/
def OppositeSurface : Type _ := S

variable [TopologicalSpace S]

/-- The topology of the opposite surface is that of the surface. -/
instance : TopologicalSpace (OppositeSurface S) := ‹TopologicalSpace S›

instance [CompactSpace S] : CompactSpace (OppositeSurface S) := ‹CompactSpace S›

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The charts of the opposite surface are those of the surface followed by the reflection. -/
instance : ChartedSpace (EuclideanHalfSpace 2) (OppositeSurface S) where
  atlas := (fun e : OpenPartialHomeomorph S _ => e.trans halfReflection.toOpenPartialHomeomorph) ''
    atlas (EuclideanHalfSpace 2) S
  chartAt p := (chartAt (EuclideanHalfSpace 2) (M := S) p).trans
    halfReflection.toOpenPartialHomeomorph
  mem_chart_source p := ⟨mem_chart_source (EuclideanHalfSpace 2) (M := S) p, mem_univ _⟩
  chart_mem_atlas p := mem_image_of_mem _ (chart_mem_atlas (EuclideanHalfSpace 2) (M := S) p)

/-- The identity, as a homeomorphism to the opposite surface. -/
def oppositeHomeomorph : S ≃ₜ OppositeSurface S := Homeomorph.refl S

variable {S}

/-- In the charts the identity to the opposite surface is the reflection. -/
theorem eqOn_oppositeHomeomorph (p : S) :
    EqOn (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p (oppositeHomeomorph S)) reflection
      (extChartAt (𝓡∂ 2) p).target := fun _ hv =>
  congrArg reflection ((extChartAt (𝓡∂ 2) p).right_inv hv)

variable (S) in
/-- The identity, as a diffeomorphism to the opposite surface. -/
def toOpposite : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ OppositeSurface S where
  toEquiv := (oppositeHomeomorph S).toEquiv
  contMDiff_toFun p := contMDiffAt_iff.2 ⟨(oppositeHomeomorph S).continuous.continuousAt,
    reflection.contDiff.contDiffWithinAt.congr_of_eventuallyEq
      ((eqOn_oppositeHomeomorph p).eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin p))
      (eqOn_oppositeHomeomorph p (mem_extChartAt_target p))⟩
  contMDiff_invFun p := by
    have h : EqOn (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p (oppositeHomeomorph S).symm) reflection
        (extChartAt (𝓡∂ 2) p).target := fun v hv =>
      (reflection_reflection _).symm.trans
        (congrArg reflection ((extChartAt (𝓡∂ 2) p).right_inv hv))
    exact contMDiffAt_iff.2 ⟨(oppositeHomeomorph S).symm.continuous.continuousAt,
      reflection.contDiff.contDiffWithinAt.congr_of_eventuallyEq
        (h.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin p)) (h (mem_extChartAt_target p))⟩

/-- The derivative of the identity to the opposite surface is the reflection. -/
theorem hasMFDerivAt_toOpposite (p : S) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (toOpposite S) p reflection :=
  ⟨(toOpposite S).continuous.continuousAt,
    reflection.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      ((eqOn_oppositeHomeomorph p).eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin p))
      (eqOn_oppositeHomeomorph p (mem_extChartAt_target p))⟩

variable (S) in
/-- The opposite surface is a Riemann surface with boundary. -/
instance [BorderedRiemannSurface S] : BorderedRiemannSurface (OppositeSurface S) where
  toIsManifold := by
    refine { compatible := ?_ }
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    have h := (contDiffGroupoid ∞ (𝓡∂ 2)).trans ((contDiffGroupoid ∞ (𝓡∂ 2)).trans
      ((contDiffGroupoid ∞ (𝓡∂ 2)).symm halfReflection_mem_contDiffGroupoid)
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ 2)) he he'))
      halfReflection_mem_contDiffGroupoid
    refine (contDiffGroupoid ∞ (𝓡∂ 2)).mem_of_eqOnSource h ?_
    show (e.trans _).symm.trans (e'.trans _) ≈ _
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    simp only [OpenPartialHomeomorph.trans_assoc]
    exact Setoid.refl _
  toT2Space := ‹BorderedRiemannSurface S›.toT2Space
  isHolomorphicInside := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ z ⟨hz, hz'⟩
    have hw (w : ℂ) (hw : 0 < w.im) :
        halfReflection.symm (ofComplex w) = ofComplex (-conj w) := by
      rw [← ofComplex_toComplex (halfReflection.symm (ofComplex w))]
      exact congrArg ofComplex ((toComplex_halfReflection (ofComplex w)).trans
        (by rw [toComplex_ofComplex hw.le]))
    have hO : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e.symm.trans e').source} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((e.symm.trans e').open_source.preimage continuous_ofComplex)
    have h := (isHolomorphicInside e he e' he').differentiableAt (x := -conj z) (hO.mem_nhds
      ⟨by simpa using hz, hw z hz ▸ ⟨hz'.1.2, hz'.2.1⟩⟩)
    have h' := (differentiableAt_conj_conj_iff.2
      (h.comp (conj z) (differentiableAt_id.neg : DifferentiableAt ℂ (fun w : ℂ => -w) _))).neg
    refine (h'.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw'
    refine (toComplex_halfReflection _).trans ?_
    show -conj (toComplex (e' (e.symm (halfReflection.symm (ofComplex w))))) = _
    rw [hw w hw']
    rfl

end BorderedRiemannSurface
