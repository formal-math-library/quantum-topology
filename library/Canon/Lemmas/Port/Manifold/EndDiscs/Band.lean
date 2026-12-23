import Canon.Lemmas.Port.Manifold.EndDiscs.Circle
import Canon.Lemmas.Port.Manifold.Surface.DehnTwist.Tube
import Canon.Lemmas.Port.Topology.Plane.DiscExtension
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A band round each end of a surface

The smooth curve cutting an end off is the core of a band which lies in the coordinate of the end.
Half of the band is in the disc round the puncture, and the other half is outside it.

## Main results

* `exists_endBand`: the band.
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

namespace Port

/-- The part of an end lying over the image of `s` under the parameter `G` of a disc round the
puncture. -/
def endSet {F : Type*} (q : {z : ℂ // z ≠ 0} → F) (G : ℂ → ℂ) (s : Set ℂ) : Set F :=
  q '' (Subtype.val ⁻¹' (G '' s))

/-- A band with a reparametrised second coordinate. -/
theorem IsAnnularBand.comp_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ) (hd : ∀ s, deriv φ s ≠ 0) :
    IsAnnularBand I fun q => e (q.1, φ q.2) := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, φ q.2) :=
    contDiff_fst.prodMk (hφ.comp contDiff_snd)
  refine ⟨he.contMDiff.comp hg.contMDiff, fun x s => he.periodic x (φ s), fun p q h => ?_,
    fun q => ?_⟩
  · obtain ⟨h₂, m, h₁⟩ := he.injective_mod _ _ h
    exact ⟨hinj h₂, m, h₁⟩
  · rw [show (fun q : ℝ × ℝ => e (q.1, φ q.2)) = e ∘ fun q : ℝ × ℝ => (q.1, φ q.2) from rfl,
      mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (he.bijective_mfderiv _).comp ?_
    have hd' := hasFDerivAt_fst (𝕜 := ℝ) (p := q) |>.prodMk
      (((hφ.differentiable (by simp) q.2).hasDerivAt).hasFDerivAt.comp q
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
    show Bijective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, φ q.2)) q)
    rw [show fderiv ℝ (fun q : ℝ × ℝ => (q.1, φ q.2)) q = _ from hd'.fderiv]
    refine ⟨fun a b h => ?_, fun w => ⟨(w.1, w.2 / deriv φ q.2), ?_⟩⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (by simpa using h1) (by simpa [hd q.2] using h2)
    · ext <;> simp [div_mul_cancel₀ _ (hd q.2)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F]

/-- A band round an end given by the coordinate `q`, with a parameter `G` of the disc that its core
bounds round the puncture: the upper half of the band is in the disc, the lower half outside. -/
structure IsEndBand (q : {z : ℂ // z ≠ 0} → F) (e : ℝ × ℝ → F) (G : ℂ → ℂ) : Prop where
  isAnnularBand : IsAnnularBand (𝓡 2) e
  range_subset : range e ⊆ range q
  continuousOn : ContinuousOn G (closedBall 0 1)
  injOn : InjOn G (closedBall 0 1)
  apply_zero : G 0 = 0
  isOpen_image_ball : IsOpen (G '' ball 0 1)
  image_core : e '' {x | x.2 = 0} = endSet q G (sphere 0 1)
  image_upper : e '' {x | 0 < x.2} ⊆ endSet q G (ball 0 1)
  disjoint_lower : Disjoint (e '' {x | x.2 < 0}) (endSet q G (closedBall 0 1))

end Port
