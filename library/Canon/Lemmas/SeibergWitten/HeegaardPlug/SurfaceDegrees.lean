/-
Gauge transformations with a logarithm on the surface of a plug keep the degrees.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.MonopoleFloer.Levels.SurfaceLogarithm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegrees

/-!
# Gauge transformations with a logarithm on a part of the surface

Let each function without zeros on the surface of a plug have a logarithm if it has one on a part of
the surface. Then gauge transformations with a logarithm on this part keep the degrees of all pairs.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.hasDegree_gaugeField`
-/

open ContinuousLog HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Gauge transformations with a logarithm** on the surface of a diagram keep the degrees. -/
theorem hasDegree_gaugeField_of_hasLogOn {D : SliceDatum}
    {o : Manifold.Orientation (𝓡 3) D.Slice} (E : AnalyticDiagram o) {γ : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) (h : HasLogOn (fun p => γ (E.inclusion p)) univ)
    {x : MonopoleFloer.Field D.Slice} {k : ℤ} (hx : IsSmoothField x) (hk : D.HasDegree x k) :
    D.HasDegree (gaugeField D.isLocalFrameOn D.field γ x) k := by
  obtain ⟨l, hl, hγl⟩ := h
  have hE := E.isDiagram.complexStructure
  have h1 (p) : Function.invFun E.inclusion (E.inclusion p) = p :=
    Function.leftInverse_invFun hE.isEmbedding.injective p
  refine hk.gaugeField_of_heegaard hx hE.isHeegaardSplitting hγ
    (f := fun y => (l (Function.invFun E.inclusion y)).im) ?_ ?_
  · rw [← hE.range_eq, continuousOn_iff_continuous_domRestrict,
      ← hE.isEmbedding.toHomeomorph.comp_continuous_iff']
    exact (Complex.continuous_im.comp (continuousOn_univ.1 hl)).congr fun p =>
      (congrArg (fun q => (l q).im) (h1 p)).symm
  · rw [← hE.range_eq]
    rintro _ ⟨p, rfl⟩
    have h2 : γ (E.inclusion p) = Complex.exp (l p) := hγl p trivial
    have h3 := hγ.2 (E.inclusion p)
    rw [h2, Complex.norm_exp, Real.exp_eq_one_iff] at h3
    rw [h2, h1]
    exact congrArg Complex.exp (Complex.ext (by simp [h3]) (by simp))

/-- **Gauge transformations with a logarithm on a part of the surface** keep the degrees, if each
function without zeros that has a logarithm there has one on the surface. -/
theorem PlugField.hasDegree_gaugeField {D : SliceDatum} {o : Manifold.Orientation (𝓡 3) D.Slice}
    {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)}
    {T L : ℝ} (F : PlugField (-o) E.inclusion E.upper E.lower c thin T L) {K : Set E.Surface}
    (hK : Disjoint K (c.symm '' closedBall 0 1))
    (hlog : ∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ)
    {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice)
    (h : HasLogOn (fun p => γ (F.page (p, 3 / 2))) K) {x : MonopoleFloer.Field D.Slice} {k : ℤ}
    (hx : IsSmoothField x) (hk : D.HasDegree x k) :
    D.HasDegree (gaugeField D.isLocalFrameOn D.field γ x) k := by
  refine hasDegree_gaugeField_of_hasLogOn E hγ (hlog _ (hγ.1.continuous.comp
    E.isDiagram.complexStructure.isEmbedding.continuous) (fun p => norm_ne_zero_iff.1
      ((hγ.2 _).trans_ne one_ne_zero)) (h.congr fun p hp => ?_)) hx hk
  exact congrArg γ (F.page_apply p (disjoint_left.1 hK hp)).symm

end SeibergWitten.HeegaardPlug
