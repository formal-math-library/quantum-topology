/-
Families over the triangle that have coefficients in every chart family, and their rotations.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledRep
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.ChartLimit

/-!
# Families with coefficients in chart families

A smooth family of almost complex structures over the triangle that takes its values on a compact
set, and whose members have straightenings along the three subsets, has coefficients in every chart
family along a triangle.  These properties are kept by rotations.  When such families converge up to
the vertices, their equations converge in every chart family.

## Main definitions

* `RefinedNotions.HasChartCoefficients`: the families.

## Main results

* `RefinedNotions.HasChartCoefficients.rotate`: rotated families.
* `RefinedNotions.HasChartCoefficients.isPuncturedCoeff`: the coefficients.
* `RefinedNotions.HasChartCoefficients.isChartLimit`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.Signs (IsSmoothTriangleFamily)
open FurtherTheory.FloerNaturality (ComeTogether)
open FloerTheory.RectangleSigns (isSmoothTriangleFamily_rotateFamily)

noncomputable section

namespace RefinedNotions

variable {d : ℕ}

/-- The family is smooth on the triangle and squares to `-1`, takes all its values on a compact set
of the triangle, and its members have straightenings along the three subsets. -/
structure HasChartCoefficients {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (Tα Tβ Tγ : Set X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  smooth : IsSmoothTriangleFamily K
  sq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
    K z q (K z q w) = -w
  values : ∃ C ⊆ puncturedTriangle, IsCompact C ∧ ∀ z ∈ puncturedTriangle, ∃ z' ∈ C, K z = K z'
  straight : ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∀ z ∈ puncturedTriangle, ∀ q ∈ T,
    ∃ G, TorusChart.IsStraightening (fun _ => K z) q T (TorusChart.coordIm d) G

namespace HasChartCoefficients

section Rotated

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (h : HasChartCoefficients Tα Tβ Tγ K)
include h

/-- **The rotated family.** -/
theorem rotate : HasChartCoefficients Tγ Tα Tβ (rotateFamily K) := by
  have hm := fun {z : ℂ} (hz : z ∈ puncturedTriangle) => vertexShiftFun_mem_puncturedTriangle hz
  have h3 : ∀ z ∈ puncturedTriangle, vertexShiftFun (vertexShiftFun (vertexShiftFun z)) = z :=
    fun z hz => congrArg Subtype.val (vertexShift_iterate_three ⟨z, hz.1⟩)
  obtain ⟨C, hC, hCc, hv⟩ := h.values
  refine ⟨isSmoothTriangleFamily_rotateFamily h.smooth, fun z hz => h.sq _ (hm hz),
    ⟨(fun z => vertexShiftFun (vertexShiftFun z)) '' C, image_subset_iff.2 fun z hz =>
      hm (hm (hC hz)), ?_, fun z hz => ?_⟩, fun T hT z hz => h.straight T ?_ _ (hm hz)⟩
  · have hd := contDiffOn_vertexShiftFun.continuousOn
    exact hCc.image_of_continuousOn (hd.comp (hd.mono fun z hz => (hC hz).1) fun z hz =>
      (hm (hC hz)).1)
  · obtain ⟨z', hz', e⟩ := hv _ (hm hz)
    exact ⟨_, mem_image_of_mem _ hz', e.trans (congrArg K (h3 z' (hC hz')).symm)⟩
  · rcases hT with rfl | rfl | rfl <;> simp

/-- Another family with the same values on the triangle. -/
theorem congr (he : ∀ z ∈ puncturedTriangle, K' z = K z) : HasChartCoefficients Tα Tβ Tγ K' := by
  obtain ⟨C, hC, hCc, hv⟩ := h.values
  refine ⟨h.smooth.congr fun a ha => ?_, fun z hz => by rw [he z hz]; exact h.sq z hz,
    ⟨C, hC, hCc, fun z hz => (hv z hz).imp fun z' hz' =>
      ⟨hz'.1, ((he z hz).trans hz'.2).trans (he z' (hC hz'.1)).symm⟩⟩,
    fun T hT z hz => by rw [he z hz]; exact h.straight T hT z hz⟩
  rw [he _ ha.1]

end Rotated

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ : Set X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (h : HasChartCoefficients Tα Tβ Tγ K) {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include h hc

/-- **The coefficients** in a chart family, with a bound that does not depend on the family. -/
theorem isPuncturedCoeff {T M : ℝ} {γ : ℝ → ℝ × ℝ} {Z : Set (ℝ × ℝ)}
    (hE : IsEndReduction Φ ρ R T M γ Z) :
    Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ (M + 1)
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) := by
  obtain ⟨C, hC, hCc, hv⟩ := h.values
  exact hE.isPuncturedCoeff_of_compact hc isOpen_univ
    (fun x₀ => (contDiffOn_coefficients_family h.smooth x₀).comp contDiff_snd.contDiffOn
      fun q hq => hq.2)
    (fun _ _ => h.sq) hCc hC (fun p hp _ => (hv _ (trianglePoint_mem hp)).imp
      fun z' hz' => ⟨hz'.1, fun _ _ => hz'.2⟩) fun T hT _ _ => h.straight T hT

/-- **The equations converge** in a chart family when the families do so up to the vertices. -/
theorem isChartLimit {ι : Type*} {f : Filter ι} {L : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hL : ∀ n, HasChartCoefficients Tα Tβ Tγ (L n))
    (hlim : ComeTogether (f ×ˢ 𝓟 puncturedTriangle) (fun k => L k.1 k.2) fun k => K k.2) :
    IsChartLimit Φ ρ L f K := by
  obtain ⟨M, γ, Z, hE⟩ := hc.exists_isEndReduction 0
  exact ⟨⟨M + 1, h.isPuncturedCoeff hc hE, fun n => (hL n).isPuncturedCoeff hc hE⟩,
    fun r hr ε hε => hlim.eventually_coefficients_close hE hc
      (fun n => contDiffOn_coefficients_family (hL n).smooth)
      (contDiffOn_coefficients_family h.smooth) (fun n => (hL n).sq) h.sq _ hr hε⟩

end HasChartCoefficients

end RefinedNotions

end
