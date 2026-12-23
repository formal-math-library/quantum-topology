/-
Representatives of triangles spliced from static representatives of the pieces.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.GluedOver
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives

/-!
# Representatives of spliced classes of triangles

A triangle that stands still near its corners and a disc that stands still and meets it at one of
them with the same frame give, spliced late, a representative of the spliced class.

## Main results

* `RefinedNotions.isOverTriangle_spliceFirst`, `RefinedNotions.isOverTriangle_spliceThird`,
  `RefinedNotions.exists_isOverTriangle_spliceSecond`: the representatives at the three corners.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic cornerRep cornerCoordinate
  cornerDerivative scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing glueCorner
  stripPointAtCorner)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x x' y y' v v' : X} {r r' : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R T : ℝ}

/-- **A disc spliced at the first corner** of a triangle, both static with one frame, represents the
spliced class. -/
theorem isOverTriangle_spliceFirst {φ : WhitneyClass Tα Tβ x' x} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr' : r'.IsOver φ) (hr : IsOverTriangle r K ψ) (hst' : r'.IsStaticBeyond R)
    (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = r.frame (u, -R)) (hT : R + 1 ≤ T) :
    IsOverTriangle (glueIncoming r' r T) K (spliceFirst φ ψ) :=
  isOverTriangle_glueIncoming hr hr' (by linarith [hst.1]) (fun p hp h h' =>
    have ⟨e₁, e₂, _, e₄⟩ := eq_at_firstSeam hr' hr hst' hst hseam hp.1 (t := p.2 + 2 * T)
      (t' := p.2) (by linarith [hst.1]) (by linarith)
    ⟨e₁.symm, e₂.symm, e₄.symm⟩) (exists_map_glueIncoming hr' hr hst' hst hT)

/-- **A disc spliced at the last corner** of a triangle, both static with one frame, represents the
spliced class. -/
theorem isOverTriangle_spliceThird {φ : WhitneyClass Tα Tγ v v'} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = r'.frame (u, -R)) (hT : R + 1 ≤ T) :
    IsOverTriangle (glueOutgoing r r' T) K (spliceThird ψ φ) :=
  isOverTriangle_glueOutgoing hr hr' (by linarith [hst.1]) (fun p hp h h' =>
    have ⟨e₁, e₂, _, e₄⟩ := eq_at_lastSeam hr hr' hst hst' hseam hp.1 (t := p.2)
      (t' := p.2 - 2 * T) (by linarith) (by linarith [hst.1])
    ⟨e₁, e₂, e₄⟩) (exists_map_glueOutgoing hr hr' hst hst' hT)

/-- **A disc spliced late at the middle corner** of a triangle, both static with one frame,
represents the spliced class. -/
theorem exists_isOverTriangle_spliceSecond {φ : WhitneyClass Tβ Tγ y' y}
    {ψ : TriangleClass Tα Tβ Tγ x y v} (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc) (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = (cornerRep r K).frame (u, -R)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, IsOverTriangle (glueCorner r r' Jbc T) K (spliceSecond φ ψ) := by
  obtain ⟨T₀, h⟩ := exists_isOverTriangle_glueCorner hJ hr hr' hst
  obtain ⟨M, hM1, hM⟩ := exists_forall_cornerCoordinate_small
  refine ⟨max T₀ (max (max R 2) M + 1), fun T hT => ?_⟩
  obtain ⟨hT₀, hT⟩ := max_le_iff.1 hT
  have hRM := le_max_left (max R 2) M
  have hMM := le_max_right (max R 2) M
  have hR2 := le_max_left R 2
  refine h T hT₀ (fun p hp hlt => ?_) _
    (exists_map_glueCorner hr hr' hst hst' (by linarith))
  by_cases hle : (cornerCoordinate p).2 ≤ -T
  · exact ⟨if_pos hle, if_pos hle, if_pos hle⟩
  obtain ⟨hm, hcp, -⟩ := hM p hp (by linarith)
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hK.eq_at_cornerSeam hr hr' hst hst' hseam hm.1
    (t := (cornerCoordinate p).2 + 2 * T) (t' := (cornerCoordinate p).2) (by linarith)
    (by linarith)
  have hK' : K (stripPoint p) = Jbc (cornerCoordinate p).1 := by
    have := ((hst.2 (cornerCoordinate p).1 hm.1 (cornerCoordinate p).2 (by linarith)).2.2).2.2.2
    rwa [hcp] at this
  have a₁ : r.map p = r'.map (stripPointAtCorner T p) := (congrArg r.map hcp).symm.trans e₁.symm
  have a₂ : r.frame p = r'.frame (stripPointAtCorner T p) :=
    (congrArg r.frame hcp).symm.trans e₂.symm
  have a₃ : r.coframe p = r'.coframe (stripPointAtCorner T p) :=
    (congrArg r.coframe hcp).symm.trans e₃.symm
  refine ⟨(if_neg hle).trans a₁, (if_neg hle).trans a₂, (if_neg hle).trans ?_⟩
  have hA : FarFloer.ContactIndependence.frameStructure r K p =
      Orientation.lead r' Jbc (stripPointAtCorner T p) := by
    show (r.coframe p).comp
      ((K (stripPoint p) (r.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame p)) = _
    rw [hK', a₁, a₂, a₃]
    rfl
  have hsq : Orientation.lead r' Jbc (stripPointAtCorner T p) *
      Orientation.lead r' Jbc (stripPointAtCorner T p) = -1 := ContinuousLinearMap.ext fun w =>
    Orientation.lead_lead (p := stripPointAtCorner T p) hr' hJ ⟨hm.1, mem_univ _⟩ w
  have e₅ : r'.potential (stripPointAtCorner T p) =
      scaleBy (conj (cornerDerivative (cornerCoordinate p)))
        (Orientation.lead r' Jbc (stripPointAtCorner T p)) * r.potential p := by
    rw [← hA, ← congrArg (FarFloer.ContactIndependence.frameStructure r K) hcp,
      ← congrArg r.potential hcp]
    exact e₄
  rw [e₅, ← mul_assoc, scaleBy_mul_scaleBy hsq, inv_mul_cancel₀
    (by simpa using cornerDerivative_ne_zero (show (cornerCoordinate p).2 < 0 by linarith)),
    scaleBy_one, one_mul]

end RefinedNotions

end
