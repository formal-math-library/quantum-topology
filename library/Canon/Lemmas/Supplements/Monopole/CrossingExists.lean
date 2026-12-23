/-
Data of monopole Floer theory with one irreducible critical class.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.Supplements.Monopole.CrossingDegrees
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# Crossings exist

If some data have a single reducible zero, as on the three-sphere, there are data with one irreducible
critical class next to the boundary stable and the boundary unstable ones.

## Main result

* `Supplements.Monopole.exists_isCrossed`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

/-- **Data with one irreducible class** for an orientation of a manifold which has data with a single
reducible zero: a positive frame, a vector field, a tame regular perturbation and a generic
section. -/
theorem exists_isCrossed {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {a : Y → Fin 3 → ℝ} (h : HasOneZero he u q a) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ (o : Manifold.Orientation (𝓡 3) Y) (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (p : Y) (σ : BlownUp Y → ℂ),
      ((∀ x, ((he.toBasisAt (mem_univ x)).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
        (∃ hu', Manifold.VectorFieldClass.mk u hu' = .mk u hu) ∧
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
        IsTame he u q' ∧ IsAdmissiblePerturbation he u q') ∧
      IsGenericSection he u q' p σ ∧ ∃ b M deg, IsCrossed he u q' b M deg := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  let D : SliceDatum :=
    { Slice := Y
      frame := e
      isLocalFrameOn := he
      field := u
      contMDiff_field := h.contMDiff_field
      field_ne_zero := h.field_ne_zero
      perturbation := q
      isTame := h.isTame }
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  obtain ⟨k, hk⟩ := exists_isCrossing (D := D) F
  have ha := h.isAdmissiblePerturbation
  obtain ⟨p⟩ : Nonempty Y := inferInstance
  obtain ⟨σ, hσ⟩ := exists_isGenericSection h.contMDiff_field h.field_ne_zero h.isTame ha p
  obtain ⟨P, hP⟩ := exists_push (D := D) ⟨a, h.contMDiff, h.starCurvature_eq_zero⟩ ha hσ
    (hk.isHillFor h hN)
  obtain ⟨n, hn⟩ := (hk.eventually_isCrossed h hP).exists
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u :=
    ⟨h.contMDiff_field.continuous, h.field_ne_zero, fun x hx => by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩
  exact ⟨o, hu, _, p, _, ⟨e.positive, ⟨hu, rfl⟩, h.contMDiff_field, P.isTame n,
    P.isAdmissiblePerturbation n⟩, P.isGenericSection n, hn⟩

end Supplements.Monopole
