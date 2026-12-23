/-
Curves on a surface that bound a smooth disc.
-/
import Canon.Surface.SmoothMulticurve
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.RoundCircle

/-!
# Curves that bound a smooth disc

A subset of a surface bounds a smooth disc (`Surface.BoundsSmoothDisk`) when it is the unit circle
in smooth plane coordinates whose image contains the closed unit disc.  This is the form in which
a trivial loop comes out of a picture drawn in a chart: no classification of curves is needed to
recognise it.

Such a curve is a contractible simple closed curve, and the property is invariant under isotopy,
so the module `Skein.LoopSkein T R A B` for it has the basis of
`Skein.exists_basis_loopSkein`; it maps onto the skein module of the surface in its diagram form,
in which all contractible simple closed curves are removed.

## Main results

* `Surface.boundsSmoothDisk_iff_exists_isSmoothChart`: the form with
  `Skein.SurfaceDiagram.IsSmoothChart`.
* `Surface.BoundsSmoothDisk.image`, `Surface.boundsSmoothDisk_image_iff`,
  `Skein.SurfaceDiagram.isotopyInvariant_boundsSmoothDisk`: diffeomorphisms and isotopies of the
  surface preserve the property.
* `Surface.BoundsSmoothDisk.boundsDisk`, `Surface.BoundsSmoothDisk.isContractibleCurve`: a curve
  that bounds a smooth disc bounds a disc, and is a contractible simple closed curve.
* `Skein.exists_basis_loopSkein_quotient`: the basis of `Skein.LoopSkein T R A B` indexed by the
  quotient of the multicurves by isotopy.
-/

open scoped Manifold ContDiff Topology

namespace Surface

open Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A subset bounds a smooth disc exactly when it is the unit circle of a system of smooth local
coordinates, in the sense of `Skein.SurfaceDiagram.IsSmoothChart`, whose image contains the closed
unit disc. -/
theorem boundsSmoothDisk_iff_exists_isSmoothChart (C : Set F) :
    BoundsSmoothDisk C ↔ ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ Metric.closedBall 0 1 ⊆ e.target ∧
        C = e.symm '' Metric.sphere 0 1 :=
  ⟨fun ⟨e, he, he', hball, hC⟩ => ⟨e, ⟨he, he'⟩, hball, hC⟩,
    fun ⟨e, he, hball, hC⟩ => ⟨e, he.1, he.2, hball, hC⟩⟩

/-- The unit circle of a system of smooth local coordinates whose image contains the closed unit
disc bounds a smooth disc. -/
theorem BoundsSmoothDisk.of_isSmoothChart {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) (hball : Metric.closedBall 0 1 ⊆ e.target) :
    BoundsSmoothDisk (e.symm '' Metric.sphere 0 1) :=
  ⟨e, he.1, he.2, hball, rfl⟩

/-- The image under a diffeomorphism of the surface of a curve that bounds a smooth disc bounds
a smooth disc. -/
theorem BoundsSmoothDisk.image {C : Set F} (h : BoundsSmoothDisk C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : BoundsSmoothDisk (φ '' C) := by
  obtain ⟨e, he, he', hball, rfl⟩ := h
  have hc := IsSmoothChart.comp_diffeomorph (J := 𝓡 2) ⟨he, he'⟩ φ.symm
  refine ⟨φ.symm.toHomeomorph.transOpenPartialHomeomorph e, hc.1, hc.2, ?_, ?_⟩
  · rw [Homeomorph.transOpenPartialHomeomorph_target]
    exact hball
  · rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    simp [Homeomorph.transOpenPartialHomeomorph_symm_apply]

/-- A diffeomorphism of the surface preserves the curves that bound a smooth disc. -/
theorem boundsSmoothDisk_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (C : Set F) :
    BoundsSmoothDisk (φ '' C) ↔ BoundsSmoothDisk C := by
  refine ⟨fun h => ?_, fun h => h.image φ⟩
  have h' := h.image φ.symm
  rwa [Set.image_image, show (fun x => φ.symm (φ x)) = id from funext φ.symm_apply_apply,
    Set.image_id] at h'

/-- A curve that bounds a smooth disc bounds a disc: the inverse of the coordinates embeds the
closed unit disc. -/
theorem BoundsSmoothDisk.boundsDisk {C : Set F} (h : BoundsSmoothDisk C) : BoundsDisk C := by
  obtain ⟨e, -, -, hball, rfl⟩ := h
  exact boundsDisk_symm_image_sphere e hball

/-- A curve that bounds a smooth disc is a contractible simple closed curve. -/
theorem BoundsSmoothDisk.isContractibleCurve {C : Set F} (h : BoundsSmoothDisk C) :
    IsContractibleCurve C :=
  h.boundsDisk.isContractibleCurve

end Surface

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Bounding a smooth disc is invariant under isotopy. -/
theorem isotopyInvariant_boundsSmoothDisk :
    IsotopyInvariant (F := F) Surface.BoundsSmoothDisk :=
  fun Φ h1 C => Surface.boundsSmoothDisk_image_iff (timeDiffeo Φ h1 1) C

end SurfaceDiagram

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- Isotopy of the multicurves for the property `T`: the link diagrams without crossings none of
whose components has the property `T`. -/
def multicurveSetoid [IsManifold (𝓡∂ 2) ∞ F] (T : Set F → Prop) (B : Set F) :
    Setoid {D : SurfaceDiagram B // IsMulticurveOf T D} where
  r D D' := D.1.IsotopicB D'.1
  iseqv := ⟨fun D => IsotopicB.refl D.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The multicurve basis for a property `T` that singles out the trivial loops**, indexed by
the quotient of the multicurves by isotopy: the basis vector of the class of a multicurve is the
class of the multicurve in the module `LoopSkein T R A B`. -/
theorem exists_basis_loopSkein_quotient [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {T : Set F → Prop} (R : Type*) [CommRing R]
    (A : Rˣ) (hB : B ⊆ (𝓡∂ 2).boundary F) (hT : IsotopyInvariant T) :
    ∃ b : Module.Basis (Quotient (multicurveSetoid T B)) R (LoopSkein T R A B),
      ∀ (D : SurfaceDiagram B) (hD : IsMulticurveOf T D),
        b (Quotient.mk (multicurveSetoid T B) ⟨D, hD⟩) = LoopSkein.mk T R A D :=
  exists_basis_loopSkein R A hB hT
    (fun D hD => Quotient.mk (multicurveSetoid T B) ⟨D, hD⟩)
    (fun _ _ _ _ => Quotient.eq (r := multicurveSetoid T B))
    (fun c => by
      obtain ⟨⟨D, hD⟩, rfl⟩ := Quotient.exists_rep c
      exact ⟨D, hD, rfl⟩)

end Skein
