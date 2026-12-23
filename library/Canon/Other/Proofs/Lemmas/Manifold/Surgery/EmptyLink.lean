import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Surgery on the empty link

Surgery on a link without components gives back the oriented three-sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.Link

/-- On a link without components every family is a family of tubes. -/
theorem isOpenTubeFamily_of_numComponents_eq_zero {L : Link} (h : L.numComponents = 0)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : L.IsOpenTubeFamily τ :=
  have : IsEmpty (Fin L.numComponents) := by rw [h]; infer_instance
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- The identity of the sphere is a surgery gluing on a link without components. -/
theorem isSurgeryGluing_id_of_numComponents_eq_zero {L : Link} (h : L.numComponents = 0)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (σ : Fin L.numComponents → ℝ × ℂ → SphereThree) :
    L.IsSurgeryGluing (ManifoldOrientation.sphere 3) τ id σ := by
  have he : L.sphereImage = ∅ := by
    have : IsEmpty (Fin L.numComponents) := by rw [h]; infer_instance
    simp [sphereImage, image]
  exact
    { tubes := isOpenTubeFamily_of_numComponents_eq_zero h τ
      exterior_localDiffeomorph := fun q _ => (Diffeomorph.refl
        (𝓡 3) SphereThree ∞).isLocalDiffeomorph q
      exterior_injective := Function.injective_id.injOn
      exterior_oriented := fun x _ =>
        isPositiveFrame_differential_single (preservesOrientationAt_toSphereThree x)
      solid_localDiffeomorph := fun i => absurd i.isLt (by omega)
      solid_periodic := fun i => absurd i.isLt (by omega)
      gluing := fun i => absurd i.isLt (by omega)
      core_eq_imp := fun i => absurd i.isLt (by omega)
      core_notMem := fun i => absurd i.isLt (by omega)
      cover := fun x => Or.inl ⟨x, by simp [he], rfl⟩ }

/-- Surgery on a link without components gives the three-sphere with its standard orientation. -/
theorem isIntegralSurgery_of_numComponents_eq_zero {L : Link} (h : L.numComponents = 0)
    (f : Fin L.numComponents → ℤ) :
    L.IsIntegralSurgery f (ManifoldOrientation.sphere 3) :=
  ⟨fun i => absurd i.isLt (by omega), id, fun i => absurd i.isLt (by omega),
    ⟨isOpenTubeFamily_of_numComponents_eq_zero h _, fun i => absurd i.isLt (by omega)⟩,
    isSurgeryGluing_id_of_numComponents_eq_zero h _ _⟩

end Canon.Link

namespace Canon.SpatialFramedLink

/-- A framed link without components is a surgery presentation of the three-sphere. -/
theorem isSurgeryPresentation_of_numComponents_eq_zero {L : SpatialFramedLink}
    (h : L.numComponents = 0) : L.IsSurgeryPresentation (ManifoldOrientation.sphere 3) :=
  ⟨L, ⟨fun _ => false, Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl,
      fun i => absurd (show (i : ℕ) < L.numComponents from i.isLt) (by omega)⟩,
    Link.isIntegralSurgery_of_numComponents_eq_zero h _⟩

end Canon.SpatialFramedLink
