/-
The smooth model of the extended surface which a family of discs cuts out.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.SphereModel
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Union
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SmoothModel

/-!
# The smooth model of a family of discs

The extended surface of a family of discs is a smooth model of itself.  Its decorated surface is
that of the marked surface up to the lengths of the framing vectors, so cylinders over the identity
pass from the one to the other.  The standard marked spheres have families of discs which make
them standard spheres with holes, the northern hemisphere below.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.DiscFamily.model`: the model.

## Main results

* `FarTopology.ConformalBlocks.Skein.DiscFamily.sameRays_model`: the decorations agree up to
  lengths.
* `FarTopology.ConformalBlocks.Skein.DiscFamily.exists_cylinder`,
  `DiscFamily.exists_cylinder_symm`: the cylinders over the identity.
* `FarTopology.ConformalBlocks.Skein.exists_standardStructure`: the standard spheres.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Filter Metric DGGPR
open BordismPresentation.ModularFunctor
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein

namespace DiscFamily

variable {S : MarkedSurface} (D : DiscFamily S)

/-- A disc after the quarter turn is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_turn (x : S.points) (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => D.disc x (Complex.I * w)) z :=
  let T : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun w => Complex.I * w
      invFun := fun w => -Complex.I * w
      left_inv := fun w => by linear_combination (-w) * Complex.I_sq
      right_inv := fun w => by linear_combination (-w) * Complex.I_sq
      contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  (T.isLocalDiffeomorph z).comp _ _ ((D.isMarkedDisc x).2.1 _)

/-- **The model of a family of discs**: the surface itself. -/
def model : SmoothModel D.parametrized where
  surface := S.surface
  homeo := Homeomorph.refl _
  preserves := Manifold.Orientation.homeomorphPreserves_id _
  smooth x z _ := D.isLocalDiffeomorphAt_turn x z
  isLagrangian := by
    have h : D.parametrized.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.id S.surface.carrier)) = D.parametrized.lagrangian := by
      rw [singularCohomologyB.map_id]
      exact Submodule.comap_id _
    exact h.symm ▸ D.parametrized.isLagrangian

/-- The Lagrangian subspace of the model is the real span of that of the marked surface. -/
theorem lagrangian_model :
    D.model.lagrangian = Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian) := by
  show D.parametrized.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
    (ContinuousMap.id S.surface.carrier)) = _
  rw [singularCohomologyB.map_id]
  exact Submodule.comap_id _

/-- The framing of the model is the image of `1` by the disc. -/
theorem framing_model (x : S.points) :
    (D.model.framing x : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc x) 0 (1 : ℂ) := by
  let T : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  show (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc x ∘ T) 0 (-Complex.I) : EuclideanSpace ℝ (Fin 2)) = _
  refine (mfderiv_comp_apply_of_eq (0 : ℂ) (((D.isMarkedDisc x).2.1 0).mdifferentiableAt (by simp))
    T.differentiableAt.mdifferentiableAt (map_zero T) (-Complex.I)).trans ?_
  rw [mfderiv_eq_fderiv, T.fderiv]
  exact congrArg _ (by simp [T] : T (-Complex.I) = 1)

variable {C : Type u}

/-- **The model decorates as the marked surface**, up to the lengths of the framing vectors. -/
theorem sameRays_model (δ : SurfaceDecoration S) (col : S.points → C) :
    DefectTQFT.MappingCylinder.SameRays (D.model.decorate col).marks
      (δ.decorate col univ).marks := by
  have key : ∀ x : S.points, ∃ c : ℝ, 0 < c ∧
      ((δ x).1 : EuclideanSpace ℝ (Fin 2)) =
        c • (D.model.framing x : EuclideanSpace ℝ (Fin 2)) := by
    intro x
    obtain ⟨hP, e⟩ := (D.isMarkedDisc x).2.2.2.2.1
    obtain ⟨hv, e'⟩ := (δ x).2
    rw [framing_model]
    exact ((ray_eq_iff hv hP).1 (e'.trans e.symm)).exists_pos_right hv hP
  constructor
  · rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc, e⟩ := key x
    exact ⟨δ.mark col x, ⟨x, mem_univ x, rfl⟩, ((D.isMarkedDisc x).1.symm.trans
      (congrArg (D.disc x) (mul_zero _).symm)), rfl, rfl, c, hc, e⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨c, hc, e⟩ := key x
    refine ⟨D.model.mark x (col x), ⟨x, rfl⟩, ((congrArg (D.disc x) (mul_zero _)).trans
      (D.isMarkedDisc x).1), rfl, rfl, c⁻¹, inv_pos.2 hc, ?_⟩
    show (D.model.framing x : EuclideanSpace ℝ (Fin 2)) = c⁻¹ • ((δ x).1 : EuclideanSpace ℝ (Fin 2))
    exact (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) e.symm)

variable [CategoryTheory.Category.{0} C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C]

/-- The cylinder over the identity from the marked surface to the model. -/
theorem exists_cylinder (δ : SurfaceDecoration S) (col : S.points → C) :
    ∃ A : DecoratedCobordism (δ.decorate col univ) (D.model.decorate col),
      A.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  DefectTQFT.MappingCylinder.exists_cylinder_of_sameRays (Manifold.Orientation.Preserves.id _)
    ((DefectTQFT.MappingCylinder.comap_map_refl _).trans D.lagrangian_model.symm)
    ((D.sameRays_model δ col).symm.map_refl)

/-- The cylinder over the identity from the model to the marked surface. -/
theorem exists_cylinder_symm (δ : SurfaceDecoration S) (col : S.points → C) :
    ∃ A : DecoratedCobordism (D.model.decorate col) (δ.decorate col univ),
      A.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  DefectTQFT.MappingCylinder.exists_cylinder_of_sameRays (Manifold.Orientation.Preserves.id _)
    ((DefectTQFT.MappingCylinder.comap_map_refl _).trans D.lagrangian_model)
    ((D.sameRays_model δ col).map_refl)

end DiscFamily

/-- **The standard spheres as standard spheres with holes**: discs at the standard points, and a
standard structure of their extended surface in which the point numbered `n - 1 - k` is the hole
`k` and below is north. -/
theorem exists_standardStructure (n : ℕ) :
    ∃ (D : DiscFamily (standardSphere n))
      (P : ParametrizedSurface.StandardSphere D.parametrized n),
      (∀ k, P.order k = standardNumbering n k.rev) ∧
      (∀ z : ℂ, SignType.sign ((P.model (z : OnePoint ℂ)).1 0) = SignType.sign (-z.im)) ∧
      (P.model OnePoint.infty).1 0 = 0 ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => P.model (z : OnePoint ℂ)) ∧
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
        (∀ k : Fin n, f (2 * (k : ℕ)) = halfCoord n k) ∧
        ∀ z : ℂ, P.model (z : OnePoint ℂ) = equatorChart (middleAngle n)
          (((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨D, Φ, hD, hdisj, ho, hdisc, hsign, hinf, hloc, hf⟩ := exists_standardDiscs n
  refine ⟨⟨D, hD, fun x y h => (hdisj h).mono (image_subset_range _ _) (image_subset_range _ _)⟩,
    ⟨(Fin.revPerm).trans (standardNumbering n), Φ, ho, fun k w hw => hdisc k w hw⟩,
    fun k => rfl, hsign, hinf, hloc, hf⟩

end FarTopology.ConformalBlocks.Skein

end
