/-
The vertical annulus of the thickened torus `(S¹ × [0, 1]) × S¹`.
-/
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Surface.BoundaryModels

/-!
# The vertical annulus of the thickened torus

In the thickened torus `(S¹ × [0, 1]) × S¹` the annulus `{1} × [0, 1] × S¹` is a properly
embedded surface that is not a torus. It is two-sided and incompressible, and the thickened
torus cut along it is Seifert fibred.

* `Manifold3.ThickenedTorus.verticalAnnulusHomeomorph`: the vertical annulus is an annulus.
* `Manifold3.ThickenedTorus.isEmpty_homeomorph_verticalAnnulus`: it is not a torus.
* `Manifold3.ThickenedTorus.isSurfaceIn_verticalAnnulus`: it is a surface in the thickened
  torus, a 3-manifold, with its boundary in the boundary.
* `Manifold3.ThickenedTorus.isTwoSided_verticalAnnulus`,
  `Manifold3.ThickenedTorus.isIncompressible_verticalAnnulus`: it is two-sided and
  incompressible.
* `Manifold3.ThickenedTorus.nonempty_seifertFibration_compl_verticalAnnulus`: the pieces of the
  thickened torus cut along it are Seifert fibred.
-/

open Set Topology

namespace Manifold3

namespace ThickenedTorus

/-- The vertical annulus `{1} × [0, 1] × S¹` of the thickened torus `(S¹ × [0, 1]) × S¹`. -/
def verticalAnnulus : Set ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  {p | p.1.1 = 1}

/-- The vertical annulus is the product of the interval `[0, 1]` with the circle. -/
noncomputable def verticalAnnulusHomeomorph : verticalAnnulus ≃ₜ Icc (0 : ℝ) 1 × Circle where
  toFun p := (p.1.1.2, p.1.2)
  invFun q := ⟨((1, q.1), q.2), rfl⟩
  left_inv := by
    rintro ⟨⟨⟨a, b⟩, c⟩, hp⟩
    change a = 1 at hp
    exact Subtype.ext (Prod.ext (Prod.ext hp.symm rfl) rfl)
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_snd.comp continuous_fst).comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).subtype_mk _

/-- The vertical annulus is not a torus: it has boundary points. -/
theorem isEmpty_homeomorph_verticalAnnulus : IsEmpty (verticalAnnulus ≃ₜ Circle × Circle) := by
  refine ⟨fun e => ?_⟩
  let f : Circle × unitInterval ≃ₜ Circle × Circle :=
    ((Homeomorph.prodComm Circle unitInterval).trans verticalAnnulusHomeomorph.symm).trans e
  have h1 : ((1 : Circle), (0 : unitInterval)) ∈
      TopManifold.boundary 2 (Circle × unitInterval) := by
    rw [boundary_annulus]
    exact Or.inl rfl
  have h2 : f ((1 : Circle), (0 : unitInterval)) ∈ TopManifold.boundary 2 (Circle × Circle) := by
    rw [← TopManifold.image_boundary f]
    exact mem_image_of_mem _ h1
  rw [TopManifold.boundary_torus] at h2
  exact h2

/-- The vertical annulus is two-sided: it is a slice of a product with the circle. -/
theorem isTwoSided_verticalAnnulus : IsTwoSided verticalAnnulus := by
  let σ : (Icc (0 : ℝ) 1 × Circle) × Circle ≃ₜ (Circle × Icc (0 : ℝ) 1) × Circle :=
    { toFun := fun p => ((p.2, p.1.1), p.1.2)
      invFun := fun q => ((q.1.2, q.2), q.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)
      continuous_invFun :=
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_fst.comp continuous_fst) }
  have hσ : verticalAnnulus = σ '' {p : (Icc (0 : ℝ) 1 × Circle) × Circle | p.2 = 1} := by
    ext ⟨⟨a, b⟩, c⟩
    constructor
    · intro h
      change a = 1 at h
      exact ⟨((b, c), 1), rfl, by rw [h]; rfl⟩
    · rintro ⟨⟨⟨b', c'⟩, a'⟩, ha, hp⟩
      change a' = 1 at ha
      have h2 : ((a', b'), c') = ((a, b), c) := hp
      have h3 : a' = a := congrArg (fun p : (Circle × Icc (0 : ℝ) 1) × Circle => p.1.1) h2
      change a = 1
      rw [← h3, ha]
  rw [hσ]
  exact (isTwoSided_slice_circle (Icc (0 : ℝ) 1 × Circle) 1).image_homeomorph σ

/-- The thickened torus `(S¹ × [0, 1]) × S¹` is a topological 3-manifold with boundary. -/
theorem isTopologicalManifold_annulus_prod_circle :
    TopManifold.IsTopologicalManifold 3 ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  (TopManifold.isTopologicalManifold_circle.prod_one
    TopManifold.isTopologicalManifold_unitInterval).prod_one
    TopManifold.isTopologicalManifold_circle

/-- The vertical annulus is a surface in the thickened torus, and its two boundary circles lie
on the boundary of the thickened torus. -/
theorem isSurfaceIn_verticalAnnulus : IsSurfaceIn verticalAnnulus := by
  refine IsSurfaceIn.of_homeomorph isTopologicalManifold_annulus_prod_circle
    (TopManifold.isTopologicalManifold_circle.prod_one
      TopManifold.isTopologicalManifold_unitInterval)
    (verticalAnnulusHomeomorph.trans (Homeomorph.prodComm _ _)) (fun x hx => ?_)
    (isClosed_eq (continuous_fst.comp continuous_fst) continuous_const)
  rw [boundary_annulus] at hx
  rw [boundary_annulus_prod_circle]
  exact hx

/-- The vertical annulus is incompressible: the thickened torus retracts onto it, and it is the
product of an interval with the circle. -/
theorem isIncompressible_verticalAnnulus : IsIncompressible verticalAnnulus := by
  have hloop : IsLoopContractible verticalAnnulus :=
    Slice.isLoopContractible_of_retract (fun p => ⟨((1, p.1.2), p.2), rfl⟩)
      (((continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd).subtype_mk _) (by
        rintro ⟨⟨⟨a, b⟩, c⟩, hp⟩
        change a = 1 at hp
        exact Subtype.ext (Prod.ext (Prod.ext hp.symm rfl) rfl))
  exact hloop.isIncompressible_of_annulus isSurfaceIn_verticalAnnulus verticalAnnulusHomeomorph

/-- The pieces of the thickened torus cut along the vertical annulus are Seifert fibred. -/
theorem nonempty_seifertFibration_compl_verticalAnnulus (p : (Circle × Icc (0 : ℝ) 1) × Circle) :
    Nonempty (SeifertFibration (connectedComponentIn verticalAnnulusᶜ p)) :=
  nonempty_seifertFibration_piece
    (isClosed_eq continuous_fst continuous_const :
      IsClosed {y : Circle × Icc (0 : ℝ) 1 | y.1 = 1}) p

end ThickenedTorus

end Manifold3
