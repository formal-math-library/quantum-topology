/-
The action of all singular chains of homeomorphisms in dimension one and for balls.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Balls
import Canon.Lemmas.StatementNotions.ContinuousFamilies.DimensionOne
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.Extension

/-!
# All singular chains on homeomorphisms act on the blob complex

The singular chains on the space of piecewise-linear homeomorphisms, with the compact-open topology,
act on the blob complexes of one-dimensional manifolds and of balls.

## Main results

* `PLBlob.exists_continuousHomeoChains_action_of_dimension_one`: the action in dimension one.
* `PLBlob.exists_continuousHomeoChains_action_of_isBall`: the action for balls.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K]

/-- **All singular chains on homeomorphisms act on the blob complex in dimension one.**  A vertex
acts as the homeomorphism does; the action commutes up to homotopy with gluing; it is associative up
to homotopy, and the homotopy belongs to a coherent system. -/
theorem exists_continuousHomeoChains_action_of_dimension_one {S : SystemOfFields 1}
    (U : LocalRelations S K) :
    ∃ e : ∀ (X : Manifold 1) (C : Set (S.Field X.boundary)),
        (continuousHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (X : Manifold 1) (C : Set (S.Field X.boundary))
          (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
            (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
          (m : ℕ) (b : (U.blobComplex C).X m),
        (e X C).f m ((HomologicalComplex.ιTensorObj (continuousHomeoAlgebra K X).X
            (U.blobComplex C) 0 m m (zero_add m)).hom
          ((homeoChainsInclusion K X).f 0
            (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) ⊗ₜ[K] b)) =
              HomologicalComplex.Hom.f (U.homeoAction C f) m b) ∧
      (∀ (X Z : Manifold 1) (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((g.continuousHomeoChainsMap K ⊗ₘ U.glue g h) ≫ e Z C')
          (e X C ≫ U.glue g h))) ∧
      (∀ (X : Manifold 1) (C : Set (S.Field X.boundary)),
        Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e X C)
          ((α_ _ _ _).hom ≫ _ ◁ e X C ≫ e X C))) ∧
      ∀ (X : Manifold 1) (C : Set (S.Field X.boundary)), IsCoherentAction (e X C) := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := exists_continuousHomeoChains_action U
  have h (X : Manifold 1) := quasiIso_homeoChainsInclusion_of_dimension_one X K
  exact ⟨fun X => e X (h X), fun X => h₁ X (h X), fun X Z => h₂ X Z (h X) (h Z),
    fun X => h₃ X (h X), fun X => h₄ X (h X)⟩

/-- **All singular chains on the homeomorphisms of a ball act on its blob complex.**  A vertex acts
as the homeomorphism does; the action is associative up to homotopy, and the homotopy belongs to a
coherent system. -/
theorem exists_continuousHomeoChains_action_of_isBall {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : LocalRelations S K) {X : Manifold (n + 1)} (hX : X.IsBall) (C : Set (S.Field X.boundary)) :
    ∃ e : (continuousHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
            (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
          (m : ℕ) (b : (U.blobComplex C).X m),
        e.f m ((HomologicalComplex.ιTensorObj (continuousHomeoAlgebra K X).X
            (U.blobComplex C) 0 m m (zero_add m)).hom
          ((homeoChainsInclusion K X).f 0
            (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) ⊗ₜ[K] b)) =
              HomologicalComplex.Hom.f (U.homeoAction C f) m b) ∧
      Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e) ((α_ _ _ _).hom ≫ _ ◁ e ≫ e)) ∧
      IsCoherentAction e := by
  obtain ⟨e, h₁, -, h₃, h₄⟩ := exists_continuousHomeoChains_action U
  have h := quasiIso_homeoChainsInclusion_of_isBall K hX
  exact ⟨e X h C, h₁ X h C, h₃ X h C, h₄ X h C⟩

end PLBlob

end
