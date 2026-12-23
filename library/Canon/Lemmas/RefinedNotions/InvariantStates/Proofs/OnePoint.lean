/-
Diffeomorphisms of a sphere with at most one point act as the identity.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Transparent

/-!
# The sphere with one point

Every diffeomorphism of the standard sphere with one point is isotopic to the identity up to turns
about this point.  So all mapping cylinders have the identity as their map, whether the point is
kept or not, and every vector is invariant.

## Main results

* `RefinedNotions.InvariantStates.map_eq_id_onePoint`: mapping cylinders act as the identity.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR Set
open DefectTQFT.MappingCylinder
open FarTopology.ConformalBlocks (SurfaceDecoration)
open FarTopology.ConformalBlocks.Skein BordismPresentation.ModularFunctor
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.InvariantStates

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  (Z : DefectTQFT.RTTheory ℂ θ r) {δ : SurfaceDecoration (standardSphere (0 + 1))}
  {a : (standardSphere (0 + 1)).points → C} {s : Set (standardSphere (0 + 1)).points}

/-- **Mapping cylinders of the sphere with one point act as the identity.** -/
theorem map_eq_id_onePoint
    {φ : Morphism.MarkedDiffeo (standardSphere (0 + 1)) (standardSphere (0 + 1))}
    {M : DecoratedCobordism (δ.decorate a s) (δ.decorate a s)} (hM : M.IsMappingCylinder φ.1) :
    Z.map M = 𝟙 _ := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hp : Subsingleton (standardSphere (0 + 1)).points :=
    (standardNumbering (0 + 1)).symm.subsingleton
  have hS := subsingleton_decorate δ a s
  have hex (φ : Morphism.MarkedDiffeo (standardSphere (0 + 1)) (standardSphere (0 + 1))) :
      ∃ A : DecoratedCobordism (δ.decorate a s) (δ.decorate a s), A.IsMappingCylinder φ.1 :=
    exists_cylinder_of_preserves (S := δ.decorate a s) (T := δ.decorate a s) φ.1 φ.2.1
      (FarTopology.ConformalBlocks.sameRays_decorate φ (fun x => congrArg a (Subsingleton.elim _ _))
        fun x => iff_of_eq (congrArg (· ∈ s) (Subsingleton.elim _ _)))
  have h₀ : φ.1 (standardPoint (0 + 1) 0) = standardPoint (0 + 1) 0 :=
    congrArg Subtype.val (Subsingleton.elim (⟨_, (φ.2.apply_mem_points_iff _).2
      (standardNumbering (0 + 1) 0).2⟩ : (standardSphere (0 + 1)).points) (standardNumbering _ 0))
  refine induction_of_apply_first (Q := fun φ => ∀ M : DecoratedCobordism (δ.decorate a s)
    (δ.decorate a s), M.IsMappingCylinder φ.1 → Z.map M = 𝟙 _) (fun φ ψ h hφ M hM => ?_)
    (fun M hM => Z.isGraphTQFT.1.map_id _ M hM) (fun φ ψ hφ hψ M hM => ?_) (fun φ hφ M hM => ?_)
    (fun l => l.elim0) (fun hn => absurd hn (by norm_num)) h₀ M hM
  · exact hφ M (isMappingCylinder_of_isotopic h.symm hM)
  · obtain ⟨A, hA⟩ := hex φ
    obtain ⟨B, hB⟩ := hex ψ
    obtain ⟨X, hX, e⟩ := exists_map_eq_comp Z hS hA hB
    rw [map_eq_of_isMappingCylinder Z.isGraphTQFT.1 hM hX, e, hφ A hA, hψ B hB, Category.comp_id]
  · obtain ⟨A, hA⟩ := hex φ
    have e := map_comp_map_symm Z hS hA hM
    rwa [hφ A hA, Category.id_comp] at e

end RefinedNotions.InvariantStates
