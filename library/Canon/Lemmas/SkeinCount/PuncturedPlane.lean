/-
The boundary isomorphism of the plane relative to the punctured plane.
-/
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops in the punctured plane

`H₂(ℂ, ℂ ∖ {0}) → H₁(ℂ ∖ {0})` is bijective, as the plane is contractible; a generator of the
first group gives a homomorphism of the second to `ℤ`.
-/

noncomputable section

open Set AlgebraicTopology

namespace SkeinsOnBranes.PuncturedPlane

instance : ContractibleSpace (univ : Set ℂ) :=
  (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace univ_nonempty

theorem subsingleton_homology_univ (n : ℕ) (hn : n ≠ 0) :
    Subsingleton ((singularChainComplexB ℤ (univ : Set ℂ)).homology n) :=
  subsingleton_singularHomology_of_contractibleSpace (R := ℤ) _ hn _

/-- The connecting map of the pair is bijective. -/
theorem bijective_boundary :
    Function.Bijective (relativeHomology.boundary ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ)
      (subset_univ _) 1).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ (subset_univ _) 1 z).1 hz
    rw [(subsingleton_homology_univ 2 two_ne_zero).elim x 0, map_zero]
  · exact fun y => (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ (subset_univ _) 1 y).1
      ((subsingleton_homology_univ 1 one_ne_zero).elim _ _)

/-- A generator of the local classes at `0` gives a homomorphism of the loops which is one on its
boundary. -/
theorem exists_hom (g : relativeHomology ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ) (subset_univ _) 2)
    (hg : Function.Bijective fun r : ℤ => r • g) :
    ∃ φ : (singularChainComplexB ℤ ({0}ᶜ : Set ℂ)).homology 1 →ₗ[ℤ] ℤ,
      φ ((relativeHomology.boundary ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom g) = 1 := by
  have hg' : Function.Bijective (LinearMap.toSpanSingleton ℤ _ g) := by
    convert hg using 1
    funext r
    exact int_smul_eq_zsmul _ _ _
  refine ⟨(LinearEquiv.ofBijective _ hg').symm.toLinearMap ∘ₗ
    (LinearEquiv.ofBijective _ bijective_boundary).symm.toLinearMap, ?_⟩
  show (LinearEquiv.ofBijective _ hg').symm ((LinearEquiv.ofBijective _ bijective_boundary).symm
    (LinearEquiv.ofBijective _ bijective_boundary g)) = 1
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact (LinearMap.toSpanSingleton_apply_one ℤ _ g).symm

end SkeinsOnBranes.PuncturedPlane
