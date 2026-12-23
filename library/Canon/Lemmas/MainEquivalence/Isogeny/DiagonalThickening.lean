import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.Lemmas.CategoryTheory.FourierMukai.Inversion
import Canon.Lemmas.MainEquivalence.Isogeny.EtaleLifts

/-!
# The first neighbourhood of the diagonal is a nilpotent thickening

## Main results

* `AlgebraicGeometry.isNilpotent_ker_firstDiag`
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry

/-- The ideal of a closed subscheme in another one is nilpotent if a power of its ideal is in that
of the other one. -/
theorem isNilpotent_ker_of_pow_le {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsClosedImmersion f]
    [IsClosedImmersion g] {n : ℕ} (h : (f ≫ g).ker ^ n ≤ g.ker) : IsNilpotent f.ker := by
  refine ⟨n, Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := Z.affineOpens)
    (fun U => ⟨g ⁻¹ᵁ U, U.2.preimage g⟩) (top_le_iff.1 fun y _ => ?_) fun U => ?_⟩
  · obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y)) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hy⟩
  · have h₁ : f.ker.ideal ⟨g ⁻¹ᵁ U, U.2.preimage g⟩ ≤
        ((f ≫ g).ker.ideal U).map (g.app U).hom := by
      rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
      intro x hx
      obtain ⟨y, rfl⟩ := g.app_surjective U U.2 x
      refine Ideal.mem_map_of_mem _ ?_
      rw [RingHom.mem_ker, Scheme.Hom.comp_app]
      exact hx
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    refine le_bot_iff.1 ((Ideal.pow_right_mono h₁ n).trans ?_)
    rw [← Ideal.map_pow]
    have h₂ := h U
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply g] at h₂
    exact Ideal.map_le_iff_le_comap.2 h₂

variable {B : Scheme.{u}}

open Scheme.diagonalNeighbourhood

/-- **The diagonal in its first neighbourhood**, over any base. -/
theorem isNilpotent_ker_firstDiag (X S : Over B) [IsSeparated X.hom] :
    IsClosedImmersion (firstDiag X ▷ S).left ∧ IsNilpotent (firstDiag X ▷ S).left.ker := by
  have h : diag X.hom 1 ≫ ι X.hom 1 = pullback.diagonal X.hom := diag_ι _ _
  have : IsClosedImmersion (diag X.hom 1 ≫ ι X.hom 1) := h ▸ inferInstance
  have : IsClosedImmersion (diag X.hom 1) := .of_comp _ (ι X.hom 1)
  have h₁ : IsNilpotent (diag X.hom 1).ker := isNilpotent_ker_of_pow_le _ (ι X.hom 1) (n := 2) (by
    rw [h]
    exact (ker_ι X.hom 1).ge)
  have h₂ : IsPullback (firstDiag X ▷ S).left (CartesianMonoidalCategory.fst X S).left
      (CartesianMonoidalCategory.fst (firstOver X) S).left (firstDiag X).left :=
    ((FourierMukai.isPullback_whiskerRight_fst (firstDiag X) S).map (Over.forget B)).flip
  exact ⟨MorphismProperty.of_isPullback h₂.flip ‹IsClosedImmersion (diag X.hom 1)›,
    isNilpotent_ker_of_isPullback (t := diag X.hom 1) h₂ h₁⟩

end AlgebraicGeometry
