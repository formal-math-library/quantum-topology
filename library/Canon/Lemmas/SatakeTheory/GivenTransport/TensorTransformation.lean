import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.GivenTransport.OneSpace

/-!
# Pointwise tensor products as universal transformations

A pointwise tensor product of families of sections along a space is a universal transformation from
the tuple of the factors.

See more: Lurie, *Higher algebra*, 2.1.3.

## Main results

* `SatakeTheory.isUniversalTransformation_of_isPointwiseTensorOf`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A strongly cocartesian arrow is universal for the identity functor. -/
theorem isUniversalOver_of_isStronglyCocartesian {C D : Type*} [Category* C] [Category* D]
    {P : C ⥤ D} {R : C ⥤ C} (hR : R = 𝟭 C) {a b : D} {φ : a ⟶ b} {x y : C} {θ : x ⟶ R.obj y}
    (hθ : P.IsStronglyCocartesian φ θ) : IsUniversalOver P P R φ (𝟙 b) θ := by
  subst hR
  intro W g hg
  rw [Category.comp_id] at hg
  exact hθ.universal_property P φ θ (𝟙 b) φ (Category.comp_id φ).symm g

variable {B E K L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {k : K ⟶ B} {r : ℕ}
  {V : Fin r → (L ⟶ (underlying (coCartesianSectionsProj p (k ▷ NFin.{w})) : SSet.{w}))}
  {N : L ⟶ (underlying (coCartesianSectionsProj p (k ▷ NFin.{w})) : SSet.{w})}
  {x : L ⟶ sectionsOn p k} {pr : Fin r → (L ⊗ Δ[1] ⟶ sectionsOn p k)}
  {u : L ⊗ Δ[1] ⟶ sectionsOn p k}

/-- **A pointwise tensor product of sections along a space** is a universal transformation. -/
theorem isUniversalTransformation_of_isPointwiseTensorOf [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p)
    (h : IsPointwiseTensorOf (coCartesianSectionsProj p (k ▷ NFin.{w})) V x pr N u) :
    IsUniversalTransformation (fun i => V i ≫ (underlying _).ι) (N ≫ (underlying _).ι) (𝟙 K)
      (Category.id_comp k) x pr u := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have hI := (hp.isCoCartesianFibration_familiesProj (g := k ▷ NFin.{w})).1
  have : Quasicategory (sectionsOn p k) :=
    quasicategory_of_innerFibration (coCartesianSectionsProj p (k ▷ NFin.{w}))
  obtain ⟨⟨-, hr₀, hr₁, hr⟩, ⟨hu₀, hu₁, hu⟩, huc⟩ := h
  have hu₁' : ι₁ ≫ u = (N ≫ (underlying _).ι) ≫
      sectionsPullback p (𝟙 K) (Category.id_comp k) := by
    rw [sectionsPullback_id, Category.comp_id, hu₁]
  refine ⟨hr₀, hr₁, hr, hu₀, hu₁', hu, fun l => ?_⟩
  let e := MapEdge.component u hu₀ hu₁' l
  have he : (coCartesianSectionsProj p (k ▷ NFin.{w})).app _ e.edge =
      ComposableArrows.mk₁ (FinPtd.fold.{w} r) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hu, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    rfl
  exact isUniversalOver_of_isStronglyCocartesian (sectionsFunctor_id k)
    (IsCoCartesianEdge.isStronglyCocartesian_homMk
      (p := coCartesianSectionsProj p (k ▷ NFin.{w})) (e := e) (huc.2 l) (FinPtd.fold.{w} r) he)

end SatakeTheory

end
