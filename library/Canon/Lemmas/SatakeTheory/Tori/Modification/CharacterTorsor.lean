import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiSite
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Torsors of the multiplicative group along characters

A character of an affine group takes its torsors to torsors of the multiplicative group. The
degree of the line on a family of curves is kept by maps of torsors and does not change when a
torsor is induced in two steps.

## Main definitions

* `SatakeTheory.Tori.characterTorsor`: the torsor of the multiplicative group along a character.

## Main results

* `SatakeTheory.Tori.hasFibreDegree_characterLine`: maps of torsors keep degrees.
* `SatakeTheory.Tori.hasFibreDegree_inducedAlong`: torsors induced in two steps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
open LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

section Character

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The torsor of the multiplicative group induced along a character. -/
abbrev characterTorsor {Y : Over (Spec (CommRingCat.of k))} (χ : AddMonoidAlgebra k ℤ →ₐc[k] H)
    (P : SchemeTorsor (hopfGroup k H) Y) : SchemeTorsor (multiplicativeGroup k) Y :=
  haveI : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := BorelTorus.isMonHom_algHomEquivSpec χ
  inducedAlong (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) P

end Character

section Degree

variable {k : Type u} [Field k] {X S T : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}
  {Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T)} {d : ℤ}

/-- Maps of torsors over maps of bases keep the degree of the line. -/
theorem hasFibreDegree_characterLine {s : T ⟶ S} (m : MapOver (X ◁ s) Q P)
    (h : HasFibreDegree P.characterLine d) : HasFibreDegree Q.characterLine d :=
  (h.pullback s).of_iso (lineComparisonIso m rfl rfl (HEq.refl _) HEq.rfl HEq.rfl)

variable {G G₁ : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G₁] (π : G ⟶ G₁)
  (χ : G₁ ⟶ multiplicativeGroup k) [IsMonHom π] [IsMonHom χ] [IsAffineHom G₁.hom] [Flat G₁.hom]
  [LocallyOfFinitePresentation G₁.hom] [IsAffineHom (multiplicativeGroup k).hom]
  [Flat (multiplicativeGroup k).hom] [LocallyOfFinitePresentation (multiplicativeGroup k).hom]

/-- The degree of the line of a torsor induced in two steps. -/
theorem hasFibreDegree_inducedAlong {E : SchemeTorsor G (X ⊗ S)} {ρ : G ⟶ multiplicativeGroup k}
    [IsMonHom ρ] (hρ : ρ = π ≫ χ) (h : HasFibreDegree (inducedAlong ρ E).characterLine d) :
    HasFibreDegree (inducedAlong χ (inducedAlong π E)).characterLine d := by
  subst hρ
  obtain ⟨θ, -⟩ := exists_inducedComposite π χ E (f := X ◁ 𝟙 S) (by simp)
  exact hasFibreDegree_characterLine
    (θ.lift (.idMap _ (show (X ◁ 𝟙 S) ≫ (X ◁ 𝟙 S) = 𝟙 _ by simp)) (X ◁ 𝟙 S) rfl) h

end Degree

end SatakeTheory.Tori

end
