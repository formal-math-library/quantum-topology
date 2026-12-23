import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TrivialisedPoints
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusRhoTorsor
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines

/-!
# Lines of trivial bundles

A torsor with a section has trivial lines along all characters.  For a torus, the bundles with the
twisted canonical bundle as their torus bundle are of this kind.

## Main results

* `SatakeTheory.MainEquivalence.lineClassAlong_eq_one_of_section`: torsors with a section.
* `SatakeTheory.MainEquivalence.lineClassAlong_groupPoint`: the bundles for a torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.BunPicard
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SatakeTheory.Tori (lineClassAlong flat_hopfGroup locallyOfFinitePresentation_hopfGroup)

namespace SatakeTheory.MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- A torsor with a section has trivial lines. -/
theorem lineClassAlong_eq_one_of_section {k : Type u} [Field k]
    {Y G : Over (Spec (CommRingCat.of k))} [GrpObj G] (χ : G ⟶ multiplicativeGroup k) [IsMonHom χ]
    {E : SchemeTorsor G Y} {σ : Y ⟶ E.tot} (hσ : σ ≫ E.proj = 𝟙 Y) : lineClassAlong χ E = 1 :=
  (Scheme.LineClass.pullback_id _).symm.trans
    (LanglandsSpectral.RankOne.along_mk_characterLine_eq_one_of_point (inducedAlong χ E) (𝟙 Y)
      (σ ≫ toInducedAlong χ E) (by rw [Category.assoc, toInducedAlong_proj, hσ]))

/-- **For a torus the bundles with fixed torus bundle** have trivial lines. -/
theorem lineClassAlong_groupPoint {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H X : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : BorelTorus k H X} (hT : Function.Injective P.torus)
    {C : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian C.left] {θ : C.left.Modules}
    {F : SchemeTorsor P.torusGroup C} (hF : IsRhoTorsor P θ F) (b : BunUnipotentPoint P C F)
    (χ : P.ambientGroup ⟶ multiplicativeGroup k) [IsMonHom χ] :
    lineClassAlong χ b.groupPoint.torsor = 1 := by
  obtain ⟨σ, hσ⟩ := hF.exists_section_of_injective hT
  obtain ⟨s, hs⟩ := exists_section_groupPoint hT hσ b
  exact lineClassAlong_eq_one_of_section χ hs

end SatakeTheory.MainEquivalence

end
