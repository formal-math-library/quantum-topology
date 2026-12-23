import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.EigenOfBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperBaseChange

/-!
# The transform of a skyscraper at a point with affine path replacement

Over a field of characteristic zero a Fourier transform sends the skyscraper at a point of the
local systems to an eigen line bundle of the point as soon as the path replacement of the point
is affine over the stack of local systems.

## Main results

* `LanglandsStatement.HasPoincareKernel.nonempty_iso_bundleOfPoint_of_isAffineMorphism`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne _root_.LanglandsStatement
open ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- **Skyscrapers go to eigen line bundles** at the points with affine path replacement. -/
theorem HasPoincareKernel.nonempty_iso_bundleOfPoint_of_isAffineMorphism
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (LanglandsStatement.localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) {σ : Prestack.point k ⟶ LanglandsStatement.localSystems X Z}
    (haff : IsAffineMorphism (Prestack.dgPointsMap (Prestack.pathReplacement.proj σ)))
    {s : (Prestack.QCoh (LanglandsStatement.localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    (hs : Prestack.IsSkyscraper σ s)
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : Prestack.IsImageOf F s d) :
    Prestack.IsLineBundle _ d ∧ Nonempty (hoObj ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)).app _ d) ≅
        hoObj (bundleOfPoint L σ)) := by
  obtain ⟨o, ho, hr⟩ := hs.exists_representableBy_prod haff (picardPrestack X).deRham
  exact hF.nonempty_iso_bundleOfPoint_of_representableBy σ ho hr h

end SatakeTheory.RankOne.LanglandsStatement

end
