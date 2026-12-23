import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.EigenClause

/-!
# Points of local systems with affine diagonal

A point of a prestack with affine diagonal has affine path replacement, so it has a skyscraper,
and when the local systems have affine diagonal a Fourier transform sends the skyscraper at any
of their points to an eigen line bundle.

## Main results

* `DerivedGeometry.Prestack.isAffineMorphism_pathReplacement_proj_point`: affineness.
* `DerivedGeometry.Prestack.exists_isSkyscraper_of_hasAffineDiagonal`: the skyscraper.
* `LanglandsStatement.HasPoincareKernel.nonempty_iso_bundleOfPoint_of_hasAffineDiagonal`: the
  eigen clause.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- A point of a prestack with affine diagonal has affine path replacement. -/
theorem isAffineMorphism_pathReplacement_proj_point (hY : HasAffineDiagonal Y.proj)
    (σ : point k ⟶ Y) : IsAffineMorphism (dgPointsMap (pathReplacement.proj σ)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨o, ho⟩ := animatedAlgebras.exists_isStronglyInitial k
  exact isAffineMorphism_pathReplacement_proj σ (isEquivalence_toAnimated k) hY ⟨o, ho⟩

/-- Every point of a prestack with affine diagonal has a skyscraper. -/
theorem exists_isSkyscraper_of_hasAffineDiagonal (hY : HasAffineDiagonal Y.proj)
    (σ : point k ⟶ Y) : ∃ s, IsSkyscraper σ s :=
  exists_isSkyscraper_of_isAffineMorphism (isAffineMorphism_pathReplacement_proj_point hY σ)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne _root_.LanglandsStatement
open ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- **Skyscrapers go to eigen line bundles** when the local systems have affine diagonal. -/
theorem HasPoincareKernel.nonempty_iso_bundleOfPoint_of_hasAffineDiagonal
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (LanglandsStatement.localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) (hLS : HasAffineDiagonal
      (LanglandsStatement.localSystems X Z).proj)
    {σ : Prestack.point k ⟶ LanglandsStatement.localSystems X Z}
    {s : (Prestack.QCoh (LanglandsStatement.localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    (hs : Prestack.IsSkyscraper σ s)
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : Prestack.IsImageOf F s d) :
    Prestack.IsLineBundle _ d ∧ Nonempty (hoObj ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)).app _ d) ≅
        hoObj (bundleOfPoint L σ)) :=
  hF.nonempty_iso_bundleOfPoint_of_isAffineMorphism
    (Prestack.isAffineMorphism_pathReplacement_proj_point hLS σ) hs h

/-- A Fourier transform is linear over the sheaves on the point. -/
theorem HasPoincareKernel.isLinearFunctor
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (LanglandsStatement.localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) :
    InfinityCat.IsLinearFunctor (InfinityCat.associativeMonoidal (Prestack.pointMonoidal k))
      (Prestack.tensoredQCohAlgebra (LanglandsStatement.localSystems X Z))
      (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F := by
  obtain ⟨Φ, K, -, -, rfl⟩ := hF
  exact (InfinityCat.vertex_mem_linearFunctors_iff _).1 (Φ.app _ K).2.1

end SatakeTheory.RankOne.LanglandsStatement

end
