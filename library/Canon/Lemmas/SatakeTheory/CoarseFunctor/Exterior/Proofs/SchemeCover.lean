import Canon.DerivedGeometry.SchemeStack.Proofs.PointsClauses
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.StackForgetful
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Graph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProperScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TuplesCover

/-!
# The perfect cover of the de Rham prestack of a smooth proper scheme

The de Rham prestack of a smooth proper scheme has a perfect cover: the path replacement of the map
from the stack of the scheme. So do the de Rham prestacks of the tuples of its points.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isPerfectCover_schemeStack`
* `SatakeTheory.CoarseFunctor.exists_isPerfectCover_schemeDeRham`
* `SatakeTheory.CoarseFunctor.exists_isPerfectCover_tuplesDeRham`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open InfinityCat LanglandsStatement ClassicalLanglands

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom]

/-- **The path replacement of a map from the stack of a smooth proper scheme** to its de Rham
prestack is a perfect cover. -/
theorem exists_isPerfectCover_schemeStack {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, SSet.IsUniversalMapTo IsDerivedStack (θ.app Y)) :
    ∃ c : F.obj X ⟶ (schemePrestack X).deRham, IsPerfectCover (pathReplacement.proj c) := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  obtain ⟨c, hc⟩ := LanglandsSpectral.RK1.exists_isConservative_schemeStack_deRham hθ
    (W := X) ⟨inferInstance, inferInstance, inferInstance⟩
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := quasicategory_qcoh (F.obj X)
  have := quasicategory_qcoh (schemePrestack X).deRham
  have : (sheafPullback c).ReflectsIsomorphisms := hc.reflectsIsomorphisms_hoFunctor
  exact ⟨c, isPerfectCover_pathReplacement
    (isPerfectArtinStack_of_schemeOnClassicalPoints (hθ X)
      (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ X)))
    (isUniversallyLeftAdjointable_toSchemeDeRham ⟨inferInstance, inferInstance, inferInstance⟩ c
      (isUniversallyLeftAdjointable_toPoint_schemeStack hθ X))⟩

/-- **The de Rham prestack of a smooth proper scheme has a perfect cover.** -/
theorem exists_isPerfectCover_schemeDeRham :
    ∃ (Y : Prestack k) (q : Y ⟶ (schemePrestack X).deRham), IsPerfectCover q := by
  obtain ⟨F, θ, hθ, -⟩ := exists_schemeStacks_points k
  obtain ⟨c, hc⟩ := exists_isPerfectCover_schemeStack X hθ
  exact ⟨_, _, hc⟩

/-- **The de Rham prestacks of the tuples of points have perfect covers.** -/
theorem exists_isPerfectCover_tuplesDeRham (ι : Type u) [Finite ι] [Nonempty ι] :
    ∃ (Y : Prestack k) (q : Y ⟶ tuplesDeRham X ι), IsPerfectCover q :=
  have ⟨_, _, h⟩ := exists_isPerfectCover_schemeDeRham X
  exists_isPerfectCover_tuplesDeRham_of_scheme h ι

end SatakeTheory.CoarseFunctor
