import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.AdjunctionUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImagePreservation
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.InverseImageClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.DirectImagePreservesHolonomic

/-!
# The operations on holonomic complexes of smooth varieties

Over an algebraically closed field of characteristic zero duality, direct images and extraordinary
inverse images of smooth varieties keep bounded complexes with holonomic cohomology, and along a
closed immersion `g_* ⊣ g^!` on them with invertible unit.

## Main results

* `LanglandsSatake.holonomicPreservation`
* `LanglandsSatake.exists_closedAdjunction`
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Extraordinary inverse images between smooth varieties keep holonomic complexes. -/
theorem holonomicComplexes_shriekPullback {X Y : SmoothVariety k} (f : X ⟶ Y)
    (N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj)))
    (hN : holonomicComplexes Y.obj N) :
    holonomicComplexes X.obj ((shriekPullback f.hom).obj N) := by
  refine holonomicComplexes_shriekPullback_of_closed (fun {X Y} _ _ _ _ _ _ g hg N hN => ?_)
    f.hom hN
  let X' : SmoothVariety k := ⟨X, ‹_›, ‹_›, ‹_›⟩
  let Y' : SmoothVariety k := ⟨Y, ‹_›, ‹_›, ‹_›⟩
  let g' : X' ⟶ Y' := ObjectProperty.homMk g
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  exact holonomicComplexes_derivedInverseImage_of_rightComparison g
    (nonempty_rightComparison g' hg) hN

/-- Duality, direct images and extraordinary inverse images of smooth varieties keep holonomic
complexes. -/
theorem holonomicPreservation : HolonomicPreservation.{w} k where
  dual X := holonomicComplexes_duality X.obj
  push {X Y} f M hM :=
    haveI : Y.obj.left.IsSeparated := ⟨by
      rw [← Limits.terminal.comp_from Y.obj.hom]
      infer_instance⟩
    holonomicComplexes_directImage f.hom M hM
  pull f := holonomicComplexes_shriekPullback f

/-- Along a closed immersion `g_* ⊣ g^!` on holonomic complexes, with invertible unit. -/
theorem exists_closedAdjunction (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}
    (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)) :
    ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit := by
  have := hg
  have : IsClosedImmersion g.hom.left := hg
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y.obj)
  exact P.exists_holPush_adjunction_of_comparison g (nonempty_rightComparison g hg)

end SatakePackage.LanglandsSatake

end
