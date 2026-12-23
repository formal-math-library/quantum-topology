import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence

/-!
# Direct images live on the image

For a closed immersion the direct image of a D-module has no sections off the closed set.

## Main results

* `ClassicalLanglands.isZeroOn_pushforwardDModule_compl_range`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- The direct image of any module along a closed immersion vanishes off the image. -/
theorem isZeroOn_pushforwardDModule_compl_range
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsZeroOn ((pushforwardDModule g).obj M)
      ⟨(Set.range g.left)ᶜ, g.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ :=
  (isZeroOn_pushforwardDModule_iff g M).2 fun U hU =>
    subsingleton_of_forall_eq (0 : DSections M U) fun _ =>
      dSections_ext_nhds fun z hz => (hU hz ⟨z, rfl⟩).elim

end SatakePackage.ClassicalLanglands

end
