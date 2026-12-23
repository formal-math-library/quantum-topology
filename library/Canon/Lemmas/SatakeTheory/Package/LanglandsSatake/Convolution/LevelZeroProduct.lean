import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OpenImmersion.PushforwardStructure
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OpenImmersion.Surjective

/-!
# The product with a module of level zero

The window of level zero is a point, so at level zero the pair of windows of a graph is the
diagonal after the lattice of the graph, and descending the product of a lifted module with the
functions gives the module back on the diagonal.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement TopologicalSpace DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Iso

variable {k : Type u} [Field k] [CharZero k] {Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth Y.hom] (f : Z ⟶ Y) [IsIso f]

/-- Along an isomorphism the pushforward of the inverse image is the identity. -/
theorem nonempty_pushforward_pullback_iso
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty ((pushforwardDModule f).obj ((modulePullback f).obj M) ≅ M) := by
  have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget _).map f))
  have : IsOpenImmersion f.left := inferInstance
  have hr : Set.range f.left.base = Set.univ :=
    Set.range_eq_univ.2 f.left.homeomorph.surjective
  exact ⟨(pushforwardDModule f).mapIso ((sheafTensorTransferIso f).app M) ≪≫
    (pushforwardDModuleOpenIso f).app _ ≪≫
    ((@asIso _ _ _ _ (restrictDModulesAdjunction f).unit
      (isIso_unit_restrictDModulesAdjunction f (Scheme.Hom.opensRange_of_isIso _))).app M).symm⟩

end Iso

end SatakePackage.LanglandsSatake

end
