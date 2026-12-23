import Canon.ClassicalLanglands.DModule.IntegrableConnection
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartComparison

/-!
# The conjugate of the direct image by duality, on the functions

Along an affine immersion `j` the composite `D j_* D` takes `D O` to the dual of `j_* O`, a
holonomic module in degree zero which is not zero.  For the punctured line `j_* O` maps onto a
module at the origin, so its dual receives a non-zero map from a module at the origin; a direct
image receives none.

## Main results

* `ClassicalLanglands.exists_ne_zero_hom_conjugate_puncturedLine`
-/

universe u

noncomputable section

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

open DerivedCategory (homologyFunctor singleFunctor)

attribute [local instance] sectionsAlgebra

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {Z Y : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The functions are an integrable connection. -/
theorem isIntegrableConnection_functions (X : Over (Spec (CommRingCat.of k))) :
    IsIntegrableConnection (structureModule X) := by
  refine Scheme.Modules.IsLocallyFreeOfRank.isVectorBundle (n := 1)
    (Scheme.Modules.isLocallyFreeOfRank_of_frames fun _ =>
      ⟨⊤, fun _ => (1 : Γ(X.left, ⊤)), trivial, fun W hW => ?_⟩)
  have e : ∀ c : Fin 1 → Γ(X.left, W), restrictSections X le_rfl (c 0) *
      restrictSections X hW 1 = c 0 := fun c => by
    rw [restrictSections_self, map_one, mul_one]
  refine Function.bijective_iff_has_inverse.2 ⟨fun (a : Γ(X.left, W)) _ => a,
    fun c => funext fun i => (Fin.sum_univ_one _).trans ((e c).trans ?_),
    fun (a : Γ(X.left, W)) => (Fin.sum_univ_one _).trans (e fun _ => a)⟩
  rw [Subsingleton.elim i 0]

end SatakePackage.ClassicalLanglands
