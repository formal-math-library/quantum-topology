/-
The monodromy of a 1-morphism between objects of the sylleptic centre.
-/
import Canon.HigherFusion.FusionTwo.SyllepticCentre
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Collapse

/-!
# Monodromy

For objects `a`, `b` of the sylleptic centre the double braiding of a 1-morphism `f` of the
underlying objects with `y` is, through the trivialisations, an automorphism of `f ⊗ 1_y`, natural
in `f`; `f` is compatible exactly when all these automorphisms are identities.

## Main results

* `FarTopology.Fusion.monodromy`.
* `FarTopology.Fusion.isCompatible_iff_monodromy`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {M : Type u} [Bicategory.{w, v} M] {MB : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors} (a b : SyllepticCentre Br)

/-- The double braiding of `f` with `y`, through the trivialisations at the two ends. -/
def monodromy (f : a.obj ⟶ b.obj) (y : M) : MB.tensorHom f (𝟙 y) ≅ MB.tensorHom f (𝟙 y) :=
  collapse ((doubleBraiding Br.braiding).naturality (f ×ₘ 𝟙 y)) (a.trivialisation y)
    (b.trivialisation y)

/-- A 1-morphism is compatible exactly when its monodromy is trivial. -/
theorem isCompatible_iff_monodromy (f : a.obj ⟶ b.obj) :
    SyllepticCentre.IsCompatible a b f ↔ ∀ y, (monodromy a b f y).hom = 𝟙 _ :=
  forall_congr' fun y => (collapse_hom_eq_id_iff _ (a.trivialisation y) (b.trivialisation y)).symm

end FarTopology.Fusion

end
