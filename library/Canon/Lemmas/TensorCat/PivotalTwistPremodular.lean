/-
The twist of a spherical structure on a braided fusion category with split simple objects.
-/
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.PivotalTwistTrace
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Modular

/-!
# A braided spherical fusion category with split simple objects is pre-modular

Müger states his modularity criterion twice: for a pre-modular category, a braided fusion
category with a ribbon structure, and for a braided fusion category with a spherical
structure. The passage from the second setting to the first is the subject of this file.

Let `C` be a braided semisimple tensor category over a field `F` with a spherical structure,
in which every endomorphism of a simple object is a scalar. No hypothesis is made on the field.
The spherical structure determines the automorphism `TensorCat.pivotalTwist C` of the identity
functor, which satisfies the balancing axiom in every braided pivotal category
(`TensorCat.isTwist_pivotalTwist`) and is compatible with duality because the left and the
right traces agree (`TensorCat.isRibbon_pivotalTwist_of_isTwist`).

* `TensorCat.isRibbon_pivotalTwist_of_surjective_algebraMap`: the twist of the spherical
  structure is a ribbon structure. Finiteness is not needed here.
* `TensorCat.isPremodular_pivotalTwist_of_surjective_algebraMap`: if `C` is moreover a fusion
  category, it is pre-modular for this twist.

Both are stated with the structure maps `F → End X` of the simple objects, of which only the
surjectivity is needed: this is the form in which the hypothesis on the simple objects appears
in the statements on modularity.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

variable (F : Type w) [Field F] {C : Type u} [Category.{v} C] [Preadditive C] [Linear F C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C]

/-- **The twist of a spherical structure is a ribbon structure.** Let `C` be a braided
semisimple tensor category over a field `F` with a spherical structure, and suppose that the
structure map `F → End X` is surjective for every simple object `X`. Then the twist of the
spherical structure is a ribbon structure: it satisfies the balancing axiom and is compatible
with duality. -/
theorem isRibbon_pivotalTwist_of_surjective_algebraMap [IsTensor F C] [IsSemisimple C]
    (hsplit : ∀ X : C, Simple X → Function.Surjective (algebraMap F (End X))) :
    IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  isRibbon_pivotalTwist_of_isTwist F (isTwist_pivotalTwist C) fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX)

/-- **A braided spherical fusion category with split simple objects is pre-modular.** Let `C`
be a braided fusion category over a field `F` with a spherical structure, and suppose that the
structure map `F → End X` is surjective for every simple object `X`. Then `C` is pre-modular
for the twist of the spherical structure. -/
theorem isPremodular_pivotalTwist_of_surjective_algebraMap [IsFusion F C]
    (hsplit : ∀ X : C, Simple X → Function.Surjective (algebraMap F (End X))) :
    IsPremodular F (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  ⟨inferInstance, isRibbon_pivotalTwist_of_surjective_algebraMap F hsplit⟩

end TensorCat
