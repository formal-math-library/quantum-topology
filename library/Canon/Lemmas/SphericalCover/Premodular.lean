import Canon.Lemmas.SphericalCover.Braided
import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.TensorCat.PivotalTwistTrace
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# The spherical cover of a braided fusion category is pre-modular

Let `C` be a braided fusion category over an algebraically closed field of characteristic
zero.  Its spherical cover `TensorCat.SphericalCover C`, a braided spherical fusion category,
is pre-modular for the twist of its spherical structure
(`TensorCat.SphericalCover.isPremodular_pivotalTwist`).
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

namespace SphericalCover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The spherical cover of a braided fusion category is pre-modular.** Over an algebraically
closed field of characteristic zero, the spherical cover of a braided fusion category is a
braided spherical fusion category, hence pre-modular for the twist of its spherical
structure. -/
theorem isPremodular_pivotalTwist (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [IsFusion k C] :
    IsPremodular k (pivotalTwist (SphericalCover C) pivotalIso pivotalIso_naturality) := by
  have hP : IsFusion k (SphericalCover C) := isFusion k two_ne_zero
  exact ⟨hP, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist (SphericalCover C))
    fun X _ => exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k X).2⟩

end SphericalCover

end TensorCat
