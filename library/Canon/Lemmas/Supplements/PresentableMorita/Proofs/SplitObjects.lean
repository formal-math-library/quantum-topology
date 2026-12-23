import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitAlgebras
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitPresheaves

/-!
# Algebras of presheaves determine idempotent complete rigid braided categories

## Main result

* `Supplements.exists_presheafObjects`
-/

open CategoryTheory InfinityCat HigherFusion

namespace Supplements

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)

include hT

/-- **Presheaves on rigid braided categories form algebras, naturally.**  The categories in which
all idempotents split are determined by these algebras, with their equivalences. -/
theorem exists_presheafObjects (P : PresentableMorita S T) :
    ∃ X : PresheafObjects P, IsComponentEquivalence (nerveMap splitIdempotents.ι ≫ X.r) :=
  exists_presheafObjects_of_isComponentEquivalence P hT fun F _ _ hf hΨ =>
    isComponentEquivalence_presheafAlgebras F hf hΨ

end Supplements
