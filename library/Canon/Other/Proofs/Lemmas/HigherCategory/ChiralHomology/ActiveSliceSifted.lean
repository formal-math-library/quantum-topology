import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ActiveOverFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsSifted
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedTransfer

/-!
# The active discs over a tuple are sifted

The discs over the fibres of a tuple over one vertex of its simplex are right anodyne in the
active discs over it, so these are sifted as the discs over a framed manifold are.

See more: Lurie, *Higher algebra*, Proposition 5.5.2.15.

## Main results

* `Canon.DiscsAndFamilies.isSifted_activeSlice`
-/

open CategoryTheory Simplicial Limits

universe u

namespace Canon

namespace DiscsAndFamilies

variable {n : ℕ}

/-- The active discs over a tuple are sifted, in every universe. -/
theorem isSifted_activeSlice (T : FamilyTuple n) :
    SSet.IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (activeSlice T : SSet.{0})) :=
  (isSifted_discsOver.{u} (T.fibreUnion (stdSimplex.vertex 0))).of_rightAnodyne
    (SSet.rightAnodyne_uliftFunctor_map (rightAnodyne_fibreToActive T _))

end DiscsAndFamilies

end Canon
