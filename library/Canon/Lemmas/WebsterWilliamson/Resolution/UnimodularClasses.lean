import Canon.Lemmas.WebsterWilliamson.Resolution.Devissage
import Canon.Lemmas.WebsterWilliamson.Resolution.LineClasses

/-!
# Classes on the spaces of unimodular families over a quotient stack

Let `V` be a sheaf of modules on the lisse-étale site of a quotient stack that is compatible with
inverse images and that a power of `ℓ` kills. Over every object of the site, the classes of `V` on
the space of unimodular families of `M + 1` matrices come from the object, in the degrees below `M`.

## Main results

* `WebsterWilliamson.Resolution.isAcyclicBelow_unimodular_functions`
-/

universe w

open CategoryTheory Abelian

noncomputable section

namespace WebsterWilliamson.Resolution

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ m : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {R : Type} [CommRing R]
  [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- The functor of the unimodular families of `M + 1` matrices is acyclic below `M` for the sheaves
of modules that are compatible with inverse images and that a power of `ℓ` kills. -/
theorem isAcyclicBelow_unimodular_functions (hV : IsCartesian S F R V) (hV' : ℓ ^ m • 𝟙 V = 0)
    (n : Type) [Fintype n] [DecidableEq n] (M : ℕ) :
    IsAcyclicBelow (freeSheaf _ R) V (fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) M
      (functions S F ⋙ unimodular n (M + 1)) := by
  have := HasExt.standard (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ZMod ℓ)))
  exact isAcyclicBelow_unimodular (isUnitLocal_functions S F R) (isUnimodularClass S F n)
    (isAcyclicBelow_functions_of_pow_smul isAcyclicBelow_functions_zmod hV hV') M

end WebsterWilliamson.Resolution
