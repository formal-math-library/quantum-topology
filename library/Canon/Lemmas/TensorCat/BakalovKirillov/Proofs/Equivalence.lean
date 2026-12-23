/-
Modular functors extended by a category are the modular functors of Bakalov and Kirillov.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.OfExtended
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.PairingBijective
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.ToExtended

/-!
# Modular functors extended by a category and those of Bakalov and Kirillov

For a fusion category `C` over `ℂ` with a braiding and a ribbon structure `θ`, the modular functors
extended by `C` are the same as the modular functors of Bakalov and Kirillov with labels in `C`
which induce the given ribbon structure.

## Main results

* `TensorCat.ExtendedModularFunctor.exists_equivalence_ribbonFunctor`: the equivalence of the two
  categories.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat.ExtendedModularFunctor

open BakalovKirillov

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C]

attribute [local instance] category

/-- **A modular functor extended by `C` is a modular functor of Bakalov and Kirillov** with labels
in `C` which induces the ribbon structure `θ`: the two categories are equivalent, and corresponding
modular functors have the same spaces of surfaces, the same morphisms for standard spheres and the
same gluings. -/
theorem exists_equivalence_ribbonFunctor (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ)
    (hC : IsSemisimple C ∧ Finite (SimpleClass C)) :
    ∃ e : ExtendedModularFunctor C θ hθ hC ≌ RibbonFunctor θ, ∀ τ, ∃ φ,
      Corresponds τ (e.functor.obj τ) φ :=
  exists_equivalence_of_corresponds (fun F => F.data.bijective_pairing) exists_corresponds
    fun F => BakalovKirillov.exists_corresponds hθ hC F F.data.bijective_pairing

end TensorCat.ExtendedModularFunctor
