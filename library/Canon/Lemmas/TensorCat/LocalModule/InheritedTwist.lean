/-
The twist that local modules inherit is a ribbon structure, and the only twist over the given one.
-/
import Canon.Lemmas.TensorCat.LocalModule.RigidAlgebra
import Canon.Published5.LocalModules.Twist

/-!
# The inherited twist of local modules

Let `C` be a category with duals and a ribbon structure `θ`, and `A` a rigid algebra in `C` with
`θ_A = 𝟙`.  With the twist inherited from `C` the local `A`-modules form a ribbon category
(Kirillov and Ostrik, Theorem 1.17).

## Main results

* `Published5.LocalModules.eq_twist_iff`: the inherited twist is determined by `θ`.
* `Published5.LocalModules.isRibbon_twist`: it is a ribbon structure.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj TensorCat

namespace Published5.LocalModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A]

/-- The inherited twist is the only automorphism of the identity functor of the local modules that
is `θ` on the underlying objects. -/
theorem eq_twist_iff (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)
    (t : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)) :
    t = twist hθ hA ↔ ∀ M, (t.hom.app M).1 = θ.hom.app M.X := by
  refine ⟨fun h M => h ▸ rfl, fun h => ?_⟩
  ext M
  exact Subtype.ext (h M)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [RightRigidCategory C]
  [MonoidalPreadditive C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The local modules over a rigid algebra with trivial twist form a ribbon category with the
inherited twist**, whichever duals of local modules are chosen. -/
theorem isRibbon_twist (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A)
    [RightRigidCategory (LocalMod A)] : IsRibbon (twist h.1.1 hA) :=
  LocalMod.isRibbon_twistIso h hA

end Published5.LocalModules
