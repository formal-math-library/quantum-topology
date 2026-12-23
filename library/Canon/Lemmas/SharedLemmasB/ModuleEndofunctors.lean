import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.TensorCat.ModuleEnd

/-!
# Right exact module functors: the two definitions agree

Let a monoidal category `C` act on a linear category `M`.  The objects of the dual category,
`TensorCat.ModuleEnd k C M`, are the `LeftModuleFunctor`s from `M` to itself, and its morphisms are
the natural transformations that satisfy `NatTrans.IsLeftLinear`.  The first condition on morphisms
is written with the module structure from `F (c ⊙ₗ m)` to `c ⊙ₗ F m`, the second with its inverse.

## Main results

* `SharedLemmasB.moduleEndEquiv`: the two types of functors are the same.
* `SharedLemmasB.isLeftLinear_iff`: so are the morphisms between them.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear TensorCat

namespace SharedLemmasB

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

variable (k C M) in
/-- Right exact module endofunctors in the two senses are the same, with the same functor and the
same module structure. -/
def moduleEndEquiv : ModuleEnd k C M ≃ LeftModuleFunctor k C M M where
  toFun F :=
    { functor := F.toFunctor
      leftLinear := F.leftLinear
      isRightExactLinear := ⟨F.additive, F.linear, F.preservesFiniteColimits⟩ }
  invFun F :=
    { toFunctor := F.functor
      leftLinear := F.leftLinear
      additive := F.isRightExactLinear.1
      linear := F.isRightExactLinear.2.1
      preservesFiniteColimits := F.isRightExactLinear.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A natural transformation is a module transformation if and only if it underlies a morphism of
the dual category. -/
theorem isLeftLinear_iff {F G : ModuleEnd k C M} (η : F.toFunctor ⟶ G.toFunctor) :
    NatTrans.IsLeftLinear C η ↔ ∃ f : F ⟶ G, ModuleEnd.natTrans f = η := by
  refine ⟨fun h => ⟨⟨η, fun c m => ?_⟩, rfl⟩, ?_⟩
  · rw [← cancel_epi (μₗ F.toFunctor c m), ← cancel_mono (μₗ G.toFunctor c m)]
    simpa using h c m
  · rintro ⟨f, rfl⟩ c m
    exact ModuleEnd.natTrans_μₗ f c m

end SharedLemmasB
