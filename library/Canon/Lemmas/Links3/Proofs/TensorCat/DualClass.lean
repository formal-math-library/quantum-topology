import Canon.Lemmas.Links3.Proofs.TensorCat.Rank
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing

/-!
# The duality of classes of simple objects

`Canon.GrothendieckRing.dualClass` sends the class of a simple object of a semisimple category with
right duals to the class of its dual.  In a multifusion category this is the official duality
`TensorCat.SimpleClass.dual`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.CategoryRank

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [Canon.IsSemisimpleCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [TensorCat.IsMultifusion k C]

/-- **The dual class.**  The bijection between the two versions of the classes of simple objects
takes dual classes to dual classes. -/
theorem simpleClassEquiv_dualClass (s : Canon.SimpleClass C) :
    simpleClassEquiv C (Canon.GrothendieckRing.dualClass k s) =
      TensorCat.SimpleClass.dual k (simpleClassEquiv C s) := by
  have := Canon.GrothendieckRing.simple_rightDual k s.rep
  have h := TensorCat.SimpleClass.dual_mk k s.rep (s.repᘁ)
  rw [← simpleClassEquiv_mk, ← simpleClassEquiv_mk, Canon.SimpleClass.mk_rep] at h
  exact h.symm

end Published3.Links.CategoryRank
