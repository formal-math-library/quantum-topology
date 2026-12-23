import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive

/-!
# The pinning of a torus

A torus is a pinned group. It has no roots and is its own maximal torus.

## Main results

* `MainEquivalence.exists_torusPinning`: the pinning, with the root datum
  `MainEquivalence.torusDatum` without roots.
-/

noncomputable section

open HopfAlgebra Module RootPairing Set

universe u

namespace MainEquivalence

variable (Z : Type u) [AddCommGroup Z] [Free ℤ Z] [Module.Finite ℤ Z]

/-- The root datum of a torus. -/
def torusDatum : RootDatum PEmpty.{u + 1} Z (Dual ℤ Z) where
  toLinearMap := Dual.eval ℤ Z
  root := .ofIsEmpty
  coroot := .ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The base of the root datum of a torus. -/
def torusBase : (torusDatum Z).Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- A torus is a pinned group that is its maximal torus. -/
theorem exists_torusPinning (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ T : Pinning k (AddMonoidAlgebra k Z) Z, T.torus = BialgHom.id k _ ∧
      T.HasBasedRootDatum (torusDatum Z) (torusBase Z) := by
  have := finiteType_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k Z
  have : (torusDatum Z).IsReduced := ⟨fun i => i.elim⟩
  let F : RootDecomposition (BialgHom.id k (AddMonoidAlgebra k Z)) (torusDatum Z) :=
    { rootVec := PEmpty.elim
      surjective := Function.surjective_id
      rootVec_ne_zero := fun i => i.elim
      lie_torus := fun _ i => i.elim
      lie_neg := fun i => i.elim
      span_eq_top := eq_top_iff.2 fun ξ _ => Submodule.mem_sup_left <|
        (range_torusLieHom (BialgHom.id k (AddMonoidAlgebra k Z))).symm ▸
          ⟨ξ, PointDerivation.ext fun a => PointDerivation.toForm_map _ ξ a⟩ }
  exact ⟨F.toPinning F.minimal_isTorus_ker (torusBase Z), rfl, F.hasBasedRootDatum_toPinning _ _⟩

end MainEquivalence

end
