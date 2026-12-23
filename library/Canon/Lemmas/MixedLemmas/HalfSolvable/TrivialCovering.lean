/-
The trivial infinite cyclic covering of a space.
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The trivial infinite cyclic covering

The product `ℤ × N` consists of disjoint copies of `N`, permuted by the translation.

## Main definitions

* `MixedLemmas.translation N`: the generating covering transformation.
* `MixedLemmas.copy i`: the inclusion of the copy with number `i`.
-/

open Set Topology

namespace MixedLemmas

variable {N : Type} [TopologicalSpace N]

variable (N) in
/-- The generating covering transformation of the trivial covering. -/
def translation : ℤ × N ≃ₜ ℤ × N :=
  (Homeomorph.addRight 1).prodCongr (.refl N)

/-- The inclusion of a copy of `N`. -/
def copy (i : ℤ) : C(N, ℤ × N) :=
  ⟨Prod.mk i, by fun_prop⟩

/-- The powers of the translation carry copies to copies. -/
theorem translation_zpow_comp_copy (n i : ℤ) :
    ((translation N ^ n : ℤ × N ≃ₜ ℤ × N) : C(ℤ × N, ℤ × N)).comp (copy i) = copy (i + n) := by
  have h : ∀ (n i : ℤ) (p : N), (translation N ^ n) (i, p) = (i + n, p) := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro i p
      rw [zpow_add_one, Homeomorph.mul_apply, show translation N (i, p) = (i + 1, p) from rfl, ih]
      exact Prod.ext (by ring) rfl
    | pred m ih =>
      intro i p
      rw [zpow_sub_one, Homeomorph.mul_apply, show (translation N)⁻¹ (i, p) = (i - 1, p) from rfl,
        ih]
      exact Prod.ext (by ring) rfl
  exact ContinuousMap.ext (h n i)

/-- The copies are open. -/
theorem isOpenEmbedding_copy (i : ℤ) : IsOpenEmbedding (copy (N := N) i) := by
  refine .of_continuous_injective_isOpenMap (copy i).continuous (fun p q h => congrArg Prod.snd h)
    fun U hU => ?_
  rw [show copy i '' U = {i} ×ˢ U by ext ⟨j, p⟩; simp [copy, eq_comm, and_comm]]
  exact (isOpen_discrete _).prod hU

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_snd : IsLocalHomeomorph (Prod.snd : ℤ × N → N) :=
  IsLocalHomeomorph.mk _ fun q => by
    have : Nonempty N := ⟨q.2⟩
    refine ⟨((isOpenEmbedding_copy q.1).toOpenPartialHomeomorph _).symm, ⟨q.2, mem_univ _, rfl⟩, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact ((isOpenEmbedding_copy q.1).toOpenPartialHomeomorph_left_inv _).symm

end MixedLemmas
