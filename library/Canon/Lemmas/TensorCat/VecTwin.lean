/-
A second copy of the ground field among the finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.Vec
import Mathlib.Algebra.Module.TransferInstance

/-!
# Two distinct isomorphic simple vector spaces

In Mathlib's category `FGModuleCat k` the one-dimensional spaces are the simple objects,
and they are all isomorphic. They are not all equal: `TensorCat.fgModuleCatTwin k` is the
set `k` with the vector space structure transported along the transposition of `0` and `1`,
so that its zero vector is `1`. It is isomorphic to the unit object `k` and different from
it. A definition that counts simple objects where it should count isomorphism classes is
wrong on this pair.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

/-- The set `k`, to carry the vector space structure transported along the transposition
of `0` and `1`. -/
def Twin (k : Type u) : Type u := k

namespace Twin

variable (k : Type u) [Field k]

open Classical in
/-- The transposition of `0` and `1`, from the twin to the field. -/
noncomputable def swap : Twin k ≃ k := (Equiv.swap (0 : k) 1 : Equiv.Perm k)

noncomputable instance : AddCommGroup (Twin k) := (swap k).addCommGroup

noncomputable instance : Module k (Twin k) := (swap k).module k

/-- The transposition of `0` and `1` as a linear isomorphism from the twin to the field. -/
noncomputable def linearEquiv : Twin k ≃ₗ[k] k := (swap k).linearEquiv k

instance : Module.Finite k (Twin k) := Module.Finite.equiv (linearEquiv k).symm

/-- The zero vector of the twin is the element `1` of `k`. -/
theorem zero_eq_one : ((0 : Twin k) : k) = (1 : k) := by
  classical
  change (Equiv.swap (0 : k) 1).symm 0 = 1
  simp

end Twin

variable (k : Type u) [Field k]

/-- The twin of the ground field, as a finite-dimensional vector space. -/
noncomputable def fgModuleCatTwin : FGModuleCat.{u} k := FGModuleCat.of k (Twin k)

/-- The twin of the ground field is isomorphic to the ground field. -/
theorem fgModuleCatTwin_nonempty_iso : Nonempty (fgModuleCatTwin k ≅ FGModuleCat.of k k) :=
  ⟨(Twin.linearEquiv k).toFGModuleCatIso⟩

/-- The twin of the ground field is isomorphic to the unit object. -/
theorem fgModuleCatTwin_nonempty_iso_unit :
    Nonempty (fgModuleCatTwin k ≅ 𝟙_ (FGModuleCat.{u} k)) :=
  fgModuleCatTwin_nonempty_iso k

/-- The twin of the ground field is a simple object. -/
theorem fgModuleCatTwin_simple : Simple (fgModuleCatTwin k) :=
  have := fgModuleCat_simple_field (k := k)
  Simple.of_iso (fgModuleCatTwin_nonempty_iso k).some

/-- The twin of the ground field is not the ground field: their zero vectors differ. -/
theorem fgModuleCatTwin_ne : fgModuleCatTwin k ≠ FGModuleCat.of k k := by
  intro h
  have h1 := congrArg (fun M : FGModuleCat.{u} k => (⟨M, (0 : M)⟩ : Σ T : Type u, T)) h
  have h2 : ((0 : Twin k) : k) = (0 : k) := eq_of_heq (Sigma.mk.inj h1).2
  have h3 : (1 : k) = 0 := (Twin.zero_eq_one k).symm.trans h2
  exact one_ne_zero h3

/-- The twin of the ground field is not the unit object. -/
theorem fgModuleCatTwin_ne_unit : fgModuleCatTwin k ≠ 𝟙_ (FGModuleCat.{u} k) :=
  fgModuleCatTwin_ne k

end TensorCat
