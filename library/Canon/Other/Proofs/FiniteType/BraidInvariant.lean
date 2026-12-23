import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Vassiliev invariants of braids

A singular braid is written as a word in the Artin generators, their inverses and double points;
resolving each double point as positive minus negative crossing gives an element of the group
algebra. An invariant of the braids with a given permutation has order at most `n` when it
vanishes on all resolved singular braids of that permutation with more than `n` double points.
For pure braids this is vanishing on a power of the augmentation ideal.
-/

namespace Canon

open BraidGroup

/-- A word for a singular braid on `m` strands: each letter is a generator index with `some true`
for a positive crossing, `some false` for a negative one and `none` for a transverse double
point. Words are not identified up to isotopy. -/
abbrev SingularWord (m : ℕ) : Type := List (Fin (m - 1) × Option Bool)

namespace SingularWord

variable {m : ℕ}

/-- The number of double points of a singular braid word.


-/
def doublePoints (w : SingularWord m) : ℕ :=
  w.countP fun l => l.2.isNone

/-- The permutation of a singular braid, bottom positions to top positions; a double point
exchanges its two positions as a crossing does.


-/
def permutation : SingularWord m → Equiv.Perm (Fin m)
  | [] => 1
  | (i, _) :: w => Equiv.swap (left i) (right i) * permutation w

variable (R : Type*) [CommRing R]

/-- The contribution of one letter to a resolution. -/
noncomputable def letterResolution : Fin (m - 1) × Option Bool → MonoidAlgebra R (BraidGroup m)
  | (i, some true) => MonoidAlgebra.single (σ i) 1
  | (i, some false) => MonoidAlgebra.single (σ i)⁻¹ 1
  | (i, none) => MonoidAlgebra.single (σ i) 1 - MonoidAlgebra.single (σ i)⁻¹ 1

/-- The resolution of a singular braid in the group algebra: each double point becomes the
positive crossing minus the negative one, the product being expanded.


-/
noncomputable def resolution (w : SingularWord m) : MonoidAlgebra R (BraidGroup m) :=
  (w.map (letterResolution R)).prod

/-- The resolution of a singular pure braid in the group algebra of the pure braid group: the
coefficients at pure braids of the resolution.


-/
noncomputable def pureResolution (w : SingularWord m) :
    MonoidAlgebra R (pureBraidGroup m) :=
  (MonoidAlgebra.coeffLinearEquiv R).symm
    ((resolution R w).coeff.subtypeDomain (· ∈ pureBraidGroup m))

/-- The horizontal chord diagram of a singular braid: one chord for each double point, between
the two strands through it, in the height order of the double points.


-/
noncomputable def chordDiagram : SingularWord m → HorizontalChordAlgebra R m
  | [] => 1
  | (i, none) :: w =>
    chord ((permutation w).symm (left i)) ((permutation w).symm (right i)) * chordDiagram w
  | (_, some _) :: w => chordDiagram w

end SingularWord

section GroupAlgebra

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The augmentation ideal of a group algebra: the combinations whose coefficients sum to zero.

-/
noncomputable def augmentationIdeal : Submodule R (MonoidAlgebra R G) :=
  LinearMap.ker (MonoidAlgebra.lift R R G 1).toLinearMap

/-- The powers `Iⁿ` of the augmentation ideal, as subspaces of the group algebra; `I⁰` is the
whole group algebra.

-/
noncomputable def augmentationPower : ℕ → Submodule R (MonoidAlgebra R G)
  | 0 => ⊤
  | n + 1 => augmentationPower n * augmentationIdeal R G

/-- The `n`-th augmentation quotient `Aₙ(G) = Iⁿ / Iⁿ⁺¹` of a group algebra, one degree at a
time: for the pure braid group it is `Aₙ(Pₘ)`.


-/
abbrev AugmentationQuotient (n : ℕ) : Type _ :=
  augmentationPower R G n ⧸ (augmentationPower R G (n + 1)).comap (augmentationPower R G n).subtype

variable {R G} {V : Type*} [AddCommGroup V] [Module R V]

/-- The linear extension to the group algebra of a function on a group.

-/
noncomputable def groupAlgebraExtend (f : G → V) : MonoidAlgebra R G →ₗ[R] V :=
  (MonoidAlgebra.basis G R).constr R f

/-- A linear map on a group algebra is a Vassiliev invariant of order at most `n` when it
vanishes on the power `n + 1` of the augmentation ideal.

-/
def IsVassilievMap (n : ℕ) (v : MonoidAlgebra R G →ₗ[R] V) : Prop :=
  ∀ x ∈ augmentationPower R G (n + 1), v x = 0

end GroupAlgebra

variable {m : ℕ}

/-- The braids with a given underlying permutation: a coset of the pure braid group.

-/
def BraidClass (π : Equiv.Perm (Fin m)) : Type :=
  {β : BraidGroup m // toPerm β = π}

/-- Left translation by `b`, from the pure braid group onto the class of `b`.

-/
def BraidClass.translate (b : BraidGroup m) : pureBraidGroup m ≃ BraidClass (toPerm b) where
  toFun p := ⟨b * p, by rw [map_mul, MonoidHom.mem_ker.mp p.2, mul_one]⟩
  invFun β := ⟨b⁻¹ * β.1, by simp [pureBraidGroup, MonoidHom.mem_ker, β.2]⟩
  left_inv p := by simp
  right_inv β := Subtype.ext (by simp)

/-- An invariant of the braids with permutation `π` is a Vassiliev invariant of order at most `n`
when its extension, by the skein relation at double points, vanishes on every singular braid
with permutation `π` and more than `n` double points.


-/
def IsVassilievBraidInvariant {π : Equiv.Perm (Fin m)} {A : Type*} [AddCommGroup A] (n : ℕ)
    (v : BraidClass π → A) : Prop :=
  ∀ w : SingularWord m, w.permutation = π → n < w.doublePoints →
    Finsupp.linearCombination ℤ v
      ((w.resolution ℤ).coeff.subtypeDomain _) = 0

end Canon
