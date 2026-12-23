/-
The simple boundary conditions of a non-extendable semisimple theory.
-/
import Canon.Lemmas.OpenClosedTFT.AdjoinPoint
import Canon.Lemmas.Semisimple.HomFamilyEquivalence

/-!
# Simple boundary conditions at every point

For boundary conditions over a power of an algebraically closed field, with split idempotents, a
choice of a simple supported object at every point generates the category, and it exists as soon
as every point supports some object. If some point supports none, a point can be adjoined.

## Main statements

* `OpenClosedTFT.BoundaryHyp.exists_simple_family`: the simple objects.
* `OpenClosedTFT.BoundaryHyp.homOrthogonal`: they are Hom-orthogonal.
* `OpenClosedTFT.BoundaryHyp.exists_extension`: the enlargement at a point supporting no object.
-/

open CategoryTheory Module

namespace OpenClosedTFT

universe u v w

variable {k : Type} [Field k] {C : Type w} [CommRing C] [Algebra k C] {B : Type u}
  [Category.{v} B] [Preadditive B] [Linear k B] {θC : C →ₗ[k] k}
  {θ : ∀ a : B, (a ⟶ a) →ₗ[k] k} {ι : ∀ a : B, C →ₗ[k] (a ⟶ a)}
  {adj : ∀ a : B, (a ⟶ a) →ₗ[k] C} {X : Type*} [DecidableEq X]

namespace BoundaryHyp

variable (H : BoundaryHyp k C B θC θ ι adj) (φ : C ≃ₐ[k] (X → k))
include H

/-- If every point supports an object, every point supports a simple object. -/
theorem exists_simple_family [IsAlgClosed k] [CharZero k] [IsIdempotentComplete B]
    (hsupp : ∀ i, ∃ b, ι b (φ.symm (Pi.single i 1)) ≠ 0) :
    ∃ S : X → B, ∀ i, ι (S i) (φ.symm (Pi.single i 1)) = 𝟙 (S i) ∧ 𝟙 (S i) ≠ 0 ∧
      ∀ f : S i ⟶ S i, ∃ c : k, f = c • 𝟙 (S i) := by
  choose S hS using fun i => H.exists_simple_of_ne_zero φ (hsupp i).choose_spec
  exact ⟨S, hS⟩

/-- Objects supported at distinct points form a Hom-orthogonal family. -/
theorem homOrthogonal (S : X → B) (hs : ∀ i, ι (S i) (φ.symm (Pi.single i 1)) = 𝟙 (S i)) :
    HomOrthogonal S := fun _ _ hij =>
  ⟨fun f g => (H.eq_zero_of_ne φ hij (hs _) (hs _) f).trans
    (H.eq_zero_of_ne φ hij (hs _) (hs _) g).symm⟩

/-- If no object is supported at the point `i`, the theory extends by an object isomorphic to no
old one, in the same universes. -/
theorem exists_extension [IsAlgClosed k] {i : X}
    (hi : ∀ b, ι b (φ.symm (Pi.single i 1)) = 0) :
    ∃ (t : k) (e : C), BoundaryHyp k C (AdjoinPoint k B) θC (AdjoinPoint.pointForm θ t)
      (AdjoinPoint.unit ι ((Pi.evalAlgHom k (fun _ : X => k) i).comp φ.toAlgHom))
      (AdjoinPoint.adjointMap adj e) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (θC (φ.symm (Pi.single i 1)))
  exact ⟨t, _, AdjoinPoint.boundaryHyp φ H hi ht.symm⟩

end BoundaryHyp

end OpenClosedTFT
