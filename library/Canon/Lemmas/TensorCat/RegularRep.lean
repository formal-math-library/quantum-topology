import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FDRep

/-!
# The regular representation of a finite group

Two lemmas, over Mathlib alone, that bound the simple finite-dimensional representations of a
finite group `G` over a field `k`.

* `TensorCat.RegularRep.exists_iso_of_hom_ne_zero`: in an abelian category, a simple object
  that receives a non-zero morphism from a finite direct sum of simple objects is isomorphic
  to one of the summands.
* `TensorCat.RegularRep.exists_hom_ne_zero`: every representation that is not zero receives a
  non-zero morphism from the regular representation on the group algebra.

So, as soon as the regular representation is a finite direct sum of simple representations,
its summands are all the simple representations up to isomorphism.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace TensorCat.RegularRep

section Abelian

variable {C : Type*} [Category C] [Abelian C]

/-- A simple object that receives a non-zero morphism from a finite direct sum of simple
objects is isomorphic to one of the summands, by Schur's lemma. -/
theorem exists_iso_of_hom_ne_zero {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit)
    (hS : ∀ i, Simple (S i)) {Z : C} [Simple Z] (φ : b.pt ⟶ Z) (hφ : φ ≠ 0) :
    ∃ i, Nonempty (Z ≅ S i) := by
  by_contra hcon
  apply hφ
  refine hb.isColimit.hom_ext fun ⟨i⟩ => ?_
  have := hS i
  have h0 : b.ι i ≫ φ = 0 := by
    by_contra hne
    have : IsIso (b.ι i ≫ φ) := isIso_of_hom_simple hne
    exact hcon ⟨i, ⟨(asIso (b.ι i ≫ φ)).symm⟩⟩
  simpa using h0

end Abelian

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- A finite-dimensional representation of a finite group that is not zero receives a
non-zero morphism from the regular representation: for a vector `x`, the group element `g`
goes to `g • x`. -/
theorem exists_hom_ne_zero (V : FDRep k G) (hV : ¬ IsZero V) :
    ∃ φ : FDRep.of (Representation.leftRegular k G) ⟶ V, φ ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
    by_contra hcon
    apply hV
    rw [IsZero.iff_id_eq_zero]
    ext y
    have hy : y = 0 := not_not.1 fun h => hcon ⟨y, h⟩
    rw [hy]
    exact (map_zero _).trans (map_zero _).symm
  let L : MonoidAlgebra k G →ₗ[k] V :=
    Finsupp.lift V k G (fun g => V.ρ g x) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hL : ∀ (g : G) (r : k), L (MonoidAlgebra.single g r) = r • V.ρ g x := fun g r => by
    simp [L]
  let φ : FDRep.of (Representation.leftRegular k G) ⟶ V :=
    { hom := ObjectProperty.homMk (X := FGModuleCat.of k (MonoidAlgebra k G))
        (ModuleCat.ofHom L)
      comm := fun g => by
        ext h : 2
        refine LinearMap.ext_ring ?_
        show L (Representation.leftRegular k G g (MonoidAlgebra.single h 1)) =
          V.ρ g (L (MonoidAlgebra.single h 1))
        simp [hL] }
  refine ⟨φ, fun h0 => hx ?_⟩
  have h1 : L (MonoidAlgebra.single 1 1) = 0 :=
    congrArg (fun t : FDRep.of (Representation.leftRegular k G) ⟶ V =>
      t.hom.hom.hom (MonoidAlgebra.single 1 1)) h0
  rw [hL] at h1
  simpa using h1

end TensorCat.RegularRep
