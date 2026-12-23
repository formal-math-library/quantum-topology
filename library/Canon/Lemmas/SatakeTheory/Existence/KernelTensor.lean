import Canon.Lemmas.SatakeTheory.Existence.MiddleTensor

/-!
# Tensoring with a kernel on the middle spaces

A kernel is a section, over the operators, of the sheaves on the middle spaces.  Pulled back to the
middle spaces and tensored with it, a sheaf on a space over the tuples gives one on the middle
spaces.

## Main definitions

* `SatakeTheory.kernelTensor`: the map `F ↦ q^* F ⊗ K`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (V : Over (operationTuples X).left) (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H V)
  (hK : K ≫ middleSheaves.proj k H V = 𝟙 _)

/-- The pullback of a sheaf on the space over the tuples and the kernel over its operator. -/
def kernelPair :
    spaceSheaves V ⟶ Limits.pullback (middleSheaves.proj k H V) (middleSheaves.proj k H V) :=
  pullback.lift (middleSheaves.fromSpace k H V) (spaceSheaves.proj V ≫ K)
    (by rw [Category.assoc, hK, Category.comp_id, middleSheaves.fromSpace_proj])

/-- **Tensoring with a kernel**: the pullback of a sheaf to the middle spaces, tensored with the
kernel. -/
def kernelTensor : spaceSheaves V ⟶ middleSheaves k H V :=
  kernelPair V H K hK ≫ sheafTensor _ _ τ

/-- It lies over the operators. -/
theorem kernelTensor_proj :
    kernelTensor V H τ K hK ≫ middleSheaves.proj k H V = spaceSheaves.proj V := by
  rw [kernelTensor, Category.assoc, sheafTensor_proj, kernelPair, pullback.lift_fst_assoc,
    middleSheaves.fromSpace_proj]

end SatakeTheory

end
