import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProduct
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient

/-!
# Coefficients of kernels

A kernel on pairs of points has coefficients in the second point: the product of the kernel with the
pullback of a sheaf from the first point is integrated over a family of second points.

## Main definition

* `SatakeTheory.MainEquivalence.kernelCoefficient`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- The coefficient, in the second variable, of the product of sheaves `F` on the first one with a
kernel. -/
def kernelCoefficient (K : sheafColours (fiberProduct τ₁ τ₂).deRham)
    {g : (fiberProduct τ₁ b).obj} {z : (fiberProduct τ₂ b).obj} (c : FamilyProduct g z)
    [Algebra.Smooth k (T₁.p.obj g.fst)] [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj c.pair)]
    (ψ : T₂.p.obj z.fst) : sheafColours T₁.deRham ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k (T₁.p.obj g.fst))) :=
  colourPullback (deRhamMap (fiberProductFst τ₁ τ₂)) ⋙ tensorRight K ⋙
    colourCoefficient c.pair c.fromLeft (c.fromRight ψ)

end SatakeTheory.MainEquivalence

end
