import Canon.Lemmas.Links3.Proofs.Category.FormalSeries
import Canon.Other.Proofs.Category.Fusion.Deformation

/-!
# Formal deformations of tensor categories and their equivalences

The formal deformations of the constraints of a monoidal category that are used in the proofs are
the official ones, and so are their equivalences.

## Main definitions

* `Published3.Links.DeformationEquivalence.deformationEquiv`: the two kinds of deformations
  correspond, with the same power series as constraints.

## Main results

* `Published3.Links.DeformationEquivalence.nonempty_equivalence_iff`: two deformations are
  equivalent in one sense exactly when they are in the other.
* `Published3.Links.DeformationEquivalence.isTrivial_iff`: the trivial deformations agree.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.DeformationEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- **Formal deformations.**  The two notions correspond to each other, with the same power series
as constraints. -/
def deformationEquiv : Canon.FormalDeformation C ≃ TensorCat.FormalDeformation C where
  toFun D :=
    { assoc := fun X Y Z => (FormalSeries.equivalence C).functor.mapIso (D.associator X Y Z)
      assoc_zero := D.associator_coeff_zero
      assoc_naturality := fun f g h => D.associator_naturality f g h
      leftUnitor := fun X => (FormalSeries.equivalence C).functor.mapIso (D.leftUnitor X)
      leftUnitor_zero := D.leftUnitor_coeff_zero
      leftUnitor_naturality := fun f => D.leftUnitor_naturality f
      rightUnitor := fun X => (FormalSeries.equivalence C).functor.mapIso (D.rightUnitor X)
      rightUnitor_zero := D.rightUnitor_coeff_zero
      rightUnitor_naturality := fun f => D.rightUnitor_naturality f
      pentagon := D.pentagon
      triangle := D.triangle }
  invFun D :=
    { associator := fun X Y Z => (FormalSeries.equivalence C).inverse.mapIso (D.assoc X Y Z)
      leftUnitor := fun X => (FormalSeries.equivalence C).inverse.mapIso (D.leftUnitor X)
      rightUnitor := fun X => (FormalSeries.equivalence C).inverse.mapIso (D.rightUnitor X)
      associator_coeff_zero := D.assoc_zero
      leftUnitor_coeff_zero := D.leftUnitor_zero
      rightUnitor_coeff_zero := D.rightUnitor_zero
      associator_naturality := fun f g h => D.assoc_naturality f g h
      leftUnitor_naturality := fun f => D.leftUnitor_naturality f
      rightUnitor_naturality := fun f => D.rightUnitor_naturality f
      pentagon := D.pentagon
      triangle := D.triangle }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Equivalence of formal deformations.**  There is an equivalence of two deformations exactly
when they are equivalent in the official sense. -/
theorem nonempty_equivalence_iff (D₁ D₂ : Canon.FormalDeformation C) :
    Nonempty (Canon.FormalDeformation.Equivalence D₁ D₂) ↔
      (deformationEquiv D₁).IsEquivalent (deformationEquiv D₂) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨fun X Y => (FormalSeries.equivalence C).functor.mapIso (e.μ X Y),
      (FormalSeries.equivalence C).functor.mapIso e.ε, e.μ_coeff_zero, e.ε_coeff_zero,
      fun f g => e.μ_naturality f g, e.associativity, e.left_unitality, e.right_unitality⟩
  · rintro ⟨μ, ε, hμ, hε, hn, ha, hl, hr⟩
    exact ⟨{
      μ := fun X Y => (FormalSeries.equivalence C).inverse.mapIso (μ X Y)
      ε := (FormalSeries.equivalence C).inverse.mapIso ε
      μ_coeff_zero := hμ
      ε_coeff_zero := hε
      μ_naturality := fun f g => hn f g
      associativity := ha
      left_unitality := hl
      right_unitality := hr }⟩

/-- **Trivial deformations.**  A deformation is trivial exactly when it is equivalent in the
official sense to the deformation with the constraints of `C`. -/
theorem isTrivial_iff (D : Canon.FormalDeformation C) :
    D.IsTrivial ↔ (deformationEquiv D).IsEquivalent (TensorCat.FormalDeformation.trivial C) :=
  nonempty_equivalence_iff D (Canon.FormalDeformation.trivial C)

end Published3.Links.DeformationEquivalence
