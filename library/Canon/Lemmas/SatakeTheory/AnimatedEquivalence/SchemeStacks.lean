import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.FullyFaithful
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SpecEquivalence
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Schemes as derived stacks over the rationals

Schemes over a `ℚ`-algebra embed fully faithfully in derived stacks. The stack of a scheme has the
same points over ordinary algebras, and that of a spectrum is the affine prestack of its algebra.

## Main results

* `SatakeTheory.AnimatedEquivalence.exists_fullyFaithful_schemeStacks`
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

/-- **Schemes embed fully faithfully in derived stacks.** -/
theorem exists_fullyFaithful_schemeStacks (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧
      IsFullyFaithfulToPrestacks F ∧
      (∀ R : CommAlgCat.{u} k,
        ∃ θ : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
            (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ⟶
            F.obj ((algSpec (CommRingCat.of k)).obj (op R)),
          InfinityCat.IsEquivalence θ.hom.left ∧
            θ.hom.left.app _ (Prestack.Spec.identityPoint _) =
              (η.app ((algSpec (CommRingCat.of k)).obj (op R))).left.app (op ⦋0⦌)
                (specOrdinaryPoint R)) ∧
      ∀ X, InfinityCat.IsEquivalence (schemeOnClassicalPoints (η.app X)) := by
  have h := exists_schemeStacks (k := k) (𝟭 (Over (Spec (CommRingCat.of k))))
  rw [Functor.id_comp] at h
  obtain ⟨F, η, hη⟩ := h
  have hT := isEquivalence_toAnimated k
  have hcl := fun X => isEquivalence_schemeOnClassicalPoints hT _ (hη X)
  exact ⟨F, η, hη,
    isFullyFaithfulToPrestacks_of_isEquivalence_schemeOnClassicalPoints F η hη hcl,
    fun R => exists_isEquivalence_spec R (Prestack.isDerivedStack_spec hT _) _ (hη _), hcl⟩

end SatakeTheory.AnimatedEquivalence

end
