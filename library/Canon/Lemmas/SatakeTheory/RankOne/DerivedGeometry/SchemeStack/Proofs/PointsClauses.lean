import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SpecEquivalence
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Products

/-!
# The stacks of schemes and their points

Schemes over a field of characteristic zero have stacks, whose points over ordinary algebras are
those of the scheme, and the stack of a spectrum is the affine prestack of its algebra.

## Main results

* `DerivedGeometry.exists_schemeStacks_points`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- **The stacks of schemes and their points.** -/
theorem exists_schemeStacks_points (k : Type u) [Field k] [CharZero k] :
    ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧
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
  exact ⟨F, η, hη,
    fun R => exists_isEquivalence_spec R (Prestack.isDerivedStack_spec hT _) _ (hη _),
    fun X => isEquivalence_schemeOnClassicalPoints hT _ (hη X)⟩

end SatakeTheory.RankOne.DerivedGeometry

end
