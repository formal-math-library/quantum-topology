import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.Monoid
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SphereClass

/-!
# The group of `Y_n`-classes from units

When every class is a unit of the monoid of `Y_n`-classes, connected sum makes the classes a
commutative group with the class of every manifold homeomorphic to the sphere as neutral element.

## Main results

* `Canon.SphereYClass.exists_commGroup_sphere`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open BraidGroup

/-- The commutative group of `Y_n`-classes of homology spheres, given that in the monoid, where
braids side by side are the product, all classes are units. -/
theorem SphereYClass.exists_commGroup_sphere {n : ℕ}
    (hunit : ∀ _ : CommMonoid (SphereYClass n),
      (1 : SphereYClass n) = mk n OrientedHomologySphere.sphere →
      (∀ (m k : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ) (γ : BraidGroup k) (ψ : Fin k → ℤ)
        (c d e : HomologySphereClass), IsClosureClass β φ c → IsClosureClass γ ψ d →
        IsClosureClass (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ) (Fin.append φ ψ) e →
          ofClass n c * ofClass n d = ofClass n e) → ∀ a : SphereYClass n, IsUnit a) :
    ∃ _ : CommGroup (SphereYClass n),
      (∀ M N P : OrientedHomologySphere,
        IsOrientedConnectedSum M.orientation N.orientation P.orientation →
          mk n M * mk n N = mk n P) ∧
      ∀ S : OrientedHomologySphere, Nonempty (S.carrier ≃ₜ SphereThree) →
        mk n S = 1 := by
  obtain ⟨inst, hone, hmul, hside⟩ := exists_commMonoid_sphere (n := n)
  obtain ⟨G, rfl⟩ := exists_commGroup (hunit inst hone hside)
  exact ⟨G, hmul, fun S hS => (mk_eq_mk_sphere n hS).trans hone.symm⟩

end Canon
