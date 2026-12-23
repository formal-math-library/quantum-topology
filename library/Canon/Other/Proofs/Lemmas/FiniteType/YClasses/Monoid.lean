import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidExistence
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidMonoid
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SideBySide
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SumSurgery

/-!
# The monoid of `Y_n`-classes of homology spheres

Connected sum makes the `Y_n`-classes of homology spheres a commutative monoid with the class of
the sphere as one, closed braids side by side presenting the product.

## Main results

* `Canon.SphereYClass.exists_commMonoid_sphere`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open BraidGroup

/-- The commutative monoid of `Y_n`-classes of homology spheres, the sphere its one and closed
braids side by side giving the product. -/
theorem SphereYClass.exists_commMonoid_sphere {n : ℕ} :
    ∃ _ : CommMonoid (SphereYClass n),
      (1 : SphereYClass n) = mk n OrientedHomologySphere.sphere ∧
      (∀ M N P : OrientedHomologySphere,
        IsOrientedConnectedSum M.orientation N.orientation P.orientation →
          mk n M * mk n N = mk n P) ∧
      ∀ (m k : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ) (γ : BraidGroup k) (ψ : Fin k → ℤ)
        (c d e : HomologySphereClass), IsClosureClass β φ c → IsClosureClass γ ψ d →
        IsClosureClass (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ) (Fin.append φ ψ) e →
          ofClass n c * ofClass n d = ofClass n e :=
  exists_commMonoid_of_braids _ mk_congr_isOrientedConnectedSum
    (fun c => let ⟨m, β, φ, _, h⟩ := exists_isClosureClass c; ⟨m, β, φ, h⟩)
    (fun _ _ _ _ _ _ _ _ h h' => h.exists_isOrientedConnectedSum h') isClosureClass_sphere

end Canon
