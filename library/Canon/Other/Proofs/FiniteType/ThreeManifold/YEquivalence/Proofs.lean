import Canon.Other.Proofs.FiniteType.ThreeManifold.YEquivalence
import Canon.Other.Proofs.Manifold.Casson.Basic
import Canon.Other.Proofs.Manifold.ConnectedSum.Smooth
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Units
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.ClosureValuation
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.Group

/-!
# The groups of `Y_n`-classes of homology spheres

Connected sum makes the `Y_n`-classes of homology spheres a commutative monoid, and every class is
a unit in it, since it is the value of surgery on a closed braid and such values are units.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open BraidGroup SphereYClass

/-- **The `Y_n`-classes of homology spheres form a commutative group.**

Route: departs from the clasper proof of Goussarov and Habiro, which cancels claspers modulo
higher degree. The product is `SphereYClass.exists_commGroup_sphere`: sums respect the relation
(`SphereYClass.mk_congr_isOrientedConnectedSum`) and homeomorphic manifolds are diffeomorphic
(`exists_diffeomorph_of_homeomorph`). For inverses every class is the value of surgery on a closed
framed braid (`exists_isClosureClass`, Alexander's theorem). These values form a surgery valuation
(`SphereYClass.closureValuation`: Markov moves, slides and deep pure commutators, the last being
tree surgeries by `apply_closureClass_mul_of_respects_ofClass`), and descent along the lower
central series of the pure braid groups with slides makes every value a unit
(`SurgeryValuation.isUnit_val`). -/
theorem yEquivalenceClasses_commGroup_proved {n : ℕ} (hn : 1 ≤ n) :
    (∀ M N : OrientedHomologySphere, ∃ P : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation) ∧
    (∃ S : OrientedHomologySphere, Nonempty (S.carrier ≃ₜ SphereThree)) ∧
    ∃ _ : CommGroup (Quot fun M N : OrientedHomologySphere =>
        IsYEquivalent n M.toClosedOrientedManifold N.toClosedOrientedManifold),
      (∀ M N P : OrientedHomologySphere,
        IsOrientedConnectedSum M.orientation N.orientation P.orientation →
          (Quot.mk _ M : Quot fun M N : OrientedHomologySphere =>
              IsYEquivalent n M.toClosedOrientedManifold N.toClosedOrientedManifold) *
            Quot.mk _ N = Quot.mk _ P) ∧
      ∀ S : OrientedHomologySphere, Nonempty (S.carrier ≃ₜ SphereThree) →
        (Quot.mk _ S : Quot fun M N : OrientedHomologySphere =>
          IsYEquivalent n M.toClosedOrientedManifold N.toClosedOrientedManifold) = 1 := by
  refine ⟨exists_orientedHomologySphere_connectedSum,
    ⟨OrientedHomologySphere.sphere, ⟨Homeomorph.refl _⟩⟩,
    exists_commGroup_sphere fun inst hone hside a => ?_⟩
  obtain ⟨m, β, φ, h⟩ := exists_val_closureValuation (hn := hn) (hone := hone) (hside := hside) a
  have hu : IsUnit ((closureValuation hn hone hside).val β φ) :=
    (closureValuation hn hone hside).isUnit_val β φ (by rw [h]; exact WithZero.coe_ne_zero)
  rw [h] at hu
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
  induction b using WithZero.recZeroCoe with
  | zero => simp at hb
  | coe b =>
    exact IsUnit.of_mul_eq_one b (WithZero.coe_inj.1 (by rwa [WithZero.coe_mul, WithZero.coe_one]))

end Canon
