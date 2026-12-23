/-
Part of the Canon library: the tautological knot invariant on singular knots.
-/
import Canon.Vassiliev.Tautological
import Canon.Lemmas.Vassiliev.SkeinExtension
import Canon.Lemmas.Knot.KnotMonoid
import Canon.Lemmas.Knot.TrefoilKnotted
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The tautological knot invariant on singular knots

The facts about `Vassiliev.tautological` that are used to build on it.

* `Vassiliev.tautological_eq_sum`, `Vassiliev.tautological_ofLink`,
  `Vassiliev.tautological_eq_sub`: the alternating sum over every positive resolution, the value
  on knots and the skein relation.
* `Vassiliev.exists_linearMap_of_knotType`: every function of knot types is the restriction of
  one additive function on the algebra of knots.
* `Vassiliev.map_tautological`: an additive function on the algebra of knots takes on the
  tautological value of a singular knot the value of the extension of its restriction to knots.
* `Vassiliev.tautological_trefoilCrossingSingular`,
  `Vassiliev.tautological_trefoilUnfoldSingular`: two values.
-/

open scoped Manifold

namespace Vassiliev

open Knot Knot.MarkedSingularLink

variable {A : Type*} [AddCommGroup A] {k : ℕ}

/-- The tautological value of a singular knot is the alternating sum of the knots of every
positive complete resolution. -/
theorem tautological_eq_sum
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    tautological K = ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        KnotAlgebra.of (T ε).knotType :=
  skeinExtension_eq_sum _ hT

/-- The tautological value of a knot is its class. -/
theorem tautological_ofLink
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    tautological (ofLink L) = KnotAlgebra.of L.knotType :=
  skeinExtension_ofLink _ L

/-- The Vassiliev skein relation for the tautological invariant. -/
theorem tautological_eq_sub
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)}
    {T : (Fin (k + 1) → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (j : Fin (k + 1))
    {Kp Kn : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (hp : Kp.IsPositiveResolution fun ε => T (j.insertNth true ε))
    (hn : Kn.IsPositiveResolution fun ε => T (j.insertNth false ε)) :
    tautological K = tautological Kp - tautological Kn :=
  skeinExtension_eq_sub _ hT j hp hn

/-- The tautological value of a singular knot with `k + 1` double points is the difference of
the tautological values of two singular knots with `k` double points. -/
theorem exists_tautological_eq_sub
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)) :
    ∃ Kp Kn : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      tautological K = tautological Kp - tautological Kn := by
  obtain ⟨Kp, Kn, h⟩ := exists_skeinExtension_eq_sub K
  exact ⟨Kp, Kn, h _ _⟩

/-- The algebra of knots is free on the knot types: every function of knot types with values in
an abelian group is the restriction of an additive function on the algebra of knots. -/
theorem exists_linearMap_of_knotType (u : KnotType → A) :
    ∃ φ : KnotAlgebra →ₗ[ℤ] A, ∀ K : KnotType, φ (KnotAlgebra.of K) = u K := by
  let b : Module.Basis KnotType ℤ KnotAlgebra :=
    Module.Basis.mk KnotAlgebra.linearIndependent_of (by rw [KnotAlgebra.span_range_of])
  refine ⟨b.constr ℤ u, fun K => ?_⟩
  have h := b.constr_basis ℤ u K
  rwa [Module.Basis.mk_apply] at h

/-- Every invariant of knots with values in an abelian group is the restriction of an additive
function on the algebra of knots. -/
theorem exists_linearMap_of_quot
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) :
    ∃ φ : KnotAlgebra →ₗ[ℤ] A,
      ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        φ (KnotAlgebra.of L.knotType) = v (Quot.mk _ L) := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_knotType fun K =>
    v (Quot.mk _ (Function.surjInv Link.knotType_surjective K))
  refine ⟨φ, fun L => ?_⟩
  rw [hφ]
  exact congrArg v (Quot.sound (Link.knotType_eq_iff.1
    (Function.surjInv_eq Link.knotType_surjective L.knotType)))

/-- An additive function on the algebra of knots takes on the tautological value of a singular
knot the value of the extension of its restriction to knots. -/
theorem map_tautological (φ : KnotAlgebra →+ A)
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (h : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      φ (KnotAlgebra.of L.knotType) = v (Quot.mk _ L))
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    φ (tautological K) = skeinExtension v K := by
  rw [tautological, map_skeinExtension]
  congr 1
  funext c
  induction c using Quot.ind with
  | mk L => exact h L

/-- The tautological value of the singular knot with one double point between the trivial knot
and the left trefoil. -/
theorem tautological_trefoilCrossingSingular :
    tautological trefoilCrossingSingular =
      KnotAlgebra.of unknot.knotType - KnotAlgebra.of leftTrefoil.knotType :=
  skeinExtension_trefoilCrossingSingular _

/-- The tautological value of the singular knot with two double points whose positive
resolution consists of the left trefoil and three trivial knots. -/
theorem tautological_trefoilUnfoldSingular :
    tautological trefoilUnfoldSingular =
      KnotAlgebra.of leftTrefoil.knotType - KnotAlgebra.of unknot.knotType :=
  skeinExtension_trefoilUnfoldSingular _

/-- The left trefoil and the trivial knot are different elements of the algebra of knots. -/
theorem of_knotType_leftTrefoil_ne :
    KnotAlgebra.of leftTrefoil.knotType ≠ KnotAlgebra.of unknot.knotType := fun h =>
  not_isotopic_leftTrefoil_unknot (Link.knotType_eq_iff.1 (KnotAlgebra.of_injective h))

end Vassiliev
