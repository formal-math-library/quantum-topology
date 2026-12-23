/-
The stable maps of genus zero and degree two to the line.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.EllipticMaps

/-!
# Stable maps of genus zero and degree two

Such a map is the double cover `y² = b` of the line for a binary quadratic form `b ≠ 0`, and it is
determined by the two zeros of `b`, its branch points.  If these are equal the curve is a pair of
lines.  The only automorphism but the identity is `y ↦ -y`.  So the maps with numbered branch points
form the space `ℙ¹ × ℙ¹`, whose dimension is that of the virtual class, and an integral over all
maps is a quarter of the integral over this space: there are two numberings and two automorphisms.
The line `H¹(f^* O(-1))` is spanned by `y`, and its square by `b`.  So the Chern class of
`R¹π_* f^* O(-1)` is half of that of `O(-1) ⊠ O(-1)`.

For `ℙ¹` we take the space `M̄_{0,4}`, where the cotangent lines at a marked point form `O(1)`.

## Main definitions

* `StatementNotions.GromovWitten.DoubleCovers`: the space `ℙ¹ × ℙ¹`.
* `StatementNotions.GromovWitten.DoubleCovers.chernClass`: the Chern class of `R¹π_* f^* O(-1)`.

## Main results

* `StatementNotions.GromovWitten.virtualIntegral_eq_doubleCovers`,
  `conifoldInvariant_eq_doubleCovers`: the invariant of genus zero and degree two is the integral of
  the Euler class of the sum of two such bundles.
-/

open FurtherTheory GromovWitten FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace StatementNotions.GromovWitten

open StableNodalCurve (Moduli)

/-- The space `ℙ¹ × ℙ¹` of stable maps of genus zero and degree two with numbered branch points. -/
abbrev DoubleCovers : Type 1 := ∀ i : Fin 2, Moduli (![0, 0] i) (![4, 4] i)

namespace DoubleCovers

/-- The first branch point of a double cover. -/
def first : C(DoubleCovers, Moduli 0 4) := ⟨fun x => x 0, continuous_apply 0⟩

/-- The second branch point of a double cover. -/
def second : C(DoubleCovers, Moduli 0 4) := ⟨fun x => x 1, continuous_apply 1⟩

/-- The Chern class `-(h₁ + h₂) / 2` of the line bundle spanned by `y`. -/
def chernClass : evenRing DoubleCovers :=
  -((1 / 2 : ℂ) • (evenPullback first (cotangentClass 0) + evenPullback second (cotangentClass 0)))

/-- The integral over `ℙ¹ × ℙ¹` of a product. -/
theorem productIntegral_mul (x y : evenRing (Moduli 0 4)) :
    DeligneMumford.productIntegral ![0, 0] ![4, 4]
        (evenPullback first x * evenPullback second y : evenRing DoubleCovers).1 =
      DeligneMumford.integral 0 4 x.1 * DeligneMumford.integral 0 4 y.1 := by
  have h := FixedLocus.productIntegral_prod ![0, 0] ![4, 4]
    (Fin.cons x (Fin.cons y finZeroElim) : ∀ i : Fin 2, evenRing (Moduli (![0, 0] i) (![4, 4] i)))
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at h
  exact h

end DoubleCovers

open DoubleCovers

/-- **The localisation sum is an ordinary integral in genus zero and degree two**: for every torus
it is the integral over the stable maps of the Euler class of `R¹π_* f^* (O(-1) ⊕ O(-1))`. -/
theorem virtualIntegral_eq_doubleCovers (t a b : ℂ) : virtualIntegral t 0 2 a b =
    DeligneMumford.productIntegral ![0, 0] ![4, 4] (chernClass ^ 2).1 / 4 := by
  wlog ht : t ≠ 0 generalizing t a b
  · rw [not_not.1 ht, virtualIntegral_zero]
    exact this _ _ _ one_ne_zero
  rw [virtualIntegral_eq_conifoldSum ht 0 two_pos, conifoldSum_doubleCovers ht]
  have h : chernClass ^ 2 = (1 / 4 : ℂ) •
      (evenPullback first (cotangentClass 0 ^ 2) * evenPullback second 1 +
        (evenPullback first (cotangentClass 0) * evenPullback second (cotangentClass 0) +
          evenPullback first (cotangentClass 0) * evenPullback second (cotangentClass 0)) +
        evenPullback first 1 * evenPullback second (cotangentClass 0 ^ 2)) := by
    rw [chernClass, map_pow, map_pow, map_one, map_one, neg_sq, smul_pow]
    congr 1
    · norm_num
    · ring
  rw [h, Subalgebra.coe_smul, Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_add, map_smul,
    map_add, map_add, map_add, productIntegral_mul, productIntegral_mul, productIntegral_mul,
    EllipticMaps.integral_point.1, EllipticMaps.integral_point.2]
  norm_num

/-- **The invariant `N_{0,2}` is the integral over the stable maps** of the Euler class of
`R¹π_* f^* (O(-1) ⊕ O(-1))`. -/
theorem conifoldInvariant_eq_doubleCovers : (conifoldInvariant 0 2 : ℂ) =
    DeligneMumford.productIntegral ![0, 0] ![4, 4] (chernClass ^ 2).1 / 4 := by
  rw [ratCast_conifoldInvariant_eq_virtualIntegral, virtualIntegral_eq_doubleCovers]

end StatementNotions.GromovWitten
