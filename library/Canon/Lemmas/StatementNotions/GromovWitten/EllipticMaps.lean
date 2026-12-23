/-
The stable maps of genus one and degree one to the line.
-/
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant
import Canon.Lemmas.StatementNotions.GromovWitten.EllipticIntegral

/-!
# Stable maps of genus one and degree one

Such a map is an isomorphism from one component of the curve to the line.  The rest of the curve has
genus one, meets this component in one point and is contracted.  So the maps form the space
`M̄_{1,1} × ℙ¹`, whose dimension is that of the virtual class, which is the ordinary fundamental
class.  On the contracted curve `E` over the point `p` the pull back of `O(-1)` is trivial, and
`H¹(f^* O(-1)) = H¹(E, O_E) ⊗ O(-1)_p`.  So `R¹π_* f^* O(-1)` is the line bundle `𝔼^∨ ⊠ O(-1)`, for
the Hodge bundle `𝔼`.

For `ℙ¹` we take the space `M̄_{0,4}`, where the cotangent lines at a marked point form `O(1)`.

## Main definitions

* `StatementNotions.GromovWitten.EllipticMaps`: the space `M̄_{1,1} × ℙ¹`.
* `StatementNotions.GromovWitten.EllipticMaps.chernClass`: the Chern class of `𝔼^∨ ⊠ O(-1)`.

## Main results

* `StatementNotions.GromovWitten.virtualIntegral_eq_productIntegral`,
  `conifoldInvariant_eq_productIntegral`: the invariant of genus one and degree one is the integral
  of the Euler class of the sum of two such bundles.
-/

open FurtherTheory GromovWitten FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace StatementNotions.GromovWitten

open StableNodalCurve (Moduli)

/-- The space `M̄_{1,1} × ℙ¹` of stable maps of genus one and degree one, with `ℙ¹ = M̄_{0,4}`. -/
abbrev EllipticMaps : Type 1 := ∀ i : Fin 2, Moduli (![1, 0] i) (![1, 4] i)

namespace EllipticMaps

/-- The contracted curve of a stable map. -/
def curve : C(EllipticMaps, Moduli 1 1) := ⟨fun x => x 0, continuous_apply 0⟩

/-- The point of the line over which the contracted curve lies. -/
def point : C(EllipticMaps, Moduli 0 4) := ⟨fun x => x 1, continuous_apply 1⟩

/-- The Chern class `-λ_1 - h` of the line bundle `𝔼^∨ ⊠ O(-1)`. -/
def chernClass : evenRing EllipticMaps :=
  -evenPullback curve (hodgeClass 1 1 1) - evenPullback point (cotangentClass 0)

/-- The integral over `M̄_{1,1} × ℙ¹` of a product. -/
theorem productIntegral_mul (x : evenRing (Moduli 1 1)) (y : evenRing (Moduli 0 4)) :
    DeligneMumford.productIntegral ![1, 0] ![1, 4]
        (evenPullback curve x * evenPullback point y : evenRing EllipticMaps).1 =
      DeligneMumford.integral 1 1 x.1 * DeligneMumford.integral 0 4 y.1 := by
  have h := FixedLocus.productIntegral_prod ![1, 0] ![1, 4]
    (Fin.cons x (Fin.cons y finZeroElim) : ∀ i : Fin 2, evenRing (Moduli (![1, 0] i) (![1, 4] i)))
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at h
  exact h

/-- The Chern class of the Hodge bundle has the integral `1 / 24` over `M̄_{1,1}`, and the constant
`1` has the integral `0`. -/
theorem integral_curve : DeligneMumford.integral 1 1 (hodgeClass 1 1 1).1 = 1 / 24 ∧
    DeligneMumford.integral 1 1 (1 : evenRing (Moduli 1 1)).1 = 0 := by
  have h (P : MvPolynomial ℕ ℂ) := FixedLocus.hodgeIntegral_eq_integral_prod (g := 1) P
    (fun _ : Fin 1 => 0)
  simp only [pow_zero, Finset.prod_const_one, mul_one] at h
  constructor
  · have hX : (MvPolynomial.X 1 : MvPolynomial ℕ ℂ) =
        MvPolynomial.C (-1) * (dualHodgePolynomial 1 0 * MvPolynomial.X 1 ^ 0) := by
      simp [dualHodgePolynomial, Finset.sum_range_succ]
    rw [← MvPolynomial.aeval_X (R := ℂ) (hodgeClass 1 1) 1, ← h, hX, hodgeIntegral_C_mul]
    refine (congrArg _ (hodgeIntegral_one_singleton 0 0 0)).trans ?_
    norm_num
  · rw [← map_one (MvPolynomial.aeval (R := ℂ) (hodgeClass 1 1)), ← h]
    exact hodgeIntegral_eq_zero 1 _ (MvPolynomial.isWeightedHomogeneous_one ℂ _) (by simp)

/-- The cotangent line class has the integral `1` over `M̄_{0,4}`, and the constant `1` has the
integral `0`. -/
theorem integral_point :
    DeligneMumford.integral 0 4 (cotangentClass (g := 0) (0 : Fin 4)).1 = 1 ∧
      DeligneMumford.integral 0 4 (1 : evenRing (Moduli 0 4)).1 = 0 := by
  have h := FixedLocus.hodgeIntegral_eq_integral_prod (g := 0) (n := 4) (1 : MvPolynomial ℕ ℂ)
  constructor
  · have h1 := h ![1, 0, 0, 0]
    rw [hodgeIntegral_one, psiIntegral_eq_psiNumber, map_one, one_mul, Fin.prod_univ_four] at h1
    have h2 : psiNumber 0 ↑[1, 0, 0, 0] = 1 := by decide +kernel
    simpa [h2] using h1.symm
  · have h1 := h fun _ => 0
    simp only [pow_zero, Finset.prod_const_one, mul_one, map_one] at h1
    rw [← h1]
    exact hodgeIntegral_eq_zero 0 _ (MvPolynomial.isWeightedHomogeneous_one ℂ _) (by simp)

end EllipticMaps

open EllipticMaps in
/-- **The localisation sum is an ordinary integral in genus one and degree one**: for every torus it
is the integral over the space `M̄_{1,1} × ℙ¹` of the stable maps of the Euler class of
`R¹π_* f^* (O(-1) ⊕ O(-1))`. -/
theorem virtualIntegral_eq_productIntegral (t a b : ℂ) : virtualIntegral t 1 1 a b =
    DeligneMumford.productIntegral ![1, 0] ![1, 4] (EllipticMaps.chernClass ^ 2).1 := by
  wlog ht : t ≠ 0 generalizing t a b
  · rw [not_not.1 ht, virtualIntegral_zero]
    exact this _ _ _ one_ne_zero
  rw [virtualIntegral_eq_conifoldSum ht 1 one_pos, conifoldSum_elliptic ht]
  have h : chernClass ^ 2 =
      evenPullback curve (hodgeClass 1 1 1 ^ 2) * evenPullback point 1 +
        (evenPullback curve (hodgeClass 1 1 1) * evenPullback point (cotangentClass 0) +
          evenPullback curve (hodgeClass 1 1 1) * evenPullback point (cotangentClass 0)) +
        evenPullback curve 1 * evenPullback point (cotangentClass 0 ^ 2) := by
    rw [chernClass, map_pow, map_pow, map_one, map_one]
    ring
  rw [h, Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_add, map_add, map_add, map_add,
    productIntegral_mul, productIntegral_mul, productIntegral_mul, integral_curve.1,
    integral_curve.2, integral_point.1, integral_point.2]
  norm_num

/-- **The invariant `N_{1,1}` is the integral over the space of stable maps** of the Euler class of
`R¹π_* f^* (O(-1) ⊕ O(-1))`. -/
theorem conifoldInvariant_eq_productIntegral : (conifoldInvariant 1 1 : ℂ) =
    DeligneMumford.productIntegral ![1, 0] ![1, 4] (EllipticMaps.chernClass ^ 2).1 := by
  rw [ratCast_conifoldInvariant_eq_virtualIntegral, virtualIntegral_eq_productIntegral]

end StatementNotions.GromovWitten
