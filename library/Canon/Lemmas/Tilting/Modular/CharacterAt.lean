/-
The value of the character of a representation of the restricted quantum group at a point of
the torus.
-/
import Canon.Lemmas.Tilting.Character.Trace
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Hopf.FDRep

/-!
# The value of a character at `q ^ (2 (x + ρ))`

For a finite-dimensional representation `N` of the restricted quantum group at `ζ = s ^ D`,
`D` the determinant of the Cartan matrix, and a weight `x`, the sum

  `χ_N(x) = ∑_μ dim N_μ · s ^ (2 D (μ, x + ρ))`

over the weights `μ` is the value of the character of `N` at the point `q ^ (2 (x + ρ))` of the
torus.  It is the scalar by which the partial trace over `N` of the double braiding acts on a
vector of highest weight `x`, and at `x = 0` it is the trace of `K_{2ρ}` on `N`, the dimension
of `N` for the pivotal structure of `K_{2ρ}`.

* `Tilting.characterAt C s N x`: the value `χ_N(x)`.
* `Tilting.trace_K_twoRho_eq_characterAt_zero`: for `N` of type 1 and a datum of finite type,
  the trace of `K_{2ρ}` on `N` is `χ_N(0)`.
-/

universe u

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ)

/-- The value `χ_N(x) = ∑_μ dim N_μ · s ^ (2 D (μ, x + ρ))` of the character of a
finite-dimensional representation `N` of the restricted quantum group at `ζ = s ^ D`, at the
point `q ^ (2 (x + ρ))` of the torus: the sum over the weights `μ` of the dimension of the
weight space of `μ` times `s ^ (2 D (μ, x + ρ))`, where `D (·, ·)` is the integer form
`CartanDatum.scaledWeightForm` and `ρ` the Weyl vector. -/
noncomputable def characterAt
    (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) (x : I → ℤ) : k :=
  ∑ᶠ μ : I → ℤ, (Module.finrank k (RestrictedUq.weightSpace N.ρ μ) : k) *
    ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k)

variable {C} in
/-- For a datum of finite type, `D` times the pairing of a weight `μ` with the sum `2ρ` of the
positive roots is twice the integer form of `μ` with the Weyl vector. -/
theorem index_mul_weight_twoRho (hC : C.IsFiniteType) (μ : I → ℤ) :
    C.index * C.weight μ C.twoRho = 2 * C.scaledWeightForm μ C.rho := by
  have h1 : C.weight μ C.twoRho = C.form C.twoRho μ := by
    simp [CartanDatum.weight, CartanDatum.form, Finsupp.liftAddHom_apply, Finsupp.sum_fintype]
  rw [h1, ← CartanDatum.scaledWeightForm_toWeight_left, hC.toWeight_twoRho, two_smul,
    CartanDatum.scaledWeightForm_add_left, CartanDatum.scaledWeightForm_comm, two_mul]

variable {C} in
/-- **The trace of `K_{2ρ}` is the value of the character at `0`.**  On a finite-dimensional
representation of type 1 of the restricted quantum group of a Cartan datum of finite type. -/
theorem trace_K_twoRho_eq_characterAt_zero (hC : C.IsFiniteType)
    (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))
    (hN : RestrictedUq.IsTypeOne N.ρ) :
    LinearMap.trace k N.V
        (N.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho)) =
      characterAt C s N 0 := by
  rw [RestrictedUq.trace_K_eq_finsum_finrank N.ρ hN C.twoRho, characterAt]
  refine finsum_congr fun μ => ?_
  rw [← zpow_mul, index_mul_weight_twoRho hC, zero_add]

end Tilting
