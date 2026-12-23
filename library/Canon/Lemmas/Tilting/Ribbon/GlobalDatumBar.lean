/-
Homomorphisms from `V(n)` and the bar map of a global datum.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.IntegralFormOperator
import Canon.Lemmas.Crystal.KashiwaraModule

/-!
# Homomorphisms from `V(n)` intertwine the bar involution with the bar map of a global datum

Let `D` be a global datum on a module `M` of the generic quantum group and let `φ : V(n) → M` be
a homomorphism of modules whose value at the highest weight vector `v_n` is fixed by the bar map
`Ψ` of `D`.

* `Tilting.GlobalDatum.Ψ_map`: `Ψ (φ x) = φ (bar x)` for every `x` in `V(n)`. Both sides are
  semilinear for the bar involution of `ℚ(q)` and commute with the `F_i`, and `V(n)` is spanned
  by the vectors `F_{i₁} ⋯ F_{iᵣ} v_n`.
-/

namespace Tilting

open QuantumGroup IntegrableModule IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

namespace GlobalDatum

/-- A homomorphism `φ` from `V(n)` whose value at the highest weight vector is fixed by the bar
map `Ψ` of a global datum intertwines the bar involution of `V(n)` with `Ψ`. -/
theorem Ψ_map (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M)
    (hφ : D.Ψ (φ (IntegrableModule.RootForm.vector C n)) =
      φ (IntegrableModule.RootForm.vector C n))
    (x : IntegrableModule.RootForm C n) :
    D.Ψ (φ x) = φ (IntegrableModule.RootForm.bar C n x) := by
  induction x using induction_word_smul_vector C n with
  | hw w =>
    change D.Ψ (φ (wordVector C n w)) = φ (bar C n (wordVector C n w))
    induction w with
    | nil => rw [wordVector_nil, bar_vector, hφ]
    | cons i w ih =>
      rw [wordVector_cons, bar_opF, ← F_smul C n i (wordVector C n w),
        ← F_smul C n i (bar C n (wordVector C n w)), φ.map_smul, φ.map_smul, D.Ψ_F, ih]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul a x hx =>
    rw [φ.map_smul_of_tower, D.Ψ_smul, hx, bar_smul, φ.map_smul_of_tower]

end GlobalDatum

end Tilting
