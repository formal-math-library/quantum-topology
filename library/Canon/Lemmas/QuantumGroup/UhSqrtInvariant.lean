/-
The universal invariant of `U_√h` as an extension of scalars, and its clasp element.
-/
import Canon.Lemmas.Hadic.ClaspSymmetry
import Canon.Lemmas.Hadic.SemilinearInvariant
import Canon.Lemmas.QuantumGroup.RMatrix.SqrtWordIndependence
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhInvariant
import Canon.QuantumGroup.UhSqrtInvariant

/-!
# The universal invariant of `U_√h` and that of `U_h(𝔤)`

The universal invariant of a bottom tangle for `U_√h` is the image of its universal invariant for
`U_h(𝔤)`, under the extension of scalars `h ↦ X ^ 2` from power series in `h` to power series in
`X = √h`.

## Main results

* `QuantumGroup.UhSqrt.exists_map_universalInvariant`: the extension of scalars of the invariants.
* `QuantumGroup.UhSqrt.isAntipode`: the axioms of a topological Hopf algebra for `U_√h`.
* `QuantumGroup.UhSqrt.completionLinearMap_claspElement`: `(id ⊗̂ S²)(c) = c₂₁` for the clasp
  element.
-/

open PowerSeries

namespace QuantumGroup

namespace UhSqrt

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- **The universal invariants of `U_√h` and of `U_h(𝔤)`.**  Let `f : k₀ → k` be a homomorphism of
commutative `ℚ`-algebras.  There is a ring homomorphism `Θ` from `U_h(𝔤)` over `k₀`, at
`v = e^{h/2}`, to `U_√h` over `k` that is semilinear over the substitution `h ↦ X ^ 2` and preserves
the generators, and for every `n` its completed tensor power carries the universal invariant of
every bottom tangle with `n` components for `U_h(𝔤)` to its universal invariant for `U_√h`. -/
theorem exists_map_universalInvariant {k₀ : Type*} [CommRing k₀] [Algebra ℚ k₀] (f : k₀ →+* k)
    (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) (n : ℕ) :
    ∃ (Θ : UhB k₀ C (UhB.halfParameter k₀) →+* UhSqrt k C)
      (Θn : Hadic.completedPower k₀ (UhB k₀ C (UhB.halfParameter k₀)) n →+*
        Hadic.completedPower k (UhSqrt k C) n),
      (∀ r u, Θ (r • u) = UhB.sqrtHom f r • Θ u) ∧
      ((∀ i, Θ (UhB.E k₀ C _ i) = UhB.E k C (parameter k) i) ∧
        (∀ i, Θ (UhB.F k₀ C _ i) = UhB.F k C (parameter k) i) ∧
        ∀ i, Θ (UhB.H k₀ C _ i) = UhB.H k C (parameter k) i) ∧
      (∀ r x, Θn (r • x) = UhB.sqrtHom f r • Θn x) ∧
      (∀ a : Fin n → UhB k₀ C (UhB.halfParameter k₀),
        Θn (Hadic.toCompletion k₀ _ (PiTensorProduct.tprod k₀⟦X⟧ a)) =
          Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => Θ (a i))) ∧
        ∀ T, Θn (UhB.universalInvariant k₀ C hC w T n) = universalInvariant k C hC w T n := by
  obtain ⟨Θ, Θ₂, hΘ, ⟨hE, hF, hH⟩, h₂, hT⟩ := exists_ringHom_tensorSquare k C f
  have ht := X_mul_sqrtHom_halfParameter k f
  have hσ : UhB.sqrtHom f X = X * X := by rw [UhB.sqrtHom_X, sq]
  obtain ⟨Θn, hn, hnt⟩ := Hadic.exists_ringHom_completedPower_of_mul (UhB.sqrtHom f) hσ Θ hΘ n
  refine ⟨Θ, Θn, hΘ, ⟨hE, hF, hH⟩, hn, hnt, fun T => ?_⟩
  have hR := UhB.map_rMatrixOp_of_sqrtSemilinear f C _ ht Θ hΘ hE hF hH Θ₂ h₂ hT hC w
  have hK := UhB.map_rootK_of_sqrtSemilinear f C _ ht Θ hΘ hH (-C.twoRho)
  have h := Hadic.map_bottomTangleInvariant_of_semilinear (UhB.sqrtHom f) hσ Θ Θ₂ h₂ hT Θn hn hnt
    (UhB.antipode k₀ C (UhB.halfParameter k₀)) (UhB.antipode k C (parameter k))
    (UhB.map_antipode_of_sqrtSemilinear f C _ ht Θ hΘ hE hF hH) hΘ
    (R := UhB.rMatrixOp k₀ C (UhB.halfParameter k₀) hC w)
    ((Units.isUnit _).mul (UhB.isUnit_quasiRMatrixOp k₀ C _ _).ringInverse)
    (UhB.rootK k₀ C (UhB.halfParameter k₀) (-C.twoRho)).isUnit T
  rw [hR, hK] at h
  exact h

omit [Fintype I] [DecidableEq I] in
/-- The antipode of `U_√h` is an antipode for its coproduct and its counit. -/
theorem isAntipode : Hadic.IsAntipode k (UhB.comul k C (parameter k)) (UhB.counit k C (parameter k))
    (UhB.antipode k C (parameter k)) :=
  ⟨UhB.isBialgebra k C _, fun x => ⟨UhB.antipodeMulLeft_comul k C _ x,
    UhB.antipodeMulRight_comul k C _ x⟩, UhB.antipode_bijective k C _⟩

/-- **The symmetry of the clasp element of `U_√h`**: `(id ⊗̂ S²)(c) = c₂₁`. -/
theorem completionLinearMap_claspElement (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    Hadic.completionLinearMap k (TensorProduct.map LinearMap.id
        (UhB.antipode k C (parameter k) ∘ₗ UhB.antipode k C (parameter k)))
        (Hadic.claspElement k (UhB.antipode k C (parameter k))
          (UhB.rMatrixOp k C (parameter k) hC w)) =
      Hadic.completedTensorComm k _ _ (Hadic.claspElement k (UhB.antipode k C (parameter k))
        (UhB.rMatrixOp k C (parameter k) hC w)) :=
  (isUniversalRMatrix_rMatrixOp k C hC hw).completionLinearMap_claspElement k (isAntipode k C)

end UhSqrt

end QuantumGroup
