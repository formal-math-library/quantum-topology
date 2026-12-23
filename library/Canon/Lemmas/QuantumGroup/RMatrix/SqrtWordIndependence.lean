/-
The R-matrix of the quantum group over power series in `√h`.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChangeTensor
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhUniversalRMatrix

/-!
# The universal R-matrix of `U_√h`

Over every commutative `ℚ`-algebra `k`, the algebra `U_√h` over `k⟦X⟧`, `X = √h`, receives a ring
homomorphism from `U_h(𝔤)` over the rational numbers that carries `h` to `X ^ 2` and preserves the
generators, and the R-matrix `D Θ⁻¹` of `U_√h` is the image of that of `U_h(𝔤)`.  So it is a
universal R-matrix when it is formed along a reduced word of the longest element of the Weyl group,
and it does not depend on that word.

## Main results

* `QuantumGroup.UhSqrt.rMatrixOp_eq_of_isLongestWord`: independence of the word.
* `QuantumGroup.UhSqrt.isUniversalRMatrix_rMatrixOp`: the axioms of a universal R-matrix.
-/

open PowerSeries

namespace QuantumGroup

namespace UhSqrt

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- The parameter `X / 2` is `X` times the image of the parameter `1 / 2` under the substitution
`h ↦ X ^ 2`. -/
theorem X_mul_sqrtHom_halfParameter {k₀ : Type*} [CommRing k₀] [Algebra ℚ k₀] (f : k₀ →+* k) :
    X * UhB.sqrtHom f (UhB.halfParameter k₀) = parameter k := by
  rw [UhB.halfParameter, UhB.sqrtHom_C, RingHom.map_rat_algebraMap, parameter, one_div,
    ← PowerSeries.algebraMap_apply, mul_comm, Algebra.smul_def]

/-- **The algebra `U_√h` as an extension of `U_h(𝔤)`.**  For a homomorphism `f : k₀ → k` there are a
ring homomorphism `Θ` from `U_h(𝔤)` over `k₀`, at `v = e^{h/2}`, to `U_√h` over `k` that is
semilinear over the substitution `h ↦ X ^ 2` and preserves the generators, and a semilinear ring
homomorphism between the completed tensor squares that sends `u ⊗̂ v` to `Θ u ⊗̂ Θ v`. -/
theorem exists_ringHom_tensorSquare {k₀ : Type*} [CommRing k₀] [Algebra ℚ k₀] (f : k₀ →+* k) :
    ∃ (Θ : UhB k₀ C (UhB.halfParameter k₀) →+* UhB k C (parameter k))
      (Θ₂ : Hadic.completedTensor k₀ (UhB k₀ C (UhB.halfParameter k₀))
          (UhB k₀ C (UhB.halfParameter k₀)) →+*
        Hadic.completedTensor k (UhB k C (parameter k)) (UhB k C (parameter k))),
      (∀ r u, Θ (r • u) = UhB.sqrtHom f r • Θ u) ∧
      ((∀ i, Θ (UhB.E k₀ C _ i) = UhB.E k C _ i) ∧ (∀ i, Θ (UhB.F k₀ C _ i) = UhB.F k C _ i) ∧
        ∀ i, Θ (UhB.H k₀ C _ i) = UhB.H k C _ i) ∧
      (∀ r x, Θ₂ (r • x) = UhB.sqrtHom f r • Θ₂ x) ∧
        ∀ u v, Θ₂ (Hadic.tmul k₀ u v) = Hadic.tmul k (Θ u) (Θ v) := by
  have ht := X_mul_sqrtHom_halfParameter k f
  generalize parameter k = t at ht ⊢
  subst ht
  obtain ⟨Θ, hΘ, hE, hF, hH⟩ := UhB.exists_ringHom_sqrtSemilinear f C (UhB.halfParameter k₀)
    (AlgHom.id k⟦X⟧ (UhB k C (X * UhB.sqrtHom f (UhB.halfParameter k₀))))
  obtain ⟨Θ₂, h₂, hT⟩ := Hadic.exists_ringHom_completedTensor_of_mul (UhB.sqrtHom f)
    (by rw [UhB.sqrtHom_X, sq]) Θ hΘ Θ hΘ
  exact ⟨Θ, Θ₂, hΘ, ⟨hE, hF, hH⟩, h₂, hT⟩

/-- The parameter `1 / 2` is not a multiple of `h`. -/
private theorem halfParameter_ne : constantCoeff (UhB.halfParameter ℚ) ≠ 0 := by
  rw [UhB.halfParameter, PowerSeries.constantCoeff_C]
  norm_num

variable [Fintype I] [DecidableEq I]

/-- **Independence of the word.**  Over every commutative `ℚ`-algebra, the R-matrix `D Θ⁻¹` of
`U_√h` is the same along every reduced word of the longest element of the Weyl group. -/
theorem rMatrixOp_eq_of_isLongestWord (hC : C.IsFiniteType) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    UhB.rMatrixOp k C (parameter k) hC w = UhB.rMatrixOp k C (parameter k) hC w' := by
  obtain ⟨Θ, Θ₂, hΘ, ⟨hE, hF, hH⟩, h₂, hT⟩ := exists_ringHom_tensorSquare k C (algebraMap ℚ k)
  have h := UhB.map_rMatrixOp_of_sqrtSemilinear (algebraMap ℚ k) C (UhB.halfParameter ℚ)
    (X_mul_sqrtHom_halfParameter k (algebraMap ℚ k)) Θ hΘ hE hF hH Θ₂ h₂ hT hC
  rw [← h w, ← h w', UhB.rMatrixOp_eq_of_isLongestWord ℚ C _ hC halfParameter_ne hw hw']

/-- **The R-matrix of `U_√h` is a universal R-matrix.**  For a Cartan datum of finite type and a
reduced word `w` of the longest element of the Weyl group, over every commutative `ℚ`-algebra, the
R-matrix `D Θ⁻¹` of `U_√h` is invertible, satisfies `R Δ(x) = Δᵒᵖ(x) R` for all `x` and has
`(Δ ⊗̂ id) R = R₁₃ R₂₃` and `(id ⊗̂ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_rMatrixOp (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (UhB.comul k C (parameter k))
      (UhB.rMatrixOp k C (parameter k) hC w) := by
  obtain ⟨Θ, Θ₂, hΘ, ⟨hE, hF, hH⟩, h₂, hT⟩ := exists_ringHom_tensorSquare k C (algebraMap ℚ k)
  have ht := X_mul_sqrtHom_halfParameter k (algebraMap ℚ k)
  have h₀ := UhB.isUniversalRMatrix_rMatrixOp ℚ C (UhB.halfParameter ℚ) hC halfParameter_ne hw
  have hΔ := UhB.map_comul_of_sqrtSemilinear (algebraMap ℚ k) C _ ht Θ hΘ hE hF hH Θ₂ h₂ hT
  have hσ : UhB.sqrtHom (algebraMap ℚ k) X = X * X := by rw [UhB.sqrtHom_X, sq]
  have hgen := fun e => Hadic.map_mul_comul_of_semilinear (UhB.sqrtHom (algebraMap ℚ k)) hσ Θ Θ₂ h₂
    hT _ _ hΔ (h₀.mul_comul e)
  rw [← UhB.map_rMatrixOp_of_sqrtSemilinear (algebraMap ℚ k) C (UhB.halfParameter ℚ) ht Θ hΘ hE hF
    hH Θ₂ h₂ hT hC w]
  refine h₀.map_of_semilinear (UhB.sqrtHom (algebraMap ℚ k)) hσ Θ hΘ Θ₂ h₂ hT hΔ
    (UhB.mul_comul_of_generators k _ (fun i => ?_) (fun i => ?_) fun i => ?_)
  · exact hE i ▸ hgen (UhB.E ℚ C _ i)
  · exact hF i ▸ hgen (UhB.F ℚ C _ i)
  · exact hH i ▸ hgen (UhB.H ℚ C _ i)

end UhSqrt

end QuantumGroup
