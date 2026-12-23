/-
The universal R-matrix of the h-adic quantum group does not depend on the reduced word of the
longest element.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChangeTensor
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiParts

/-!
# Independence of the reduced word of the longest element

The factors of the universal R-matrix of `QuantumGroup.UhB k C t` are products of
`q`-exponentials at the root vectors of a word `w`.  Let `k` be a field of characteristic zero
and `t` a power series with nonzero constant coefficient.  When `w` is a reduced word of the
longest element of the Weyl group, the part of height `n` of the root part `R̃` along `w` is the
image of the part of degree `n` of the quasi-R-matrix of `U_q(𝔤)` over the field of fractions
of `k⟦X⟧` (`QuantumGroup.UhB.fracTensor_ofUq_quasiLevel`), which is defined without any word.
Since the completed tensor square of `U_h(𝔤)` embeds into its extension of scalars to that
field, the parts along two reduced words of the longest element are equal, and so are their
sums.  Hence none of the elements built from `R̃` depends on the choice of the word.

At a constant parameter `t = c`, with `c` a unit, the same holds over every commutative
`ℚ`-algebra `k`: the semilinear homomorphism from the algebra over the rational numbers at the
parameter `1`, with `h ↦ c h`, carries the root part along a word to the root part along the
same word.

## Main results

* `QuantumGroup.UhB.rMatrix.quasi_eq_of_isLongestWord`,
  `QuantumGroup.UhB.rMatrix.quasi_C_eq_of_isLongestWord`: the root part `R̃`.
* `QuantumGroup.UhB.rMatrix_eq_of_isLongestWord`,
  `QuantumGroup.UhB.rMatrix_C_eq_of_isLongestWord`: the element `R̃ R̊`.
* `QuantumGroup.UhB.quasiRMatrixOp_eq_of_isLongestWord`,
  `QuantumGroup.UhB.quasiRMatrixOp_C_eq_of_isLongestWord`: the quasi-R-matrix `Θ`.
* `QuantumGroup.UhB.rMatrixOp_eq_of_isLongestWord`,
  `QuantumGroup.UhB.rMatrixOp_C_eq_of_isLongestWord`: the universal R-matrix `D Θ⁻¹`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I]

section Reduction

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

omit [Fintype I] in
/-- If the root parts `R̃` of the algebra at the parameter `-t` along two words are equal, then
so are the quasi-R-matrices `Θ` of `UhB k C t` along them: `Θ` is the inverse of the flipped
image of that root part. -/
theorem quasiRMatrixOp_eq_of_quasi_neg_eq {w w' : List I}
    (h : rMatrix.quasi k C (-t) w = rMatrix.quasi k C (-t) w') :
    quasiRMatrixOp k C t w = quasiRMatrixOp k C t w' := by
  have hu := ((rMatrix.isUnit_quasi k C (-t) w).map
    (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t))).map
    (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))
  have h₁ := completedTensorComm_map_quasi_mul_quasiRMatrixOp k C t w
  have h₂ := completedTensorComm_map_quasi_mul_quasiRMatrixOp k C t w'
  rw [← h] at h₂
  exact hu.mul_right_injective (h₁.trans h₂.symm)

/-- If the root parts `R̃` of the algebra at the parameter `-t` along two words are equal, then
so are the elements `D Θ⁻¹` of `UhB k C t` along them. -/
theorem rMatrixOp_eq_of_quasi_neg_eq (hC : C.IsFiniteType) {w w' : List I}
    (h : rMatrix.quasi k C (-t) w = rMatrix.quasi k C (-t) w') :
    rMatrixOp k C t hC w = rMatrixOp k C t hC w' := by
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi,
    rMatrixOp_eq_mul_completedTensorComm_map_quasi, h]

end Reduction

section Field

variable (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The part of height `n` of the root part `R̃` is the same along all reduced words of the
longest element: it is the image of the part of degree `n` of the quasi-R-matrix of
`U_q(𝔤)`. -/
theorem rMatrix.quasiPart_eq_of_isLongestWord (ht : constantCoeff t ≠ 0) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') (n : ℕ) :
    rMatrix.quasiPart k C t hw.1 n = rMatrix.quasiPart k C t hw'.1 n := by
  apply fracMk_injective_tensor ht hw
  rw [← fracTensor_ofUq_quasiLevel k C t ht hw n, ← fracTensor_ofUq_quasiLevel k C t ht hw' n]

/-- **The root part `R̃` does not depend on the reduced word of the longest element.**  Over a
field of characteristic zero and for `t` with nonzero constant coefficient, the products of
`q`-exponentials along two reduced words of the longest element of the Weyl group are
equal. -/
theorem rMatrix.quasi_eq_of_isLongestWord (ht : constantCoeff t ≠ 0) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrix.quasi k C t w = rMatrix.quasi k C t w' := by
  have h := rMatrix.hasSum_quasiPart k C t hw.1
  rw [funext (rMatrix.quasiPart_eq_of_isLongestWord k C t ht hw hw')] at h
  exact h.unique k (rMatrix.hasSum_quasiPart k C t hw'.1)

/-- The element `R̃ R̊` does not depend on the reduced word of the longest element. -/
theorem rMatrix_eq_of_isLongestWord (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrix k C t hC w = rMatrix k C t hC w' := by
  rw [rMatrix, rMatrix, rMatrix.quasi_eq_of_isLongestWord k C t ht hw hw']

/-- The quasi-R-matrix `Θ` does not depend on the reduced word of the longest element. -/
theorem quasiRMatrixOp_eq_of_isLongestWord (ht : constantCoeff t ≠ 0) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    quasiRMatrixOp k C t w = quasiRMatrixOp k C t w' :=
  quasiRMatrixOp_eq_of_quasi_neg_eq k C t
    (rMatrix.quasi_eq_of_isLongestWord k C (-t) (by rwa [map_neg, neg_ne_zero]) hw hw')

/-- **The universal R-matrix `D Θ⁻¹` does not depend on the reduced word of the longest
element.**  Over a field of characteristic zero and for `t` with nonzero constant coefficient,
the elements `D Θ⁻¹` of `UhB k C t` along two reduced words of the longest element of the Weyl
group are equal. -/
theorem rMatrixOp_eq_of_isLongestWord (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrixOp k C t hC w = rMatrixOp k C t hC w' :=
  rMatrixOp_eq_of_quasi_neg_eq k C t hC
    (rMatrix.quasi_eq_of_isLongestWord k C (-t) (by rwa [map_neg, neg_ne_zero]) hw hw')

end Field

section Constant

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- **The root part `R̃` at a constant parameter.**  Over every commutative `ℚ`-algebra `k` and
at every constant parameter `t = c` with `c` a unit of `k`, the root parts along two reduced
words of the longest element are equal: both are the images of the root part over the rational
numbers at the parameter `1`. -/
theorem rMatrix.quasi_C_eq_of_isLongestWord {c : k} (hc : IsUnit c) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrix.quasi k C (PowerSeries.C c) w = rMatrix.quasi k C (PowerSeries.C c) w' := by
  have ht : PowerSeries.C c * scalarHom (algebraMap ℚ k) c (1 : ℚ⟦X⟧) = PowerSeries.C c := by
    rw [map_one, mul_one]
  obtain ⟨Θ, hΘ, hE, hF, hH⟩ := exists_ringHom_semilinear_of_eq (algebraMap ℚ k) hc C 1 ht
  obtain ⟨Θ₂, h₂, hT⟩ := Hadic.exists_ringHom_completedTensor_of_semilinear
    (scalarHom (algebraMap ℚ k) c) (hc.map PowerSeries.C).unit (scalarHom_X (algebraMap ℚ k) c)
    Θ hΘ Θ hΘ
  have h1 : constantCoeff (1 : ℚ⟦X⟧) ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  rw [← map_rMatrix_quasi_of_semilinear (algebraMap ℚ k) hc C 1 ht Θ hΘ hE hF hH Θ₂ h₂ hT w,
    ← map_rMatrix_quasi_of_semilinear (algebraMap ℚ k) hc C 1 ht Θ hΘ hE hF hH Θ₂ h₂ hT w',
    rMatrix.quasi_eq_of_isLongestWord ℚ C 1 h1 hw hw']

/-- The element `R̃ R̊` at a constant unit parameter does not depend on the reduced word of the
longest element, over every commutative `ℚ`-algebra. -/
theorem rMatrix_C_eq_of_isLongestWord (hC : C.IsFiniteType) {c : k} (hc : IsUnit c)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrix k C (PowerSeries.C c) hC w = rMatrix k C (PowerSeries.C c) hC w' := by
  rw [rMatrix, rMatrix, rMatrix.quasi_C_eq_of_isLongestWord k C hc hw hw']

/-- The quasi-R-matrix `Θ` at a constant unit parameter does not depend on the reduced word of
the longest element, over every commutative `ℚ`-algebra. -/
theorem quasiRMatrixOp_C_eq_of_isLongestWord {c : k} (hc : IsUnit c) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    quasiRMatrixOp k C (PowerSeries.C c) w = quasiRMatrixOp k C (PowerSeries.C c) w' := by
  refine quasiRMatrixOp_eq_of_quasi_neg_eq k C _ ?_
  rw [← map_neg]
  exact rMatrix.quasi_C_eq_of_isLongestWord k C hc.neg hw hw'

/-- **The universal R-matrix `D Θ⁻¹` at a constant parameter.**  Over every commutative
`ℚ`-algebra `k` and at every constant parameter `t = c` with `c` a unit of `k`, among them
Habiro and Lê's `t = 1/2`, the elements `D Θ⁻¹` along two reduced words of the longest element
of the Weyl group are equal. -/
theorem rMatrixOp_C_eq_of_isLongestWord (hC : C.IsFiniteType) {c : k} (hc : IsUnit c)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrixOp k C (PowerSeries.C c) hC w = rMatrixOp k C (PowerSeries.C c) hC w' := by
  refine rMatrixOp_eq_of_quasi_neg_eq k C _ hC ?_
  rw [← map_neg]
  exact rMatrix.quasi_C_eq_of_isLongestWord k C hc.neg hw hw'

end Constant

end UhB

end QuantumGroup
