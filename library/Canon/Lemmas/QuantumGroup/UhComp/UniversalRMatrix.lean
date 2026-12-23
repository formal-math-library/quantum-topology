/-
The universal R-matrix of an invariant inner product by the formula of Habiro and Lê.
-/
import Canon.QuantumGroup.UhCompRMatrix
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.Lemmas.QuantumGroup.UhComp.FormOfScale
import Canon.Lemmas.QuantumGroup.UhComp.RMatrix
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixOpExplicit

/-!
# The formula `R = D Θ⁻¹` for an invariant inner product

Let `B` be an invariant inner product on the simple roots of a Cartan datum `C` of finite type,
and write `t_i = B i i / (4 d_i)`, so that `t_i = 1/2` for the inner product `d_i a_ij` of Habiro
and Lê.  The universal R-matrix of the quantum group of `B` is the product of the diagonal part
`D` and of the inverse quasi-R-matrix `Θ⁻¹`, both written out in the generators and in the root
vectors of a longest reduced word, and it satisfies the axioms of a universal R-matrix.

## Main results

* `QuantumGroup.UhComp.rMatrixOp_eq_exp_mul_prod_qExp`: the formula `R = D Θ⁻¹`.
* `QuantumGroup.UhComp.isUniversalRMatrix_rMatrixOp`: over a field of characteristic zero `R` is
  a universal R-matrix for the coproduct.
-/

namespace QuantumGroup

namespace UhComp

open PowerSeries

section Formula

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)
  (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
    ∀ i, IsUnit (B i i)})

/-- **The formula `R = D Θ⁻¹` of Habiro and Lê.**  Let `t_i` be the constant of `B` on the
component of the node `i`, which is `1/2` for the inner product `B i j = d_i a_ij`.  The
universal R-matrix along a longest reduced word `w` is the product of the diagonal part
`D = exp (h • ∑_{i,j} t_i c_ij • (d_i H_i) ⊗̂ (d_j H_j))`, where `(c_ij)` is the inverse of the
matrix `(d_i a_ij)`, and of the product `Θ⁻¹`, from the first position `r` of `w` to the last, of
the `q`-exponentials `exp_{v_r⁻²} ((v_r - v_r⁻¹) • F_r ⊗̂ E_r)`, where `v_r = e^{d_i t_i h}` for
the letter `i` of `w` at `r`, and `E_r`, `F_r` are the root vectors of `w`. -/
theorem rMatrixOp_eq_exp_mul_prod_qExp (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    letI t : C.Component → k⟦X⟧ := C.formConstant k B
    letI v : Fin w.length → k⟦X⟧ˣ := fun r =>
      UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r)
    letI K : I → ofSeries k C t := fun i => (ofSeries.K k C t i : ofSeries k C t)
    letI K' : I → ofSeries k C t := fun i => ((ofSeries.K k C t i)⁻¹ : (ofSeries k C t)ˣ)
    rMatrixOp k C B hC w hw =
      Hadic.exp k ((X : k⟦X⟧) • ∑ i, ∑ j,
        (t (C.component i) *
            PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j))) •
          Hadic.tmul k (ofSeries.H k C t i) (ofSeries.H k C t j)) *
        (List.ofFn fun r : Fin w.length =>
          Hadic.qExp k ((v r ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            (((v r : k⟦X⟧) - ((v r)⁻¹ : k⟦X⟧ˣ)) •
              Hadic.tmul k
                (rootVectorF (UhB.q k (t (C.component (w.get r)))) C (ofSeries.E k C t)
                  (ofSeries.F k C t) K K' w r)
                (rootVectorE (UhB.q k (t (C.component (w.get r)))) C (ofSeries.E k C t)
                  (ofSeries.F k C t) K K' w r))).prod :=
  (ofSeries.rMatrixOp_eq_cartanPart_mul k C (C.formConstant k B) hC w).trans
    (congrArg (ofSeries.cartanPart k C (C.formConstant k B) (C.formConstant k B) * ·)
      (ofSeries.completedTensorComm_map_rootPart k C (C.formConstant k B) w))

end Formula

section Universal

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I)
  (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
    ∀ i, IsUnit (B i i)})

/-- **The universal R-matrix.**  Over a field of characteristic zero the element `R` is
invertible, `R Δ(x) = Δᵒᵖ(x) R` for all `x`, `(Δ ⊗̂ id) R = R₁₃ R₂₃` and
`(id ⊗̂ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_rMatrixOp (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (UhComp.comul k C B) (rMatrixOp k C B hC w hw) :=
  ofSeries.isUniversalRMatrix_rMatrixOp k C (C.formConstant k B) hC w fun κ =>
    UhB.isUniversalRMatrix_rMatrixOp k C (C.formConstant k B κ) hC
      (by
        obtain ⟨c, hc, h⟩ := C.exists_isUnit_eq_C_of_form k (C.formConstant k B) B (fun _ => rfl) κ
        rw [h, constantCoeff_C]
        exact hc.ne_zero) hw

end Universal

end UhComp

end QuantumGroup
