/-
The R-matrices of the reversed braiding of the representations of the quantum general linear group.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TransparentRMatrix
import Canon.Lemmas.QuantumGroup.ReflectionCoend.PowerMatrix

/-!
# The R-matrices of the reversed braiding of `Rep_q(GL_N)`

* `QuantumGroup.ReflectionCoend.isGlFamily_crossing`: on the vector representation this R-matrix
  is that of the reflection equation.
* `QuantumGroup.ReflectionCoend.crossing_eq_one`: it is `1` next to the pull-backs under the quantum
  Frobenius map.
-/

open CategoryTheory MonoidalCategory TensorProduct ChainFactorization FurtherNotions.ModuliAlgebra
open QuantumGroup.ReductiveDatum ShortProofs

noncomputable section

namespace QuantumGroup.ReflectionCoend

variable {N : ℕ} {q : ℂˣ}

/-- **The R-matrix of the reversed braiding** on the square of the vector representation. -/
theorem isGlFamily_crossing : IsGlFamily (crossing (rFamily (glData N q)) false) := by
  intro j l
  let b := squareBasis N q
  have h1 : Matrix.toLin b b (glRMatrix q⁻¹ N) =
      rMatrixOp (glData N q) (glVector N q) (glVector N q) := by
    rw [← toMatrix_rMatrixOp, Matrix.toLin_toMatrix]
  have h2 : Matrix.toLin b b (glRMatrix q⁻¹ N) ∘ₗ Matrix.toLin b b (glRMatrix q N) =
      LinearMap.id := by
    have h3 := glRMatrix_mul_inv q⁻¹ N
    rw [inv_inv] at h3
    rw [← Matrix.toLin_mul, h3, Matrix.toLin_one]
  have h4 : Matrix.toLin b b (glRMatrix q N) (b (j, l)) =
      ∑ e, ∑ n, glRMatrix q N (e, n) (j, l) • (revBasis N q e ⊗ₜ[ℂ] revBasis N q n) := by
    rw [Matrix.toLin_self, Fintype.sum_prod_type]
    simp only [b, Module.Basis.tensorProduct_apply]
  have h5 : (flipFamily (rFamily (glData N q)) (glVector N q) (glVector N q)).1 =
      Matrix.toLin b b (glRMatrix q⁻¹ N) := h1.symm
  rw [← h4, ← Module.Basis.tensorProduct_apply]
  refine inv_apply_eq (flipFamily (rFamily (glData N q)) (glVector N q) (glVector N q)) ?_
  rw [h5]
  exact LinearMap.congr_fun h2 (b (j, l))

/-- The form of `GL_N` has no value at a root of unity on the multiples of its order. -/
theorem bicharacter_glData (x y : Fin N → ℤ) :
    (glData N q).bicharacter (orderOf q • x) y = 1 := by
  rw [RibbonDatum.bicharacter, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, zpow_mul]
  change (q ^ ((orderOf q : ℕ) : ℤ)) ^ _ = 1
  rw [zpow_natCast, pow_orderOf_eq_one, one_zpow]

/-- The R-matrix of the reversed braiding next to an object invariant under the small quantum
group. -/
theorem crossing_eq_one (hq : (gl N).IsFrobeniusOrder q) (b : Bool)
    {V W : FreeLusztigRep (gl N) ℂ q} (hV : V.obj.smallInvariants = ⊤) :
    crossing (rFamily (glData N q)) b V W = 1 := by
  cases b
  · refine inv_eq_one.2 (Units.ext ?_)
    exact rMatrixOp_eq_one_left hq bicharacter_glData hV W
  · exact Units.ext (rMatrix_eq_one_left hq bicharacter_glData hV W)

/-- The same with the invariant object on the right. -/
theorem crossing_eq_one_right (hq : (gl N).IsFrobeniusOrder q) (b : Bool)
    {V W : FreeLusztigRep (gl N) ℂ q} (hW : W.obj.smallInvariants = ⊤) :
    crossing (rFamily (glData N q)) b V W = 1 := by
  cases b
  · refine inv_eq_one.2 (Units.ext ?_)
    exact rMatrixOp_eq_one_right hq bicharacter_glData hW V
  · exact Units.ext (rMatrix_eq_one_right hq bicharacter_glData hW V)

end QuantumGroup.ReflectionCoend
