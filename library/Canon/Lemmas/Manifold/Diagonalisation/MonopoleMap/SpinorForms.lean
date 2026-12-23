/-
Endomorphisms of positive spinors as vectors of three coordinates, and the curvature term of a
twisted Dirac operator.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.ChartSymbol
import Canon.Lemmas.Manifold.SpincFour.QuadraticMap.Pointwise
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Endomorphisms of spinors and the curvature term

A Hermitian trace-free endomorphism `h` of `ℂ²` has three real coordinates, and
`⟨v, h v⟩` is their scalar product with the quadratic map `q(v)`, of norm `|v|²`.  In a chart with
symbol `M m` the sum `∑ Dₘₗ ⟨M m u, M l (i u)⟩` depends on `D` through the two-form
`β m l = Dₘₗ - Dₗₘ` alone, and equals `-⟨endoCoords (i ρ(β)), q(u)⟩`.

## Main results

* `SeibergWitten.inner_endoCoords_quadCoords`, `SeibergWitten.norm_quadCoords_self`.
* `Manifold.SpincStructureFour.isHermitian_I_smul_cliffordTwoForm`.
* `Manifold.SpincStructureFour.sum_inner_symbol_spinorI`: the curvature term.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The space `ℂ²` of coordinates of a spinor. -/
abbrev Spinor := EuclideanSpace ℂ (Fin 2)

/-- Multiplication by the imaginary unit, as a real linear map. -/
def spinorI : Spinor →L[ℝ] Spinor :=
  (Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ

/-- The value of `spinorI`. -/
theorem spinorI_apply (v : Spinor) : spinorI v = Complex.I • v := rfl

/-- The real scalar product of two spinors. -/
theorem inner_eq_re (u v : Spinor) : ⟪u, v⟫ = (star u.ofLp ⬝ᵥ v.ofLp).re := by
  simp [PiLp.inner_apply, Complex.inner, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Multiplication by the imaginary unit is skew. -/
theorem inner_spinorI (p q : Spinor) : ⟪spinorI p, q⟫ = -⟪p, spinorI q⟫ := by
  simp [inner_eq_re, spinorI_apply, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  ring

/-- The real scalar product of the values of two matrices. -/
theorem inner_matrixRealCLM (A B : Matrix (Fin 2) (Fin 2) ℂ) (u v : Spinor) :
    ⟪Manifold.matrixRealCLM (fun a b => A a b) u, Manifold.matrixRealCLM (fun a b => B a b) v⟫ =
      (star u.ofLp ⬝ᵥ ((Aᴴ * B) *ᵥ v.ofLp)).re := by
  rw [inner_eq_re, Manifold.matrixRealCLM_apply, Manifold.matrixRealCLM_apply, star_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec]

/-- Matrices commute with the imaginary unit. -/
theorem matrixRealCLM_spinorI (A : Fin 2 → Fin 2 → ℂ) (v : Spinor) :
    Manifold.matrixRealCLM A (spinorI v) = spinorI (Manifold.matrixRealCLM A v) := by
  rw [spinorI_apply, spinorI_apply]
  exact congrArg (WithLp.toLp 2) (mulVec_smul (Matrix.of A) Complex.I v.ofLp)

/-- The three real coordinates of the Hermitian trace-free part of an endomorphism. -/
def endoCoords : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun h := !₂[((h 0 0).re - (h 1 1).re) / 2, (h 1 0).re, (h 1 0).im]
  map_add' h k := by
    ext r; fin_cases r <;> simp; ring
  map_smul' c h := by
    ext r; fin_cases r <;> simp; ring

/-- The symmetric bilinear map whose diagonal is the quadratic map, in coordinates. -/
def quadCoords : Spinor →L[ℝ] Spinor →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
    (fun v w : Spinor => endoCoords (vecMulVec v.ofLp (star w.ofLp) + vecMulVec w.ofLp (star v.ofLp)))
    (fun v v' w => by
      rw [← map_add]; congr 1; simp [add_vecMulVec, vecMulVec_add]; abel)
    (fun c v w => by
      rw [← map_smul]; congr 1; simp [smul_vecMulVec, vecMulVec_smul, smul_add])
    (fun v w w' => by
      rw [← map_add]; congr 1; simp [add_vecMulVec, vecMulVec_add]; abel)
    (fun c v w => by
      rw [← map_smul]; congr 1; simp [smul_vecMulVec, vecMulVec_smul, smul_add])

/-- The diagonal of `quadCoords` is twice the coordinates of the quadratic map. -/
theorem quadCoords_self (v : Spinor) :
    quadCoords v v = (2 : ℝ) • endoCoords (Manifold.SpincStructureFour.spinorQuadratic v.ofLp) := by
  ext r
  fin_cases r <;>
    simp [quadCoords, endoCoords, Manifold.SpincStructureFour.spinorQuadratic, vecMulVec_apply,
      dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- **The pairing with the quadratic map is the quadratic form of the endomorphism.** -/
theorem inner_endoCoords_quadCoords {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian)
    (ht : h.trace = 0) (v : Spinor) :
    ⟪endoCoords h, quadCoords v v⟫ = (star v.ofLp ⬝ᵥ (h *ᵥ v.ofLp)).re := by
  have e00 := hh.apply 0 0
  have e10 := hh.apply 0 1
  have e11 : h 1 1 = -h 0 0 := eq_neg_of_add_eq_zero_right (by simpa [trace_fin_two] using ht)
  simp [Complex.ext_iff] at e00 e10
  simp [quadCoords, endoCoords, PiLp.inner_apply, Fin.sum_univ_three, vecMulVec_apply, dotProduct,
    mulVec, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, e11, ← e10.1, ← e10.2]
  linear_combination (0 : ℝ) * e00

/-- The quadratic map has norm the square of the norm. -/
theorem norm_quadCoords_self (v : Spinor) : ‖quadCoords v v‖ = ‖v‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [quadCoords, endoCoords, Fin.sum_univ_three, vecMulVec_apply, Fin.sum_univ_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

end SeibergWitten

namespace Manifold.SpincStructureFour

open SeibergWitten

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o) {i : S.Index} {x : M}

/-- A real two-form acts on positive spinors by a matrix that is Hermitian times `i`. -/
theorem isHermitian_I_smul_cliffordTwoForm (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    (Complex.I • S.cliffordTwoForm i x β).IsHermitian := by
  obtain ⟨b, hb, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  rw [Matrix.IsHermitian, cliffordTwoForm_eq_sum β hb, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, conjTranspose_smul, star_trivial, conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, conjTranspose_neg,
    conjTranspose_mul, conjTranspose_conjTranspose, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [β.apply_pair_swap (b k) (b l)]
  simp

/-- **The curvature term of a twisted Dirac operator in a chart.** -/
theorem sum_inner_symbol_spinorI {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin 4)) M) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ φ.target) (hi : φ.symm y ∈ S.baseSet i)
    (β : TangentSpace (𝓡 4) (φ.symm y) [⋀^Fin 2]→L[ℝ] ℝ) {D : Fin 4 → Fin 4 → ℝ}
    (hD : ∀ m l, β ![chartPush φ y (EuclideanSpace.single m 1),
      chartPush φ y (EuclideanSpace.single l 1)] = D m l - D l m) (u : Spinor) :
    ∑ m, ∑ l, D m l * ⟪chartClifford g φ (S.clifford i) m y u,
        chartClifford g φ (S.clifford i) l y (spinorI u)⟫ =
      -⟪endoCoords (Complex.I • S.cliffordTwoForm i (φ.symm y) β), quadCoords u u⟫ := by
  set X := fun m l => Complex.I *
    (star u.ofLp ⬝ᵥ (((S.symbolMatrix i φ m y)ᴴ * S.symbolMatrix i φ l y) *ᵥ u.ofLp)) with hX
  have hin : ∀ m l, ⟪chartClifford g φ (S.clifford i) m y u,
      chartClifford g φ (S.clifford i) l y (spinorI u)⟫ = (X m l).re := fun m l => by
    rw [chartClifford_eq_symbolMatrix, chartClifford_eq_symbolMatrix, inner_matrixRealCLM,
      spinorI_apply, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hsym : ∀ m l, (X m l).re + (X l m).re = 0 := fun m l => by
    rw [← Complex.add_re, hX, ← mul_add, ← dotProduct_add, ← add_mulVec,
      S.conjTranspose_symbolMatrix_mul_add hφ hy hi, smul_mulVec, one_mulVec, dotProduct_smul]
    simp [dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    exact Or.inr (by ring)
  rw [inner_endoCoords_quadCoords (S.isHermitian_I_smul_cliffordTwoForm β)
    (by rw [trace_smul, trace_cliffordTwoForm hi, smul_zero]),
    cliffordTwoForm_chart S hφ hy β, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul]
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, neg_mulVec, dotProduct_neg,
    hin, hD, Complex.real_smul, smul_eq_mul, Finset.mul_sum, Complex.re_sum, mul_neg,
    Finset.sum_neg_distrib, Complex.neg_re, neg_neg]
  have hswap : ∑ m, ∑ l, D l m * (X m l).re = -∑ m, ∑ l, D m l * (X m l).re := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination D m l * hsym m l
  have hterm : ∀ m l, (Complex.I * (((1 / 2 : ℝ) : ℂ) * (((D m l - D l m : ℝ) : ℂ) *
      (star u.ofLp ⬝ᵥ (((S.symbolMatrix i φ m y)ᴴ * S.symbolMatrix i φ l y) *ᵥ u.ofLp))))).re =
      1 / 2 * (D m l * (X m l).re - D l m * (X m l).re) := fun m l => by
    simp [hX, Complex.mul_re, Complex.mul_im]; ring
  simp only [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
  ring

end Manifold.SpincStructureFour
