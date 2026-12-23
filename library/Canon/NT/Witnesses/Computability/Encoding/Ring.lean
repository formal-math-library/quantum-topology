import Canon.Computability.Encoding.Ring
import Canon.Computability.Encoding.Ring.Sanity
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.AdjoinRoot

open Computability Polynomial

namespace NT.Witnesses.Computability.Encoding.Ring

/-- The additive group of `ℤ[i]` as `ZModPi [0, 0] = ℤ²`, by real and imaginary part. -/
def gaussianIntEquiv : GaussianInt ≃+ ZModPi [0, 0] where
  toFun z := ZModPi.ofInts [0, 0] ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  left_inv z := by
    simp only [ZModPi.ofInts, AddMonoidHom.mk'_apply]
    rfl
  right_inv f := by
    funext j
    fin_cases j <;> rfl
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext j
    fin_cases j <;> simp

/-- The ring code of the Gaussian integers `ℤ[i]` on the additive basis `(1, i)`:
`d = (0, 0)` and `1 · 1 = 1`, `1 · i = i · 1 = i`, `i · i = -1`. -/
def gaussianIntCode : RingCode :=
  ⟨[0, 0], ![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]]⟩

/-- `gaussianIntCode` presents `ℤ[i]`. -/
theorem gaussianIntCode_presents : gaussianIntCode.Presents GaussianInt := by
  refine ⟨gaussianIntEquiv, ?_⟩
  intro i j
  funext l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [gaussianIntCode, gaussianIntEquiv, ZModPi.ofInts] <;> rfl

/-- The algebra code of `ℂ` over `ℝ` on the basis `(1, i)`: `i · i = -1`. -/
def complexCode : AlgebraCode ℝ :=
  ⟨2, ![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]]⟩

/-- `complexCode` presents `ℂ` as an `ℝ`-algebra. -/
theorem complexCode_presents : complexCode.Presents ℂ :=
  Computability.Encoding.Ring.Sanity.algebraCode_presents_complex

/-- The polynomial `X² + X + 1` over `𝔽₂`. -/
noncomputable def f4Poly : (ZMod 2)[X] := X ^ 2 + X + 1

/-- `X² + X + 1` is monic. -/
theorem f4Poly_monic : f4Poly.Monic := by
  unfold f4Poly; monicity!

/-- `X² + X + 1` has degree `2`. -/
theorem f4Poly_natDegree : f4Poly.natDegree = 2 := by
  unfold f4Poly; compute_degree!

/-- `X² + X + 1` is irreducible over `𝔽₂`: it has no root in `𝔽₂`. -/
theorem f4Poly_irreducible : Irreducible f4Poly := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [f4Poly_natDegree]) ?_
  intro x
  rw [IsRoot.def]
  simp only [f4Poly, eval_add, eval_pow, eval_X, eval_one]
  revert x
  decide

/-- Irreducibility of `X² + X + 1`, so that `AdjoinRoot f4Poly` is a field. -/
instance fact_f4Poly_irreducible : Fact (Irreducible f4Poly) := ⟨f4Poly_irreducible⟩

/-- `𝔽₄ = 𝔽₂[α]/(α² + α + 1)`. -/
abbrev F4 : Type := AdjoinRoot f4Poly

/-- The basis `(1, α)` of `𝔽₄` over `𝔽₂`. -/
noncomputable def f4Basis : Module.Basis (Fin 2) (ZMod 2) F4 :=
  (AdjoinRoot.powerBasis' f4Poly_monic).basis.reindex (finCongr f4Poly_natDegree)

/-- The `i`-th basis vector of `f4Basis` is `α ^ i`. -/
theorem f4Basis_apply (i : Fin 2) : f4Basis i = AdjoinRoot.root f4Poly ^ (i : ℕ) := by
  simp [f4Basis]
  rfl

/-- `𝔽₄` has characteristic `2`. -/
theorem two_eq_zero : (2 : F4) = 0 := by
  calc (2 : F4) = algebraMap (ZMod 2) F4 2 := (map_ofNat _ 2).symm
    _ = algebraMap (ZMod 2) F4 0 := congrArg _ (by decide)
    _ = 0 := map_zero _

/-- `α² = α + 1` in `𝔽₄`. -/
theorem root_sq : AdjoinRoot.root f4Poly ^ 2 = AdjoinRoot.root f4Poly + 1 := by
  generalize hr : AdjoinRoot.root f4Poly = r
  have h : aeval r (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := by
    rw [← hr]
    exact (AdjoinRoot.aeval_eq f4Poly).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, map_one] at h
  linear_combination h - (r + 1) * two_eq_zero

/-- `α · α = α + 1` in `𝔽₄`. -/
theorem root_mul_self : AdjoinRoot.root f4Poly * AdjoinRoot.root f4Poly =
    AdjoinRoot.root f4Poly + 1 := by
  rw [← sq, root_sq]

/-- The finite field code of `𝔽₄` on the basis `(1, α)`, `α² = α + 1`: `p = 2`, `n = 2`. -/
@[reducible] def f4Code : FiniteFieldCode :=
  ⟨2, ⟨2, ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 1]]]⟩⟩

/-- `f4Code` presents `𝔽₄`. -/
theorem f4Code_presents : f4Code.Presents F4 := by
  have key : ∀ i j, f4Basis i * f4Basis j =
      ∑ l, f4Code.toAlgebraCode.table i j l • f4Basis l := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f4Basis_apply, Fin.sum_univ_two, root_mul_self, add_comm]
  refine ⟨f4Basis, fun i j l => ?_⟩
  rw [Module.Basis.structureConstants, key, Module.Basis.repr_sum_self]

end NT.Witnesses.Computability.Encoding.Ring
