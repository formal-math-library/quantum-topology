import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.WeightCartan
import Canon.Models.QuantumSlTwoQuasiR

noncomputable section

namespace SlTwoWeightsModel

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.WeightCartan Finsupp TensorProduct
open scoped Matrix

open SlTwoQuasiRModel (sl2 gram_sl2)

/-- `det (2) = 2 ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem det_sl2 : (Matrix.of sl2.pairing).det = 2 := by
  rw [Matrix.det_unique]
  exact gram_sl2

/-- `det (2) ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem det_sl2_ne : (Matrix.of sl2.pairing).det ≠ 0 := by
  rw [det_sl2]
  norm_num

/-- `v_i = v` for `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  rw [SlTwoModule.param, Matrix.of_apply, gram_sl2]
  norm_num

/-- The weight of `e_j` in `V_N`, as a function on the one vertex.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def wt (N : ℕ) (j : Fin N) : Unit → ℤ := fun _ => SlTwoModule.weight N j

/-- The weights of `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def wts (N : ℕ) : Finset (Unit → ℤ) := Finset.univ.image (wt N)

/-- The projection of `V_N` onto the span of the `e_j` of weight `w`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def proj (N : ℕ) (w : Unit → ℤ) : Module.End (RatFunc ℚ) (Fin N → RatFunc ℚ) :=
  Matrix.toLin' (Matrix.diagonal fun j => if SlTwoModule.weight N j = w () then 1 else 0)

/-- The weights `N - 1 - 2j` are distinct.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem weight_inj {N : ℕ} {i j : Fin N} :
    SlTwoModule.weight N i = SlTwoModule.weight N j ↔ i = j := by
  constructor
  · intro h
    simp only [SlTwoModule.weight] at h
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

/-- `proj N w` at a vector.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem proj_apply (N : ℕ) (w : Unit → ℤ) (x : Fin N → RatFunc ℚ) (i : Fin N) :
    proj N w x i = if SlTwoModule.weight N i = w () then x i else 0 := by
  simp only [proj, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The weight decomposition of `V_N`: the coordinate projections grouped by weight, with
`K_β` acting on the weight-`w` piece by `v^{β · w}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem isWeightDecomposition (N : ℕ) :
    IsWeightDecomposition (SlTwoModule.rep ℚ sl2 N) (wts N) (proj N) where
  sum_eq_one := by
    rw [wts, Finset.sum_image fun a _ b _ h => weight_inj.1 (congrFun h ())]
    refine LinearMap.ext fun x => funext fun i => ?_
    rw [LinearMap.sum_apply, Finset.sum_apply]
    simp only [proj_apply, wt, weight_inj, Module.End.one_apply]
    rw [Finset.sum_ite_eq]
    simp
  mul_self w _ := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [Module.End.mul_apply, proj_apply]
    split_ifs <;> rfl
  mul_of_ne w w' _ _ hne := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [Module.End.mul_apply, proj_apply, LinearMap.zero_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (funext fun u => by rw [Subsingleton.elim u (), ← h1, ← h2]) hne
    · rfl
    · rfl
  K_mul β w _ := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, proj_apply,
      SlTwoModule.rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      SlTwoModule.matRep_K, SlTwoModule.kMat, Matrix.toLinAlgEquiv'_apply,
      Matrix.mulVec_diagonal]
    split_ifs with h
    · rw [param_sl2, h, smul_eq_mul]
      congr 2
      simp [dotProduct]
    · simp

/-- `e_j` lies in its weight piece: `proj N (wt N j) e_j = e_j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem proj_single (N : ℕ) (j : Fin N) :
    proj N (wt N j) (Pi.single j 1) = Pi.single j 1 := by
  funext i
  rw [proj_apply]
  split_ifs with h
  · rfl
  · rw [wt, weight_inj] at h
    simp [h]

end SlTwoWeightsModel
