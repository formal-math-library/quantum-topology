import Canon.Topology.Stratified.VariFraming
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Topology.Homotopy.Equiv

open CategoryTheory Simplicial Opposite

namespace MooreModelData

/-- The barycentric point `(1/2, 1/4, 1/4)` of the topological `2`-simplex.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def z₂ : stdSimplex ℝ (Fin 3) :=
  ⟨![1 / 2, 1 / 4, 1 / 4], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- The coordinates of `z₂`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem coe_z₂ : (z₂ : Fin 3 → ℝ) = ![1 / 2, 1 / 4, 1 / 4] := rfl

/-- The barycentre `(1/2, 1/2)` of the topological `1`-simplex.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def mid : stdSimplex ℝ (Fin 2) :=
  ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num, by simp; norm_num⟩

/-- The coordinates of `mid`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem coe_mid : (mid : Fin 2 → ℝ) = ![1 / 2, 1 / 2] := rfl

/-- The straight-line contraction of `ℝ` to `0`, `(t, x) ↦ (1 - t) x`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def lineContraction :
    ContinuousMap.Homotopy (ContinuousMap.id ℝ) (ContinuousMap.const ℝ (0 : ℝ)) where
  toFun q := (1 - (q.1 : ℝ)) * q.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- The `1`-simplex of `Sing ℝ` constant at `3`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def constThree : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of ℝ) (op ⦋1⦌)).symm (ContinuousMap.const _ 3)

/-- The non-degenerate `1`-simplex `0 → 1` of `Δ[1]`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def edge01 : Δ[1] _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- `ℝ` is homotopy equivalent to a point, by the straight-line contraction.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def realHEquivUnit : ContinuousMap.HomotopyEquiv ℝ Unit where
  toFun := ContinuousMap.const ℝ ()
  invFun := ContinuousMap.const Unit (0 : ℝ)
  left_inv := ⟨lineContraction.symm⟩
  right_inv := by
    rw [show (ContinuousMap.const ℝ ()).comp (ContinuousMap.const Unit (0 : ℝ)) =
      ContinuousMap.id Unit from ContinuousMap.ext fun _ => rfl]

/-- The object `ℝ²` of the Moore-path model framed by the point reflection `-id`, in the full
subcategory of dimension at most `2`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def reflTwo : VectInj.Framed.AtMost 2 :=
  ⟨⟨2, ContinuousLinearEquiv.neg ℝ⟩, le_rfl⟩

end MooreModelData
