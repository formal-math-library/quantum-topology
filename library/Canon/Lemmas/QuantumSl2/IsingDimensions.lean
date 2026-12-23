import Canon.Lemmas.QuantumSl2.IsingClasses
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The dimensions of quantum `sl₂` at a sixteenth root of unity

The quotient category `QuantumSl2.FundamentalQuotient s` of quantum `sl₂`, for `q = s ^ 2` with
`q ^ 2` a primitive fourth root of unity, has three classes of simple objects, of dimensions
`1`, `d`, `1` with `d = s ^ 2 + s ^ (-2)` and `d ^ 2 = 2`: the sum of the squares of the
dimensions is `4`, the sum of the dimensions is `2 + d`.

* `QuantumSl2.FundamentalQuotient.exists_simpleClass_equiv_ribbonScalarDim_of_four`: the
  labelling of the classes by `Fin 3` with the dimensions and the traces of the double
  braidings.
* `QuantumSl2.FundamentalQuotient.sum_ribbonScalarDim_sq_of_four`,
  `QuantumSl2.FundamentalQuotient.sum_ribbonScalarDim_of_four`: the two sums.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory TensorCat

universe u

namespace FundamentalQuotient

variable {k : Type u} [Field k] [IsAlgClosed k] {s : kˣ}

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the classes of simple objects of
the quotient category of quantum `sl₂` are labelled by `Fin 3`, the label `0` being the class of
the unit object and the label `1` that of the fundamental object; the dimensions of the three
classes are `1`, `d`, `1` with `d = s ^ 2 + s ^ (-2)`, and the traces of the double braidings of
the dual of one representative with another are the entries of the matrix with rows
`(1, d, 1)`, `(d, 0, -d)`, `(1, -d, 1)`. -/
theorem exists_simpleClass_equiv_ribbonScalarDim_of_four
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    ∃ e : Fin 3 ≃ SimpleClass (FundamentalQuotient s),
      Nonempty ((e 0).out ≅ 𝟙_ (FundamentalQuotient s)) ∧
      Nonempty ((e 1).out ≅ fundamental s) ∧
      (∀ i, ribbonScalarDim k (twist s) (e i).out =
        ![1, (s : k) ^ 2 + ((s : k) ^ 2)⁻¹, 1] i) ∧
      ∀ i j, endScalar k (sPairing (twist s) ((e i).out)ᘁ (e j).out) =
        !![1, (s : k) ^ 2 + ((s : k) ^ 2)⁻¹, 1;
          (s : k) ^ 2 + ((s : k) ^ 2)⁻¹, 0, -((s : k) ^ 2 + ((s : k) ^ 2)⁻¹);
          1, -((s : k) ^ 2 + ((s : k) ^ 2)⁻¹), 1] i j := by
  have h2 : 2 ≤ 4 := by decide
  have hF := isFusion h2 hs
  obtain ⟨e, h0, h1, -, hS⟩ := exists_simpleClass_equiv_of_four hs
  refine ⟨e, h0, h1, fun i => ?_, hS⟩
  have hu : e 0 = SimpleClass.unit k (FundamentalQuotient s) := by
    have := IsFusion.simple_unit k (FundamentalQuotient s)
    exact (SimpleClass.mk_out (e 0)).symm.trans ((SimpleClass.mk_eq_mk_iff _ _).2 h0)
  rw [← dualSMatrix_unit_left k (twist s) (e i), ← hu, dualSMatrix_apply, hS]
  fin_cases i <;> rfl

variable [Fintype (SimpleClass (FundamentalQuotient s))]

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the sum of the squares of the
dimensions of the classes of simple objects of the quotient category of quantum `sl₂` is `4`. -/
theorem sum_ribbonScalarDim_sq_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    ∑ c : SimpleClass (FundamentalQuotient s), ribbonScalarDim k (twist s) c.out ^ 2 = 4 := by
  obtain ⟨e, -, -, hd, -⟩ := exists_simpleClass_equiv_ribbonScalarDim_of_four hs
  rw [← e.sum_comp, Fin.sum_univ_three, hd, hd, hd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [sq_add_inv_sq_of_four hs]
  norm_num

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the sum of the dimensions of the
classes of simple objects of the quotient category of quantum `sl₂` is `2 + d`, where
`d = s ^ 2 + s ^ (-2)`. -/
theorem sum_ribbonScalarDim_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    ∑ c : SimpleClass (FundamentalQuotient s), ribbonScalarDim k (twist s) c.out =
      2 + ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) := by
  obtain ⟨e, -, -, hd, -⟩ := exists_simpleClass_equiv_ribbonScalarDim_of_four hs
  rw [← e.sum_comp, Fin.sum_univ_three, hd, hd, hd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end FundamentalQuotient

end QuantumSl2
