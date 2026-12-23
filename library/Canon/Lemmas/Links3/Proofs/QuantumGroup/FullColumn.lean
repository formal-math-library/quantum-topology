import Canon.Lemmas.KazhdanWenzl.WordPieriDet
import Canon.Lemmas.Links3.Proofs.QuantumGroup.DeterminantVector

/-!
# The object of the full column

In the Pieri system of the vector comodule `V` of `O_q(SL_n)` the object of the column with `n`
cells, a summand of `V^{⊗n}`, is isomorphic to the unit. The isomorphism of the proofs is given by
the quantum determinant.

## Main result

* `Published3.Links.WordComodule.wordPieriDetIso_inv_comp`
-/

open CategoryTheory QuantumGroup QuantumGroup.OqSL HeckeAlgebraB.ContentRep YoungDiagram
  KazhdanWenzl

universe u

namespace Published3.Links.WordComodule

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ} (hn : 2 ≤ n) (ht : Admissible (q ^ 2))

/-- The inclusion of the object of the full column in the tensor power `V^{⊗n}`. -/
noncomputable def columnIncl : (wordPieri q n ht).T n ((YDn.colChain n hn).c n) ⟶
    BraidRep.tensorPow (vectorComodule q n) n :=
  eqToHom (congrArg ((wordPieri q n ht).T n) (ofStd_column n hn).symm) ≫
    wordTabIncl q ht (Std.column n) (colLen_shape_column_le n) ≫ (tensorPowIso q n n).hom

/-- **The isomorphism of the unit with the object of the full column** followed by the inclusion in
`V^{⊗n}` is the official quantum determinant, divided by the value of the sign functional on it. -/
theorem wordPieriDetIso_inv_comp : (wordPieriDetIso q n hn ht).inv ≫ columnIncl q hn ht =
    (FRT.signFn q n (FRT.signVec q n))⁻¹ • VectorComodule.determinant q n := by
  have h : detIn q n ≫ wordTabProj q ht (Std.column n) (colLen_shape_column_le n) ≫
      wordTabIncl q ht (Std.column n) (colLen_shape_column_le n) = detIn q n := by
    have h' : detOut q n ≫ detIn q n = heckeEnd q n n (matUnit ht (Std.column n) (Std.column n)) :=
      detOut_detIn ht
    rw [wordTabProj_comp_wordTabIncl, ← h', ← Category.assoc, detIn_detOut ht, Category.id_comp]
  rw [← detIn_tensorPowIso, columnIncl, wordPieriDetIso, Iso.trans_inv, eqToIso.inv]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (wordTabProj ..), ← Category.assoc (detIn q n), h]

end Published3.Links.WordComodule
