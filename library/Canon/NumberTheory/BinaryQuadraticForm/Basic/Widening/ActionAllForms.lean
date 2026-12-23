import Canon.NumberTheory.BinaryQuadraticForm.Basic

namespace BinaryQuadraticFormWidening

open BinaryQuadraticForm QuadraticMap Matrix

/-- `S = (0 −1; 1 0)` acts on the indefinite `x² − y²` by `(x² − y²) ∘ S = −x² + y²`, a form
other than the one it starts from.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-sl-2-action-on-binary-quadratic-forms. -/
theorem smul_S_mk_one_zero_neg_one :
    MulOpposite.op ModularGroup.S • mk (1 : ℤ) 0 (-1) = mk (-1) 0 1 ∧
      mk (-1 : ℤ) 0 1 ≠ mk 1 0 (-1) := by
  refine ⟨QuadraticMap.ext fun v => ?_, fun h => ?_⟩
  · rw [op_smul_apply, ModularGroup.coe_S]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · have h1 := congrArg (fun q : BinaryQuadraticForm ℤ => q ![1, 0]) h
    simp at h1

/-- The assumption `Q ∈ Q_D` fails for `x² − y²`, for every `D`: it takes the value `−1` at
`(0, 1)`, so it is not positive definite.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-sl-2-action-on-binary-quadratic-forms. -/
theorem mk_one_zero_neg_one_not_mem (D : ℤ) : mk (1 : ℤ) 0 (-1) ∉ primitivePosDefForms D := by
  rintro ⟨-, hpos, -⟩
  have h := hpos ![0, 1] fun h0 => by simpa using congrFun h0 1
  simp at h

end BinaryQuadraticFormWidening
