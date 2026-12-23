import Canon.Lemmas.Quantum.Relabel
import Canon.Lemmas.Quantum.SiteString

/-!
# Support and relabelling of strings of Pauli operators

A string of Pauli operators acts only on the qubits at which its bit pattern is not zero, and a
relabelling of the qubits carries it to the string of the relabelled pattern.
-/

namespace Quantum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An `x`-string acts only on the qubits at which its bit pattern is not zero. -/
theorem support_pauliXString_subset (a : ι → ZMod 2) :
    support (L := fun _ : ι => ZMod 2) (pauliXString a) ⊆ {i | a i ≠ 0} := by
  intro i hi
  have h := hi (Finset.univ.filter fun i => a i ≠ 0)
    ⟨_, (SiteString.localOpOn_xMatrix _ a fun j hj => by simpa using hj).symm⟩
  simpa using h

/-- A `z`-string acts only on the qubits at which its bit pattern is not zero. -/
theorem support_pauliZString_subset (b : ι → ZMod 2) :
    support (L := fun _ : ι => ZMod 2) (pauliZString b) ⊆ {i | b i ≠ 0} := by
  intro i hi
  have h := hi (Finset.univ.filter fun i => b i ≠ 0)
    ⟨_, (SiteString.localOpOn_zMatrix _ b fun j hj => by simpa using hj).symm⟩
  simpa using h

/-- Relabelling the qubits along `g` carries the `x`-string of a pattern to that of the pattern
moved along `g`. -/
theorem relabel_pauliXString (g : ι ≃ κ) (a : ι → ZMod 2) :
    relabel g (pauliXString a) = pauliXString (a ∘ g.symm) := by
  rw [pauliXString, pauliXString, relabel_toEuclideanCLM]
  congr 1
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    funext i
    simpa using congrFun h (g.symm i)
  · intro h
    subst h
    funext i
    simp

/-- Relabelling the qubits along `g` carries the `z`-string of a pattern to that of the pattern
moved along `g`. -/
theorem relabel_pauliZString (g : ι ≃ κ) (b : ι → ZMod 2) :
    relabel g (pauliZString b) = pauliZString (b ∘ g.symm) := by
  rw [pauliZString, pauliZString, relabel_toEuclideanCLM]
  congr 1
  rw [Matrix.submatrix_diagonal _ _ fun x y h => funext fun i => by
    simpa using congrFun h (g.symm i)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  refine if_congr ?_ rfl rfl
  rw [comp_equiv_symm_dotProduct]

end Quantum
