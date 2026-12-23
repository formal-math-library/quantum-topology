import Canon.Lemmas.RepresentationTheory.CellAction.Forest.Paths
import Canon.Lemmas.Soergel.Cartan.CellForest
import Canon.Lemmas.Soergel.Cartan.CellVertices

/-!
# The cell model of a Cartan datum of finite type

In finite type two letters are orthogonal, joined by a simple edge or joined by a multiple edge,
and in each case the cells of the forest have a path through every vertex of the length of the
braid relation, so they form a cell model.

* `Soergel.exists_cellModel`: a Cartan datum of finite type has a cell model.
-/

open MvPolynomial CellAction

noncomputable section

namespace Soergel

open QuantumGroup

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {C : CartanDatum (Fin n)}

/-- Letters that are not joined by an edge commute. -/
theorem coxeterMatrix_of_not_isEdge {a b : Fin n} (hne : a ≠ b)
    (h : ¬(cartanWeights k C).IsEdge a b) : C.coxeterMatrix b a = 2 := by
  have h0 : C.cartan b a * C.cartan a b = 0 := by
    by_contra h0
    rw [mul_eq_zero, not_or] at h0
    exact h ⟨hne, by simpa [cartanWeights] using h0.2, by simpa [cartanWeights] using h0.1⟩
  simp only [CartanDatum.coxeterMatrix, Matrix.of_apply, if_neg hne.symm, if_pos h0]

/-- Letters joined by a simple edge have a braid relation of length three. -/
theorem coxeterMatrix_of_isSimple {a b : Fin n} (h : (cartanWeights k C).IsSimple a b) :
    C.coxeterMatrix b a = 3 := by
  have h1 : C.cartan a b = -1 := Int.cast_injective (α := k) (by simpa [cartanWeights] using h.2.1)
  have h2 : C.cartan b a = -1 := Int.cast_injective (α := k) (by simpa [cartanWeights] using h.2.2)
  simp [CartanDatum.coxeterMatrix, if_neg h.1.symm, h1, h2]

variable (k) in
/-- A Cartan datum of finite type has a cell model. -/
theorem exists_cellModel (hfin : C.cartan.IsFiniteTypeCartan) : Nonempty (CellModel k C) := by
  classical
  let Ω := cartanWeights k C
  let len : Fin n → Fin n → ℕ := fun a b => C.coxeterMatrix a b
  have hfor : Ω.IsForest len := isForest_cartanWeights hfin k
  have := finite_vertex Ω len
  have := Fintype.ofFinite (Vertex Ω len)
  refine ⟨CellModel.ofCells (Vertex.cells Ω len) (Vertex.links hfor)
    (CellModel.rootMatrix_det_ne_zero hfin) (fun r => Vertex.exists_letter_eq hfor r) ?_
    (isHomogeneousIdeal_ideal Ω) (d := fun v => v.base.height + v.path.length)
    (fun v => Vertex.hasTop hfor v) fun v => rfl⟩
  intro v i hi
  change i ≠ v.letter at hi
  change ∃ (P : Path (Vertex.links hfor) v.letter i (C.coxeterMatrix i v.letter)) (p : ℤ),
    1 ≤ p ∧ p < C.coxeterMatrix i v.letter ∧ P.place p = v
  by_cases he : Ω.IsEdge v.letter i
  · by_cases hs : Ω.IsSimple v.letter i
    · rw [coxeterMatrix_of_isSimple hs]
      obtain ⟨P, hP⟩ := Vertex.exists_path_of_simple hfor v hs
      exact ⟨P, 1, le_rfl, by norm_num, hP⟩
    · rw [C.coxeterMatrix.symmetric i v.letter]
      exact Vertex.exists_path_of_multiple hfor v ⟨he, hs⟩
  · rw [coxeterMatrix_of_not_isEdge hi.symm he]
    obtain ⟨P, hP⟩ := Vertex.exists_path_of_orth hfor v he
    exact ⟨P, 1, le_rfl, by norm_num, hP⟩

end Soergel
