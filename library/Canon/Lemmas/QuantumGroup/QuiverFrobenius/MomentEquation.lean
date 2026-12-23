/-
The moment map equation for the product of the moment matrices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrderChange

/-!
# The moment map equation

At every vertex the ordered product of the moment matrices of all arrows crosses the matrices of
every arrow: the factors of smaller arrows commute with the conjugated matrix, that of the arrow
itself inverts the conjugation, and those of larger arrows commute with the result.

* `QuantumGroup.QuiverFrobenius.crosses_momentProduct`: the equation.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] in
/-- Products of elements passing a matrix on the second leg pass it. -/
theorem Braiding.passes_list_prod (β : Braiding B d) {v r c : Q.I₀}
    (P : Matrix (Fin (d r)) (Fin (d c)) B) (l : List (Matrix (Fin (d v)) (Fin (d v)) B))
    (h : ∀ M ∈ l, β.Passes M P) : β.Passes l.prod P := by
  induction l with
  | nil => simp [Braiding.Passes]
  | cons M l ih =>
    rw [List.prod_cons]
    exact (h M List.mem_cons_self).mul_left (ih fun N hN => h N (List.mem_cons_of_mem _ hN))

/-- **The moment map equation**: at every vertex the moment product crosses the matrices of every
arrow. -/
theorem crosses_momentProduct [Fintype Q.I₁] (h : IsLocalizedFamily q G Gs Gt) (v : Q.I₀)
    (x : Q.I₁ ⊕ Q.I₁) :
    Crosses q (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v) (G x) := by
  classical
  set e := Sum.elim id id x with he
  set M := arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v
  set β := stdBraiding B q d
  have hp : ((Finset.univ : Finset Q.I₁).sort.reverse).Pairwise fun a b => b < a :=
    List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  obtain ⟨hi, lo, hl⟩ := List.mem_iff_append.1
    (show e ∈ (Finset.univ : Finset Q.I₁).sort.reverse by simp)
  rw [hl, List.pairwise_append] at hp
  obtain ⟨-, hlo, hhi⟩ := hp
  have h₁ : β.symm.Passes (hi.map M).prod (G x) := by
    refine Braiding.passes_list_prod _ _ _ fun N hN => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hN
    exact Braiding.Passes.flip (β := β.symm)
      (moves_momentMatrices h x (f := f) (hhi f hf e List.mem_cons_self) v)
  have h₂ : β.Passes (lo.map M).prod (G x) := by
    refine Braiding.passes_list_prod _ _ _ fun N hN => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hN
    exact (isBraidPair_iff_passes _ _).1
      (braid_momentMatrices h x (f := f) ((List.pairwise_cons.1 hlo).1 f hf) v)
  have h₃ : Crosses q (M e) (G x) := crosses_momentMatrices h x he.symm v
  have hprod : momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v =
      (hi.map M).prod * (M e * (lo.map M).prod) := by
    rw [momentProduct, hl, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [hprod]
  unfold Crosses at h₃ ⊢
  unfold Braiding.Passes at h₁ h₂
  simp only [legOne_mul, Matrix.mul_assoc]
  rw [← h₂, ← Matrix.mul_assoc (legOne (M e) _) (β.conj v (G x)), h₃,
    Matrix.mul_assoc (β.symm.conj v (G x)), ← Matrix.mul_assoc (legOne (hi.map M).prod _), ← h₁,
    Matrix.mul_assoc]

end QuantumGroup.QuiverFrobenius

end
