import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FunctionMap
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ReducedPair
import Canon.OblomkovRozansky.ClosurePullback

/-!
# Tests of the pullback along the closure map

On two strands the factorization of the identity braid pulls back to the Koszul complex of the
equation `[X, Y] = 0`, and that of the crossing to the Koszul complex of `x₁₁ = x₂₂`, with the
weights of these equations.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory.ClosurePullbackSanity

open ReducedPair

/-- The functor for minus the reduced potential, to which the potential of `𝒳_2` restricts. -/
abbrev pullback (n : ℕ) :
    MixedFactorization (reducedSpace n) (fun z => -reducedPotential n z) ⥤
      MixedFactorization (freeTripleSpace n) fun _ => 0 :=
  closurePullback fun p => neg_eq_zero.2 (reducedPotential_unitPoint p)

/-- The same functor for the reduced potential itself. -/
abbrev pullbackReduced (n : ℕ) :
    MixedFactorization (reducedSpace n) (reducedPotential n) ⥤
      MixedFactorization (freeTripleSpace n) fun _ => 0 :=
  closurePullback reducedPotential_unitPoint

variable {n : ℕ} (P : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)

/-- The differential is that of the factorization at `(X, 1, Y)`. -/
theorem diff_empty (p : FreeTriple n) :
    ((pullback n).obj P).diff ∅ p =
      P.diff ∅ (ReducedPoint.mk p.X 1 p.Y p.upper fun _ _ h => p.strictlyUpper h) := by
  refine LinearMap.ext fun w => (closureField_apply P.diff ∅ p w).trans ?_
  simp [splitRoots]
  rfl

/-- A correction with one form is the sum of those of the two copies. -/
theorem correction_sum (r : Root n 1) (p : FreeTriple n) (w : P.carrier) :
    ((pullback n).obj P).diff {r} p w =
      P.diff {r.moveTo 0} (closureMap n p) w + P.diff {r.moveTo 1} (closureMap n p) w := by
  refine (closureField_apply P.diff {r} p w).trans ?_
  rw [← insert_empty_eq r, Finset.sum_powerset_insert (Finset.notMem_empty r)]
  simp [splitRoots, add_comm]

/-- Multiplication by an eigenvalue of `X` pulls back to multiplication by it. -/
theorem map_eigenvalue (i : Fin n) (p : FreeTriple n) (w : P.carrier) :
    ((pullback n).map (eigenvalueHom i P)).field ∅ p w = p.X i i • w := by
  refine (closureField_apply (eigenvalueHom i P).field ∅ p w).trans ?_
  simp [splitRoots, eigenvalueHom, EquivariantFactorization.functionHom, Forms.single_apply_self]
  rfl

/-- Factorizations that agree up to homotopy have pullbacks that agree up to homotopy. -/
theorem nonempty_iso {Q : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
    (e : (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj P ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Q) :
    Nonempty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        ((pullback n).obj P) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        ((pullback n).obj Q)) :=
  ⟨(CategoryTheory.Quotient.lift _ (pullback n ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_closurePullback _ h)).mapIso e⟩

/-- The identity braid on two strands closes up to the Koszul complex of the equation `[X, Y] = 0`
of the commuting triples. -/
theorem pullback_identityBraid (p : FreeTriple 2) (w : ℂ × ℂ) :
    ((pullback 2).obj identityBraid).diff ∅ p w = (0, (p.X * p.Y - p.Y * p.X) 0 1 * w.1) := by
  have hY : p.Y 0 0 = 0 ∧ p.Y 1 1 = 0 := ⟨p.strictlyUpper le_rfl, p.strictlyUpper le_rfl⟩
  rw [diff_empty]
  refine (identityBraid_diff _ w).trans (Prod.ext ?_ ?_)
  · simp [lowerEntry]
  · simp [framedEntry, scaledEntry, Matrix.mul_apply, Fin.sum_univ_two, hY]
    exact Or.inl (by ring)

/-- The crossing of two strands closes up to the Koszul complex of the equation `x₁₁ = x₂₂`. -/
theorem pullback_crossing (p : FreeTriple 2) (w : ℂ × ℂ) :
    ((pullback 2).obj crossing).diff ∅ p w = ((p.X 0 0 - p.X 1 1) * w.2, 0) := by
  rw [diff_empty]
  refine (crossing_diff _ w).trans (Prod.ext ?_ ?_)
  · simp [framedEntry]
  · simp [lowerEntry]

/-- On the closed identity braid the odd generator has the weight of the equation. -/
theorem pullback_identityBraid_rep (h : EquivGroup Unit 2 1) (w : ℂ × ℂ) :
    ((pullback 2).obj identityBraid).rep h w =
      (w.1, (h.2.2.2 : ℂ) * ((h.2.1 0 : GL (Fin 2) ℂ).val 0 0 /
        (h.2.1 0 : GL (Fin 2) ℂ).val 1 1) * w.2) := by
  show (w.1, (oddWeight 0 1 (diagonalHom 2 h) : ℂ) * w.2) = _
  simp [oddWeight, diagonalHom, OblomkovRozansky.borelEntry, div_eq_mul_inv]

/-- On the closed crossing `B` acts trivially on the generators. -/
theorem pullback_crossing_rep (h : EquivGroup Unit 2 1) (w : ℂ × ℂ) :
    ((pullback 2).obj crossing).rep h w = (w.1, (h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ) * w.2) := by
  show (w.1, (oddWeight 1 0 (diagonalHom 2 h) : ℂ) * w.2) = _
  simp [oddWeight, diagonalHom]

/-- The first generator is even and the second odd. -/
theorem pullback_identityBraid_sign (w : ℂ × ℂ) :
    ((pullback 2).obj identityBraid).sign w = (w.1, -w.2) :=
  rfl

end FurtherTheory.ClosurePullbackSanity

end
