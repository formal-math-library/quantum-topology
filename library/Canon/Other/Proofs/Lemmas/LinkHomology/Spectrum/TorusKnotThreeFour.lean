import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TorusBraidWord

/-!
# The standard diagram of the torus knot `T(3, 4)`

The closure of the positive braid `(σ₁σ₂)⁴` on three strands, with crossing `i` the `i`-th letter
and its edges as a table, so that questions about its circles are decided quickly.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

/-- The slots joined to those of each crossing in `torusThreeFour`. -/
def torusThreeFourEdge (x : Fin 8 × Fin 4) : Fin 8 × Fin 4 :=
  ![![(6, 1), (2, 0), (1, 0), (7, 1)], ![(0, 2), (2, 3), (3, 3), (7, 2)],
    ![(0, 1), (4, 0), (3, 0), (1, 1)], ![(2, 2), (4, 3), (5, 3), (1, 2)],
    ![(2, 1), (6, 0), (5, 0), (3, 1)], ![(4, 2), (6, 3), (7, 3), (3, 2)],
    ![(4, 1), (0, 0), (7, 0), (5, 1)], ![(6, 2), (0, 3), (1, 3), (5, 2)]] x.1 x.2

/-- The closure of the positive braid `(σ₁σ₂)⁴` on three strands. -/
abbrev torusThreeFour : LinkDiagram where
  numCrossings := 8
  numFreeCircles := 0
  edge := ⟨torusThreeFourEdge, torusThreeFourEdge,
    by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isPositive _ := true
  edge_outgoing := by decide +kernel

theorem numNegative_torusThreeFour : torusThreeFour.numNegative = 0 := by decide +kernel

private theorem mk_congr {n f f' : ℕ} {e e' : Equiv.Perm (Fin n × Fin 4)}
    {h₁ h₂ h₁' h₂'} {s s' : Fin n → Bool} {h₃ h₃'} (hf : f = f') (he : ∀ x, e x = e' x)
    (hs : ∀ c, s c = s' c) :
    (⟨⟨n, f, e, h₁, h₂⟩, s, h₃⟩ : LinkDiagram) = ⟨⟨n, f', e', h₁', h₂'⟩, s', h₃'⟩ := by
  obtain rfl : e = e' := Equiv.ext he
  obtain rfl : s = s' := funext hs
  subst hf
  rfl

/-- It is the closed-up diagram of the word `(0 1)⁴`. -/
theorem torusThreeFour_eq : torusThreeFour = (TorusKnotJones.torusWord 2 4).closureDiagram := by
  refine mk_congr ?_ ?_ ?_
  · decide +kernel
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  · intro c
    fin_cases c <;> rfl

/-- It represents the torus knot of type `(3, 4)`. -/
theorem represents_torusThreeFour (h : IsCoprime ((3 : ℕ) : ℤ) ((4 : ℕ) : ℤ)) :
    torusThreeFour.Represents (torusKnot 3 4 h).1 := by
  rw [torusThreeFour_eq]
  exact TorusKnotJones.represents_torusWord 2 4

theorem isPlanar_torusThreeFour : torusThreeFour.IsPlanar :=
  (represents_torusThreeFour ⟨-1, 1, by norm_num⟩).isPlanar

end LinkDiagram

end Canon
