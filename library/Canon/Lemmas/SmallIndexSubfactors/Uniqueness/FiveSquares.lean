import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AlternatingFive
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SymmetricFive

/-!
# The pairs of `A₄ < A₅` and `S₄ < S₅` determine the lattice

The squares of the two pairs with their depths and bases are rigid, so λ-lattices of the same
modulus matched with one of them, or with one of the exchanged squares, are isomorphic.

## Main results

* `SmallIndexSubfactors.a5Graded_rigid`, `SmallIndexSubfactors.s5Graded_rigid`.
* `SmallIndexSubfactors.a5Graded_isomorphic`, `SmallIndexSubfactors.s5Graded_isomorphic`,
  `SmallIndexSubfactors.a5Dual_isomorphic`, `SmallIndexSubfactors.s5Dual_isomorphic`.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

/-- The square of `A₄ < A₅` with depths and bases. -/
abbrev a5Graded : GradedSquare (Fin 7) (Fin 4) (Fin 4) (Fin 5) where
  toSquare := a5Square
  dX := ![0, 6, 6, 4, 2, 4, 4]
  dY := ![1, 5, 5, 3]
  dZ := ![1, 5, 5, 3]
  dU := ![0, 4, 4, 2, 4]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := by decide
  dist_bottom := by decide
  dist_left := by decide
  dist_right := by decide
  wX_pos x := by fin_cases x <;> simp [a5Square]
  wY_pos y := by fin_cases y <;> simp [a5Square]
  wZ_pos z := by fin_cases z <;> simp [a5Square]
  wU_pos u := by fin_cases u <;> simp [a5Square]

/-- The square of `S₄ < S₅` with depths and bases. -/
abbrev s5Graded : GradedSquare (Fin 8) (Fin 5) (Fin 5) (Fin 7) where
  toSquare := s5Square
  dX := ![0, 8, 6, 4, 6, 2, 6, 4]
  dY := ![1, 7, 5, 3, 5]
  dZ := ![1, 7, 5, 3, 5]
  dU := ![0, 8, 2, 6, 4, 6, 4]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := by decide
  dist_bottom := by decide
  dist_left := by decide
  dist_right := by decide
  wX_pos x := by fin_cases x <;> simp [s5Square]
  wY_pos y := by fin_cases y <;> simp [s5Square]
  wZ_pos z := by fin_cases z <;> simp [s5Square]
  wU_pos u := by fin_cases u <;> simp [s5Square]

/-- The exchange of `3` and `3'` as a symmetry of the square of `A₄ < A₅`. -/
def a5Exchange : a5Graded.Symmetry where
  σX := Equiv.refl _
  σY := Equiv.refl _
  σZ := Equiv.refl _
  σU := Equiv.swap 1 2
  top_eq _ _ := rfl
  left_eq _ _ := rfl
  right_eq := by decide
  bottom_eq := by decide
  dX_eq _ := rfl
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq := by decide
  wX_eq _ := rfl
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq u := by fin_cases u <;> simp [a5Square, Equiv.swap_apply_def]
  x₀_eq := rfl
  u₀_eq := by decide

/-- **The square of `A₄ < A₅` is rigid.** -/
theorem a5Graded_rigid (W W' : Cells (Fin 7) (Fin 4) (Fin 4) (Fin 5))
    (hW : a5Graded.toSquare.IsBiunitary W) (hW' : a5Graded.toSquare.IsBiunitary W') :
    ∃ σ : a5Graded.Symmetry, GaugeEq (σ.comp W) W' :=
  (a5_gaugeEq_or hW' hW).elim (fun h => a5Graded.exists_symmetry_gaugeEq h.symm)
    fun h => ⟨a5Exchange, h.symm⟩

/-- **The square of `S₄ < S₅` is rigid.** -/
theorem s5Graded_rigid (W W' : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 7))
    (hW : s5Graded.toSquare.IsBiunitary W) (hW' : s5Graded.toSquare.IsBiunitary W') :
    ∃ σ : s5Graded.Symmetry, GaugeEq (σ.comp W) W' :=
  s5Graded.exists_symmetry_gaugeEq (s5_gaugeEq hW hW')

/-- The square of the dual of `A₄ < A₅`. -/
abbrev a5Dual : GradedSquare (Fin 5) (Fin 4) (Fin 4) (Fin 7) :=
  a5Graded.swap (by decide) (by decide)

/-- The square of the dual of `S₄ < S₅`. -/
abbrev s5Dual : GradedSquare (Fin 7) (Fin 5) (Fin 5) (Fin 8) :=
  s5Graded.swap (by decide) (by decide)

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- λ-lattices with the graphs of `A₄ < A₅` are isomorphic. -/
theorem a5Graded_isomorphic (hd : L.modulus = L'.modulus)
    {f : a5Graded.topShape.V ≃ L.PrincipalVertex}
    {g : a5Graded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : a5Graded.topShape.V ≃ L'.PrincipalVertex}
    {g' : a5Graded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L a5Graded.topShape a5Graded.bottomShape a5Graded.sideShape f g)
    (h' : IsShapeMatching L' a5Graded.topShape a5Graded.bottomShape a5Graded.sideShape f' g') :
    L.Isomorphic L' :=
  a5Graded.isomorphic_of_isShapeMatching hd (by decide) a5Graded_rigid h h'

/-- λ-lattices with the graphs of `S₄ < S₅` are isomorphic. -/
theorem s5Graded_isomorphic (hd : L.modulus = L'.modulus)
    {f : s5Graded.topShape.V ≃ L.PrincipalVertex}
    {g : s5Graded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : s5Graded.topShape.V ≃ L'.PrincipalVertex}
    {g' : s5Graded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L s5Graded.topShape s5Graded.bottomShape s5Graded.sideShape f g)
    (h' : IsShapeMatching L' s5Graded.topShape s5Graded.bottomShape s5Graded.sideShape f' g') :
    L.Isomorphic L' :=
  s5Graded.isomorphic_of_isShapeMatching hd (by decide) s5Graded_rigid h h'

/-- λ-lattices with the graphs of the dual of `A₄ < A₅` are isomorphic. -/
theorem a5Dual_isomorphic (hd : L.modulus = L'.modulus)
    {f : a5Dual.topShape.V ≃ L.PrincipalVertex} {g : a5Dual.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : a5Dual.topShape.V ≃ L'.PrincipalVertex}
    {g' : a5Dual.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L a5Dual.topShape a5Dual.bottomShape a5Dual.sideShape f g)
    (h' : IsShapeMatching L' a5Dual.topShape a5Dual.bottomShape a5Dual.sideShape f' g') :
    L.Isomorphic L' :=
  a5Dual.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ => a5Graded.rigid_swap a5Graded_rigid) h h'

/-- λ-lattices with the graphs of the dual of `S₄ < S₅` are isomorphic. -/
theorem s5Dual_isomorphic (hd : L.modulus = L'.modulus)
    {f : s5Dual.topShape.V ≃ L.PrincipalVertex} {g : s5Dual.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : s5Dual.topShape.V ≃ L'.PrincipalVertex}
    {g' : s5Dual.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L s5Dual.topShape s5Dual.bottomShape s5Dual.sideShape f g)
    (h' : IsShapeMatching L' s5Dual.topShape s5Dual.bottomShape s5Dual.sideShape f' g') :
    L.Isomorphic L' :=
  s5Dual.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ => s5Graded.rigid_swap s5Graded_rigid) h h'

end SmallIndexSubfactors

end
