/-
The determinant of the frame of a stabilised presentation of the free group on two generators.
-/
import Canon.Lemmas.SU2Rep.TraceFrame

/-!
# The frame determinant of a stabilised presentation

The free group on `a`, `b` is also presented by three generators `a`, `b`, `c` and the relator
`c`.  A frame of this presentation at a representation `ρ` consists of the three orbit directions,
three crossed homomorphisms for `ρ` and three functions on the free group on `a`, `b`, `c` which
are normal to the relator.  Its matrix, in the coordinates of `su(2)³`, is block triangular: the
orbit directions and the crossed homomorphisms, pulled back along the map killing `c`, vanish at
`c`.

## Main results

* `SU2Rep.stabIndex`: the numbering of the rows and columns that shows the blocks.
* `SU2Rep.det_stabilised_frame_freeGroup_two`: the frame determinant of the stabilised
  presentation, in terms of the derivatives of the trace functions of `a`, `b`, `a b`.
-/

namespace SU2Rep

open Matrix FreeGroup

section Stabilised

/-- The numbering of the nine rows and of the nine columns of a frame matrix of the free group
on three generators: first the six of the first two blocks, then the three of the last block. -/
def stabIndex : Fin (2 * 3) ⊕ Fin 3 ≃ Fin (3 * 3) :=
  finSumFinEquiv.trans (finCongr (by norm_num))

/-- The first six columns belong to the first two generators. -/
theorem stabIndex_inl (i : Fin 2) (t : Fin 3) :
    stabIndex (Sum.inl (finProdFinEquiv (i, t))) = finProdFinEquiv (Fin.castSucc i, t) :=
  Fin.ext rfl

/-- The last three columns belong to the generator `2`. -/
theorem stabIndex_inr (t : Fin 3) :
    stabIndex (Sum.inr t) = finProdFinEquiv ((2 : Fin 3), t) := by
  apply Fin.ext
  have h : ((finSumFinEquiv (Sum.inr t) : Fin (2 * 3 + 3)) : ℕ) = 2 * 3 + t := rfl
  simp [stabIndex, finProdFinEquiv, h]
  omega

/-- The coordinates of a real multiple of a matrix. -/
theorem su2Coord_smul (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coord (r • X) = r • su2Coord X := by
  ext t
  fin_cases t <;> simp [su2Coord]

/-- **The frame determinant of a stabilised presentation.**  Present the free group on `a`, `b`
by three generators `a`, `b`, `c` and the relator `c`.  Let `ρ` be a representation of the free
group on `a`, `b` in `SU(2)` with `ρ a` and `ρ b` not commuting, let `f 0`, `f 1`, `f 2` be
crossed homomorphisms for `ρ`, and let `ν 0 0`, `ν 0 1`, `ν 0 2` be functions on the free group
on `a`, `b`, `c` whose values at `c` are `ε` times the basis of `su(2)`.  Then the determinant of
the `9 × 9` matrix whose rows list the coordinates of the values at `a`, `b`, `c` of the three
orbit directions, of `f 0`, `f 1`, `f 2` and of `ν 0 0`, `ν 0 1`, `ν 0 2` is `-ε³` times the
determinant of the matrix of the derivatives of the trace functions of `a`, `b` and `a b` along
`f 0`, `f 1`, `f 2`. -/
theorem det_stabilised_frame_freeGroup_two
    (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : ρ (of 0) * ρ (of 1) ≠ ρ (of 1) * ρ (of 0))
    {f : Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ)
    (h : 3 + (3 + 1 * 3) = 3 * 3)
    (ν : Fin 1 → Fin 3 → FreeGroup (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hν : ∀ e, ν 0 e (of 2) = ε • ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e) :
    (Matrix.of fun q s : Fin (3 * 3) =>
      su2Coord (Fin.append
        (fun e γ => ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e -
          (ρ (FreeGroup.lift ![of 0, of 1, 1] γ)).1 *
            ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e *
            (ρ (FreeGroup.lift ![of 0, of 1, 1] γ))⁻¹.1)
        (Fin.append (fun j => f j ∘ FreeGroup.lift ![of 0, of 1, 1])
          fun q => ν (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
        (Fin.cast h.symm q) (of (finProdFinEquiv.symm s).1)) (finProdFinEquiv.symm s).2).det =
      -(ε ^ 3 * (Matrix.of fun i j : Fin 3 => (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
        (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re).det) := by
  have hp0 : ∀ i : Fin 2, FreeGroup.lift ![(of 0 : FreeGroup (Fin 2)), of 1, 1]
      (of (Fin.castSucc i)) = of i := by
    intro i
    fin_cases i <;> simp
  have hp2 : FreeGroup.lift ![(of 0 : FreeGroup (Fin 2)), of 1, 1] (of 2) = 1 := by simp
  have h₀ : 3 + (3 + 0 * 3) = 2 * 3 := rfl
  have hrow : ∀ t : Fin 3, Fin.cast h.symm (stabIndex (Sum.inr t)) =
      Fin.natAdd 3 (Fin.natAdd 3 (finProdFinEquiv ((0 : Fin 1), t))) := by
    intro t
    apply Fin.ext
    have h1 : ((finSumFinEquiv (Sum.inr t) : Fin (2 * 3 + 3)) : ℕ) = 2 * 3 + t := rfl
    simp [stabIndex, finProdFinEquiv, h1]
    omega
  have hsub : (Matrix.of fun q s : Fin (3 * 3) =>
      su2Coord (Fin.append
        (fun e γ => ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e -
          (ρ (FreeGroup.lift ![of 0, of 1, 1] γ)).1 *
            ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e *
            (ρ (FreeGroup.lift ![of 0, of 1, 1] γ))⁻¹.1)
        (Fin.append (fun j => f j ∘ FreeGroup.lift ![of 0, of 1, 1])
          fun q => ν (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
        (Fin.cast h.symm q) (of (finProdFinEquiv.symm s).1))
          (finProdFinEquiv.symm s).2).submatrix stabIndex stabIndex =
      Matrix.fromBlocks
        (Matrix.of fun q s : Fin (2 * 3) =>
          su2Coord (Fin.append
            (fun e γ => ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e -
              (ρ γ).1 * ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e * (ρ γ)⁻¹.1)
            (Fin.append f fun q : Fin (0 * 3) => (Fin.elim0 (finProdFinEquiv.symm q).1 :
              Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (finProdFinEquiv.symm q).2)
            (Fin.cast h₀.symm q) (of (finProdFinEquiv.symm s).1)) (finProdFinEquiv.symm s).2)
        0
        (Matrix.of fun (t : Fin 3) (s : Fin (2 * 3)) =>
          su2Coord (ν 0 t (of (Fin.castSucc (finProdFinEquiv.symm s).1))) (finProdFinEquiv.symm s).2)
        (ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    ext (q | t) (s | t')
    · obtain ⟨⟨i, t'⟩, rfl⟩ := finProdFinEquiv.surjective s
      obtain ⟨x, rfl⟩ := frameIndex.surjective q
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        stabIndex_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases x with e | j
      · have h1 : Fin.cast h.symm (stabIndex (Sum.inl (frameIndex (Sum.inl e)))) =
            Fin.castAdd (3 + 1 * 3) e := Fin.ext rfl
        have h2 : Fin.cast h₀.symm (frameIndex (Sum.inl e)) = Fin.castAdd (3 + 0 * 3) e :=
          Fin.ext rfl
        rw [h1, h2, Fin.append_left, Fin.append_left, hp0]
      · have h1 : Fin.cast h.symm (stabIndex (Sum.inl (frameIndex (Sum.inr j)))) =
            Fin.natAdd 3 (Fin.castAdd (1 * 3) j) := Fin.ext rfl
        have h2 : Fin.cast h₀.symm (frameIndex (Sum.inr j)) =
            Fin.natAdd 3 (Fin.castAdd (0 * 3) j) := Fin.ext rfl
        rw [h1, h2, Fin.append_right, Fin.append_right, Fin.append_left, Fin.append_left,
          Function.comp_apply, hp0]
    · obtain ⟨x, rfl⟩ := frameIndex.surjective q
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, stabIndex_inr,
        Equiv.symm_apply_apply, Matrix.zero_apply]
      rcases x with e | j
      · have h1 : Fin.cast h.symm (stabIndex (Sum.inl (frameIndex (Sum.inl e)))) =
            Fin.castAdd (3 + 1 * 3) e := Fin.ext rfl
        rw [h1, Fin.append_left, hp2]
        simp [su2Coord_zero]
      · have h1 : Fin.cast h.symm (stabIndex (Sum.inl (frameIndex (Sum.inr j)))) =
            Fin.natAdd 3 (Fin.castAdd (1 * 3) j) := Fin.ext rfl
        rw [h1, Fin.append_right, Fin.append_left, Function.comp_apply, hp2, cocycle_one ρ (hf j),
          su2Coord_zero]
        rfl
    · obtain ⟨⟨i, t'⟩, rfl⟩ := finProdFinEquiv.surjective s
      have h1 : Fin.cast h.symm (stabIndex (Sum.inr t)) =
          Fin.natAdd 3 (Fin.natAdd 3 (finProdFinEquiv ((0 : Fin 1), t))) := hrow t
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
        stabIndex_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h1, Fin.append_right,
        Fin.append_right, Equiv.symm_apply_apply]
    · have h1 : Fin.cast h.symm (stabIndex (Sum.inr t)) =
          Fin.natAdd 3 (Fin.natAdd 3 (finProdFinEquiv ((0 : Fin 1), t))) := hrow t
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, stabIndex_inr t',
        Equiv.symm_apply_apply, h1, Fin.append_right, Fin.append_right, Equiv.symm_apply_apply,
        hν, su2Coord_smul]
      fin_cases t <;> fin_cases t' <;> simp [su2Coord_su2Mat]
  rw [← Matrix.det_submatrix_equiv_self stabIndex, hsub, Matrix.det_fromBlocks_zero₁₂,
    det_append_frame_freeGroup_two ρ hρ hf h₀, Matrix.det_smul, Matrix.det_one]
  simp
  ring

end Stabilised

end SU2Rep
