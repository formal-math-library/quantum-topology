/-
Sums of positive permutation braids in the Hecke algebra.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Homfly.AistonMorton

/-!
# Young idempotents as combinations of braids

The class of the positive braid of a permutation `π` in the Hecke algebra `H_m(t)` is the element
`T_π`. So the sums of positive permutation braids over the rows and over the columns of a Young
diagram give the element `A T_β B T_β⁻¹` of Aiston and Morton.

* `Published5.braidHom_positivePermBraid`: the class of a positive permutation braid.
* `Published5.exists_youngElt_eq`: the element of a Young diagram.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace Published5

variable {R : Type*} [CommRing R] {m : ℕ} {μ : YoungDiagram}

/-- The class of the positive braid of a permutation in the Hecke algebra. -/
theorem braidHom_positivePermBraid (t : Rˣ) (π : Equiv.Perm (Fin (m + 1))) :
    braidHom ((t : R) - 1) (t : R) (m + 1) (Hecke.positivePermBraid π) = permT t π :=
  (Garside.Perm.map_permBraid (Braid.braidRel_σ m)
      (braidHom ((t : R) - 1) (t : R) (m + 1)) π).trans
    (congrArg (fun f => Garside.Perm.permBraid f π) (funext fun i => braidHom_σ _ _ (n := m + 1) i))

/-- The class of a braid, as a combination of braids. -/
theorem lift_braidHom_single (t : Rˣ) (g : Braid.BraidGroup m) :
    MonoidAlgebra.lift R _ _ (braidHom ((t : R) - 1) (t : R) m) (MonoidAlgebra.single g 1) =
      braidHom ((t : R) - 1) (t : R) m g :=
  (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)

/-- The weighted sum of the positive permutation braids over the permutations that preserve the rows
of a Young diagram. -/
theorem lift_braidHom_rowSum (t : Rˣ) (d : R) (μ : YoungDiagram) (h : μ.cells.card = m + 1) :
    MonoidAlgebra.lift R _ _ (braidHom ((t : R) - 1) (t : R) (m + 1)) (Homfly.rowSum d μ h) =
      Garside.Perm.stabSum (genT t) d fun a => (Homfly.readingCell μ h a).1 := by
  classical
  rw [Homfly.rowSum, Garside.Perm.stabSum, map_sum]
  refine Finset.sum_congr (Finset.ext fun π => ?_) fun π _ => ?_
  · rw [Garside.Perm.mem_colourStab, Finset.mem_filter]
    exact ⟨fun hπ => hπ.2, fun hπ => ⟨Finset.mem_univ _, hπ⟩⟩
  · refine (MonoidAlgebra.lift_single _ _ _).trans ?_
    rw [braidHom_positivePermBraid]
    rfl

/-- **The rows and the columns of a Young diagram.** The symmetrisers of the rows and the
antisymmetrisers of the columns give the element `A T_β B T_β⁻¹` of the row reading tableau `P` and
the column reading tableau `Q`. -/
theorem exists_youngElt_eq (t : Rˣ) (hμ : μ.cells.card = m + 1) :
    ∃ (P Q : Std (m + 1)) (β : Equiv.Perm (Fin (m + 1)))
      (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)),
      P.shape = μ ∧ P.shape = Q.shape ∧
      (∀ a, P.box a = Homfly.readingCell μ hμ a) ∧
      (∀ i j : Fin (m + 1), i < j →
        (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2)) ∧
      (∀ i j : Fin (m + 1), i < j →
        (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1)) ∧
      (∀ a, P.box (β a) = Q.box a) ∧ permT t β * Y = 1 ∧
      MonoidAlgebra.lift R _ _ (braidHom ((t : R) - 1) (t : R) (m + 1)) (Homfly.rowSum 1 μ hμ *
        (MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading hμ)⁻¹) 1 *
          Homfly.rowSum (-⅟(t : R)) μ.transpose ((card_cells_transpose μ).trans hμ) *
          MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading hμ)⁻¹)⁻¹ 1)) =
        youngElt t P Q β Y := by
  obtain ⟨P, hP, hPbox, hPmono⟩ := Homfly.exists_std_readingCell μ hμ
  obtain ⟨Q, hQ, hQbox, hQmono⟩ := Homfly.exists_std_readingCell_transpose μ hμ
  have hβ : ∀ a, P.box ((μ.transposeReading hμ)⁻¹ a) = Q.box a := by
    intro a
    conv_rhs => rw [← Equiv.apply_symm_apply (μ.transposeReading hμ) a]
    rw [hQbox, Homfly.readingCell_transposeReading, Prod.swap_swap, hPbox]
    rfl
  have hX := braidHom_positivePermBraid t (μ.transposeReading hμ)⁻¹
  refine ⟨P, Q, (μ.transposeReading hμ)⁻¹, braidHom ((t : R) - 1) (t : R) (m + 1)
    (Hecke.positivePermBraid (μ.transposeReading hμ)⁻¹)⁻¹, hP, hP.trans hQ.symm, hPbox, hPmono,
    hQmono, hβ, ?_, ?_⟩
  · rw [← hX, ← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul, map_mul, lift_braidHom_rowSum, lift_braidHom_rowSum, lift_braidHom_single,
    lift_braidHom_single, hX, youngElt, youngRow, youngCol, invOf_units]
  simp only [mul_assoc, hPbox, hQbox]
  rfl

end Published5
