/-
Irreducible comultiplicative matrices and irreducible corepresentations.
-/
import Canon.Lemmas.QuantumGroup.Haar.CoefficientAlgebra
import Canon.QuantumGroup.Corepresentation

/-!
# Irreducible corepresentations of a compact matrix quantum group

For the comultiplication of a compact matrix quantum group, the irreducible unitary comultiplicative
matrices are its irreducible unitary corepresentations, and two of them are related by a nonzero
intertwiner exactly when the corepresentations are isomorphic.

* `SharedLemmasB.irrEquiv`: the bijection.
* `SharedLemmasB.irr_equiv_iff_nonempty_iso`: the classes of the two notions agree.
-/

open CategoryTheory QuantumHaar

universe u

noncomputable section

namespace SharedLemmasB

variable {n : ℕ} (G : CompactMatrixQuantumGroup.{u} n)

/-- The irreducible unitary comultiplicative matrices are the irreducible corepresentations, with
the same size and the same matrix. -/
def irrEquiv : Irr G.comul ≃ {V : UnitaryCorep G // V.IsIrreducible} where
  toFun v := ⟨⟨v.dim, v.mat, v.mem_unitary, v.comul⟩, fun h => by
    obtain ⟨i⟩ := v.irred.nonempty
    exact (h ▸ i : Fin 0).elim0, fun f => by
    obtain ⟨a, ha⟩ := v.irred.eq_smul_one f.1 f.2
    exact ⟨a, Subtype.ext ha⟩⟩
  invFun V := ⟨V.1.dim, V.1.mat, V.1.comul_mat, V.1.mat_mem_unitary,
    ⟨⟨0, Nat.pos_of_ne_zero V.2.1⟩⟩, fun T hT => by
      obtain ⟨a, ha⟩ := V.2.2 ⟨T, hT⟩
      exact ⟨a, congrArg Subtype.val ha⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two irreducible matrices are related by a nonzero intertwiner exactly when the corepresentations
are isomorphic. -/
theorem irr_equiv_iff_nonempty_iso (v w : Irr G.comul) :
    v ≈ w ↔ Nonempty ((irrEquiv G v).1 ≅ (irrEquiv G w).1) := by
  constructor
  · rintro ⟨T, hT, h0⟩
    obtain ⟨U, hU, hUU, hUU'⟩ := FreeOrth.exists_unitary_of_irreducible v.mem_unitary w.mem_unitary
      v.irred.eq_smul_one w.irred.eq_smul_one hT h0
    have hU' := FreeOrth.conjTranspose_mem_intertwiners v.mem_unitary w.mem_unitary hU
    exact ⟨⟨⟨U, hU⟩, ⟨U.conjTranspose, hU'⟩, Subtype.ext hUU, Subtype.ext hUU'⟩⟩
  · rintro ⟨e⟩
    refine ⟨e.hom.1, e.hom.2, fun h0 => ?_⟩
    have := v.irred.nonempty
    have h1 : 𝟙 (irrEquiv G v).1 = 0 := by
      rw [← e.hom_inv_id, show e.hom = 0 from Subtype.ext h0, Limits.zero_comp]
    exact one_ne_zero (α := Matrix (Fin v.dim) (Fin v.dim) ℂ) (congrArg Subtype.val h1)

end SharedLemmasB

end
