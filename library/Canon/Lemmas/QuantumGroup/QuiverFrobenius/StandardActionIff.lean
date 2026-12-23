/-
Standard actions of the quantum groups at the vertices of a quiver are those of tensor products.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction

/-!
# Standard actions through the vector representations

An action of Lusztig's quantum groups of the vertices of a quiver is standard exactly when the
entries of the matrix of an arrow from `r` to `c` transform as the products of a basis vector at `r`
and a covector at `c`, that is, when the matrix is a homomorphism from the tensor product of the
vector representation at `r` and the dual of that at `c`.

* `QuantumGroup.isStandardAction_iff_forall_act`: this statement.
-/

noncomputable section

open SourceTargetQuiver

namespace QuantumGroup

open ReductiveDatum QuiverFrobenius

variable {Q : SourceTargetQuiver} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A]

/-- **Standard actions are those of the vector representations.**  An action `ρ` of Lusztig's
quantum groups of the vertices on an algebra with a matrix for every arrow of the doubled quiver is
standard if and only if, for every arrow from `r` to `c` with matrix `M` and every vertex `w`, the
linear map `v_i ⊗ φ_j ↦ M i j` is equivariant for the quantum group at `w`.  On `v_i` this acts by
the vector representation if `r = w` and trivially otherwise, on `φ_j` by the dual of the vector
representation if `c = w` and trivially otherwise, and on the tensor by the coproduct. -/
theorem isStandardAction_iff_forall_act {G : Q.MatrixFamily d A}
    {ρ : QuantumGlModuleAlgebra q d A} :
    IsStandardAction G ρ ↔ ∀ w x i j (h : LusztigUq (gl (d w)).latticeDatum q),
      (ρ.fullAtVertex w).act h (G x i j) =
        ∑ y, kronRep (fullVertexRep d q w _) (fullDualVertexRep d q w _) h y (i, j) •
          G x y.1 y.2 := by
  refine ⟨fun hρ w x i j h => fullAct_gen_eq hρ w x h i j, fun H => ?_⟩
  have key : ∀ w x i j (u : VertexUq d q w),
      (ρ.atVertex w).act u (G x i j) = actSum w (G x) i j u := fun w x i j u => by
    refine (H w x i j (LusztigUq.ofRestricted _ q u)).trans ?_
    rw [kronRep_apply_map _ (fullVertexRep_ofRestricted d q w _)
      (fullDualVertexRep_ofRestricted d q w _)]
    rfl
  exact
    { act_K := fun w x i j μ => (key w x i j _).trans (actSum_K w (G x) i j μ)
      act_binom := fun w x i j μ n => by
        rw [H, LusztigUq.kronRep_binom (fullVertexRep_K w _ μ) (fullDualVertexRep_K_neg w _ μ)
          (fullVertexRep_binom w _ μ) (fullDualVertexRep_binom w _ μ),
          Fintype.sum_eq_single (i, j) fun y hy => by rw [Matrix.diagonal_apply_ne _ hy, zero_smul],
          Matrix.diagonal_apply_eq, sub_eq_add_neg]
      act_E := fun w x i j p => (key w x i j _).trans (actSum_E_one w (G x) i j p)
      act_F := fun w x i j p => (key w x i j _).trans (actSum_F_one w (G x) i j p)
      act_E_two := fun w x i j p => (key w x i j _).trans (actSum_E_two w (G x) i j p)
      act_F_two := fun w x i j p => (key w x i j _).trans (actSum_F_two w (G x) i j p)
      act_high := fun w x i j p n hn => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact ⟨(key w x i j _).trans (actSum_E_high w (G x) i j p m),
          (key w x i j _).trans (actSum_F_high w (G x) i j p m)⟩ }

end QuantumGroup

end
