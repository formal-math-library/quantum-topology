import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Intertwiner
import Canon.QuantumGroup.Corepresentation

/-!
# Isomorphisms of corepresentations from scalar matrices

An isomorphism of unitary corepresentations is a pair of mutually inverse scalar intertwiners.
Renumbering, block sums and the passage of irreducibility along isomorphisms follow.

## Main definitions

* `FreeOrth.isoOfInverse`: the isomorphism of two mutually inverse intertwiners.
* `FreeOrth.directSumIso`: direct sums of isomorphic families are isomorphic.
-/

noncomputable section

namespace FreeOrth

open Matrix CategoryTheory

universe u

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- The isomorphism given by two mutually inverse intertwiners. -/
def isoOfInverse {V W : UnitaryCorep G} (T : Matrix (Fin W.dim) (Fin V.dim) ℂ)
    (S : Matrix (Fin V.dim) (Fin W.dim) ℂ) (hT : T ∈ intertwiners V.mat W.mat)
    (hS : S ∈ intertwiners W.mat V.mat) (h₁ : S * T = 1) (h₂ : T * S = 1) : V ≅ W where
  hom := ⟨T, hT⟩
  inv := ⟨S, hS⟩
  hom_inv_id := UnitaryCorep.hom_ext h₁
  inv_hom_id := UnitaryCorep.hom_ext h₂

/-- The isomorphism given by a unitary intertwiner. -/
def isoOfUnitary {V W : UnitaryCorep G} (U : Matrix (Fin W.dim) (Fin V.dim) ℂ)
    (hU : U ∈ intertwiners V.mat W.mat) (h₁ : Uᴴ * U = 1) (h₂ : U * Uᴴ = 1) : V ≅ W :=
  isoOfInverse U Uᴴ hU (conjTranspose_mem_intertwiners V.mat_mem_unitary W.mat_mem_unitary hU) h₁ h₂

/-- Renumbering keeps one-sided inverses. -/
theorem submatrix_mul_submatrix_eq_one {R α β γ δ : Type*} [Semiring R] [Fintype β] [Fintype δ]
    [DecidableEq α] [DecidableEq γ] (e : γ ≃ α) (f : δ ≃ β) {S : Matrix α β R} {T : Matrix β α R}
    (h : S * T = 1) : S.submatrix e f * T.submatrix f e = 1 := by
  rw [submatrix_mul_equiv, h, submatrix_one_equiv]

/-- Block sums of one-sided inverses are one-sided inverses. -/
theorem blockDiagonal'_mul_eq_one {R o : Type*} [Semiring R] [Fintype o] [DecidableEq o]
    {σ τ : o → Type*} [∀ a, Fintype (τ a)] [∀ a, DecidableEq (σ a)]
    {S : ∀ a, Matrix (σ a) (τ a) R} {T : ∀ a, Matrix (τ a) (σ a) R} (h : ∀ a, S a * T a = 1) :
    blockDiagonal' S * blockDiagonal' T = 1 := by
  rw [← blockDiagonal'_mul, funext h]
  exact blockDiagonal'_one

/-- Block sums of mutually inverse intertwiners give isomorphic direct sums. -/
theorem nonempty_directSum_iso_of_inverse {N : ℕ} {V W : Fin N → UnitaryCorep G}
    {T : ∀ i, Matrix (Fin (W i).dim) (Fin (V i).dim) ℂ}
    {S : ∀ i, Matrix (Fin (V i).dim) (Fin (W i).dim) ℂ}
    (hT : ∀ i, T i ∈ intertwiners (V i).mat (W i).mat)
    (hS : ∀ i, S i ∈ intertwiners (W i).mat (V i).mat) (h₁ : ∀ i, S i * T i = 1)
    (h₂ : ∀ i, T i * S i = 1) :
    Nonempty (UnitaryCorep.directSum V ≅ UnitaryCorep.directSum W) := by
  let eV := (finSigmaFinEquiv (n := fun i => (V i).dim)).symm
  let eW := (finSigmaFinEquiv (n := fun i => (W i).dim)).symm
  have hT' := submatrix_mem_intertwiners eV eW (blockDiagonal'_mem_intertwiners hT)
  have hS' := submatrix_mem_intertwiners eW eV (blockDiagonal'_mem_intertwiners hS)
  have h₁' : (blockDiagonal' S).submatrix eV eW * (blockDiagonal' T).submatrix eW eV = 1 :=
    submatrix_mul_submatrix_eq_one eV eW (blockDiagonal'_mul_eq_one h₁)
  have h₂' : (blockDiagonal' T).submatrix eW eV * (blockDiagonal' S).submatrix eV eW = 1 :=
    submatrix_mul_submatrix_eq_one eW eV (blockDiagonal'_mul_eq_one h₂)
  exact ⟨isoOfInverse (V := UnitaryCorep.directSum V) (W := UnitaryCorep.directSum W)
    _ _ hT' hS' h₁' h₂'⟩

/-- Irreducibility passes along isomorphisms. -/
theorem isIrreducible_of_iso {V W : UnitaryCorep G} (e : V ≅ W) (h : W.IsIrreducible) :
    V.IsIrreducible := by
  refine ⟨fun hd => h.1 ?_, fun f => ?_⟩
  · have h₂ : e.hom.1 * e.inv.1 = 1 := congrArg Subtype.val e.inv_hom_id
    by_contra hW
    have hd' : IsEmpty (Fin V.dim) := by rw [hd]; infer_instance
    have := congrFun (congrFun h₂ ⟨0, Nat.pos_of_ne_zero hW⟩) ⟨0, Nat.pos_of_ne_zero hW⟩
    simp [Matrix.mul_apply] at this
  · obtain ⟨c, hc⟩ := h.2 (e.inv ≫ f ≫ e.hom)
    refine ⟨c, ?_⟩
    have : f = e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv := by simp
    rw [this, hc]
    simp

end FreeOrth
