/-
Basic lemmas on matrix representations: equivalence is an equivalence relation, and Schur's lemma
(central elements act by scalars).
-/
import Canon.RepresentationTheory.MatrixRep
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Schur's lemma for irreducible matrix representations

Over an algebraically closed field, a central element of `R` acts by a scalar matrix in every
irreducible matrix representation, so such a representation has exactly one central character.
-/

namespace MatrixRep

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Every matrix representation is equivalent to itself. -/
theorem IsEquivalent.refl {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : IsEquivalent ρ ρ :=
  ⟨1, fun a => by simp⟩

/-- Equivalence of matrix representations is symmetric. -/
theorem IsEquivalent.symm {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsEquivalent ρ₁ ρ₂) : IsEquivalent ρ₂ ρ₁ := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x⁻¹, fun a => ?_⟩
  rw [hx a, inv_inv]
  simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  simp only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Equivalence of matrix representations is transitive. -/
theorem IsEquivalent.trans {n : ℕ} {ρ₁ ρ₂ ρ₃ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsEquivalent ρ₁ ρ₂) (h' : IsEquivalent ρ₂ ρ₃) : IsEquivalent ρ₁ ρ₃ := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  refine ⟨x * y, fun a => ?_⟩
  rw [hx a, hy a, mul_inv_rev]
  simp only [Units.val_mul, mul_assoc]

/-- In an irreducible matrix representation, a matrix commuting with all `ρ a` that has an
eigenvalue `μ` is the scalar matrix `μ`. -/
theorem IsIrreducible.eq_smul_one_of_commute {n : ℕ} {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsIrreducible ρ) (M : Matrix (Fin n) (Fin n) k) (hM : ∀ a : R, M * ρ a = ρ a * M)
    (μ : k) (hμ : Module.End.HasEigenvalue (Matrix.toLin' M) μ) :
    M = μ • (1 : Matrix (Fin n) (Fin n) k) := by
  have hW := h.2 (Module.End.eigenspace (Matrix.toLin' M) μ) (by
    intro a v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hM a, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
  rcases hW with hW | hW
  · exact absurd hW hμ
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' M) μ := by rw [hW]; trivial
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv]
    simp

/-- **Schur's lemma** for matrix representations over an algebraically closed field: in an
irreducible representation every matrix commuting with all `ρ a` is scalar. -/
theorem IsIrreducible.exists_eq_smul_one_of_commute [IsAlgClosed k] {n : ℕ}
    {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h : IsIrreducible ρ)
    (M : Matrix (Fin n) (Fin n) k) (hM : ∀ a : R, M * ρ a = ρ a * M) :
    ∃ μ : k, M = μ • (1 : Matrix (Fin n) (Fin n) k) := by
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  have : Nontrivial (Fin n → k) := Function.nontrivial
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  exact ⟨μ, h.eq_smul_one_of_commute M hM μ hμ⟩

/-- Central elements act by scalar matrices in an irreducible matrix representation over an
algebraically closed field. -/
theorem IsIrreducible.exists_eq_smul_one_of_mem_center [IsAlgClosed k] {n : ℕ}
    {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h : IsIrreducible ρ)
    (z : Subalgebra.center k R) : ∃ μ : k, ρ (z : R) = μ • (1 : Matrix (Fin n) (Fin n) k) := by
  refine h.exists_eq_smul_one_of_commute (ρ (z : R)) (fun a => ?_)
  have hz : (z : R) * a = a * (z : R) :=
    ((Subalgebra.mem_center_iff (R := k)).mp z.2 a).symm
  rw [← map_mul, ← map_mul, hz]

/-- Two central characters of one representation of positive dimension agree. -/
theorem HasCentralCharacter.unique {n : ℕ} {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (hn : 0 < n) {τ τ' : Subalgebra.center k R →ₐ[k] k}
    (h : HasCentralCharacter ρ τ) (h' : HasCentralCharacter ρ τ') : τ = τ' := by
  apply AlgHom.ext
  intro z
  have e := (h z).symm.trans (h' z)
  have e0 := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
  simpa using e0

/-- Over an algebraically closed field, an irreducible matrix representation has exactly one
central character. -/
theorem IsIrreducible.existsUnique_hasCentralCharacter [IsAlgClosed k] {n : ℕ}
    {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h : IsIrreducible ρ) :
    ∃! τ : Subalgebra.center k R →ₐ[k] k, HasCentralCharacter ρ τ := by
  have hn := h.1
  have key : ∀ z : Subalgebra.center k R,
      ρ (z : R) = (ρ (z : R) ⟨0, hn⟩ ⟨0, hn⟩) • (1 : Matrix (Fin n) (Fin n) k) := by
    intro z
    obtain ⟨μ, hμ⟩ := h.exists_eq_smul_one_of_mem_center z
    have : ρ (z : R) ⟨0, hn⟩ ⟨0, hn⟩ = μ := by rw [hμ]; simp
    rw [this]; exact hμ
  let τ : Subalgebra.center k R →ₐ[k] k :=
    { toFun := fun z => ρ (z : R) ⟨0, hn⟩ ⟨0, hn⟩
      map_one' := by simp
      map_mul' := by
        intro z w
        have hz := key z
        have hw := key w
        have : ρ ((z * w : Subalgebra.center k R) : R) = ρ (z : R) * ρ (w : R) := by
          rw [← map_mul]; rfl
        rw [this]
        conv_lhs => rw [hz, hw]
        simp [mul_comm]
      map_zero' := by simp
      map_add' := by
        intro z w
        have : ρ ((z + w : Subalgebra.center k R) : R) = ρ (z : R) + ρ (w : R) := by
          rw [← map_add]; rfl
        rw [this]; rfl
      commutes' := by
        intro c
        have : ((algebraMap k (Subalgebra.center k R) c : Subalgebra.center k R) : R)
            = algebraMap k R c := rfl
        rw [this, AlgHom.commutes]
        simp [Matrix.algebraMap_matrix_apply] }
  refine ⟨τ, key, fun τ' h' => ?_⟩
  exact HasCentralCharacter.unique hn h' key

/-- Every matrix representation of dimension one is irreducible. -/
theorem isIrreducible_of_dim_one (ρ : R →ₐ[k] Matrix (Fin 1) (Fin 1) k) : IsIrreducible ρ := by
  refine ⟨Nat.one_pos, fun W _ => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
    have hv00 : v 0 ≠ 0 := fun h0 => hv0 (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
    rw [eq_top_iff]
    intro u _
    have hu : u = (u 0 / v 0) • v := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [div_mul_cancel₀ _ hv00]
    rw [hu]
    exact W.smul_mem _ hv

/-- An irreducible matrix representation all of whose matrices are scalar has dimension one. -/
theorem IsIrreducible.eq_one_of_forall_eq_smul_one {n : ℕ}
    {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h : IsIrreducible ρ)
    (hs : ∀ a : R, ∃ μ : k, ρ a = μ • (1 : Matrix (Fin n) (Fin n) k)) : n = 1 := by
  by_contra hn
  have hn0 := h.1
  let e : Fin n → k := Pi.single (⟨0, hn0⟩ : Fin n) (1 : k)
  have hW := h.2 (Submodule.span k {e}) (by
    intro a v hv
    obtain ⟨μ, hμ⟩ := hs a
    rw [hμ, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Submodule.smul_mem _ _ hv)
  rcases hW with hW | hW
  · have he : e ∈ Submodule.span k {e} := Submodule.mem_span_singleton_self e
    rw [hW, Submodule.mem_bot] at he
    have := congrFun he ⟨0, hn0⟩
    simp [e] at this
  · have h1 : 1 < n := by omega
    have he : (Pi.single (⟨1, h1⟩ : Fin n) (1 : k) : Fin n → k) ∈ Submodule.span k {e} := by
      rw [hW]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
    have := congrFun hc ⟨1, h1⟩
    simp [e, Fin.ext_iff] at this

/-- Over an algebraically closed field, an irreducible matrix representation whose matrices
commute with each other has dimension one. -/
theorem IsIrreducible.eq_one_of_forall_commute [IsAlgClosed k] {n : ℕ}
    {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h : IsIrreducible ρ)
    (hc : ∀ a b : R, ρ a * ρ b = ρ b * ρ a) : n = 1 :=
  h.eq_one_of_forall_eq_smul_one (fun a => h.exists_eq_smul_one_of_commute (ρ a) (hc a))

/-- Two matrix representations of dimension one are equivalent exactly when they are equal. -/
theorem isEquivalent_iff_eq_of_dim_one (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin 1) (Fin 1) k) :
    IsEquivalent ρ₁ ρ₂ ↔ ρ₁ = ρ₂ := by
  constructor
  · rintro ⟨x, hx⟩
    apply AlgHom.ext
    intro a
    rw [hx a]
    have hc : ∀ M N : Matrix (Fin 1) (Fin 1) k, M * N = N * M := fun M N => by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply, mul_comm]
    rw [hc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · rintro rfl
    exact IsEquivalent.refl ρ₁

end MatrixRep
