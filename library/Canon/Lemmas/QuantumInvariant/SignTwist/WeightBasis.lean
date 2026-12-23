/-
Sums of highest weight modules in a basis of weight vectors.
-/
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Sums of highest weight modules in a basis of weight vectors

The irreducible module of highest weight `μ` is spanned by vectors of weights `μ - β`, with `β` in
the root lattice, so it has a basis of such vectors.  Hence a sum of highest weight modules with
given colours can be written in a basis in which every `K_i` is diagonal, with the eigenvalue
`v ^ (α_i, μ - β)` at a basis vector of colour `μ` and weight `μ - β`.

## Main definitions

* `QuantumInvariant.IsWeightBasis`: a module in matrix form is written in a basis of weight vectors.

## Main results

* `QuantumInvariant.exists_isHighestWeightSum_isWeightBasis`: such a sum exists for every family of
  dominant colours.
-/

namespace QuantumInvariant

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- The module `ρ` is written in a basis of weight vectors, the basis vector `a` having the weight
`wt a`: every `K_i` acts by a diagonal matrix, with the entry `v ^ (α_i, wt a)` at `a`. -/
def IsWeightBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (wt : ι → I → ℤ) : Prop :=
  ∀ i, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
    Matrix.diagonal fun a => (((s ^ C.index) ^ ((C.d i : ℤ) * wt a i) : Kˣ) : K)

section Basis

variable {C s} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} {wt : ι → I → ℤ}

/-- In a basis of weight vectors, the vectors of weight `μ` are the combinations of the basis
vectors of weight `μ`. -/
theorem IsWeightBasis.isWeightVector_iff (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (h : IsWeightBasis C s ρ wt) {μ : I → ℤ} {x : ι → K} :
    IsWeightVector C s ρ μ x ↔ ∀ a, x a ≠ 0 → wt a = μ := by
  refine ⟨fun hx a ha => funext fun i => ?_, fun hx i => funext fun a => ?_⟩
  · have h1 := congrFun (hx i) a
    rw [h i, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    exact mul_left_cancel₀ h2
      (zpow_injective_of_not_root hq (Units.ext (mul_right_cancel₀ ha h1)))
  · rw [h i, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases ha : x a = 0
    · rw [ha, mul_zero, mul_zero]
    · rw [hx a ha]

/-- A module written in a basis of weight vectors is the sum of its weight spaces. -/
theorem IsWeightBasis.iSup_weightVectors_eq_top (h : IsWeightBasis C s ρ wt) :
    ⨆ μ, weightVectors C s ρ μ = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  refine Submodule.mem_iSup_of_mem (wt a) fun i => funext fun b => ?_
  rw [h i, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
  by_cases hb : b = a
  · rw [hb]
  · rw [Pi.single_eq_of_ne hb, mul_zero, mul_zero]

/-- In a basis of weight vectors every `K_γ` acts by a diagonal matrix, with the entry
`v ^ (γ, wt a)` at `a`. -/
theorem IsWeightBasis.map_K (h : IsWeightBasis C s ρ wt) (γ : I →₀ ℤ) :
    ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) =
      Matrix.diagonal fun a => (((s ^ C.index) ^ (∑ i, γ i * (C.d i * wt a i)) : Kˣ) : K) := by
  ext b a
  have hmem : Pi.single a (1 : K) ∈ weightVectors C s ρ (wt a) := fun i => funext fun c => by
    rw [h i, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hc : c = a
    · rw [hc]
    · rw [Pi.single_eq_of_ne hc, mul_zero, mul_zero]
  have h1 := congrFun (K_mulVec_of_mem_weightVectors hmem γ) b
  rw [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h1
  refine h1.trans ?_
  by_cases hb : b = a
  · subst hb
    rw [Pi.single_eq_same, mul_one, Matrix.diagonal_apply_eq]
  · rw [Pi.single_eq_of_ne hb, mul_zero, Matrix.diagonal_apply_ne _ hb]

end Basis

section Irreducible

variable {C s} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} {μ : I → ℤ}

/-- The irreducible module of highest weight `μ` is spanned by the vectors whose weights differ
from `μ` by an element of the root lattice. -/
theorem span_isWeightVector_sub_toWeight (hρ : IsHighestWeightSum C s ρ fun _ => μ) (a : ι) :
    Submodule.span K {x | ∃ β, IsWeightVector C s ρ (μ - C.toWeight β) x} = ⊤ := by
  have hgen : ∀ (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)),
      (∀ β x, IsWeightVector C s ρ (μ - C.toWeight β) x →
        ∃ γ, IsWeightVector C s ρ (μ - C.toWeight γ) ((ρ u).mulVec x)) →
      ∀ x ∈ Submodule.span K {x | ∃ β, IsWeightVector C s ρ (μ - C.toWeight β) x},
        (ρ u).mulVec x ∈ Submodule.span K {x | ∃ β, IsWeightVector C s ρ (μ - C.toWeight β) x} := by
    intro u hu x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, hβ⟩ := hx
      exact Submodule.subset_span (hu β x hβ)
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx
  have hinv : ∀ (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)),
      ∀ x ∈ Submodule.span K {x | ∃ β, IsWeightVector C s ρ (μ - C.toWeight β) x},
        (ρ u).mulVec x ∈ Submodule.span K {x | ∃ β, IsWeightVector C s ρ (μ - C.toWeight β) x} := by
    intro u
    induction u using Uq.induction_on with
    | algebraMap r =>
      intro x hx
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Submodule.smul_mem _ r hx
    | E i =>
      refine hgen _ fun β x hx => ⟨β - Pi.single i 1, ?_⟩
      have h := E_mulVec_mem_weightVectors (ρ := ρ) hx i
      rwa [sub_add, ← C.toWeight_single, ← C.toWeight_sub] at h
    | F i =>
      refine hgen _ fun β x hx => ⟨β + Pi.single i 1, ?_⟩
      have h := F_mulVec_mem_weightVectors (ρ := ρ) hx i
      rwa [sub_sub, ← C.toWeight_single, ← C.toWeight_add] at h
    | K γ =>
      refine hgen _ fun β x hx => ⟨β, ?_⟩
      rw [K_mulVec_of_mem_weightVectors (ρ := ρ) hx γ]
      exact (weightVectors C s ρ _).smul_mem _ hx
    | add u v hu hv =>
      intro x hx
      rw [map_add, Matrix.add_mulVec]
      exact Submodule.add_mem _ (hu x hx) (hv x hx)
    | mul u v hu hv =>
      intro x hx
      rw [map_mul, ← Matrix.mulVec_mulVec]
      exact hu _ (hv x hx)
  obtain ⟨⟨z, hz, -, hzw, -⟩, hirr⟩ := hρ.2 a
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨u, rfl⟩ := hirr z hz (fun b hb => absurd rfl hb) t fun b hb => absurd rfl hb
  exact hinv u z (Submodule.subset_span ⟨0, by rwa [C.toWeight_zero, sub_zero]⟩)

end Irreducible

/-- The irreducible module of a dominant highest weight `μ`, in matrix form in a basis of vectors
whose weights differ from `μ` by elements of the root lattice. -/
theorem exists_isHighestWeightSum_const_isWeightBasis (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {μ : I → ℤ} (hμ : C.IsDominant μ) :
    ∃ (N : ℕ)
      (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
      (β : Fin N → I → ℤ), 0 < N ∧ IsHighestWeightSum C s ρ (fun _ => μ) ∧
        IsWeightBasis C s ρ fun a => μ - C.toWeight (β a) := by
  classical
  obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const C s hC hq hμ
  have hspan := span_isWeightVector_sub_toWeight hρ ⟨0, hN⟩
  let b₀ := Module.Basis.ofSpan hspan.ge
  have hb₀ : ∀ j, ∃ β, IsWeightVector C s ρ (μ - C.toWeight β) (b₀ j) := fun j =>
    Module.Basis.ofSpan_subset hspan.ge ⟨j, rfl⟩
  have : Fintype _ := FiniteDimensional.fintypeBasisIndex b₀
  let b := b₀.reindex (Fintype.equivFin _)
  have hb : ∀ j, ∃ β, IsWeightVector C s ρ (μ - C.toWeight β) (b j) := fun j => by
    rw [Module.Basis.reindex_apply]
    exact hb₀ _
  choose β hβ using hb
  let ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix _ _ K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      ((Matrix.toLinAlgEquiv' : _ ≃ₐ[K] _).toAlgHom.comp ρ)
  have hρ' : ∀ u x, (ρ' u).mulVec (b.equivFun x) = b.equivFun ((ρ u).mulVec x) := fun u x =>
    LinearMap.toMatrix_mulVec_repr b b _ x
  have hsymm : ∀ y, b.equivFun (b.equivFun.symm y) = y := b.equivFun.apply_symm_apply
  refine ⟨_, ρ', β, ?_, ⟨fun u a c h => absurd rfl h, fun a => ?_⟩, fun i => ?_⟩
  · rwa [← Module.finrank_eq_card_basis b₀, Module.finrank_fin_fun]
  · obtain ⟨⟨z, hz, -, hzw, hzs⟩, hirr⟩ := hρ.2 ⟨0, hN⟩
    refine ⟨⟨b.equivFun z, fun h => hz (b.equivFun.map_eq_zero_iff.1 h), fun c hc => absurd rfl hc,
      fun i => ?_, fun i => ?_⟩, fun y hy _ t _ => ?_⟩
    · rw [hρ', hzw i, map_smul]
    · rw [hρ', hzs i, map_zero]
    · obtain ⟨u, hu⟩ := hirr (b.equivFun.symm y) (fun h => hy (b.equivFun.symm.map_eq_zero_iff.1 h))
        (fun c hc => absurd rfl hc) (b.equivFun.symm t) fun c hc => absurd rfl hc
      exact ⟨u, by rw [← hsymm y, hρ', hu, hsymm]⟩
  · ext a c
    have h := congrFun (hρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))
      (b c)) a
    have hc : b.equivFun (b c) = Pi.single c 1 := funext fun j => by
      rw [b.equivFun_self, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [hβ c i, map_smul, hc, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at h
    rw [Matrix.diagonal_apply]
    refine h.trans ?_
    by_cases hac : a = c
    · subst hac
      rw [if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg hac, if_neg hac, mul_zero]

/-- For every family of dominant weights there is a sum of highest weight modules in which every
weight of the family occurs as a colour, written in a basis of weight vectors: the basis vector `a`,
of colour `col a`, has the weight `col a - β a` for an element `β a` of the root lattice. -/
theorem exists_isHighestWeightSum_isWeightBasis (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {m : ℕ} (wt : Fin m → I → ℤ)
    (hwt : ∀ c, C.IsDominant (wt c)) :
    ∃ (N : ℕ)
      (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
      (col β : Fin N → I → ℤ), IsHighestWeightSum C s ρ col ∧ (∀ c, ∃ a, col a = wt c) ∧
        IsWeightBasis C s ρ fun a => col a - C.toWeight (β a) := by
  classical
  have hdom : ∀ μ : Finset.univ.image wt, C.IsDominant μ.1 := fun μ => by
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 μ.2
    exact hc ▸ hwt c
  choose n ρ β hn hρ hK using
    fun μ : Finset.univ.image wt => exists_isHighestWeightSum_const_isWeightBasis C s hC hq (hdom μ)
  let e : (Σ μ : Finset.univ.image wt, Fin (n μ)) ≃
    Fin (Fintype.card (Σ μ : Finset.univ.image wt, Fin (n μ))) := Fintype.equivFin _
  refine ⟨_, (Matrix.reindexAlgEquiv K K e : _ →ₐ[K] _).comp (blockSum ρ),
    (fun a : Σ μ : Finset.univ.image wt, Fin (n μ) => (a.1 : I → ℤ)) ∘ e.symm,
    (fun a : Σ μ : Finset.univ.image wt, Fin (n μ) => β a.1 a.2) ∘ e.symm,
    (isHighestWeightSum_blockSum C s ρ Subtype.val_injective hρ).reindex e, fun c => ?_,
    fun i => ?_⟩
  · exact ⟨e ⟨⟨wt c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩, ⟨0, hn _⟩⟩, by simp⟩
  · show Matrix.reindex e e (blockSum ρ _) = _
    rw [blockSum_apply, funext fun μ => hK μ i]
    rw [Matrix.blockDiagonal'_diagonal, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    rfl

end QuantumInvariant
