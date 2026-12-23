/-
Rank zero: the quantum invariants of the Cartan datum on the empty index set.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Rank zero

For the Cartan datum on the empty index set the quantum group is the field of scalars: there
are no `E_i` and `F_i`, and the root lattice is zero, so the only `K_μ` is `K_0 = 1`.  There is
one weight, a sum of highest weight modules has dimension at most one, the braiding along the
empty word is the identity, and every state sum of a closed braid has one state.

## Main results

* `QuantumGroup.Uq.exists_eq_algebraMap_of_isEmpty`: every element is a scalar.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.le_one_of_isEmpty`: a sum of highest weight
  modules has dimension at most one.
* `QuantumInvariant.braidValue_of_isEmpty`: the state sum of a closed braid is `1`.

The zero Lie algebra is not simple, and these facts show what the conditions on a strong Kirby
colour would allow without simplicity: every invariant is `1`.
-/

open scoped TensorProduct

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace QuantumGroup

section RankZero

variable {I : Type*} [IsEmpty I] {Λ : Type*} [AddCommGroup Λ] [Subsingleton Λ]
  {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- In rank zero with a trivial lattice every element of the quantum group is a scalar. -/
theorem Uq.exists_eq_algebraMap_of_isEmpty (u : Uq k q R) :
    ∃ c : k, u = algebraMap k (Uq k q R) c := by
  refine Uq.induction_on (P := fun u => ∃ c : k, u = algebraMap k (Uq k q R) c) u
    (fun r => ⟨r, rfl⟩) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    (fun μ => ⟨1, ?_⟩) ?_ ?_
  · rw [Subsingleton.elim μ 0, Uq.K_zero, map_one]
  · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (map_add _ _ _).symm⟩
  · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, (map_mul _ _ _).symm⟩

end RankZero

section Module

variable {I : Type*} [Fintype I] [DecidableEq I] [IsEmpty I] (C : CartanDatum I)
  {K : Type*} [Field K] (s : Kˣ)

/-- In rank zero every element of the quantum group acts on a module by a scalar matrix. -/
theorem exists_eq_smul_one_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    ∃ c : K, ρ u = c • (1 : Matrix ι ι K) := by
  obtain ⟨c, rfl⟩ := Uq.exists_eq_algebraMap_of_isEmpty u
  exact ⟨c, by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩

/-- In rank zero `K_μ` acts by the identity. -/
theorem map_K_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (μ : I →₀ ℤ) :
    ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) = 1 := by
  rw [Subsingleton.elim μ 0, Uq.K_zero, map_one]

/-- In rank zero a sum of highest weight modules has dimension at most one: all weights are
equal, so there is one block, and it is irreducible under scalars. -/
theorem _root_.QuantumInvariant.IsLinkValue.IsHighestWeightSum.le_one_of_isEmpty {N : ℕ}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K}
    {col : Fin N → I → ℤ} (h : QuantumInvariant.IsLinkValue.IsHighestWeightSum C s ρ col) :
    N ≤ 1 := by
  by_contra hN
  have hN2 : 2 ≤ N := by omega
  let a0 : Fin N := ⟨0, by omega⟩
  let a1 : Fin N := ⟨1, by omega⟩
  have hy : (Pi.single a0 1 : Fin N → K) ≠ 0 := fun h0 => by
    have := congrFun h0 a0
    simp at this
  obtain ⟨u, hu⟩ := (h.2 a0).2 (Pi.single a0 1) hy
    (fun b hb => absurd (Subsingleton.elim _ _) hb) (Pi.single a1 1)
    (fun b hb => absurd (Subsingleton.elim _ _) hb)
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_isEmpty C s ρ u
  have h1 := congrFun hu a1
  rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  simp [a0, a1, Fin.ext_iff] at h1

/-- In rank zero every vector of a module has the one weight there is. -/
theorem weightVectors_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (μ : I → ℤ) :
    weightVectors C s ρ μ = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ i => isEmptyElim i

/-- In rank zero the projection onto the weight space is the identity. -/
theorem weightProj_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (μ : I → ℤ) :
    weightProj C s ρ μ = 1 := by
  have : IsEmpty {ν : I → ℤ // ν ≠ μ} := ⟨fun ν => ν.2 (Subsingleton.elim _ _)⟩
  have hc : IsCompl (weightVectors C s ρ μ)
      (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) := by
    rw [iSup_of_empty, weightVectors_of_isEmpty]
    exact isCompl_top_bot
  rw [weightProj, dif_pos hc]
  have hp : (weightVectors C s ρ μ).projection
      (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) hc = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    exact Submodule.projection_apply_of_mem_left hc
      (by rw [weightVectors_of_isEmpty]; exact Submodule.mem_top)
  rw [hp, LinearMap.toMatrix'_id]

/-- In rank zero the R-matrix along the empty word is the identity, so the braiding is the
exchange of the two factors. -/
theorem braiding_nil_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) :
    braiding C s ρ ρ [] = (1 : Matrix (ι × ι) (ι × ι) K).submatrix id Prod.swap := by
  rw [braiding_of_isLongestWord (CartanDatum.isLongestWord_nil_of_isEmpty C), rMatrixFormula]
  have hsum : (∑ᶠ x : (I → ℤ) × (I → ℤ),
      ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
        (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2)) = 1 := by
    have h0 : ∀ x y : I → ℤ, C.scaledWeightForm x y = 0 := fun x y => by
      simp [CartanDatum.scaledWeightForm, dotProduct]
    have : Unique ((I → ℤ) × (I → ℤ)) := Unique.mk' _
    rw [finsum_unique, weightProj_of_isEmpty, weightProj_of_isEmpty, h0, zpow_zero,
      Units.val_one, one_smul]
    rfl
  rw [hsum]
  simp only [List.length_nil, List.ofFn_zero, List.prod_nil, mul_one, map_one]

/-- In rank zero the braiding of a module of dimension one along the empty word is the
identity. -/
theorem braiding_nil_eq_one_of_isEmpty
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 1) (Fin 1) K) :
    braiding C s ρ ρ [] = 1 := by
  rw [braiding_nil_of_isEmpty]
  funext p q
  rw [Matrix.submatrix_apply, Matrix.one_apply, Matrix.one_apply, if_pos (Subsingleton.elim _ _),
    if_pos (Subsingleton.elim _ _)]

end Module

end QuantumGroup

namespace QuantumInvariant

section RankZero

variable {I : Type*} [Fintype I] [DecidableEq I] [IsEmpty I] (C : CartanDatum I)
  {K : Type*} [Field K] (s : Kˣ)

/-- On the one state of a space of dimension one, the operator of a letter with the identity
matrix is the identity. -/
theorem siteOp_one_of_subsingleton {n : ℕ} (i : Fin (n - 1)) :
    siteOp i (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) K) = 1 := by
  funext f g
  rw [siteOp, Matrix.of_apply, if_pos (fun j _ _ => Subsingleton.elim _ _), Matrix.one_apply,
    Matrix.one_apply, if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _)]

/-- On a space of dimension one, the operator of a braid word with the identity matrix is the
identity. -/
theorem wordOp_one_of_subsingleton {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    wordOp (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) K) w = 1 := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [wordOp, ih, inv_one, ite_self, siteOp_one_of_subsingleton, mul_one]

/-- On a space of dimension one, the tensor power of the identity matrix is the identity. -/
theorem powOp_one_of_subsingleton {n : ℕ} :
    (powOp (1 : Matrix (Fin 1) (Fin 1) K) : Matrix (Fin n → Fin 1) (Fin n → Fin 1) K) = 1 := by
  funext f g
  rw [powOp, Matrix.of_apply, Matrix.one_apply, if_pos (Subsingleton.elim _ _)]
  exact Finset.prod_eq_one fun j _ => by rw [Matrix.one_apply, if_pos (Subsingleton.elim _ _)]

/-- In rank zero, in a module of dimension one, the state sum of a closed braid whose colours
have the coefficient `1` is `1`: there is one state, and every operator is the identity. -/
theorem braidValue_of_isEmpty {n : ℕ}
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 1) (Fin 1) K)
    (col : Fin 1 → I → ℤ) (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) (hω : ∀ k μ, ω k μ = 1) :
    braidValue C s ρ col (braiding C s ρ ρ []) w ω = 1 := by
  rw [braidValue, braiding_nil_eq_one_of_isEmpty, map_K_of_isEmpty, wordOp_one_of_subsingleton,
    powOp_one_of_subsingleton, mul_one, Fintype.sum_unique, Matrix.one_apply_eq, mul_one]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> simp [hω]

end RankZero

end QuantumInvariant
