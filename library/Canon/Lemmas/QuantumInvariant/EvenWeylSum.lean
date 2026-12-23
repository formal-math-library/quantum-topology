/-
The sum of the simple modules of quantum sl₂ of odd dimension.
-/
import Canon.Lemmas.Matrix.BlockDiagonalAlgHom
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.Sl2AdjointHopf

/-!
# The sum of the simple modules of odd dimension of quantum `sl₂`

* `QuantumInvariant.isHighestWeightSum_blockDiagonal`: a block diagonal sum of irreducible highest
  weight modules of different highest weights is a sum of highest weight modules.
* `QuantumInvariant.evenWeylSum`: the sum `V_0 ⊕ V_2 ⊕ … ⊕ V_(2 m - 2)` of quantum `sl₂`, with
  its colours `QuantumInvariant.evenWeylColour`.
* `QuantumInvariant.isHighestWeightSum_evenWeylSum`: it is a sum of highest weight modules.
-/

namespace QuantumInvariant

open IsLinkValue

open QuantumGroup CartanDatum

section Sigma

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {o : Type*} [Fintype o] [DecidableEq o] {β : o → Type*} [∀ j, Fintype (β j)]
  [∀ j, DecidableEq (β j)]

/-- A block diagonal sum of irreducible highest weight modules of different highest weights is a
sum of highest weight modules, coloured by the weight of the block. -/
theorem isHighestWeightSum_blockDiagonal
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Σ j, β j) (Σ j, β j) K)
    (ρs : ∀ j, Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (β j) (β j) K)
    (hρ : ∀ u, ρ u = Matrix.blockDiagonal' fun j => ρs j u) {wt : o → I → ℤ}
    (hwt : Function.Injective wt)
    (h : ∀ j, IsLinkValue.IsHighestWeightSum C s (ρs j) fun _ => wt j) :
    IsLinkValue.IsHighestWeightSum C s ρ fun a => wt a.1 := by
  have hblock : ∀ u, ρ u ∈ blockSubring fun a : Σ j, β j => wt a.1 := fun u a b hab => by
    obtain ⟨j, x⟩ := a
    obtain ⟨j', y⟩ := b
    rw [hρ]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ fun h => hab (congrArg wt h)
  refine ⟨fun u a b hab => hblock u a b hab, fun ⟨j, i⟩ => ?_⟩
  set e : β j → Σ j, β j := Sigma.mk j
  have he : Function.Injective e := sigma_mk_injective
  have hrange : ∀ a : Σ j, β j, a ∈ Set.range e ↔ wt a.1 = wt j := fun a => by
    refine ⟨?_, fun ha => ?_⟩
    · rintro ⟨b, rfl⟩
      rfl
    · obtain ⟨j', b⟩ := a
      obtain rfl := hwt ha
      exact ⟨b, rfl⟩
  have hres : ∀ u, ρs j u = (ρ u).submatrix e e := fun u => by
    ext a b
    rw [Matrix.submatrix_apply, hρ, Matrix.blockDiagonal'_apply_eq]
  have hsupp : ∀ x : β j → K, ∀ a : Σ j, β j, wt a.1 ≠ wt j → Function.extend e x 0 a = 0 :=
    fun x a ha => Function.extend_apply' _ _ _ fun h => ha ((hrange a).1 h)
  obtain ⟨⟨z, hz0, -, hzwt, hzsing⟩, hcyc⟩ := (h j).2 i
  refine ⟨⟨Function.extend e z 0, fun h0 => hz0 (extend_zero_injective he
      (h0.trans (extend_zero_zero e).symm)), hsupp z,
    (isWeightVector_extend_iff C s ρ (ρs j) he hrange hblock hres _ z).2 hzwt,
    (isSingular_extend_iff C s ρ (ρs j) he hrange hblock hres z).2 hzsing⟩,
    fun y hy0 hyc t htc => ?_⟩
  have hext : ∀ x : (Σ j, β j) → K, (∀ a, wt a.1 ≠ wt j → x a = 0) →
      x = Function.extend e (x ∘ e) 0 := fun x hx => by
    funext a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      rw [he.extend_apply, Function.comp_apply]
    · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply, hx a fun h => ha ((hrange a).2 h)]
  obtain ⟨u, hu⟩ := hcyc (y ∘ e)
    (fun h0 => hy0 (by rw [hext y hyc, h0, extend_zero_zero]))
    (fun _ hb => absurd rfl hb) (t ∘ e) fun _ hb => absurd rfl hb
  refine ⟨u, ?_⟩
  rw [hext y hyc, mulVec_extend he hrange (hblock u), ← hres, hu, ← hext t htc]

end Sigma

variable {K : Type*} [Field K] (s : Kˣ) (hs4 : (s : K) ^ 4 ≠ 1) (m : ℕ)

/-- The sum `V_0 ⊕ V_2 ⊕ … ⊕ V_(2 m - 2)` of the modules of odd dimension of quantum `sl₂`, as
block diagonal matrices. -/
noncomputable def evenWeylSum :
    Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
      Matrix (Σ j : Fin m, Fin (2 * (j : ℕ) + 1)) (Σ j : Fin m, Fin (2 * (j : ℕ) + 1)) K :=
  Matrix.blockDiagonalAlgHom fun j : Fin m => weylRep s (2 * (j : ℕ)) hs4

/-- The action on the sum of the modules of odd dimension is block diagonal. -/
theorem evenWeylSum_apply (u : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))) :
    evenWeylSum s hs4 m u = Matrix.blockDiagonal' fun j : Fin m => weylRep s (2 * (j : ℕ)) hs4 u :=
  rfl

/-- The colours of the basis of `V_0 ⊕ V_2 ⊕ … ⊕ V_(2 m - 2)`: the highest weights `2 j`. -/
def evenWeylColour (a : Σ j : Fin m, Fin (2 * (j : ℕ) + 1)) : Fin 1 → ℤ :=
  fun _ => 2 * ((a.1 : ℕ) : ℤ)

/-- The group-likes act diagonally on the sum of the modules of odd dimension. -/
theorem evenWeylSum_K (μ : Fin 1 →₀ ℤ) :
    evenWeylSum s hs4 m (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
      Matrix.diagonal fun a : Σ j : Fin m, Fin (2 * (j : ℕ) + 1) =>
        ((s ^ (2 * (((2 * (a.1 : ℕ) : ℕ) : ℤ) - 2 * ((a.2 : ℕ) : ℤ)) * μ 0) : Kˣ) : K) := by
  rw [evenWeylSum_apply]
  simp only [weylRep_K, Matrix.blockDiagonal'_diagonal, ← mul_assoc]

/-- For a parameter that is not a root of unity, the sum of the modules of odd dimension is a sum
of highest weight modules. -/
theorem isHighestWeightSum_evenWeylSum (hs : ¬ IsOfFinOrder s) :
    IsLinkValue.IsHighestWeightSum (typeA 1) s (evenWeylSum s hs4 m) (evenWeylColour m) := by
  have hwt : Function.Injective fun (j : Fin m) (_ : Fin 1) => 2 * ((j : ℕ) : ℤ) := fun a b h =>
    Fin.ext (by simpa using congrFun h 0)
  refine isHighestWeightSum_blockDiagonal (typeA 1) s _ _ (evenWeylSum_apply s hs4 m) hwt
    fun j => ?_
  have h := isHighestWeightSum_weylRep s hs4 hs (2 * (j : ℕ))
  push_cast at h
  exact h

end QuantumInvariant
