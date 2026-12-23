/-
Monomial symmetric polynomials of Young diagrams and their coefficients.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Lemmas.Homfly.TorusKnot.AlternantVertex
import Canon.Lemmas.Young.DiagonalCount
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Monomial symmetric polynomials

The exponents of a monomial in `N` variables are the rows of one Young diagram in some order, and
the monomial occurs in the monomial symmetric polynomial of that diagram only.

## Main definitions

* `SymmetricFunction.monomialSymmetric R N ν`: the polynomial `m_ν` in `N` variables.

## Main results

* `SymmetricFunction.exists_rowLen_perm`: exponents are the rows of a diagram in some order.
* `SymmetricFunction.coeff_monomialSymmetric`: the coefficients.
* `SymmetricFunction.coeff_powerSumVariables_of_perm`,
  `SymmetricFunction.coeff_powerSumVariables_of_le`: the coefficients of a symmetric function in
  finitely many variables depend neither on the order of the exponents nor on the number of
  variables.
-/

noncomputable section

open MvPolynomial YoungDiagram
open Homfly.TorusKnot (powerSumVariables)

namespace SymmetricFunction

variable {σ R : Type*} [CommSemiring R]

/-- The coefficients of a monomial symmetric polynomial. -/
theorem coeff_msymm [Fintype σ] [DecidableEq σ] {k : ℕ} (p : k.Partition) (β : σ →₀ ℕ) :
    coeff β (msymm σ R p) = if β.support.val.map β = p.parts then 1 else 0 := by
  have hm : ∀ s : Multiset σ, (s.map (X : σ → MvPolynomial σ R)).prod =
      monomial (Multiset.toFinsupp s) 1 := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
        Multiset.toFinsupp_singleton, X, monomial_mul, one_mul]
  have hp : ∀ s : Sym σ k, Multiset.toFinsupp s.1 = β →
      (Nat.Partition.ofSym s).parts = β.support.val.map β := fun s hs => by
    subst hs
    rfl
  rw [msymm, coeff_sum]
  simp only [hm, coeff_monomial]
  split_ifs with h
  · have hc : Multiset.card (Finsupp.toMultiset β) = k := by
      rw [Finsupp.card_toMultiset, ← p.parts_sum, ← h]
      rfl
    have hs : Multiset.toFinsupp (⟨Finsupp.toMultiset β, hc⟩ : Sym σ k).1 = β := by simp
    rw [Finset.sum_eq_single ⟨⟨Finsupp.toMultiset β, hc⟩,
      Nat.Partition.ext ((hp _ hs).trans h)⟩]
    · exact if_pos hs
    · rintro ⟨⟨s, hs'⟩, hs''⟩ - hne
      refine if_neg fun e => hne (Subtype.ext (Subtype.ext ?_))
      simp only [← e, Multiset.toFinsupp_toMultiset]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun s _ => if_neg fun e => h ?_
    rw [← hp s.1 e, s.2]

/-- A finite sequence of natural numbers is the sequence of the rows of a diagram in some order. -/
theorem exists_rowLen_perm {N : ℕ} (β : Fin N → ℕ) :
    ∃ (κ : YoungDiagram) (τ : Equiv.Perm (Fin N)), κ.colLen 0 ≤ N ∧ ∀ j, β j = κ.rowLen (τ j) := by
  set ρ := Tuple.sort (OrderDual.toDual ∘ β)
  have hanti : Antitone (β ∘ ρ) := fun i j h => Tuple.monotone_sort (OrderDual.toDual ∘ β) h
  set f : ℕ → ℕ := fun i => if h : i < N then β (ρ ⟨i, h⟩) else 0 with hf
  have hfa : Antitone f := fun i j h => by
    simp only [hf]
    split_ifs with h1 h2
    · exact hanti (show (⟨i, h2⟩ : Fin N) ≤ ⟨j, h1⟩ from h)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  refine ⟨ofRows N f hfa, ρ.symm, ?_, fun j => ?_⟩
  · by_contra! h
    have := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)
    rw [rowLen_ofRows, if_neg (lt_irrefl N)] at this
    exact absurd this (Nat.not_lt_zero _)
  · rw [rowLen_ofRows, if_pos (ρ.symm j).2]
    simp [hf]

/-- The rows of a diagram are the values other than `0` of the sequence. -/
theorem map_support_eq_rowLens {N : ℕ} {β : Fin N →₀ ℕ} {κ : YoungDiagram}
    {τ : Equiv.Perm (Fin N)} (hκ : κ.colLen 0 ≤ N) (h : ∀ j, β j = κ.rowLen (τ j)) :
    β.support.val.map β = (κ.rowLens : Multiset ℕ) := by
  have h1 : β.support.val.map β = ((Finset.univ : Finset (Fin N)).val.map β).filter (· ≠ 0) := by
    rw [Multiset.filter_map]
    congr 1
    rw [← Finset.filter_val]
    congr 1
    ext j
    simp
  have h2 : (Finset.univ : Finset (Fin N)).val.map β = (Finset.range N).val.map κ.rowLen := by
    have h3 : (β : Fin N → ℕ) = (κ.rowLen ∘ (Fin.valEmbedding : Fin N ↪ ℕ)) ∘ τ := funext h
    rw [h3, ← Multiset.map_map, Multiset.map_univ_val_equiv, ← Multiset.map_map,
      ← Finset.map_val, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  have h4 : (Finset.range N).filter (fun j => κ.rowLen j ≠ 0) = Finset.range (κ.colLen 0) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, ← Nat.pos_iff_ne_zero,
      ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
    exact ⟨And.right, fun hj => ⟨hj.trans_le hκ, hj⟩⟩
  rw [h1, h2, Multiset.filter_map]
  change Multiset.map κ.rowLen ((Finset.range N).val.filter fun j => κ.rowLen j ≠ 0) = _
  rw [← Finset.filter_val, h4]
  rfl

variable (R) in
/-- The monomial symmetric polynomial of a diagram in `N` variables: the sum of the different
monomials whose exponents other than `0` are the rows of the diagram in some order. -/
def monomialSymmetric (N : ℕ) (ν : YoungDiagram) : MvPolynomial (Fin N) R :=
  msymm (Fin N) R (toPartition ⟨ν, rfl⟩)

/-- The coefficients of the monomial symmetric polynomial of a diagram. -/
theorem coeff_monomialSymmetric {N : ℕ} {β : Fin N →₀ ℕ} {κ ν : YoungDiagram}
    [Decidable (κ = ν)] {τ : Equiv.Perm (Fin N)} (hκ : κ.colLen 0 ≤ N)
    (h : ∀ j, β j = κ.rowLen (τ j)) :
    coeff β (monomialSymmetric R N ν) = if κ = ν then 1 else 0 := by
  rw [monomialSymmetric, coeff_msymm, map_support_eq_rowLens hκ h]
  refine if_congr ⟨fun e => ?_, fun e => by rw [e]; rfl⟩ rfl rfl
  exact equivListRowLens.injective (Subtype.ext
    ((Multiset.coe_eq_coe.1 e).eq_of_sortedGE κ.rowLens_sorted ν.rowLens_sorted))

/-- The coefficients of a combination of monomial symmetric polynomials. -/
theorem coeff_monomialSymmetric_add [DecidableEq YoungDiagram] {N : ℕ} {β : Fin N →₀ ℕ}
    {κ : YoungDiagram} {τ : Equiv.Perm (Fin N)} (hκ : κ.colLen 0 ≤ N)
    (hτ : ∀ j, β j = κ.rowLen (τ j)) (μ : YoungDiagram) (d : YoungDiagram →₀ R) :
    coeff β (monomialSymmetric R N μ + d.sum fun ν c => c • monomialSymmetric R N ν) =
      (if κ = μ then 1 else 0) + d κ := by
  have h : ∀ ν, coeff β (monomialSymmetric R N ν) = if κ = ν then 1 else 0 :=
    fun ν => coeff_monomialSymmetric hκ hτ
  rw [coeff_add, h, Finsupp.sum, coeff_sum]
  simp only [coeff_smul, h, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  congr 1
  split_ifs with hk
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hk).symm

/-- The first `N` rows of a diagram as an exponent. -/
def firstRows (N : ℕ) (κ : YoungDiagram) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => κ.rowLen j

variable {L : Type*} [CommRing L]

/-- The image in `N` variables is symmetric. -/
theorem coeff_powerSumVariables_of_perm {N : ℕ} (F : MvPolynomial ℕ L) {β : Fin N →₀ ℕ}
    {κ : YoungDiagram} {τ : Equiv.Perm (Fin N)} (h : ∀ j, β j = κ.rowLen (τ j)) :
    coeff β (powerSumVariables L N F) = coeff (firstRows N κ) (powerSumVariables L N F) := by
  have hs : rename τ (powerSumVariables L N F) = powerSumVariables L N F := by
    refine AlgHom.congr_fun (φ₁ := (rename τ).comp (powerSumVariables L N))
      (algHom_ext fun m => ?_) F
    rw [AlgHom.comp_apply, powerSumVariables, aeval_X]
    exact rename_psum _ _ _ τ
  have hβ : β.mapDomain τ = firstRows N κ := by
    ext j
    obtain ⟨i, rfl⟩ := τ.surjective j
    rw [Finsupp.mapDomain_apply τ.injective, h i]
    rfl
  conv_rhs => rw [← hs, ← hβ, coeff_rename_mapDomain _ τ.injective]

/-- The coefficients do not depend on the number of variables. -/
theorem coeff_powerSumVariables_of_le {N M : ℕ} (h : N ≤ M) (F : MvPolynomial ℕ L)
    {κ : YoungDiagram} (hκ : κ.colLen 0 ≤ N) :
    coeff (firstRows M κ) (powerSumVariables L M F) =
      coeff (firstRows N κ) (powerSumVariables L N F) := by
  have hs : (killCompl (Fin.castLE_injective h)).comp (powerSumVariables L M) =
      powerSumVariables L N := by
    refine algHom_ext fun m => ?_
    rw [AlgHom.comp_apply, powerSumVariables, powerSumVariables, aeval_X, aeval_X, map_sum]
    symm
    refine Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (by simp)
      (fun i _ hi => ?_) fun i _ => ?_
    · have hi' : i ∉ Set.range (Fin.castLE h) := by simpa using hi
      rw [map_pow, killCompl, aeval_X, dif_neg hi', zero_pow m.succ_ne_zero]
    · rw [map_pow, ← rename_X (Fin.castLE h) i, killCompl_rename_app]
  have hβ : (firstRows N κ).mapDomain (Fin.castLE h) = firstRows M κ := by
    ext j
    by_cases hj : j ∈ Set.range (Fin.castLE h)
    · obtain ⟨i, rfl⟩ := hj
      rw [Finsupp.mapDomain_apply (Fin.castLE_injective h)]
      rfl
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hj]
      refine (YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (hκ.trans ?_)).symm
      by_contra! hlt
      exact hj ⟨⟨j, hlt⟩, Fin.ext rfl⟩
  rw [← hs, AlgHom.comp_apply, coeff_killCompl, hβ]

end SymmetricFunction

end
