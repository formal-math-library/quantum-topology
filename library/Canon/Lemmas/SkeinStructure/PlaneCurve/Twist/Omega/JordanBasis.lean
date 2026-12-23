/-
Jordan bases of operators.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Types
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Jordan bases

On each generalised eigenspace an operator is a scalar plus a nilpotent, which has a basis of
strings, so every operator has a basis of strings along each of which it is an eigenvalue plus
the shift.  The product over the Jordan blocks is then the product over the strings.

## Main results

* `SkeinStructure.PlaneCurve.exists_jordanBasis`
* `SkeinStructure.PlaneCurve.blockProd_jordanBasis`
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **Jordan bases.** Every operator has a basis of strings on which it is an eigenvalue plus the
shift along the string. -/
theorem exists_jordanBasis [FiniteDimensional ℂ V] (a : End ℂ V) :
    ∃ (m : ℕ) (L : Fin m → ℕ) (c : Fin m → ℂ) (b : Basis (Σ i, Fin (L i)) ℂ V),
      (∀ i, 0 < L i) ∧ (∀ i, a.HasEigenvalue (c i)) ∧
        ∀ q : Σ i, Fin (L i), a (b q) = c q.1 • b q +
          (if h : (q.2 : ℕ) + 1 < L q.1 then b ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0) := by
  classical
  let Λ := (End.finite_hasEigenvalue a).toFinset
  let E : Λ → Submodule ℂ V := fun c => a.maxGenEigenspace c
  have hE : DirectSum.IsInternal E := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (a.independent_maxGenEigenspace.comp Subtype.val_injective) (top_unique ?_)
    rw [← a.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun c => ?_
    by_cases hc : a.HasEigenvalue c
    · exact le_iSup E ⟨c, (End.finite_hasEigenvalue a).mem_toFinset.2 hc⟩
    · have hbot : a.maxGenEigenspace c = ⊥ := by
        by_contra hne
        exact hc ((End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos).1 hne)
      rw [hbot]
      exact bot_le
  have hmap : ∀ c : ℂ, MapsTo (a - algebraMap ℂ (End ℂ V) c) (a.maxGenEigenspace c)
      (a.maxGenEigenspace c) := fun c =>
    a.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes a c) c
  choose m L b hL hb using fun c : Λ => exists_stringBasis
    ((a - algebraMap ℂ (End ℂ V) c).restrict (hmap c) : End ℂ (E c))
    (a.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap c)
  let e := (Fintype.equivFin (Σ c : Λ, Fin (m c))).symm
  let ρ : (Σ j, Fin (L (e j).1 (e j).2)) ≃ Σ c : Λ, Σ i, Fin (L c i) :=
    (e.sigmaCongrLeft (β := fun q => Fin (L q.1 q.2))).trans
      (Equiv.sigmaAssoc fun c i => Fin (L c i))
  refine ⟨_, fun j => L (e j).1 (e j).2, fun j => (e j).1.1, (hE.collectedBasis b).reindex ρ.symm,
    fun j => hL _ _, fun j => (End.finite_hasEigenvalue a).mem_toFinset.1 (e j).1.2,
    fun ⟨j, t⟩ => ?_⟩
  have key : ∀ (c : Λ) (q : Σ i, Fin (L c i)), a (b c q : V) = c.1 • (b c q : V) +
      ((if h : (q.2 : ℕ) + 1 < L c q.1 then b c ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0 : E c) : V) :=
    fun c q => by
      have h : (a - algebraMap ℂ (End ℂ V) c.1) (b c q : V) =
          ((if h : (q.2 : ℕ) + 1 < L c q.1 then b c ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0 : E c) : V) :=
        congrArg Subtype.val (hb c q)
      rw [← h, LinearMap.sub_apply, Module.algebraMap_end_apply, add_sub_cancel]
  simp only [Basis.reindex_apply, Equiv.symm_symm, DirectSum.IsInternal.collectedBasis_coe]
  rw [show ρ ⟨j, t⟩ = ⟨(e j).1, ⟨(e j).2, t⟩⟩ from rfl, key]
  split_ifs with h
  · rfl
  · simp

/-- The product over the Jordan blocks is the product over the strings of a Jordan basis. -/
theorem blockProd_jordanBasis {A : Type*} [CommMonoid A] (g : ℕ → A) {m : ℕ} {L : Fin m → ℕ}
    {c : Fin m → ℂ} {a : End ℂ V} (hL : ∀ i, 0 < L i) (b : Basis (Σ i, Fin (L i)) ℂ V)
    (hb : ∀ q : Σ i, Fin (L i), a (b q) = c q.1 • b q +
      (if h : (q.2 : ℕ) + 1 < L q.1 then b ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0)) :
    blockProd g a = ∏ i, g (L i) := by
  classical
  induction m generalizing V with
  | zero =>
    have : Subsingleton V := b.repr.toEquiv.subsingleton
    simp [blockProd_of_subsingleton]
  | succ m ih =>
    let b₁ := Pi.basisFun ℂ (Fin (L 0))
    let b₂ := Pi.basisFun ℂ (Σ j : Fin m, Fin (L j.succ))
    obtain ⟨S₁, hS₁⟩ : ∃ S : End ℂ (Fin (L 0) → ℂ), ∀ t : Fin (L 0),
        S (b₁ t) = if h : (t : ℕ) + 1 < L 0 then b₁ ⟨t + 1, h⟩ else 0 :=
      ⟨_, fun t => b₁.constr_basis ℂ _ t⟩
    obtain ⟨a₂, ha₂⟩ : ∃ S : End ℂ ((Σ j : Fin m, Fin (L j.succ)) → ℂ), ∀ q,
        S (b₂ q) = c q.1.succ • b₂ q +
          if h : (q.2 : ℕ) + 1 < L q.1.succ then b₂ ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0 :=
      ⟨_, fun q => b₂.constr_basis ℂ _ q⟩
    let a₁ : End ℂ (Fin (L 0) → ℂ) := S₁ + c 0 • 1
    let ρ : (Σ i, Fin (L i)) ≃ Fin (L 0) ⊕ Σ j : Fin m, Fin (L j.succ) :=
      { toFun := fun q => Fin.cases (motive := fun i => Fin (L i) → Fin (L 0) ⊕ Σ j : Fin m,
          Fin (L j.succ)) Sum.inl (fun j t => Sum.inr ⟨j, t⟩) q.1 q.2
        invFun := Sum.elim (fun t => ⟨0, t⟩) fun q => ⟨q.1.succ, q.2⟩
        left_inv := fun ⟨i, t⟩ => by cases i using Fin.cases <;> rfl
        right_inv := fun q => by rcases q with t | ⟨j, t⟩ <;> rfl }
    let eV := b.equiv (b₁.prod b₂) ρ
    have hcomm : ∀ v, eV (a v) = LinearMap.prodMap a₁ a₂ (eV v) := fun v => by
      refine LinearMap.congr_fun (b.ext (f₁ := eV.toLinearMap ∘ₗ a)
        (f₂ := LinearMap.prodMap a₁ a₂ ∘ₗ eV.toLinearMap) fun ⟨i, t⟩ => ?_) v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hb, map_add, map_smul]
      cases i using Fin.cases with
      | zero =>
        split_ifs with h <;>
          simp [eV, Basis.equiv_apply, ρ, a₁, hS₁, h, Basis.prod_apply, add_comm]
      | succ j =>
        split_ifs with h <;>
          simp [eV, Basis.equiv_apply, ρ, ha₂, h, Basis.prod_apply]
    rw [← blockProd_of_linearEquiv g eV hcomm, blockProd_prodMap,
      ih (fun j => hL j.succ) b₂ (c := fun j => c j.succ) ha₂, Fin.prod_univ_succ]
    congr 1
    rw [blockProd_add_scalar, blockProd_string g b₁ (hL 0) hS₁]

end SkeinStructure.PlaneCurve

end
