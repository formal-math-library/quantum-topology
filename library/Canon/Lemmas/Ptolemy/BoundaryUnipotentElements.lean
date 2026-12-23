/-
Boundary-unipotence read on single elements.
-/
import Canon.Lemmas.LinearAlgebra.UnipotentBasis
import Canon.Lemmas.Ptolemy.SymPowerUnipotentMatrix
import Canon.Ptolemy.BoundaryUnipotent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Boundary-unipotent representations and unipotent matrices

A subgroup of `SL(n, ℂ)` that consists of unipotent matrices lies in a conjugate of the group `N`
of upper unitriangular matrices, by Kolchin's theorem. So a representation is unipotent on a subset
exactly when it maps each element of each peripheral subgroup to a unipotent matrix.

## Main results

* `Ptolemy.exists_forall_conj_mem_unipotentSubgroup`
* `FundamentalGroup.isUnipotentOn_iff_isNilpotent`
-/

noncomputable section

open Matrix Module

/-- A subgroup of `SL(n, ℂ)` that consists of unipotent matrices lies in a conjugate of `N`. -/
theorem Ptolemy.exists_forall_conj_mem_unipotentSubgroup {n : ℕ}
    (H : Subgroup (SpecialLinearGroup (Fin n) ℂ))
    (hH : ∀ g ∈ H, IsNilpotent ((g : Matrix (Fin n) (Fin n) ℂ) - 1)) :
    ∃ P : SpecialLinearGroup (Fin n) ℂ, ∀ g ∈ H, P⁻¹ * g * P ∈ unipotentSubgroup n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, fun g _ => mem_unipotentSubgroup_of_entries (fun i => i.elim0) fun i => i.elim0⟩
  let φ : SpecialLinearGroup (Fin n) ℂ →* Module.End ℂ (Fin n → ℂ) :=
    { toFun := fun g => toLinAlgEquiv' (g : Matrix (Fin n) (Fin n) ℂ)
      map_one' := map_one _
      map_mul' := fun g h => map_mul toLinAlgEquiv' g.1 h.1 }
  obtain ⟨b, hb⟩ := Module.End.exists_basis_of_forall_isNilpotent (Module.finrank_fin_fun ℂ)
    (H.toSubmonoid.map φ) <| by
      rintro _ ⟨g, hg, rfl⟩
      have := (hH g hg).map (toLinAlgEquiv' : _ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ))
      rwa [map_sub, map_one] at this
  let Q : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix b
  have hQ : Q.det ≠ 0 := by
    rw [← Basis.det_apply]
    exact ((Pi.basisFun ℂ (Fin n)).isUnit_det b).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq Q.det⁻¹ hn
  let P : SpecialLinearGroup (Fin n) ℂ :=
    ⟨c • Q, by rw [det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hQ]⟩
  refine ⟨P, fun g hg => ?_⟩
  -- the matrix of `g` in the basis
  have hU : (g : Matrix (Fin n) (Fin n) ℂ) * Q = Q * of fun i j => b.repr (φ g (b j)) i := by
    ext i j
    refine (congrFun (b.sum_repr (φ g (b j))) i).symm.trans ?_
    rw [Finset.sum_apply, mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hP : ((P⁻¹ * g * P : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      of fun i j => b.repr (φ g (b j)) i := by
    have h : (g : Matrix (Fin n) (Fin n) ℂ) * P = P * of fun i j => b.repr (φ g (b j)) i := by
      rw [show (P : Matrix (Fin n) (Fin n) ℂ) = c • Q from rfl, Matrix.mul_smul, hU,
        Matrix.smul_mul]
    rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, h,
      ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have he := hb _ ⟨g, hg, rfl⟩
  refine mem_unipotentSubgroup_of_entries (fun i j hij => ?_) fun i => ?_
  · exact (congrFun₂ hP i j).trans ((he i j hij.le).trans (if_neg hij.ne'))
  · exact (congrFun₂ hP i i).trans ((he i i le_rfl).trans (if_pos rfl))

namespace FundamentalGroup

/-- **Boundary-unipotence of single elements.** A representation is unipotent on a subset exactly
when it maps the elements of the peripheral subgroups to unipotent matrices. -/
theorem isUnipotentOn_iff_isNilpotent {X : Type*} [TopologicalSpace X] {A : Set X} {x : X} {n : ℕ}
    (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ) :
    IsUnipotentOn A ρ ↔ ∀ (a : A) (γ : Path (a : X) x), ∀ z ∈ peripheralSubgroupB A a γ,
      IsNilpotent ((ρ z : Matrix (Fin n) (Fin n) ℂ) - 1) := by
  constructor
  · intro h a γ z hz
    obtain ⟨P, hP⟩ := h a γ
    exact Ptolemy.isNilpotent_sub_one_of_conj_mem (hP z hz)
  · intro h a γ
    obtain ⟨P, hP⟩ := Ptolemy.exists_forall_conj_mem_unipotentSubgroup
      ((peripheralSubgroupB A a γ).map ρ) (by rintro _ ⟨z, hz, rfl⟩; exact h a γ z hz)
    exact ⟨P, fun z hz => hP _ ⟨z, hz, rfl⟩⟩

end FundamentalGroup

end
