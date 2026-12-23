import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightObjects

/-!
# Representations with independent coefficients

A representation with linearly independent matrix coefficients is irreducible.  If a weight of an
irreducible representation lies above all others, then it is the highest weight.

## Main results

* `FDComod.simple_of_linearIndependent`: independent coefficients.
* `MainEquivalence.isHighestWeight_of_forall_sub_mem`: the highest weight.
-/

noncomputable section

open CategoryTheory HopfAlgebra
open scoped TensorProduct

universe u

namespace FDComod

variable {k A σ : Type*} [Field k] [Fintype σ]

/-- **A representation with linearly independent coefficients is irreducible.** -/
theorem simple_of_linearIndependent [AddCommGroup A] [Module k A] [Coalgebra k A] [Nonempty σ]
    {J : FDComod k A} (b : Module.Basis σ k J) {w : σ → σ → A}
    (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
    (hw : LinearIndependent k fun x : σ × σ => w x.1 x.2) : Simple J := by
  classical
  have : Nontrivial J := b.repr.toEquiv.nontrivial
  refine simple_of_forall_act_stable J fun W hW => or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨x, hx, hx0⟩ := W.ne_bot_iff.1 h0
  obtain ⟨p, hp⟩ : ∃ p, b.repr x p ≠ 0 := by
    by_contra! h
    exact hx0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hw)
  have hg' (q p) : g (w q p) = Finsupp.single (q, p) 1 := by
    simpa using LinearMap.congr_fun hg (Finsupp.single (q, p) 1)
  refine eq_top_iff.2 (b.span_eq ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨q, rfl⟩
  let φ : A →ₗ[k] k := Finsupp.lapply (q, p) ∘ₗ g
  have hφ (q' p') : φ (w q' p') = if q = q' ∧ p = p' then 1 else 0 := by
    simp [φ, hg', Finsupp.single_apply, eq_comm]
  have h (p') : act φ J (b p') = if p = p' then b q else 0 := by
    simp [act_apply, hb, hφ, ite_and]
  have h' := hW φ x hx
  rw [← b.sum_repr x, map_sum] at h'
  simpa [h, W.smul_mem_iff hp] using h'

/-- The weights of a representation with a basis of weight vectors. -/
theorem exists_weight_eq [CommRing A] [HopfAlgebra k A] {X : Type*} [AddCommGroup X]
    {φ : A →ₐc[k] AddMonoidAlgebra k X} {J : FDComod k A} (b : Module.Basis σ k J) {ν : σ → X}
    (hb : ∀ p, b p ∈ weightSpace φ J (ν p)) {χ : X} (hχ : weightSpace φ J χ ≠ ⊥) :
    ∃ p, ν p = χ := by
  classical
  by_contra! h
  refine hχ (eq_bot_iff.2 fun x hx => ?_)
  have hx' := act_weightFunctional_eq φ J hx χ
  rw [if_pos rfl, ← b.sum_repr x, map_sum] at hx'
  simp_rw [map_smul, act_weightFunctional_eq φ J (hb _), if_neg (h _), smul_zero,
    Finset.sum_const_zero, b.sum_repr] at hx'
  exact (Submodule.mem_bot k).2 hx'.symm

end FDComod

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}

/-- **A weight of an irreducible representation that lies above all others** is the highest one. -/
theorem isHighestWeight_of_forall_sub_mem (hH : IsReductive k H) {V : FDComod.{u, u} k H}
    [Simple V] {μ : X} (hμ : FDComod.weightSpace P.torus V μ ≠ ⊥)
    (h : ∀ χ, FDComod.weightSpace P.torus V χ ≠ ⊥ →
      μ - χ ∈ AddSubmonoid.closure P.simpleRoots) : P.toBorelTorus.IsHighestWeight V μ := by
  obtain ⟨_, _, R, b, F, -, _, -, hb, -⟩ := exists_decomposition hH P
  obtain ⟨ν, hν, -⟩ := ((BorelTorus.representations_of_rootDecomposition F hH).2.1 V ‹_›).2.1
  obtain ⟨h₁, h₂, -⟩ := SatakeCategory.weightSpace_of_isHighestWeight hH hb hν
  have h₃ := h₂ μ hμ
  have h₄ := h ν h₁
  have hl : LinearIndependent ℤ fun i : b.support => R.root i := b.linearIndepOn_root
  rw [← neg_sub, ← hb.image_support] at h₄
  rw [Set.image_eq_range] at h₃ h₄
  rwa [← sub_eq_zero.1 (SatakeCategory.eq_zero_of_mem_closure_of_neg_mem hl h₃ h₄)]

end MainEquivalence

end
