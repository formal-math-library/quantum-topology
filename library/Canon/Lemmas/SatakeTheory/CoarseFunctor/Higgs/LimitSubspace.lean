import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.TangentBracket
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.TangentSpan

/-!
# Limits of Lie subalgebras over the Laurent series

Let a linear form on the loops of a Lie algebra vanish on a Lie subalgebra `V` over the Laurent
series and on the loops with constant term zero.  The constant terms of `V` form a subspace of at
least the dimension of `V`, and the form vanishes on its brackets.

## Main results

* `SatakeTheory.CoarseFunctor.constantForm`: the form on the constant loops.
* `SatakeTheory.CoarseFunctor.exists_submodule_constantForm_lie`: the subspace of constant terms.
-/

noncomputable section

universe u

open CurveTorsor HopfAlgebra TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {F : Type u} [Field F]
  [Algebra k F]

section

variable {A : Type u} [CommRing A] [Algebra k A] {K : Type u} [Field K] [Algebra k K]
  {α : F →ₐ[k] A} {β : A →ₐ[k] K} {R : tangentSpace k H K →+ F}
  (hR : ∀ (c : F) v, R (β (α c) • v) = c * R v)

/-- The values of a linear form on loops at the constant loops. -/
def constantForm : PointDerivation F (F ⊗[k] H) →ₗ[F] F where
  toFun u := R (tangentBaseChange β (tangentBaseChange α (extensionTangent k H F u)))
  map_add' u v := by rw [map_add, tangentBaseChange_add, tangentBaseChange_add, map_add]
  map_smul' c u := by
    rw [map_smul, tangentBaseChange_smul, tangentBaseChange_smul, hR]
    rfl

/-- The value of the form at a constant loop. -/
theorem constantForm_extend (ξ : PointDerivation k H) :
    constantForm hR (extend F ξ) = R (extensionTangent k H K (extend K ξ)) := by
  refine congrArg R (Subtype.ext (LinearMap.ext fun a ↦ ?_))
  refine (congrArg (fun c ↦ β (α c)) (toForm_extend F ξ a)).trans
    (Eq.trans ?_ (toForm_extend K ξ a).symm)
  rw [AlgHom.commutes, AlgHom.commutes]

variable {ε : A →+* F} (hε : ∀ c, ε (α c) = c)
  (hI : ∀ v : tangentSpace k H A, (∀ a, ε (v.1 a) = 0) → R (tangentBaseChange β v) = 0)

include hε hI in
/-- The value at a loop of power series is that at its constant term. -/
theorem apply_smul_extend (f : A) (ξ : PointDerivation k H) :
    R (β f • extensionTangent k H K (extend K ξ)) = ε f * constantForm hR (extend F ξ) := by
  let t : tangentSpace k H A := tangentBaseChange α (extensionTangent k H F (extend F ξ))
  have h0 := hI ((f - α (ε f)) • t) fun a ↦ by
    refine (map_mul ε _ (t.1 a)).trans ?_
    rw [map_sub, hε, sub_self, zero_mul]
  rw [tangentBaseChange_smul, map_sub] at h0
  have h1 := (congrArg R (sub_smul (β f) (β (α (ε f))) (tangentBaseChange β t))).symm.trans h0
  rw [map_sub, sub_eq_zero, hR] at h1
  have ht : extensionTangent k H K (extend K ξ) = tangentBaseChange β t := by
    refine Subtype.ext (LinearMap.ext fun a ↦ (toForm_extend K ξ a).trans
      (Eq.trans ?_ (congrArg (fun c ↦ β (α c)) (toForm_extend F ξ a)).symm))
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [ht]
  exact h1

include hε hI in
/-- The form on the constant loops vanishes on the brackets of constant terms of loops in a Lie
subalgebra on which the form on the loops vanishes. -/
theorem constantForm_lie_eq_zero {V : LieSubalgebra K (PointDerivation K (K ⊗[k] H))}
    (hV : ∀ x ∈ V, R (extensionTangent k H K x) = 0) {ι : Type*} [Fintype ι]
    {ξ : ι → PointDerivation k H} {v w : ι → A} (hv : ∑ i, β (v i) • extend K (ξ i) ∈ V)
    (hw : ∑ i, β (w i) • extend K (ξ i) ∈ V) :
    constantForm hR ⁅∑ i, ε (v i) • extend F (ξ i), ∑ i, ε (w i) • extend F (ξ i)⁆ = 0 := by
  have h := hV _ (V.lie_mem hv hw)
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, ← extend_lie, map_sum, map_smul, smul_eq_mul,
    Finset.smul_sum] at h ⊢
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  rw [smul_smul, ← map_mul, apply_smul_extend hR hε hI, map_mul, mul_assoc]

include hε hI in
/-- **Limits of Lie subalgebras**: if the constant terms of a subspace form a subspace of at least
the same dimension, those of a Lie subalgebra on which the form on the loops vanishes form one on
whose brackets the form on the constant loops vanishes. -/
theorem exists_submodule_constantForm_lie [Algebra.FiniteType k H]
    (hlim : ∀ {n : ℕ} (V : Submodule K (Fin n → K)), ∃ L : Submodule F (Fin n → F),
      Module.finrank K V ≤ Module.finrank F L ∧
        ∀ c ∈ L, ∃ v : Fin n → A, (fun i ↦ β (v i)) ∈ V ∧ ∀ i, ε (v i) = c i)
    {V : LieSubalgebra K (PointDerivation K (K ⊗[k] H))}
    (hV : ∀ x ∈ V, R (extensionTangent k H K x) = 0) :
    ∃ L : Submodule F (PointDerivation F (F ⊗[k] H)), Module.finrank K V ≤ Module.finrank F L ∧
      ∀ x ∈ L, ∀ y ∈ L, constantForm hR ⁅x, y⁆ = 0 := by
  let c := Module.finBasis k (PointDerivation k H)
  obtain ⟨L, hL, hL'⟩ := hlim (V.toSubmodule.map (extendBasis K c).equivFun.toLinearMap)
  refine ⟨L.map (extendBasis F c).equivFun.symm.toLinearMap, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq] at hL ⊢
    exact hL
  have key (u) (hu : u ∈ L) : ∃ v : Fin _ → A, ∑ i, β (v i) • extend K (c i) ∈ V ∧
      (extendBasis F c).equivFun.symm u = ∑ i, ε (v i) • extend F (c i) := by
    obtain ⟨v, ⟨x, hx, hxv⟩, hv⟩ := hL' u hu
    refine ⟨v, ?_, ?_⟩
    · have h := (extendBasis K c).equivFun_symm_apply fun i ↦ β (v i)
      simp only [extendBasis_apply] at h
      rw [← h, ← hxv]
      exact ((extendBasis K c).equivFun.symm_apply_apply x).symm ▸ hx
    · rw [Module.Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hv, extendBasis_apply]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨v, hv, hv'⟩ := key x hx
  obtain ⟨w, hw, hw'⟩ := key y hy
  exact (congrArg₂ (fun x y ↦ constantForm hR ⁅x, y⁆) hv' hw').trans
    (constantForm_lie_eq_zero hR hε hI hV hv hw)

end

end SatakeTheory.CoarseFunctor
