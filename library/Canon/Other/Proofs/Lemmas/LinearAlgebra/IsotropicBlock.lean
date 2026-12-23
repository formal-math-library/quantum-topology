import Canon.Other.Proofs.Lemmas.NumberTheory.TernaryGaussSum

/-!
# Forms with a large vanishing block

A non-degenerate symmetric form which vanishes on a block of half its size is balanced: it has as
many positive as negative squares.

## Main results

* `Canon.IntegralForm.sigPos_eq_of_isotropic`
-/

noncomputable section

open Module QuadraticMap Matrix

namespace Canon

/-- A subspace on which a form vanishes bounds the positive index by its codimension. -/
theorem sigPos_add_finrank_le_of_isotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (U : Submodule ℝ V) (hU : ∀ x ∈ U, Q x = 0) :
    sigPos Q + finrank ℝ U ≤ finrank ℝ V := by
  obtain ⟨P, hr, hP⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hdisj : P ⊓ U = ⊥ := (Submodule.eq_bot_iff _).2 fun x ⟨hxP, hxU⟩ => by
    by_contra hx
    have := hP ⟨x, hxP⟩ (fun h => hx (congrArg Subtype.val h))
    rw [QuadraticMap.restrict_apply, hU x hxU] at this
    exact lt_irrefl _ this
  have h := Submodule.finrank_sup_add_finrank_inf_eq P U
  rw [hdisj, finrank_bot, add_zero, hr] at h
  exact h ▸ Submodule.finrank_le _

/-- A non-degenerate form which vanishes on a block of half its size has half of its indices of
inertia positive and half negative. -/
theorem IntegralForm.sigPos_eq_of_isotropic {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hA : A.IsSymm) (hdet : A.det ≠ 0)
    (h : A.toBlocks₁₁ = 0) (hcard : Fintype.card κ = Fintype.card ι) :
    sigPos (realForm A) = Fintype.card ι ∧ sigNeg (realForm A) = Fintype.card ι := by
  have hsum := (IntegralForm.sign_det hA hdet).1
  let U : Submodule ℝ (ι ⊕ κ → ℝ) := LinearMap.range
    ((LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
  have hrank : finrank ℝ U = Fintype.card ι := by
    have hinj : Function.Injective
        ((LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).symm.toLinearMap ∘ₗ
        LinearMap.inl ℝ _ _) := fun a b e =>
      LinearMap.inl_injective ((LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).symm.injective e)
    exact (LinearMap.finrank_range_of_inj hinj).trans (Module.finrank_fintype_fun_eq_card ℝ)
  have h0 : ∀ i j, A (Sum.inl i) (Sum.inl j) = 0 := fun i j => congrFun (congrFun h i) j
  have hU : ∀ x ∈ U, realForm A x = 0 := by
    rintro _ ⟨y, rfl⟩
    simp [realForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply,
      Fintype.sum_sum_type, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow, h0]
  have hp := sigPos_add_finrank_le_of_isotropic _ U hU
  have hn := sigPos_add_finrank_le_of_isotropic (-realForm A) U fun x hx => by
    rw [QuadraticMap.neg_apply, hU x hx, neg_zero]
  rw [sigPos_neg] at hn
  rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hp hn
  rw [Fintype.card_sum] at hsum
  omega

end Canon

end
