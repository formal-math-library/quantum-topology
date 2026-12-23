import Canon.NumberTheory.NumberField.DiscriminantCounting
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PrimitiveElement

open Module

namespace NumberField.DiscriminantCountingSanity

/-- `ℚ`, as the bottom subfield of `ℚ̄` together with its finite-dimensionality. -/
noncomputable abbrev ratSubfield : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} :=
  ⟨⊥, inferInstance⟩

/-- A degree-one subfield of `ℚ̄` is `ℚ`. -/
theorem eq_ratSubfield_of_finrank_eq_one
    (K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F})
    (h : finrank ℚ K.1 = 1) : K = ratSubfield :=
  Subtype.ext (IntermediateField.finrank_eq_one_iff.mp h)

/-- The subfield `ℚ` of `ℚ̄` has degree `1`, discriminant `1` and no complex place. -/
theorem ratSubfield_invariants :
    haveI : NumberField ratSubfield.1 := @NumberField.mk _ _ inferInstance ratSubfield.2
    finrank ℚ ratSubfield.1 = 1 ∧ discr ratSubfield.1 = 1 ∧
      InfinitePlace.nrComplexPlaces ratSubfield.1 = 0 := by
  have : NumberField ratSubfield.1 := @NumberField.mk _ _ inferInstance ratSubfield.2
  have h1 : finrank ℚ ratSubfield.1 = 1 := IntermediateField.finrank_bot
  have h2 : discr ratSubfield.1 = discr ℚ :=
    discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ))
  exact ⟨h1, h2.trans discr_rat, InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one h1⟩

/-- A finite-dimensional subfield of `ℚ̄` fixed pointwise by every automorphism of `ℚ̄` is `ℚ`. -/
theorem eq_bot_of_forall_fixed (F : IntermediateField ℚ (AlgebraicClosure ℚ))
    (h : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x ∈ F, σ x = x) : F = ⊥ := by
  have hG : IsGalois ℚ (AlgebraicClosure ℚ) := by
    have h₀ := @IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ) _ _
      (AlgebraicClosure.instAlgebra ℚ) inferInstance inferInstance
    convert h₀
    exact Subsingleton.elim _ _
  refine le_bot_iff.mp fun x hx => ?_
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)),
    IntermediateField.fixingSubgroup_bot, IntermediateField.mem_fixedField_iff]
  exact fun σ _ => h σ x hx

/-- In degree one with no complex place, for `X > 1`, the count is the number of elements of the
one-point set `{ℚ}`: exactly the field `ℚ` is counted, once. -/
theorem countByDiscr_one_zero_eq_ncard (X : ℝ) (hX : 1 < X) :
    countByDiscr 1 0 X =
      Set.ncard ({ratSubfield} :
        Set {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F}) := by
  rw [Set.ncard_singleton, countByDiscr, Set.ncard_eq_one]
  refine ⟨_, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨ratSubfield, ?_, rfl⟩, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := ratSubfield_invariants
    simp only [Set.mem_ofPred_eq]
    exact ⟨h1, by rw [h2]; simpa using hX, h3⟩
  · rintro _ ⟨K, hK, rfl⟩
    rw [eq_ratSubfield_of_finrank_eq_one K hK.1]

/-- `N_1^{(0)}(2) = 1`, the field `ℚ`. -/
theorem countByDiscr_one_zero_two : countByDiscr 1 0 2 = 1 := by
  rw [countByDiscr_one_zero_eq_ncard 2 (by norm_num), Set.ncard_singleton]

/-- The discriminant bound is strict: `N_1^{(0)}(1) = 0`, since `|D_ℚ| = 1 ≮ 1`. -/
theorem countByDiscr_one_zero_one : countByDiscr 1 0 1 = 0 := by
  rw [countByDiscr, Set.image_eq_empty.mpr, Set.ncard_empty]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro K ⟨h1, h2, -⟩
  obtain rfl := eq_ratSubfield_of_finrank_eq_one K h1
  rw [ratSubfield_invariants.2.1] at h2
  simp at h2

/-- The signature counts complex places: no degree-one field has a complex place, so
`N_1^{(1)}(X) = 0` for every `X` (while `ℚ` has one real place). -/
theorem countByDiscr_one_one (X : ℝ) : countByDiscr 1 1 X = 0 := by
  rw [countByDiscr, Set.image_eq_empty.mpr, Set.ncard_empty]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro K ⟨h1, -, h3⟩
  obtain rfl := eq_ratSubfield_of_finrank_eq_one K h1
  rw [ratSubfield_invariants.2.2] at h3
  exact absurd h3 zero_ne_one

/-- In degree one with no complex place and group `S_1 = ⊤`, for `X > 1`, the count is the number
of elements of the one-point set `{ℚ}`. -/
theorem countByDiscrGal_one_zero_top_eq_ncard (X : ℝ) (hX : 1 < X) :
    countByDiscrGal 1 0 ⊤ X =
      Set.ncard ({ratSubfield} :
        Set {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F}) := by
  rw [Set.ncard_singleton, countByDiscrGal, Set.ncard_eq_one]
  refine ⟨_, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨ratSubfield, ?_, rfl⟩, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := ratSubfield_invariants
    simp only [Set.mem_ofPred_eq]
    have hc : Fintype.card (ratSubfield.1 →ₐ[ℚ] AlgebraicClosure ℚ) = 1 := by
      rw [AlgHom.card, h1]
    refine ⟨h1, by rw [h2]; simpa using hX, h3, Fintype.equivFinOfCardEq hc, ?_⟩
    ext π
    simp only [Set.mem_ofPred_eq, Subgroup.coe_top, Set.mem_univ, iff_true]
    exact ⟨AlgEquiv.refl, fun _ => Subsingleton.elim _ _⟩
  · rintro _ ⟨K, hK, rfl⟩
    rw [eq_ratSubfield_of_finrank_eq_one K hK.1]

/-- `N_1^{(0)}(2; S_1) = 1`, the field `ℚ`. -/
theorem countByDiscrGal_one_zero_top_two : countByDiscrGal 1 0 ⊤ 2 = 1 := by
  rw [countByDiscrGal_one_zero_top_eq_ncard 2 (by norm_num), Set.ncard_singleton]

/-- Non-instance: no quadratic field has trivial Galois group, so `N_2^{(r₂)}(X; 1) = 0` for every
signature and bound. -/
theorem countByDiscrGal_two_bot (r₂ : ℕ) (X : ℝ) : countByDiscrGal 2 r₂ ⊥ X = 0 := by
  rw [countByDiscrGal, Set.image_eq_empty.mpr, Set.ncard_empty]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro K ⟨h1, -, -, e, he⟩
  have hfix : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x ∈ K.1, σ x = x := by
    intro σ x hx
    have key : ∀ (τ : K.1 →ₐ[ℚ] AlgebraicClosure ℚ),
        σ.symm.toAlgHom.comp (σ.toAlgHom.comp τ) = τ := fun τ => AlgHom.ext fun y => by simp
    have key' : ∀ (τ : K.1 →ₐ[ℚ] AlgebraicClosure ℚ),
        σ.toAlgHom.comp (σ.symm.toAlgHom.comp τ) = τ := fun τ => AlgHom.ext fun y => by simp
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 2), ∀ i, π i = e (σ.toAlgHom.comp (e.symm i)) :=
      ⟨{ toFun := fun i => e (σ.toAlgHom.comp (e.symm i))
         invFun := fun i => e (σ.symm.toAlgHom.comp (e.symm i))
         left_inv := fun i => by simp only [Equiv.symm_apply_apply, key, Equiv.apply_symm_apply]
         right_inv := fun i => by
           simp only [Equiv.symm_apply_apply, key', Equiv.apply_symm_apply] }, fun _ => rfl⟩
    have hmem : π ∈ (⊥ : Subgroup (Equiv.Perm (Fin 2))) := by
      rw [← SetLike.mem_coe, ← he]
      exact ⟨σ, fun τ => by rw [hπ, Equiv.symm_apply_apply]⟩
    have hτ : ∀ τ : K.1 →ₐ[ℚ] AlgebraicClosure ℚ, σ.toAlgHom.comp τ = τ := by
      intro τ
      have h := hπ (e τ)
      rw [Subgroup.mem_bot.mp hmem, Equiv.Perm.one_apply, Equiv.symm_apply_apply] at h
      exact e.injective h.symm
    exact AlgHom.congr_fun (hτ K.1.val) ⟨x, hx⟩
  have h2 : finrank ℚ K.1 = 1 :=
    IntermediateField.finrank_eq_one_iff.mpr (eq_bot_of_forall_fixed K.1 hfix)
  omega

end NumberField.DiscriminantCountingSanity
