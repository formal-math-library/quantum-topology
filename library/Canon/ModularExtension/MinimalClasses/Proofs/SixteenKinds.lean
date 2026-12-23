import Canon.Lemmas.ModularExtension.Minimal.Classes
import Canon.Lemmas.StandardForms.SixteenFold.Invariance
import Canon.ModularExtension.CentralCharge.Proofs
import Canon.ModularExtension.MinimalClasses
import Canon.StandardForms.SixteenFold.Proofs.Kinds

/-!
# The sixteen classes of minimal extensions of super vector spaces by name

The braiding invariant of a minimal extension of `sVec` decides which of the sixteen categories
`I_ζ`, `ζ⁸ = -1`, and `C(G_κ, q_κ)`, `κ⁸ = 1`, its target is: the invariant is `ε ζ⁻¹` with a
sign `ε` that depends on `ζ`, respectively `κ`.  Different classes have different invariants,
hence targets that are not even Witt equivalent, and the unitary extensions have the same
classes.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory StandardForms.SixteenFold Sixteen

namespace MinimalExtension

/-- The sign `ε` of the parameter `ζ` of an Ising category, with `ζ² + ζ⁻² = ε √2`. -/
noncomputable def isingSign (ζ : {ζ : ℂ // ζ ^ 8 = -1}) : ℂ :=
  (exists_sign ζ.2).choose

theorem isingSign_eq_or (ζ : {ζ : ℂ // ζ ^ 8 = -1}) : isingSign ζ = 1 ∨ isingSign ζ = -1 :=
  (exists_sign ζ.2).choose_spec.1

theorem sq_add_inv_sq_eq (ζ : {ζ : ℂ // ζ ^ 8 = -1}) :
    (ζ : ℂ) ^ 2 + ((ζ : ℂ) ^ 2)⁻¹ = isingSign ζ * (Real.sqrt 2 : ℝ) :=
  (exists_sign ζ.2).choose_spec.2.1

/-- The sign of the parameter is determined by the equation `ζ² + ζ⁻² = ε √2`. -/
theorem eq_isingSign (ζ : {ζ : ℂ // ζ ^ 8 = -1}) {ε : ℂ}
    (h : (ζ : ℂ) ^ 2 + ((ζ : ℂ) ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ)) : ε = isingSign ζ :=
  mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne')
    (h.symm.trans (sq_add_inv_sq_eq ζ))

/-- The braiding invariant of the Ising category `I_ζ`, respectively of the pointed category
`C(G_κ, q_κ)`: the number `ε ζ⁻¹`, respectively `κ`. -/
noncomputable def kindInvariant : {ζ : ℂ // ζ ^ 8 = -1} ⊕ {κ : ℂ // κ ^ 8 = 1} → ℂ
  | .inl ζ => isingSign ζ * (ζ : ℂ)⁻¹
  | .inr κ => κ

theorem kindInvariant_pow_sixteen (s : {ζ : ℂ // ζ ^ 8 = -1} ⊕ {κ : ℂ // κ ^ 8 = 1}) :
    kindInvariant s ^ 16 = 1 := by
  have h (z : ℂ) : z ^ 16 = (z ^ 8) ^ 2 := by ring
  rcases s with ζ | κ
  · rw [h, kindInvariant, (pow_eight_of_sign ζ.2 (isingSign_eq_or ζ)).1]
    norm_num
  · rw [h, kindInvariant, κ.2]
    norm_num

/-- The invariant tells the sixteen categories apart. -/
theorem injective_kindInvariant : Function.Injective kindInvariant := by
  have key (ζ : {ζ : ℂ // ζ ^ 8 = -1}) (κ : {κ : ℂ // κ ^ 8 = 1}) :
      kindInvariant (.inl ζ) ≠ kindInvariant (.inr κ) := fun h => by
    have h8 := (pow_eight_of_sign ζ.2 (isingSign_eq_or ζ)).1
    rw [show isingSign ζ * (ζ : ℂ)⁻¹ = κ from h, κ.2] at h8
    norm_num at h8
  rintro (ζ | κ) (ζ' | κ') h
  · have e := (pow_eight_of_sign ζ.2 (isingSign_eq_or ζ)).2
    have e' := (pow_eight_of_sign ζ'.2 (isingSign_eq_or ζ')).2
    have h' : isingSign ζ * (ζ : ℂ)⁻¹ = isingSign ζ' * (ζ' : ℂ)⁻¹ := h
    have hs : isingSign ζ = isingSign ζ' :=
      eq_isingSign ζ' (by rw [← e', ← h', e, sq_add_inv_sq_eq])
    have h0 : isingSign ζ ≠ 0 := by rcases isingSign_eq_or ζ with h | h <;> rw [h] <;> norm_num
    rw [hs] at h' h0
    exact congrArg Sum.inl (Subtype.ext (inv_injective (mul_left_cancel₀ h0 h')))
  · exact (key ζ κ' h).elim
  · exact (key ζ' κ h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- Every sixteenth root of unity is the invariant of one of the sixteen categories. -/
theorem exists_kindInvariant_eq {ξ : ℂ} (h : ξ ^ 16 = 1) : ∃ s, kindInvariant s = ξ := by
  have h' : (ξ ^ 8 - 1) * (ξ ^ 8 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h | h
  · exact ⟨.inr ⟨ξ, sub_eq_zero.1 h⟩, rfl⟩
  · have h8 := eq_neg_of_add_eq_zero_left h
    obtain ⟨ε, hε, he, -⟩ := exists_sign h8
    obtain ⟨h₁, h₂⟩ := pow_eight_of_sign h8 hε
    refine ⟨.inl ⟨ε * ξ⁻¹, h₁⟩, ?_⟩
    have hs := eq_isingSign ⟨ε * ξ⁻¹, h₁⟩ (h₂.trans he)
    rw [kindInvariant, ← hs]
    rcases hε with rfl | rfl <;> simp [inv_neg]

/-- The invariants of the sixteen categories are the sixteenth roots of unity. -/
theorem bijective_mkOfPowEq_kindInvariant : Function.Bijective fun s =>
    rootsOfUnity.mkOfPowEq (kindInvariant s) (kindInvariant_pow_sixteen s) := by
  refine ⟨fun s t h => injective_kindInvariant ?_, fun ξ => ?_⟩
  · simpa using congrArg (fun ξ : rootsOfUnity 16 ℂ => ((ξ : ℂˣ) : ℂ)) h
  · obtain ⟨s, hs⟩ := exists_kindInvariant_eq (ξ := ((ξ : ℂˣ) : ℂ)) (by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 16 (ξ : ℂˣ)).1 ξ.2, Units.val_one])
    exact ⟨s, Subtype.ext (Units.ext hs)⟩

/-- The sixteen categories and the classes of minimal extensions of `sVec`, matched by their
invariants. -/
noncomputable def kindEquiv :
    {ζ : ℂ // ζ ^ 8 = -1} ⊕ {κ : ℂ // κ ^ 8 = 1} ≃ MinimalMext SVec.1 :=
  (Equiv.ofBijective _ bijective_mkOfPowEq_kindInvariant).trans classEquiv.symm

/-- An extension lies in the class matched with a category when it has its invariant. -/
theorem mk_eq_kindEquiv_iff (s : {ζ : ℂ // ζ ^ 8 = -1} ⊕ {κ : ℂ // κ ^ 8 = 1})
    (E : MinimalExtension SVec.1) :
    Quot.mk _ E = kindEquiv s ↔ IsInvariant E.ι (kindInvariant s) := by
  refine (Equiv.eq_symm_apply classEquiv).trans ⟨fun h => ?_, fun h => invariantRoot_eq h⟩
  have h' : E.invariantRoot = rootsOfUnity.mkOfPowEq _ (kindInvariant_pow_sixteen s) := h
  have := E.isInvariant_invariantRoot
  rwa [h'] at this

/-- The class matched with `ζ`, `ζ⁸ = -1`, is that of the extensions with target `I_ζ`. -/
theorem mk_eq_kindEquiv_inl_iff (ζ : {ζ : ℂ // ζ ^ 8 = -1}) (E : MinimalExtension SVec.1) :
    Quot.mk _ E = kindEquiv (.inl ζ) ↔ IsIsingCategory E.carrier (ζ : ℂ) := by
  rw [mk_eq_kindEquiv_iff]
  constructor
  · intro h
    have h8 := pow_eight_of_sign ζ.2 (isingSign_eq_or ζ)
    have := isIsingCategory_of_isInvariant E.isMinimalExtension h h8.1 (isingSign_eq_or ζ)
      (h8.2.trans (sq_add_inv_sq_eq ζ))
    rwa [show isingSign ζ * (kindInvariant (.inl ζ))⁻¹ = ζ by
      change isingSign ζ * (isingSign ζ * (ζ : ℂ)⁻¹)⁻¹ = ζ
      rcases isingSign_eq_or ζ with h | h <;> rw [h] <;> simp [inv_neg]] at this
  · intro h
    obtain ⟨ι, _, hι, -, ε, -, he, h'⟩ := h.exists_minimalExtension
    obtain ⟨ξ, hξ⟩ := E.isMinimalExtension.exists_isInvariant
    rw [eq_isingSign ζ he] at h'
    rwa [invariant_eq_of_isBraidedEquivalent E.isMinimalExtension hι hξ h'
      (IsBraidedEquivalent.refl ℂ _)] at hξ

/-- The class matched with `κ`, `κ⁸ = 1`, is that of the extensions with target
`C(G_κ, q_κ)` and the fermion at `u`. -/
theorem mk_eq_kindEquiv_inr_iff (κ : {κ : ℂ // κ ^ 8 = 1}) (E : MinimalExtension SVec.1)
    [RightRigidCategory E.carrier] :
    Quot.mk _ E = kindEquiv (.inr κ) ↔
      ∃ θ : 𝟭 E.carrier ≅ 𝟭 E.carrier, IsPointedCategory κ θ (E.ι.obj SVec.fermion) := by
  rw [mk_eq_kindEquiv_iff]
  constructor
  · intro h
    obtain ⟨θ, hθ⟩ := E.isMinimalExtension.exists_isPositiveTwist
    exact ⟨θ, isPointedCategory_of_isInvariant E.isMinimalExtension h κ.2 hθ⟩
  · rintro ⟨θ, h⟩
    obtain ⟨-, ι, _, hι, -, h', -⟩ := h.exists_minimalExtension
    obtain ⟨ξ, hξ⟩ := E.isMinimalExtension.exists_isInvariant
    rwa [invariant_eq_of_isBraidedEquivalent E.isMinimalExtension hι hξ h'
      (IsBraidedEquivalent.refl ℂ _)] at hξ

/-- Minimal extensions of `sVec` with the same invariant are equivalent. -/
theorem mk_eq_mk_of_isInvariant {E₁ E₂ : MinimalExtension SVec.1} {ξ : ℂ}
    (h₁ : IsInvariant E₁.ι ξ) (h₂ : IsInvariant E₂.ι ξ) :
    (Quot.mk _ E₁ : MinimalMext SVec.1) = Quot.mk _ E₂ :=
  Quot.sound (HasType.isEquivalentExtension E₁.isMinimalExtension E₂.isMinimalExtension
    (E₁.isMinimalExtension.hasType h₁) (E₂.isMinimalExtension.hasType h₂))

/-- Extensions of `sVec` of different classes have targets that are neither braided equivalent
nor Witt equivalent. -/
theorem not_isWittEquivalent_of_mk_ne {E₁ E₂ : MinimalExtension SVec.1}
    (h : (Quot.mk _ E₁ : MinimalMext SVec.1) ≠ Quot.mk _ E₂) :
    ¬ IsBraidedEquivalent ℂ E₁.carrier E₂.carrier ∧
      ¬ IsWittEquivalent ℂ E₁.carrier E₂.carrier := by
  obtain ⟨ξ, hξ⟩ := E₁.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ', hξ'⟩ := E₂.isMinimalExtension.exists_isInvariant
  have hne : ξ ≠ ξ' := fun e => h (mk_eq_mk_of_isInvariant hξ (e ▸ hξ'))
  exact ⟨fun hE => hne (invariant_eq_of_isBraidedEquivalent E₁.isMinimalExtension
      E₂.isMinimalExtension hξ hξ' hE),
    fun hW => hne (invariant_eq_of_isWittEquivalent E₁.isMinimalExtension
      E₂.isMinimalExtension hξ hξ' hW)⟩

/-- A unitary modular extension without its unitary structure. -/
def ofModularExtension (U : ModularExtension SVec.1) : MinimalExtension SVec.1 :=
  ⟨U.carrier, U.ι, U.isMinimalExtension⟩

/-- The unitary modular extensions of `sVec` have the same classes as the minimal extensions
without unitary structure. -/
theorem exists_equiv_mext_minimalMext :
    ∃ u : Mext SVec.1 ≃ MinimalMext SVec.1,
      ∀ (U : ModularExtension SVec.1) (E : MinimalExtension SVec.1),
        u (Quot.mk _ U) = Quot.mk _ E ↔ IsEquivalentExtension U.ι E.ι := by
  obtain ⟨h₁, h₂, -⟩ := mext_sVec_addEquiv_additiveCentralCharge_proved
  have hmk (E₁ E₂ : MinimalExtension SVec.1) :
      (Quot.mk _ E₁ : MinimalMext SVec.1) = Quot.mk _ E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
    Quotient.eq (r := ⟨fun E₁ E₂ : MinimalExtension SVec.1 => IsEquivalentExtension E₁.ι E₂.ι,
      fun E => IsEquivalentExtension.refl E.ι, fun h => h.symm, fun h h' => h.trans h'⟩)
  let u : Mext SVec.1 → MinimalMext SVec.1 := Quot.lift
    (fun U => Quot.mk _ (ofModularExtension U))
    fun U₁ U₂ h => (hmk _ _).2 ((h₂ U₁ U₂).2 (Quot.sound h))
  refine ⟨Equiv.ofBijective u ⟨fun x y h => ?_, fun x => ?_⟩,
    fun U E => hmk (ofModularExtension U) E⟩
  · induction x using Quot.ind with | _ U₁ => ?_
    induction y using Quot.ind with | _ U₂ => ?_
    exact (h₂ U₁ U₂).1 ((hmk _ _).1 h)
  · induction x using Quot.ind with | _ E => ?_
    obtain ⟨⟨U, hU⟩, -⟩ := h₁ E.carrier E.ι E.isMinimalExtension
    exact ⟨Quot.mk _ U, (hmk _ _).2 hU⟩

end MinimalExtension

end TensorCat
