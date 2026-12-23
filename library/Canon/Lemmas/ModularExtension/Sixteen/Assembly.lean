import Canon.FieldTheory.MaxCyclotomicReal.ToReal
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Sixteen.Invariant
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.ModularExtension.EquivalentExtension
import Canon.ModularExtension.Product
import Canon.TensorCat.GaussSum
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.PositiveSpherical

/-!
# The sixteen-fold way: assembly of the central charge isomorphism

The statement that the additive central charge is an isomorphism from the classes of modular
extensions of super vector spaces onto `(1/2)ℤ/8ℤ` is assembled here from a list of facts about
the braiding invariant `TensorCat.Sixteen.IsInvariant` of an extension of `sVec`.  The list is
the structure `TensorCat.Sixteen.Interface`:

* every minimal extension of `sVec` has exactly one invariant, a sixteenth root of unity, and
  equivalent extensions have the same invariant;
* for every sixteenth root of unity `ξ` there is a modular extension `std ξ` with invariant `ξ`;
  every minimal extension with invariant `ξ` is equivalent to it, and every modular extension
  with invariant `ξ` has its class in `Mext(sVec)`;
* a minimal extension has, for every choice of duals, a positive spherical structure whose
  twist is modular, and its central charge for any positive spherical structure is the
  invariant;
* any two modular extensions of `sVec` have a product, and the invariant of a product is the
  product of the invariants.

`TensorCat.Sixteen.Interface.assembly` deduces the statement: the group law on `Mext(sVec)` is
transported from `(1/2)ℤ/8ℤ` along the bijection that sends the class of an extension with
invariant `ξ` to the class `c` with `exp(2πi c/8) = ξ`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory

namespace Sixteen

/-- The facts about the braiding invariant of the extensions of super vector spaces from which
the central charge isomorphism `Mext(sVec) ≃ (1/2)ℤ/8ℤ` is assembled. -/
structure Interface where
  /-- A minimal extension of `sVec` has an invariant. -/
  exists_inv : ∀ {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
    ∃ ξ, IsInvariant ι ξ
  /-- A minimal extension of `sVec` has at most one invariant. -/
  inv_unique : ∀ {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
    ∀ {ξ ξ' : ℂ}, IsInvariant ι ξ → IsInvariant ι ξ' → ξ = ξ'
  /-- The invariant of a minimal extension of `sVec` is a sixteenth root of unity. -/
  inv_pow : ∀ {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
    ∀ {ξ : ℂ}, IsInvariant ι ξ → ξ ^ 16 = 1
  /-- Equivalent extensions have the same invariant. -/
  inv_of_equiv : ∀ {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided]
    {M' : Type 1} [Category.{0} M'] [Preadditive M'] [Linear ℂ M'] [MonoidalCategory M']
    [BraidedCategory M'] (ι' : SVec.1 ⥤ M') [ι'.Braided], IsMinimalExtension ι →
    IsEquivalentExtension ι ι' → ∀ {ξ : ℂ}, IsInvariant ι ξ → IsInvariant ι' ξ
  /-- The standard modular extension of `sVec` with a given sixteenth root of unity as
  invariant. -/
  std : {ξ : ℂ // ξ ^ 16 = 1} → ModularExtension SVec.1
  /-- The invariant of the standard modular extension. -/
  inv_std : ∀ ξ : {ξ : ℂ // ξ ^ 16 = 1}, IsInvariant (std ξ).ι ξ
  /-- A minimal extension of `sVec` is equivalent to the standard one with the same
  invariant. -/
  equiv_std : ∀ {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
    ∀ ξ : {ξ : ℂ // ξ ^ 16 = 1}, IsInvariant ι ξ → IsEquivalentExtension (std ξ).ι ι
  /-- A modular extension of `sVec` has the class of the standard one with the same
  invariant. -/
  mk_eq_std : ∀ (E : ModularExtension SVec.1) (ξ : {ξ : ℂ // ξ ^ 16 = 1}), IsInvariant E.ι ξ →
    (Quot.mk _ E : Mext SVec.1) = Quot.mk _ (std ξ)
  /-- A minimal extension of `sVec` has, for every choice of duals, a positive spherical
  structure whose twist is modular. -/
  spherical : ∀ {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
    ∀ [RightRigidCategory M], ∃ _ : PivotalCategoryB M,
      IsPositiveSpherical maxCyclotomicReal.toReal M ∧ IsModular ℂ (pivotalTwist M
        pivotalIso pivotalIso_naturality)
  /-- The central charge of a minimal extension of `sVec`, for a positive spherical structure,
  is its invariant. -/
  centralCharge_eq : ∀ {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided] [RightRigidCategory M]
    [PivotalCategoryB M], IsMinimalExtension ι →
    IsPositiveSpherical maxCyclotomicReal.toReal M →
    ∀ {ξ : ℂ}, IsInvariant ι ξ → centralCharge (RingHom.id ℂ) (pivotalTwist M
      pivotalIso pivotalIso_naturality) = ξ
  /-- The invariant of a product of modular extensions of `sVec` is the product of the
  invariants. -/
  prod_inv : ∀ (E₁ E₂ E₃ : ModularExtension SVec.1), IsProductOverSVec E₁ E₂ E₃ →
    ∀ {ξ₁ ξ₂ : ℂ}, IsInvariant E₁.ι ξ₁ → IsInvariant E₂.ι ξ₂ → IsInvariant E₃.ι (ξ₁ * ξ₂)
  /-- Two modular extensions of `sVec` have a product. -/
  prod_exists : ∀ E₁ E₂ : ModularExtension SVec.1, ∃ E₃ : ModularExtension SVec.1,
    IsProductOverSVec E₁ E₂ E₃

namespace Interface

variable (I : Interface)

/-- The invariant of a modular extension of `sVec`. -/
noncomputable def inv (E : ModularExtension SVec.1) : ℂ :=
  (I.exists_inv E.ι E.isMinimalExtension).choose

/-- The chosen invariant of a modular extension of `sVec` is its invariant. -/
theorem inv_spec (E : ModularExtension SVec.1) : IsInvariant E.ι (I.inv E) :=
  (I.exists_inv E.ι E.isMinimalExtension).choose_spec

/-- The invariant of a modular extension of `sVec` is a sixteenth root of unity. -/
theorem inv_pow_sixteen (E : ModularExtension SVec.1) : I.inv E ^ 16 = 1 :=
  I.inv_pow E.ι E.isMinimalExtension (I.inv_spec E)

/-- Modular extensions of `sVec` that are equivalent extensions have the same invariant. -/
theorem inv_eq_of_isEquivalentExtension {E₁ E₂ : ModularExtension SVec.1}
    (h : IsEquivalentExtension E₁.ι E₂.ι) : I.inv E₁ = I.inv E₂ :=
  I.inv_unique E₂.ι E₂.isMinimalExtension
    (I.inv_of_equiv E₁.ι E₂.ι E₁.isMinimalExtension h (I.inv_spec E₁)) (I.inv_spec E₂)

/-- Two modular extensions of `sVec` have the same class in `Mext(sVec)` exactly when they have
the same invariant. -/
theorem mk_eq_mk_iff (E₁ E₂ : ModularExtension SVec.1) :
    (Quot.mk _ E₁ : Mext SVec.1) = Quot.mk _ E₂ ↔ I.inv E₁ = I.inv E₂ := by
  constructor
  · intro h
    exact I.inv_eq_of_isEquivalentExtension (ModularExtension.isEquivalentExtension_of_mk_eq h)
  · intro h
    have h1 := I.mk_eq_std E₁ ⟨I.inv E₁, I.inv_pow_sixteen E₁⟩ (I.inv_spec E₁)
    have h3 : IsInvariant E₂.ι (I.inv E₁) := by rw [h]; exact I.inv_spec E₂
    have h2 := I.mk_eq_std E₂ ⟨I.inv E₁, I.inv_pow_sixteen E₁⟩ h3
    exact h1.trans h2.symm

/-- The additive central charge of a class of modular extensions of `sVec`: the class `c` in
`(1/2)ℤ/8ℤ` with `exp(2πi c/8)` the invariant of the extensions of the class. -/
noncomputable def charge : Mext SVec.1 →
    AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) :=
  Quot.lift (fun E => ⟨chargeOfPhase (I.inv E),
    (chargeOfPhase_mem_zmultiples_half_iff (by norm_num) (I.inv_pow_sixteen E)).2
      (I.inv_pow_sixteen E)⟩) (fun E₁ E₂ h => by
    have := I.inv_eq_of_isEquivalentExtension h.isEquivalentExtension
    simp only [this])

/-- The additive central charge of the class of an extension is the class recovered from its
invariant. -/
theorem charge_mk (E : ModularExtension SVec.1) :
    (I.charge (Quot.mk _ E) : AddCircle (8 : ℚ)) = chargeOfPhase (I.inv E) := rfl

/-- The phase of the additive central charge of the class of an extension is its invariant. -/
theorem chargePhase_charge_mk (E : ModularExtension SVec.1) :
    chargePhase (I.charge (Quot.mk _ E) : AddCircle (8 : ℚ)) = I.inv E := by
  rw [charge_mk]
  exact chargePhase_chargeOfPhase (by norm_num) (I.inv_pow_sixteen E)

/-- The additive central charge is a bijection from `Mext(sVec)` onto `(1/2)ℤ/8ℤ`. -/
theorem charge_bijective : Function.Bijective I.charge := by
  constructor
  · intro x y h
    induction x using Quot.ind with | _ E₁ => ?_
    induction y using Quot.ind with | _ E₂ => ?_
    refine (I.mk_eq_mk_iff E₁ E₂).2 ?_
    have h' := congrArg (fun c : AddSubgroup.zmultiples
      (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) => chargePhase (c : AddCircle (8 : ℚ))) h
    simpa only [chargePhase_charge_mk] using h'
  · intro c
    have hc : chargePhase (c : AddCircle (8 : ℚ)) ^ 16 = 1 :=
      (mem_zmultiples_half_iff_chargePhase _).1 c.2
    refine ⟨Quot.mk _ (I.std ⟨_, hc⟩), Subtype.ext (chargePhase_injective ?_)⟩
    rw [chargePhase_charge_mk]
    exact I.inv_unique _ (I.std ⟨_, hc⟩).isMinimalExtension (I.inv_spec _) (I.inv_std ⟨_, hc⟩)

/-- The additive central charge, as a bijection from `Mext(sVec)` onto `(1/2)ℤ/8ℤ`. -/
noncomputable def chargeEquiv : Mext SVec.1 ≃
    AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) :=
  Equiv.ofBijective I.charge I.charge_bijective

include I in
/-- **The central charge isomorphism, from the interface.**  A minimal extension of `sVec` is
equivalent to a modular extension and has a positive spherical structure with modular twist;
two modular extensions have the same class exactly when they are equivalent extensions; and
`Mext(sVec)` has a group law, given by the products of extensions, for which the additive
central charge is an isomorphism onto `(1/2)ℤ/8ℤ`. -/
theorem assembly :
    (∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
      (∃ E : ModularExtension SVec.1, IsEquivalentExtension E.ι ι) ∧
        ∀ [RightRigidCategory M], ∃ _ : PivotalCategoryB M,
          IsPositiveSpherical maxCyclotomicReal.toReal M ∧ IsModular ℂ (pivotalTwist M
            pivotalIso pivotalIso_naturality)) ∧
    (∀ E₁ E₂ : ModularExtension SVec.1, IsEquivalentExtension E₁.ι E₂.ι ↔
      (Quot.mk _ E₁ : Mext SVec.1) = Quot.mk _ E₂) ∧
    ∃ (_ : AddGroup (Mext SVec.1))
      (c : Mext SVec.1 ≃+ AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ))),
      (∀ E₁ E₂ : ModularExtension SVec.1, ∃ E₃ : ModularExtension SVec.1,
        IsProductOverSVec E₁ E₂ E₃) ∧
      (∀ (x y : Mext SVec.1) (E₁ E₂ E₃ : ModularExtension SVec.1), Quot.mk _ E₁ = x →
        Quot.mk _ E₂ = y → IsProductOverSVec E₁ E₂ E₃ → x + y = Quot.mk _ E₃) ∧
      ∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided] [RightRigidCategory M]
        [PivotalCategoryB M] (E : ModularExtension SVec.1), IsMinimalExtension ι →
        IsPositiveSpherical maxCyclotomicReal.toReal M → IsEquivalentExtension E.ι ι →
        (c (Quot.mk _ E) : AddCircle (8 : ℚ)) = additiveCentralCharge (pivotalTwist M
          pivotalIso pivotalIso_naturality) ∧
          ∀ q : ℚ, additiveCentralCharge (pivotalTwist M
            pivotalIso pivotalIso_naturality) = (q : AddCircle (8 : ℚ)) →
            centralCharge (RingHom.id ℂ) (pivotalTwist M pivotalIso pivotalIso_naturality) =
              Complex.exp (2 * Real.pi * Complex.I * q / 8) := by
  refine ⟨fun M _ _ _ _ _ ι _ hι => ⟨?_, fun {_} => I.spherical ι hι⟩, fun E₁ E₂ => ⟨fun h => ?_,
    fun h => ModularExtension.isEquivalentExtension_of_mk_eq h⟩, ?_⟩
  · obtain ⟨ξ, hξ⟩ := I.exists_inv ι hι
    exact ⟨I.std ⟨ξ, I.inv_pow ι hι hξ⟩, I.equiv_std ι hι ⟨ξ, I.inv_pow ι hι hξ⟩ hξ⟩
  · exact (I.mk_eq_mk_iff E₁ E₂).2 (I.inv_eq_of_isEquivalentExtension h)
  · let _ : AddGroup (Mext SVec.1) := I.chargeEquiv.addGroup
    refine ⟨inferInstance, I.chargeEquiv.addEquiv, I.prod_exists, ?_, ?_⟩
    · intro x y E₁ E₂ E₃ hx hy h
      have key : I.chargeEquiv.addEquiv x + I.chargeEquiv.addEquiv y =
          I.chargeEquiv.addEquiv (Quot.mk _ E₃) := by
        subst hx hy
        apply Subtype.ext
        apply chargePhase_injective
        change chargePhase ((I.charge (Quot.mk _ E₁) : AddCircle (8 : ℚ)) +
          (I.charge (Quot.mk _ E₂) : AddCircle (8 : ℚ))) =
          chargePhase (I.charge (Quot.mk _ E₃) : AddCircle (8 : ℚ))
        rw [chargePhase_add, chargePhase_charge_mk, chargePhase_charge_mk, chargePhase_charge_mk]
        exact I.inv_unique E₃.ι E₃.isMinimalExtension
          (I.prod_inv E₁ E₂ E₃ h (I.inv_spec E₁) (I.inv_spec E₂)) (I.inv_spec E₃)
      exact I.chargeEquiv.addEquiv.injective ((map_add _ x y).trans key)
    · intro M _ _ _ _ _ ι _ _ _ E hι hpos he
      have hξ : IsInvariant ι (I.inv E) :=
        I.inv_of_equiv E.ι ι E.isMinimalExtension he (I.inv_spec E)
      have hc : centralCharge (RingHom.id ℂ) (pivotalTwist M
        pivotalIso pivotalIso_naturality) = I.inv E :=
        I.centralCharge_eq ι hι hpos hξ
      have h16 : centralCharge (RingHom.id ℂ) (pivotalTwist M
        pivotalIso pivotalIso_naturality) ^ 16 = 1 := by
        rw [hc]; exact I.inv_pow_sixteen E
      refine ⟨?_, fun q hq => ?_⟩
      · change (I.charge (Quot.mk _ E) : AddCircle (8 : ℚ)) = _
        rw [charge_mk, additiveCentralCharge_eq, hc]
      · rw [← chargePhase_coe, ← hq]
        exact (chargePhase_additiveCentralCharge _ (by norm_num) h16).symm

end Interface

end Sixteen

end TensorCat
