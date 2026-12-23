import Canon.Lemmas.Lyubashenko.GradedOperatorsThirteen
import Canon.Lyubashenko.HandleOperators

/-!
# Tests for `Lyubashenko.IsHandleOperators`

* Example: for graded vector spaces of `ℤ/3` over `ℤ/13` with braiding `3 ^ (x y)` the operators
  of `Λ = ± 3 ∑ e_g` are `T = diag 3 ^ (g²)`, `± 3` times the Fourier matrix as `S`, and
  `J = diag 3 ^ ((h - g)²)`; no other multiple of `∑ e_g` has operators.
* Values: `T` on `e_1` is `3`; `J` fixes `e_1 ⊗ e_1`; `S²` exchanges `e_1` and `e_2` and `(S T)³` is
  `S²` times the constant `λ = 8`, the counit of `T Λ`.
* Property: the data determine the three operators, and among the multiples of one integral only
  those by a square root of one are normalised.
* Non-examples: the inverse twist in `T`, the trivial twist, which is not a ribbon structure for
  this braiding, a `Λ` that is not an integral, and the unscaled `∑ e_g`.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

universe v u

namespace Lyubashenko.HandleOperatorsTest

open TensorCat TensorCat.VecG Graded

section Property

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F} {T S T' S' : F ≅ F} {J J' : F ⊗ F ≅ F ⊗ F}

/-- The data determine `T`, `S` and `J`. -/
theorem eq_of_isHandleOperators (h : IsHandleOperators θ i w Δ Λ T S J)
    (h' : IsHandleOperators θ i w Δ Λ T' S' J') : T = T' ∧ S = S' ∧ J = J' := by
  have hF := h.isLeftCoendPairing.1
  have : ∀ X : C, (tensorLeft X).IsLeftAdjoint := fun X =>
    (tensorLeftAdjunction (ᘁX : C) X).isLeftAdjoint
  have : ∀ X : C, (tensorRight X).IsLeftAdjoint := fun X =>
    (tensorRightAdjunction X (Xᘁ : C)).isLeftAdjoint
  exact ⟨Iso.ext (hF.hom_ext fun X => (h.comp_T X).trans (h'.comp_T X).symm),
    Iso.ext (h.S_hom.trans h'.S_hom.symm),
    Iso.ext (hF.tensorHom_jointly_epi _ _ fun X Y =>
      (h.comp_J X Y).trans (h'.comp_J X Y).symm)⟩

/-- In a linear category with `𝟙 ≠ 0` the integral is fixed up to sign: if `Λ` and `c Λ` both have
operators then `c ^ 2 = 1`. -/
theorem sq_eq_one_of_smul {k : Type*} [Field k] [Preadditive C] [Linear k C]
    (h0 : 𝟙 (𝟙_ C) ≠ 0) {c : k} (h : IsHandleOperators θ i w Δ Λ T S J)
    (h' : IsHandleOperators θ i w Δ (c • Λ) T S' J') : c ^ 2 = 1 := by
  obtain ⟨_, ε, -, hε, -, hn⟩ := h.exists_isTwoSidedIntegral
  obtain ⟨_, ε', -, hε', -, hn'⟩ := h'.exists_isTwoSidedIntegral
  obtain rfl : ε' = ε :=
    h.isLeftCoendPairing.1.hom_ext fun X => (hε'.2 X).trans (hε.2 X).symm
  rw [Linear.smul_comp, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, hn] at hn'
  have e : (c * c - 1) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, hn', one_smul, sub_self]
  rw [sq]
  exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right h0)

end Property

attribute [local instance] fact_prime_thirteen

/-- The group of order three. -/
abbrev G₃ : Type := Multiplicative (ZMod 3)

/-- Example (the modular category of `ℤ/3`): `T`, the normalised Fourier matrix and `J`, for
either sign of the integral. -/
theorem isHandleOperators_thirteen {c : (ZMod 13)ˣ}
    (hc : c = cubeRootThirteen ∨ c = -cubeRootThirteen) :
    IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun _ => (c : ZMod 13))
      (coendTwistIso cyclicThirteen) (fourier c) (pairTwist cyclicThirteen) where
  isRibbon := isRibbon_twist cyclicThirteen
  isLeftCoendPairing := isLeftCoendPairing_thirteen
  isNondegenerate := isNondegeneratePairing_thirteen
  isCoendComul := isCoendComul_thirteen
  exists_isTwoSidedIntegral :=
    exists_normalised_thirteen (by obtain rfl | rfl := hc <;> decide) _
  comp_T := coendι_comp_coendTwist cyclicThirteen
  S_hom := fourier_hom c
  comp_J := tensorHom_coendι_comp_pairTwist cyclicThirteen cyclicThirteen_assoc

/-- The integral is fixed up to sign: of all `c ∑ e_g` only `± 3 ∑ e_g` have operators. -/
theorem eq_or_eq_of_isHandleOperators {c : ZMod 13} {S : thirteenCoend ≅ thirteenCoend}
    {J : thirteenCoend ⊗ thirteenCoend ≅ thirteenCoend ⊗ thirteenCoend}
    (h : IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun _ => c)
      (coendTwistIso cyclicThirteen) S J) : c = 3 ∨ c = -3 := by
  obtain ⟨m, ε, -, hε, -, hn⟩ := h.exists_isTwoSidedIntegral
  obtain rfl : ε = coendCounit (ZMod 13) cyclicThirteen :=
    h.isLeftCoendPairing.1.hom_ext fun L => by
      simpa [coendι_comp_coendCounit cyclicThirteen cyclicThirteen_assoc L] using hε.2 L
  rw [weighted_comp_coendTwist_counit, weighted_comp_coendTwist_inv_counit, Linear.smul_comp,
    Category.id_comp, smul_smul] at hn
  have h1 := congrArg (fun f => mat f PUnit.unit PUnit.unit) hn
  rw [mat_smul_apply, mat_id_apply_self, mul_one] at h1
  exact (show ∀ x : ZMod 13, 7 * x * (6 * x) = 1 → x = 3 ∨ x = -3 by decide) c h1

/-- Non-example: the unscaled integral `∑ e_g`, the product of whose twisted counits is `3`. -/
theorem not_isHandleOperators_unscaled :
    ¬ IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun _ => (1 : ZMod 13))
      (coendTwistIso cyclicThirteen) (fourier 1) (pairTwist cyclicThirteen) :=
  fun h => absurd (eq_or_eq_of_isHandleOperators h) (by decide)

/-- Value: `T` multiplies `e_1` by `3`, not by its inverse `9`. -/
theorem mat_T_thirteen {T S : thirteenCoend ≅ thirteenCoend}
    {J : thirteenCoend ⊗ thirteenCoend ≅ thirteenCoend ⊗ thirteenCoend}
    (h : IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun _ => (cubeRootThirteen : ZMod 13))
      T S J) :
    mat T.hom (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
  rw [(eq_of_isHandleOperators h (isHandleOperators_thirteen (.inl rfl))).1]
  exact (mat_coendTwistIso cyclicThirteen _ _).trans (by decide)

/-- Value: `J` fixes `e_1 ⊗ e_1`, the twist of the inner strands being of degree zero. -/
theorem mat_J_thirteen {T S : thirteenCoend ≅ thirteenCoend}
    {J : thirteenCoend ⊗ thirteenCoend ≅ thirteenCoend ⊗ thirteenCoend}
    (h : IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun _ => (cubeRootThirteen : ZMod 13))
      T S J) :
    mat J.hom ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : G₃ × G₃)
      ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : G₃ × G₃) = 1 := by
  rw [(eq_of_isHandleOperators h (isHandleOperators_thirteen (.inl rfl))).2.2]
  exact (mat_pairTwist cyclicThirteen _ _).trans (by decide)

/-- The torus relations: `S²` exchanges `e_1` and `e_2`, with no scalar, and `(S T)³` is `S²`
times `λ = 8`, which is the counit of `T Λ`. -/
theorem torus_relations_thirteen {T S : thirteenCoend ≅ thirteenCoend}
    {J : thirteenCoend ⊗ thirteenCoend ≅ thirteenCoend ⊗ thirteenCoend}
    (h : IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun _ => (cubeRootThirteen : ZMod 13))
      T S J) :
    (∀ g g' : G₃, mat (S.hom ≫ S.hom) g g' = if g' = g⁻¹ then 1 else 0) ∧
      (∀ g g' : G₃, mat (T.hom ≫ S.hom ≫ T.hom ≫ S.hom ≫ T.hom ≫ S.hom) g g' =
          8 * mat (S.hom ≫ S.hom) g g') ∧
      weighted cyclicThirteen (fun _ => (cubeRootThirteen : ZMod 13)) ≫ T.hom ≫
        coendCounit (ZMod 13) cyclicThirteen = (8 : ZMod 13) • 𝟙 _ := by
  obtain ⟨rfl, rfl, -⟩ := eq_of_isHandleOperators h (isHandleOperators_thirteen (.inl rfl))
  have hS : ∀ g g' : G₃, mat (fourier cubeRootThirteen).hom g g' =
      3 * 3 ^ (g'.toAdd * g.toAdd).val := fun g g' => rfl
  have h2 : ∀ g g' : G₃, mat ((fourier cubeRootThirteen).hom ≫ (fourier cubeRootThirteen).hom)
      g g' = if g' = g⁻¹ then 1 else 0 := by
    intro g g'
    rw [mat_comp_apply]
    simp only [hS]
    revert g g'
    decide
  refine ⟨h2, fun g g' => ?_, (weighted_comp_coendTwist_counit _).trans
    (congrArg (· • 𝟙 _) (by decide))⟩
  have hTS : ∀ g g' : G₃,
      mat ((coendTwistIso cyclicThirteen).hom ≫ (fourier cubeRootThirteen).hom) g g' =
        (cyclicThirteen.1.2 g g : ZMod 13) * (3 * 3 ^ (g'.toAdd * g.toAdd).val) := by
    intro g g'
    rw [coendTwistIso, monoIso_hom, mat_mono_comp, hS]
    rfl
  rw [h2, ← Category.assoc, mat_comp_apply]
  simp only [← Category.assoc (coendTwistIso cyclicThirteen).hom (fourier cubeRootThirteen).hom,
    hTS]
  revert g g'
  decide

/-- Non-example: the inverse twist in `T`. -/
theorem not_isHandleOperators_inverse_T :
    ¬ IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun _ => (cubeRootThirteen : ZMod 13))
      (coendTwistIso cyclicThirteen).symm (fourier cubeRootThirteen)
      (pairTwist cyclicThirteen) := by
  intro h
  have h1 := mat_T_thirteen h
  rw [Iso.symm_hom, coendTwistIso, monoIso_inv] at h1
  revert h1
  decide

/-- Non-example: the identity in place of all twists, the trivial twist not being ribbon, at the
integral `9 ∑ e_g` of counit one. -/
theorem not_isHandleOperators_trivialTwist :
    ¬ IsHandleOperators (Iso.refl (𝟭 (VecG (ZMod 13) (toCocycle cyclicThirteen)))) coendι
      (coendPairing cyclicThirteen) (diagComul cyclicThirteen)
      (weighted cyclicThirteen fun _ => ((cubeRootThirteen⁻¹ : (ZMod 13)ˣ) : ZMod 13))
      (Iso.refl _) (fourier cubeRootThirteen⁻¹) (Iso.refl _) := by
  intro h
  have h1 := congrArg (fun f => mat f
      ((PUnit.unit, PUnit.unit) : PUnit × PUnit) ((PUnit.unit, PUnit.unit) : PUnit × PUnit))
    (h.isRibbon.1 (single (ZMod 13) _ (Multiplicative.ofAdd (1 : ZMod 3)))
      (single (ZMod 13) _ (Multiplicative.ofAdd (1 : ZMod 3))))
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, MonoidalCategory.id_tensorHom_id,
    Category.comp_id, mat_id_apply, braiding_hom_eq] at h1
  revert h1
  decide

/-- Non-example: `e_0 + 2 e_1 + e_2` is not an integral, though the formula for `S` then still
gives an isomorphism. -/
theorem not_isHandleOperators_nonuniform :
    ¬ IsHandleOperators (twist cyclicThirteen) coendι (coendPairing cyclicThirteen)
      (diagComul cyclicThirteen) (weighted cyclicThirteen fun g => (unevenScalar g : ZMod 13))
      (coendTwistIso cyclicThirteen) fourierUneven (pairTwist cyclicThirteen) := by
  intro h
  obtain ⟨m, ε, hm, hε, ⟨hl, -⟩, -⟩ := h.exists_isTwoSidedIntegral
  obtain rfl : ε = coendCounit (ZMod 13) cyclicThirteen :=
    h.isLeftCoendPairing.1.hom_ext fun L => by
      simpa [coendι_comp_coendCounit cyclicThirteen cyclicThirteen_assoc L] using hε.2 L
  obtain rfl : m = coendMul (ZMod 13) cyclicThirteen :=
    h.isLeftCoendPairing.1.tensorHom_jointly_epi _ _ fun L M => (hm L M).1.trans
      (isDualCoendMul_coendMul cyclicThirteen cyclicThirteen_assoc h.isLeftCoendPairing.1 L
        M).1.symm
  have h1 := congrArg (fun f => mat f (Multiplicative.ofAdd (1 : ZMod 3) : G₃)
    (Multiplicative.ofAdd (2 : ZMod 3) : G₃)) hl
  rw [mat_leftUnitor_inv_comp, mat_comp_apply, mat_comp_apply, cyclicThirteen_assoc] at h1
  change (1 : ZMod 13) * ∑ q : G₃ × G₃, _ = ∑ u : PUnit, _ at h1
  have hΛ : ∀ q : G₃ × G₃,
      mat ((weighted cyclicThirteen fun g => (unevenScalar g : ZMod 13)) ▷ thirteenCoend)
          (PUnit.unit, (Multiplicative.ofAdd (1 : ZMod 3) : G₃)) q =
        if Multiplicative.ofAdd (1 : ZMod 3) = q.2 then (unevenScalar q.1 : ZMod 13) else 0 :=
    fun q => mat_whiskerRight _ _ _ _
  have hmul : ∀ q : G₃ × G₃, mat (coendMul (ZMod 13) cyclicThirteen) q
      (Multiplicative.ofAdd (2 : ZMod 3) : G₃) =
      if q.1 * q.2 = Multiplicative.ofAdd 2 then 1 else 0 :=
    fun q => mat_coendMul cyclicThirteen q.1 q.2 _
  rw [Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) (hΛ q) (hmul q)] at h1
  revert h1
  change (1 : ZMod 13) * ∑ q : G₃ × G₃, _ = ∑ _u : PUnit, (1 : ZMod 13) *
    (unevenScalar (Multiplicative.ofAdd 2) : ZMod 13) → False
  decide

end Lyubashenko.HandleOperatorsTest

end
