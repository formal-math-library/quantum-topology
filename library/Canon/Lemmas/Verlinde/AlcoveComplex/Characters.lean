/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Verlinde.Basic
import Canon.Lemmas.RootSystem.WeylDenominator
import Canon.Lemmas.Verlinde.AlcoveComplex.Walls

/-!
# Alternants at a level

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a positive level.  For weights `x`
and `y` the number `exp (2 π i (x, y) / ℓ)`, with the form of square length two on the highest
root, is a character of `x` and of `y`.  Its alternating sum over the Weyl group changes its
sign under the reflections in the walls of the alcove, is symmetric, and is not zero at `ρ` and
a point of the open alcove.  The characters at the points conjugate to those of the open alcove
are distinct.

* `Verlinde.AlcoveComplex.alternant_wallMap`: the antisymmetry.
* `Verlinde.AlcoveComplex.alternant_rho_ne_zero`: the denominator does not vanish.
* `Verlinde.AlcoveComplex.eq_of_character_eq`: the characters are distinct.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The character `exp (2 π i (x, y) / ℓ)` of two weights at the level `ℓ`. -/
def character (ℓ : ℕ) (x y : I → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (2 * (C.scaledWeightForm x y : ℂ)) /
    ((C.index : ℂ) * (C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ)))

/-- The alternating sum of the characters over the Weyl group. -/
def alternant (ℓ : ℕ) (x y : I → ℤ) : ℂ :=
  ∑ᶠ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
    character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) y

/-- The value at `y` of an element of the group ring of the weights. -/
def evalCharacter (ℓ : ℕ) (y : I → ℤ) : Multiplicative (I → ℤ) →* ℂ where
  toFun x := character C ℓ x.toAdd y
  map_one' := by simp [character, scaledWeightForm]
  map_mul' a b := by
    rw [toAdd_mul, character, character, character, scaledWeightForm_add_left, ← Complex.exp_add]
    push_cast
    ring_nf

variable {C}

/-- The torus characters of the Verlinde ring are the characters at the shifted level. -/
theorem torusCharacter_eq_character (k : ℕ) (μ σ : I → ℤ) :
    torusCharacter C k μ σ = character C (k + C.dualCoxeterNumber) μ (σ + C.rho) := by
  rw [torusCharacter, character, Nat.cast_add]

/-- The character is additive in the first weight. -/
theorem character_add (ℓ : ℕ) (a b y : I → ℤ) :
    character C ℓ (a + b) y = character C ℓ a y * character C ℓ b y :=
  (evalCharacter C ℓ y).map_mul (.ofAdd a) (.ofAdd b)

/-- The character at the zero weight is one. -/
theorem character_zero (ℓ : ℕ) (y : I → ℤ) : character C ℓ 0 y = 1 :=
  (evalCharacter C ℓ y).map_one

/-- The character is symmetric. -/
theorem character_comm (ℓ : ℕ) (x y : I → ℤ) : character C ℓ x y = character C ℓ y x := by
  rw [character, character, scaledWeightForm_comm]

variable (hC : C.IsSimple)

include hC

/-- The value of the character at a multiple of a root is a root of unity. -/
theorem character_toWeight {ℓ : ℕ} (c y : I → ℤ) :
    character C ℓ (C.toWeight c) y = Complex.exp (2 * Real.pi * Complex.I *
      (2 * (C.form c y : ℂ)) / ((C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ))) := by
  have hidx : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
  rw [character, scaledWeightForm_toWeight_left, Int.cast_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (2 * ((C.index : ℂ) * (C.form c y : ℂ))) =
      (C.index : ℂ) * (2 * Real.pi * Complex.I * (2 * (C.form c y : ℂ))) by ring,
    mul_assoc (C.index : ℂ), mul_div_mul_left _ _ hidx]

/-- A translation by `ℓ` times a long root does not change the character. -/
theorem character_add_smul_toWeight {ℓ : ℕ} (hℓ : ℓ ≠ 0) {γ : I → ℤ} (hγ : γ ∈ C.roots)
    (hlong : C.rootNorm γ = C.rootNorm C.highestRoot) (x y : I → ℤ) :
    character C ℓ (x + (ℓ : ℤ) • C.toWeight γ) y = character C ℓ x y := by
  rw [character_add, ← toWeight_smul, character_toWeight hC, form_smul_left]
  have hn : (C.rootNorm C.highestRoot : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 (hlong ▸ C.rootNorm_pos_of_mem_roots hγ).ne'
  have h := C.corootPairing_mul_rootNorm hγ y
  rw [hlong] at h
  have h' : (C.corootPairing γ y : ℂ) * (C.rootNorm C.highestRoot : ℂ) = 2 * (C.form γ y : ℂ) := by
    exact_mod_cast h
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  have he : 2 * (Real.pi : ℂ) * Complex.I * (2 * (((ℓ : ℤ) * C.form γ y : ℤ) : ℂ)) /
      ((C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ)) =
      (C.corootPairing γ y : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [div_eq_iff (mul_ne_zero hn hℓ'), Int.cast_mul, Int.cast_natCast]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ))) * h'
  rw [he, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit hC in
/-- The Weyl group preserves the character. -/
theorem character_apply_apply (ℓ : ℕ) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    (x y : I → ℤ) : character C ℓ (w x) (w y) = character C ℓ x y := by
  rw [character, character, C.scaledWeightForm_apply_apply_of_mem_weylGroup hw]

omit hC in
/-- The alternant is symmetric. -/
theorem alternant_comm (ℓ : ℕ) (x y : I → ℤ) : alternant C ℓ x y = alternant C ℓ y x := by
  rw [alternant, alternant, ← finsum_comp_equiv (Equiv.inv C.weylGroup)]
  refine finsum_congr fun w => ?_
  have h := character_apply_apply ℓ (inv_mem w.2) x ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y)
  rw [Equiv.inv_apply, Subgroup.coe_inv, map_inv, Int.units_inv_eq_self,
    character_comm ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y), ← h]
  congr 2
  exact ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).symm_apply_apply y).symm

/-- The alternant changes by the sign of an element of the Weyl group. -/
theorem alternant_apply (ℓ : ℕ) {v : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hv : v ∈ C.weylGroup)
    (x y : I → ℤ) :
    alternant C ℓ (v x) y = ((LinearEquiv.det v : ℤˣ) : ℤ) * alternant C ℓ x y := by
  rw [alternant, alternant, ← finsum_comp_equiv (Equiv.mulRight (⟨v, hv⟩ : C.weylGroup)⁻¹),
    mul_finsum']
  · refine finsum_congr fun w => ?_
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Subgroup.coe_inv, LinearEquiv.mul_apply,
      map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
    rw [show (v⁻¹) (v x) = x from v.symm_apply_apply x]
    ring
  · have := hC.1.finite_weylGroup
    exact Set.toFinite _

omit hC in
/-- A root has a reflection in the Weyl group, of determinant minus one. -/
theorem exists_reflection_det {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ v ∈ C.weylGroup, LinearEquiv.det v = -1 ∧
      ∀ x, v x = x - C.corootPairing β x • C.toWeight β := by
  refine C.roots_induction (P := fun β => ∃ v ∈ C.weylGroup, LinearEquiv.det v = -1 ∧
    ∀ x, v x = x - C.corootPairing β x • C.toWeight β) (fun i => ?_) (fun i β _ h => ?_) hβ
  · refine ⟨_, C.simpleReflectionEquiv_mem i, C.det_simpleReflectionEquiv i, fun x => ?_⟩
    rw [simpleReflectionEquiv_apply, corootPairing_single_left, toWeight_single, simpleReflection]
  · obtain ⟨w, hw, hd, hwx⟩ := h
    refine ⟨C.simpleReflectionEquiv i * w * C.simpleReflectionEquiv i,
      mul_mem (mul_mem (C.simpleReflectionEquiv_mem i) hw) (C.simpleReflectionEquiv_mem i),
      ?_, fun x => ?_⟩
    · simp only [map_mul, det_simpleReflectionEquiv, hd, mul_neg, mul_one, neg_neg]
    · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hwx, map_sub, map_smul,
        corootPairing_rootReflection_left, toWeight_rootReflection,
        ← simpleReflectionEquiv_apply, ← simpleReflectionEquiv_apply]
      congr 1
      rw [simpleReflectionEquiv_apply, simpleReflectionEquiv_apply]
      exact C.simpleReflection_involutive i x

/-- **The alternant changes its sign under the reflections in the walls of the alcove.** -/
theorem alternant_wallMap {ℓ : ℕ} (hℓ : ℓ ≠ 0) (i : Option I) (x y : I → ℤ) :
    alternant C ℓ (wallMap C ℓ i x) y = -alternant C ℓ x y := by
  cases i with
  | some i =>
    have h : wallMap C (ℓ : ℤ) (some i) x = C.simpleReflectionEquiv i x := by
      rw [simpleReflectionEquiv_apply, wallMap, wallRoot, toWeight_single]
      rfl
    rw [h, alternant_apply hC ℓ (C.simpleReflectionEquiv_mem i), det_simpleReflectionEquiv,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
  | none =>
    obtain ⟨v, hv, hd, hvx⟩ := exists_reflection_det (highestRoot_mem hC)
    have h : wallMap C (ℓ : ℤ) none x = v x + (ℓ : ℤ) • C.toWeight C.highestRoot := by
      rw [hvx, wallMap, wallRoot, toWeight_neg, wallValue]
      module
    have h1 : alternant C ℓ (wallMap C ℓ none x) y = alternant C ℓ (v x) y := by
      refine finsum_congr fun w => ?_
      obtain ⟨c, hc⟩ := C.exists_apply_toWeight_eq w.2 C.highestRoot
      obtain ⟨γ, hγ, hnorm, hform⟩ := exists_mem_roots_form_apply w.2 (highestRoot_mem hC)
      have hcγ : (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (C.toWeight C.highestRoot) = C.toWeight γ := by
        rw [hc]
        refine congrArg C.toWeight (funext fun j => ?_)
        have h2 : C.form γ (C.toWeight c) = C.rootNorm C.highestRoot := by rw [← hc, hform]; rfl
        have h3 : C.rootNorm c = C.rootNorm C.highestRoot := by
          have h4 := C.scaledWeightForm_apply_apply_of_mem_weylGroup w.2 (C.toWeight C.highestRoot)
            (C.toWeight C.highestRoot)
          rw [hc, scaledWeightForm_toWeight_left, scaledWeightForm_toWeight_left] at h4
          exact mul_left_cancel₀ (C.index_pos hC.1).ne' h4
        have h5 : C.rootNorm (c - γ) = 0 := by
          rw [rootNorm_sub, C.form_toWeight_comm c γ, h2, h3, hnorm]
          ring
        exact congrFun (sub_eq_zero.mp (hC.1.eq_zero_of_rootNorm_eq_zero h5)) j
      rw [h, map_add, map_smul, hcγ, character_add_smul_toWeight hC hℓ hγ hnorm]
    rw [h1, alternant_apply hC ℓ hv, hd, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_mul]

/-- The alternant is the value of the Weyl alternant. -/
theorem lift_weylAlternant (ℓ : ℕ) (x y : I → ℤ) :
    AddMonoidAlgebra.lift ℤ ℂ (I → ℤ) (evalCharacter C ℓ y) (C.weylAlternant x) =
      alternant C ℓ x y := by
  have := hC.1.finite_weylGroup
  rw [weylAlternant, map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun w => ?_
  rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]
  rfl

/-- **The alternant of `ρ` does not vanish on the open alcove.** -/
theorem alternant_rho_ne_zero {ℓ : ℕ} {y : I → ℤ}
    (hy : ∀ i, 0 < wallValue C (ℓ : ℤ) i y) : alternant C ℓ C.rho y ≠ 0 := by
  rw [← lift_weylAlternant hC, hC.1.weylAlternant_rho_eq_prod, map_mul, map_prod]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun β hβ => ?_)
  · rw [AddMonoidAlgebra.lift_single, one_smul]
    exact Complex.exp_ne_zero _
  rw [map_sub, map_one, AddMonoidAlgebra.lift_single, one_smul, sub_ne_zero]
  intro h
  have hβ' : β ∈ C.positiveRoots := hC.1.finite_positiveRoots.mem_toFinset.mp hβ
  have hθ := hC.1.isGreatest_highestRoot hC.2.1
  have hpos : 0 < C.form β y := C.form_pos hβ'.2 (ne_zero_of_mem_roots hβ'.1) fun i => hy (some i)
  have hle := C.form_le_form_of_le (hθ.2 hβ'.1) (x := y) fun i => (hy (some i)).le
  have hpair := C.corootPairing_mul_rootNorm hθ.1 y
  have hN := C.rootNorm_pos_of_mem_roots hθ.1
  have hup : C.corootPairing C.highestRoot y < (ℓ : ℤ) := sub_pos.mp (hy none)
  have hℓ : (0 : ℤ) < ℓ := lt_of_le_of_lt
    (C.corootPairing_highestRoot_nonneg fun i => (hy (some i)).le) hup
  rw [evalCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ← toWeight_neg,
    character_toWeight hC, eq_comm, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hn' : -(2 * C.form β y) = n * (C.rootNorm C.highestRoot * ℓ) := by
    have hne : (C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hN.ne') (by exact_mod_cast hℓ.ne')
    rw [div_eq_iff hne, form_neg_left, Int.cast_neg] at hn
    have h2 : -(2 * (C.form β y : ℂ)) =
        (n : ℂ) * ((C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ)) :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
    exact_mod_cast h2
  have hlt : C.corootPairing C.highestRoot y * C.rootNorm C.highestRoot <
      ℓ * C.rootNorm C.highestRoot := mul_lt_mul_of_pos_right hup hN
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0 <;> nlinarith [mul_pos hN hℓ]

/-- **Distinctness of the characters.**  Two conjugates of weights of the open alcove with the
same character at the level are equal, by the same element of the Weyl group. -/
theorem eq_of_character_eq {ℓ : ℕ} {w w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    (hw' : w' ∈ C.weylGroup) {x x' : I → ℤ} (hx : ∀ i, 0 < wallValue C (ℓ : ℤ) i x)
    (hx' : ∀ i, 0 < wallValue C (ℓ : ℤ) i x')
    (h : ∀ y, character C ℓ (w x) y = character C ℓ (w' x') y) : w = w' ∧ x = x' := by
  have hℓ : (0 : ℤ) < ℓ := lt_of_le_of_lt
    (C.corootPairing_highestRoot_nonneg fun i => (hx (some i)).le) (sub_pos.mp (hx none))
  have hN : C.rootNorm C.highestRoot = 2 * C.lacingNumber := hC.rootNorm_highestRoot
  have hDpos : (0 : ℤ) < C.lacingNumber := by exact_mod_cast hC.2.1.lacingNumber_pos
  have hidx := C.index_pos hC.1
  -- the difference is a translation of the linkage
  obtain ⟨c, hc, hcv⟩ : ∃ c : I → ℤ,
      (∀ i, ((C.lacingNumber * ℓ : ℕ) : ℤ) ∣ c i * C.d i) ∧ C.toWeight c = w x - w' x' := by
    have hsw : ∀ y, ∃ n : ℤ, C.scaledWeightForm (w x - w' x') y =
        n * (C.index * C.lacingNumber * ℓ) := by
      intro y
      have h1 := h y
      have hne : (C.index : ℂ) * (C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hidx.ne')
          (Int.cast_ne_zero.2 (by omega))) (by exact_mod_cast hℓ.ne')
      rw [character, character, Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨n, hn⟩ := h1
      rw [div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne] at hn
      refine ⟨n, ?_⟩
      have h2 : 2 * (C.scaledWeightForm (w x) y : ℂ) = 2 * (C.scaledWeightForm (w' x') y : ℂ) +
          (n : ℂ) * ((C.index : ℂ) * (C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ)) :=
        mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
      rw [hN] at h2
      have h3 : 2 * C.scaledWeightForm (w x) y = 2 * C.scaledWeightForm (w' x') y +
          n * (C.index * (2 * C.lacingNumber) * ℓ) := by exact_mod_cast h2
      rw [sub_eq_add_neg, scaledWeightForm_add_left, scaledWeightForm_neg_left]
      linarith
    choose n hn using fun i : I => hsw (Pi.single i 1)
    have hd : ∀ i, (C.d i : ℤ) ∣ (C.lacingNumber : ℤ) := fun i =>
      Int.natCast_dvd_natCast.mpr (hC.d_dvd_lacingNumber i)
    choose e he using hd
    refine ⟨fun i => n i * e i * ℓ, fun i => ⟨n i, ?_⟩, ?_⟩
    · rw [Nat.cast_mul, he i]
      ring
    · have hadj : C.cartan.adjugate.mulVec (w x - w' x') =
          C.index • fun i => n i * e i * (ℓ : ℤ) := by
        funext i
        have h4 := hn i
        rw [scaledWeightForm_comm] at h4
        have h5 : C.scaledWeightForm (Pi.single i 1) (w x - w' x') =
            C.d i * C.cartan.adjugate.mulVec (w x - w' x') i := by
          rw [scaledWeightForm, ← Matrix.mulVec_mulVec, single_dotProduct, one_mul,
            Matrix.mulVec_diagonal]
        rw [h5] at h4
        refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne') ?_
        rw [h4, Pi.smul_apply, smul_eq_mul, he i]
        ring
      have h6 : C.toWeight (C.cartan.adjugate.mulVec (w x - w' x')) =
          C.index • (w x - w' x') := by
        rw [toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, index,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hadj, toWeight_smul] at h6
      exact smul_right_injective _ hidx.ne' h6
  have hmem : ∀ v : I → ℤ, (∀ i, 0 < wallValue C (ℓ : ℤ) i v) →
      v - C.rho ∈ C.alcove (C.lacingNumber * ℓ) := by
    intro v hv
    rw [alcove, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hC.2.1.lacingNumber_pos]
    refine ⟨hC.1, hC.2.1, fun i => ?_, ?_⟩
    · have := hv (some i)
      simp only [wallValue] at this
      simp only [Pi.sub_apply, rho]
      omega
    · rw [sub_add_cancel]
      exact sub_pos.mp (hv none)
  obtain ⟨c', hc', hwc⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw') hc
  have heq : x' - C.rho + C.rho = (w'⁻¹ * w) (x - C.rho + C.rho) + C.toWeight (-c') := by
    have h1 : w'⁻¹ (w' x') = x' := w'.symm_apply_apply x'
    rw [sub_add_cancel, sub_add_cancel, toWeight_neg, ← hwc, hcv, map_sub, h1,
      LinearEquiv.mul_apply]
    abel
  obtain ⟨h1, h2⟩ := hC.eq_one_and_toWeight_eq_zero_of_mem_alcove (mul_mem (inv_mem hw') hw)
    (fun i => by rw [Pi.neg_apply, neg_mul]; exact (hc' i).neg_right) heq (hmem x hx) (hmem x' hx')
  rw [h1, h2, add_zero, LinearEquiv.coe_one, id_eq, sub_add_cancel, sub_add_cancel] at heq
  exact ⟨(inv_mul_eq_one.mp h1).symm, heq.symm⟩

end Verlinde.AlcoveComplex
