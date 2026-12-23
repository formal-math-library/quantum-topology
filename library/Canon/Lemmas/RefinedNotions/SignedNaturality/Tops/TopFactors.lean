/-
The factor by which the product of two free tops differs from a free top.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.MarkedHomology
import Mathlib.Algebra.GroupWithZero.Associated

/-!
# Factors of products of free tops

Let a product of complexes with marked chains keep marked cycles, and let all three complexes have a
free top.  Then the product of two free tops is a multiple of a free top, up to a boundary, and the
factor is unique up to a unit.  Products of free tops are free tops exactly when the factor is a
unit.  For products that are associative up to boundaries and units the products of the two factors
of either bracketing agree, up to a unit.

## Main definitions

* `RefinedNotions.SignedNaturality.HasFactor`: the factors.

## Main results

* `RefinedNotions.SignedNaturality.HasFactor.isPerfect_iff`: free tops and units.
* `RefinedNotions.SignedNaturality.HasFactor.associated_mul`: the two bracketings.
-/

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {R : Type*} [CommRing R]

section Three

variable {C₁ C₂ C₃ : Type*} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup C₃] [Module R C₃]

/-- The product of two free tops is `q` times a free top, up to a boundary. -/
def HasFactor (d₁ : C₁ →ₗ[R] C₁) (T₁ : Submodule R C₁) (d₂ : C₂ →ₗ[R] C₂) (T₂ : Submodule R C₂)
    (d₃ : C₃ →ₗ[R] C₃) (T₃ : Submodule R C₃) (m : C₁ →ₗ[R] C₂ →ₗ[R] C₃) (q : R) : Prop :=
  ∃ s t w, IsFreeTop d₁ T₁ s ∧ IsFreeTop d₂ T₂ t ∧ IsFreeTop d₃ T₃ w ∧
    m s t - q • w ∈ LinearMap.range d₃

variable {d₁ : C₁ →ₗ[R] C₁} {T₁ : Submodule R C₁} {d₂ : C₂ →ₗ[R] C₂} {T₂ : Submodule R C₂}
  {d₃ : C₃ →ₗ[R] C₃} {T₃ : Submodule R C₃} {m : C₁ →ₗ[R] C₂ →ₗ[R] C₃}
  (hm : IsMarkedProduct d₁ T₁ d₂ T₂ d₃ T₃ m) {q q' : R}

include hm

/-- Products of free tops have a factor. -/
theorem IsMarkedProduct.exists_hasFactor {s : C₁} {t : C₂} {w : C₃} (hs : IsFreeTop d₁ T₁ s)
    (ht : IsFreeTop d₂ T₂ t) (hw : IsFreeTop d₃ T₃ w) :
    ∃ q, HasFactor d₁ T₁ d₂ T₂ d₃ T₃ m q :=
  have ⟨h, h0⟩ := hm.mem_and_eq_zero hs.mem hs.map_eq_zero ht.mem ht.map_eq_zero
  have ⟨q, hq⟩ := hw.exists_sub_smul_mem_range _ h h0
  ⟨q, s, t, w, hs, ht, hw, hq⟩

/-- Any free tops have the factor, up to a unit. -/
theorem HasFactor.exists_unit (h : HasFactor d₁ T₁ d₂ T₂ d₃ T₃ m q) {s : C₁} {t : C₂} {w : C₃}
    (hs : IsFreeTop d₁ T₁ s) (ht : IsFreeTop d₂ T₂ t) (hw : IsFreeTop d₃ T₃ w) :
    ∃ u : Rˣ, m s t - (u * q) • w ∈ LinearMap.range d₃ := by
  obtain ⟨s', t', w', hs', ht', hw', h⟩ := h
  obtain ⟨a, ha⟩ := hs.exists_unit hs'
  obtain ⟨b, hb⟩ := ht.exists_unit ht'
  obtain ⟨c, hc⟩ := hw'.exists_unit hw
  have h₁ := (hm.right ht.mem ht.map_eq_zero).mem_range (s := s - a • s')
    (sub_mem hs.mem (Submodule.smul_mem _ (a : R) hs'.mem))
    (by rw [map_sub, Units.smul_def, map_smul, hs.map_eq_zero, hs'.map_eq_zero]; simp) ha
  have h₂ := (hm.left hs'.mem hs'.map_eq_zero).mem_range (s := t - b • t')
    (sub_mem ht.mem (Submodule.smul_mem _ (b : R) ht'.mem))
    (by rw [map_sub, Units.smul_def, map_smul, ht.map_eq_zero, ht'.map_eq_zero]; simp) hb
  refine ⟨a * b * c, ?_⟩
  have := add_mem (add_mem h₁ (Submodule.smul_mem _ (a : R) h₂)) (add_mem
    (Submodule.smul_mem _ (a * b : R) h) (Submodule.smul_mem _ (a * b * q : R) hc))
  convert this using 1
  simp only [Units.smul_def, map_sub, map_smul, LinearMap.flip_apply, Units.val_mul]
  module

omit hm in
/-- Factors up to a unit. -/
theorem HasFactor.of_associated (h : HasFactor d₁ T₁ d₂ T₂ d₃ T₃ m q) (hq : Associated q q') :
    HasFactor d₁ T₁ d₂ T₂ d₃ T₃ m q' := by
  obtain ⟨s, t, w, hs, ht, hw, h⟩ := h
  obtain ⟨u, rfl⟩ := hq
  have e : (u : R) • (↑u⁻¹ : R) • w = w := by rw [smul_smul, Units.mul_inv, one_smul]
  refine ⟨s, t, (↑u⁻¹ : R) • w, hs, ht, (hw.of_sub_smul_mem_range (q := u)
    (Submodule.smul_mem _ _ hw.mem) ?_ ?_).1, by rwa [mul_smul, e]⟩
  · rw [map_smul, hw.map_eq_zero, smul_zero]
  · rw [e, sub_self]
    exact zero_mem _

/-- **Products of free tops are free tops** exactly when the factor is a unit. -/
theorem HasFactor.isPerfect_iff (h : HasFactor d₁ T₁ d₂ T₂ d₃ T₃ m q) :
    IsPerfect d₁ T₁ d₂ T₂ d₃ T₃ m ↔ IsUnit q := by
  constructor
  · obtain ⟨s, t, w, hs, ht, hw, h⟩ := h
    exact fun h' => ((h' s t hs ht).of_sub_smul_mem_range hw.mem hw.map_eq_zero h).2
  · rintro ⟨v, rfl⟩ s t hs ht
    obtain ⟨-, -, w, -, -, hw, -⟩ := id h
    obtain ⟨u, hu⟩ := h.exists_unit hm hs ht hw
    obtain ⟨hst, h0⟩ := hm.mem_and_eq_zero hs.mem hs.map_eq_zero ht.mem ht.map_eq_zero
    refine (hw.of_sub_smul_mem_range hst h0 (q := ↑(u * v)⁻¹) ?_).1
    have := Submodule.smul_mem _ (-(↑(u * v)⁻¹ : R)) hu
    convert this using 1
    rw [smul_sub, smul_smul, neg_mul, ← Units.val_mul, Units.inv_mul]
    module

end Three

section Four

variable {C₁₂ C₂₃ C₃₄ C₁₃ C₂₄ C₁₄ : Type*} [AddCommGroup C₁₂] [Module R C₁₂] [AddCommGroup C₂₃]
  [Module R C₂₃] [AddCommGroup C₃₄] [Module R C₃₄] [AddCommGroup C₁₃] [Module R C₁₃]
  [AddCommGroup C₂₄] [Module R C₂₄] [AddCommGroup C₁₄] [Module R C₁₄]
  {d₁₂ : C₁₂ →ₗ[R] C₁₂} {T₁₂ : Submodule R C₁₂} {d₂₃ : C₂₃ →ₗ[R] C₂₃} {T₂₃ : Submodule R C₂₃}
  {d₃₄ : C₃₄ →ₗ[R] C₃₄} {T₃₄ : Submodule R C₃₄} {d₁₃ : C₁₃ →ₗ[R] C₁₃} {T₁₃ : Submodule R C₁₃}
  {d₂₄ : C₂₄ →ₗ[R] C₂₄} {T₂₄ : Submodule R C₂₄} {d₁₄ : C₁₄ →ₗ[R] C₁₄} {T₁₄ : Submodule R C₁₄}
  {m₁₂₃ : C₁₂ →ₗ[R] C₂₃ →ₗ[R] C₁₃} {m₁₃₄ : C₁₃ →ₗ[R] C₃₄ →ₗ[R] C₁₄}
  {m₂₃₄ : C₂₃ →ₗ[R] C₃₄ →ₗ[R] C₂₄} {m₁₂₄ : C₁₂ →ₗ[R] C₂₄ →ₗ[R] C₁₄} {q₁ q₂ q₃ q₄ : R}

/-- **The two bracketings**: the products of the factors agree up to a unit. -/
theorem HasFactor.associated_mul (p₁₂₃ : IsMarkedProduct d₁₂ T₁₂ d₂₃ T₂₃ d₁₃ T₁₃ m₁₂₃)
    (p₁₃₄ : IsMarkedProduct d₁₃ T₁₃ d₃₄ T₃₄ d₁₄ T₁₄ m₁₃₄)
    (p₂₃₄ : IsMarkedProduct d₂₃ T₂₃ d₃₄ T₃₄ d₂₄ T₂₄ m₂₃₄)
    (p₁₂₄ : IsMarkedProduct d₁₂ T₁₂ d₂₄ T₂₄ d₁₄ T₁₄ m₁₂₄)
    (hassoc : ∀ s t r, IsFreeTop d₁₂ T₁₂ s → IsFreeTop d₂₃ T₂₃ t → IsFreeTop d₃₄ T₃₄ r →
      ∃ (u : Rˣ) (r' : C₃₄), IsFreeTop d₃₄ T₃₄ r' ∧
        m₁₃₄ (m₁₂₃ s t) r - u • m₁₂₄ s (m₂₃₄ t r') ∈ LinearMap.range d₁₄)
    (h₁ : HasFactor d₁₂ T₁₂ d₂₃ T₂₃ d₁₃ T₁₃ m₁₂₃ q₁)
    (h₂ : HasFactor d₁₃ T₁₃ d₃₄ T₃₄ d₁₄ T₁₄ m₁₃₄ q₂)
    (h₃ : HasFactor d₂₃ T₂₃ d₃₄ T₃₄ d₂₄ T₂₄ m₂₃₄ q₃)
    (h₄ : HasFactor d₁₂ T₁₂ d₂₄ T₂₄ d₁₄ T₁₄ m₁₂₄ q₄) : Associated (q₁ * q₂) (q₃ * q₄) := by
  obtain ⟨s, t, x, hs, ht, hx, h₁⟩ := h₁
  obtain ⟨-, r, z, -, hr, hz, -⟩ := id h₂
  obtain ⟨-, -, y, -, -, hy, -⟩ := id h₃
  obtain ⟨u, r', hr', hu⟩ := hassoc s t r hs ht hr
  obtain ⟨b, hb⟩ := h₂.exists_unit p₁₃₄ hx hr hz
  obtain ⟨c, hc⟩ := h₃.exists_unit p₂₃₄ ht hr' hy
  obtain ⟨d, hd⟩ := h₄.exists_unit p₁₂₄ hs hy hz
  obtain ⟨i, i0⟩ := p₁₂₃.mem_and_eq_zero hs.mem hs.map_eq_zero ht.mem ht.map_eq_zero
  obtain ⟨j, j0⟩ := p₂₃₄.mem_and_eq_zero ht.mem ht.map_eq_zero hr'.mem hr'.map_eq_zero
  have e₁ := (p₁₃₄.right hr.mem hr.map_eq_zero).mem_range
    (sub_mem i (Submodule.smul_mem _ q₁ hx.mem))
    (by rw [map_sub, map_smul, i0, hx.map_eq_zero, smul_zero, sub_zero]) h₁
  have e₂ := (p₁₂₄.left hs.mem hs.map_eq_zero).mem_range
    (sub_mem j (Submodule.smul_mem _ (c * q₃ : R) hy.mem))
    (by rw [map_sub, map_smul, j0, hy.map_eq_zero, smul_zero, sub_zero]) hc
  have := hz.eq_zero_of_smul_mem_range (b * (q₁ * q₂) - u * c * d * (q₃ * q₄)) (by
    have := add_mem (sub_mem hu (add_mem e₁ (Submodule.smul_mem _ q₁ hb))) (add_mem
      (Submodule.smul_mem _ (u : R) e₂) (Submodule.smul_mem _ (u * (c * q₃) : R) hd))
    convert this using 1
    simp only [Units.smul_def, map_sub, map_smul, LinearMap.flip_apply]
    module)
  refine ⟨b * (u * c * d)⁻¹, ?_⟩
  rw [Units.val_mul, ← mul_assoc, mul_comm _ (b : R), sub_eq_zero.1 this, mul_right_comm,
    ← Units.val_mul, ← Units.val_mul, Units.mul_inv, one_mul]

end Four

/-- Factors of a product followed by a bijective map of complexes. -/
theorem HasFactor.comp {C₁ C₂ C₃ C₄ : Type*} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂]
    [Module R C₂] [AddCommGroup C₃] [Module R C₃] [AddCommGroup C₄] [Module R C₄]
    {d₁ : C₁ →ₗ[R] C₁} {T₁ : Submodule R C₁} {d₂ : C₂ →ₗ[R] C₂} {T₂ : Submodule R C₂}
    {d₃ : C₃ →ₗ[R] C₃} {T₃ : Submodule R C₃} {d₄ : C₄ →ₗ[R] C₄} {T₄ : Submodule R C₄}
    {m : C₁ →ₗ[R] C₂ →ₗ[R] C₃} {m' : C₁ →ₗ[R] C₂ →ₗ[R] C₄} {φ : C₃ →ₗ[R] C₄} {q : R}
    (h : HasFactor d₁ T₁ d₂ T₂ d₃ T₃ m q) (hφ : Function.Bijective φ)
    (hd : ∀ s, d₄ (φ s) = φ (d₃ s)) (hT : ∀ s, φ s ∈ T₄ ↔ s ∈ T₃) (hm : ∀ s t, m' s t = φ (m s t)) :
    HasFactor d₁ T₁ d₂ T₂ d₄ T₄ m' q := by
  obtain ⟨s, t, w, hs, ht, hw, b, hb⟩ := h
  exact ⟨s, t, φ w, hs, ht, hw.map hφ hd hT, φ b, by rw [hd, hb, hm, map_sub, map_smul]⟩

end RefinedNotions.SignedNaturality
