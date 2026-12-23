/-
The hermitian space of normal vectors in genus one.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.Walker.LensSpace.Torus

/-!
# The hermitian form of a torus

For a character with the values `exp (i α)` and `exp (i β)` at the generators, the hermitian form of
the cup product on the crossed homomorphisms has simple coordinates, wherever `cos ((α + β) / 2)` is
not zero.

## Main results

* `Torus.hermitianForm_frame`: the form is `i (r conj s' - s conj r')` in the coordinates `r`, `s`
  of `frameZero` and `frameOne`.  So the Lagrangian subspaces are the real lines.
* `Torus.isGraph_of_apply_eq_zero`: the line of the crossed homomorphisms that vanish at an element
  is a graph in a unitary frame.
-/

open Matrix Set
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker.Torus

variable {F : Type*} [Group F]

variable (c : FreeGroupBasis (Fin (2 * 1)) F)

/-- Linear combinations of crossed homomorphisms are crossed homomorphisms. -/
theorem isCrossed_add {χ : F →* Circle} {z w : F → ℂ} (hz : IsCrossed χ z) (hw : IsCrossed χ w)
    (u v : ℂ) : IsCrossed χ (u • z + v • w) := by
  intro γ δ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz γ δ, hw γ δ]
  ring

/-- A crossed homomorphism is determined by its values at the generators. -/
theorem isCrossed_ext {χ : F →* Circle} {z w : F → ℂ} (hz : IsCrossed χ z) (hw : IsCrossed χ w)
    (h : ∀ i, z (c i) = w (c i)) : z = w :=
  crossed_ext c hz hw h

/-- The normal vectors of the representations that extend to a solid torus are the crossed
homomorphisms that vanish at the boundary of a disc. -/
theorem normalVectors_solidTorus {n : Fin (2 * 1) → ℤ} {i j : Fin (2 * 1)} (hi : n i = 1)
    (hij : i ≠ j) {χ : F →* Circle} (hχ : abelianRep χ ∈ solidTorus c n) :
    normalVectors (solidTorus c n) χ = {z | IsCrossed χ z ∧ z (c j * c i ^ (-n j)) = 0} :=
  Set.ext fun _ => exists_curve_iff c hi hij hχ

/-- The hermitian form in terms of the values at the generators. -/
theorem hermitianForm_eq {χ : F →* Circle} {z w : F → ℂ} (hz : IsCrossed χ z)
    (hw : IsCrossed χ w) :
    hermitianForm (fun _ : Fin 1 => c 0) (fun _ => c 1) χ z w =
      Complex.I / 2 * (((χ (c 1) : ℂ) ^ 2 - ((χ (c 1) : ℂ) ^ 2)⁻¹) * (z (c 0) * conj (w (c 0))) +
        (((χ (c 0) : ℂ) ^ 2)⁻¹ - 1 + (χ (c 1) : ℂ) ^ 2 +
          ((χ (c 0) : ℂ) ^ 2)⁻¹ * (χ (c 1) : ℂ) ^ 2) * (z (c 0) * conj (w (c 1))) +
        (1 - (χ (c 0) : ℂ) ^ 2 - ((χ (c 1) : ℂ) ^ 2)⁻¹ -
          (χ (c 0) : ℂ) ^ 2 * ((χ (c 1) : ℂ) ^ 2)⁻¹) * (z (c 1) * conj (w (c 0))) +
        (((χ (c 0) : ℂ) ^ 2)⁻¹ - (χ (c 0) : ℂ) ^ 2) * (z (c 1) * conj (w (c 1)))) := by
  have hA : (χ (c 0) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hB : (χ (c 1) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hc : ∀ γ, conj (χ γ : ℂ) = (χ γ : ℂ)⁻¹ := fun γ => (Circle.coe_inv_eq_conj _).symm
  simp [hermitianForm, cupForm, cup, SU2Rep.commutatorProd, isCrossed_one hz, isCrossed_one hw,
    isCrossed_inv hz, isCrossed_inv hw, hz _ _, hw _ _, hc]
  field_simp
  ring

/-- In genus one, the crossed homomorphisms that vanish at `γ` are the graph of the number `u`, if
`e₀ + u e₁` vanishes there. -/
theorem isGraph_of_apply_eq_zero {χ : F →* Circle} {γ : F} {e : Fin 1 ⊕ Fin 1 → F → ℂ}
    (he : ∀ k, IsCrossed χ (e k))
    (hdet : e (.inl 0) (c 0) * e (.inr 0) (c 1) - e (.inl 0) (c 1) * e (.inr 0) (c 0) ≠ 0)
    (hγ : ∃ z, IsCrossed χ z ∧ z γ ≠ 0) {u : Circle} (h : e (.inl 0) γ + u * e (.inr 0) γ = 0) :
    IsGraph e (unitaryOne u) {z | IsCrossed χ z ∧ z γ = 0} := by
  have hspan : ∀ z, IsCrossed χ z → ∃ x y : ℂ, z = x • e (.inl 0) + y • e (.inr 0) := by
    intro z hz
    refine ⟨(z (c 0) * e (.inr 0) (c 1) - z (c 1) * e (.inr 0) (c 0)) /
      (e (.inl 0) (c 0) * e (.inr 0) (c 1) - e (.inl 0) (c 1) * e (.inr 0) (c 0)),
      (e (.inl 0) (c 0) * z (c 1) - e (.inl 0) (c 1) * z (c 0)) /
      (e (.inl 0) (c 0) * e (.inr 0) (c 1) - e (.inl 0) (c 1) * e (.inr 0) (c 0)),
      crossed_ext c hz (isCrossed_add (he _) (he _) _ _) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    all_goals
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]
      ring
  have hne : e (.inr 0) γ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at h
    obtain ⟨z, hz, hzγ⟩ := hγ
    obtain ⟨x, y, rfl⟩ := hspan z hz
    exact hzγ (by simp [h, h0])
  ext z
  simp only [mem_ofPred_eq, mem_range, Fin.sum_univ_one, unitaryOne, mulVec_diagonal]
  constructor
  · rintro ⟨hz, h0⟩
    obtain ⟨x, y, rfl⟩ := hspan z hz
    refine ⟨fun _ => x, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hy : y = u * x := mul_right_cancel₀ hne (by linear_combination h0 - x * h)
    rw [hy]
  · rintro ⟨y, rfl⟩
    refine ⟨isCrossed_add (he _) (he _) _ _, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination y 0 * h

section Coordinates

/-- The value at the first generator of the crossed homomorphism with the coordinates `r`, `s`, for
the character with the values `p q` and `p / q`. -/
def frameZero (p q r s : ℂ) : ℂ :=
  p * q * ((((p + p⁻¹) ^ 2 + q ^ 2 - q⁻¹ ^ 2) * r + ((p * q) ^ 2 - (p * q)⁻¹ ^ 2) * s) /
    (2 * (p + p⁻¹)))

/-- The value at the second generator of the crossed homomorphism with the coordinates `r`, `s`, for
the character with the values `p q` and `p / q`. -/
def frameOne (p q r s : ℂ) : ℂ :=
  p * q⁻¹ * ((((p * q⁻¹) ^ 2 - (p⁻¹ * q) ^ 2) * r + ((p + p⁻¹) ^ 2 - q ^ 2 + q⁻¹ ^ 2) * s) /
    (2 * (p + p⁻¹)))

/-- The first value is linear in the coordinates. -/
theorem frameZero_add (p q r s r' s' u : ℂ) :
    frameZero p q r s + u * frameZero p q r' s' = frameZero p q (r + u * r') (s + u * s') := by
  simp only [frameZero]
  ring

/-- The second value is linear in the coordinates. -/
theorem frameOne_add (p q r s r' s' u : ℂ) :
    frameOne p q r s + u * frameOne p q r' s' = frameOne p q (r + u * r') (s + u * s') := by
  simp only [frameOne]
  ring

/-- The number `p + p⁻¹` vanishes only if `p² = -1`. -/
theorem add_inv_ne_zero {p : ℂ} (hp0 : p ≠ 0) (hp : p ^ 2 + 1 ≠ 0) : p + p⁻¹ ≠ 0 := by
  intro h
  apply hp
  field_simp at h
  linear_combination h

/-- On the unit circle, conjugation is inversion. -/
theorem circle_conj (u : Circle) : conj (u : ℂ) = (u : ℂ)⁻¹ := (Circle.coe_inv_eq_conj _).symm

/-- The hermitian form in the coordinates. -/
theorem hermitianForm_frame {χ : F →* Circle} {p q : Circle} (hp : (p : ℂ) ^ 2 + 1 ≠ 0)
    (h0 : χ (c 0) = p * q) (h1 : χ (c 1) = p * q⁻¹) (r s r' s' : ℂ) :
    hermitianForm (fun _ : Fin 1 => c 0) (fun _ => c 1) χ
      (crossed c χ (frameZero p q r s) (frameOne p q r s))
      (crossed c χ (frameZero p q r' s') (frameOne p q r' s')) =
        Complex.I * (r * conj s' - s * conj r') := by
  have hp0 : (p : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hq0 : (q : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hp' := add_inv_ne_zero hp0 hp
  have hp'' : 1 + (p : ℂ) ^ 2 ≠ 0 := by rwa [add_comm]
  rw [hermitianForm_eq c (crossed_mul c _ _ _) (crossed_mul c _ _ _)]
  simp only [crossed_zero, crossed_one, h0, h1, frameZero, frameOne, map_mul, map_add,
    map_sub, map_div₀, map_pow, map_inv₀, circle_conj, Circle.coe_mul, Circle.coe_inv, inv_inv,
    map_ofNat]
  generalize conj r' = r''
  generalize conj s' = s''
  generalize (p : ℂ) = p at *
  generalize (q : ℂ) = q at *
  field_simp
  ring

end Coordinates

end ComparisonTheorems.Walker.Torus
