/-
Clean meetings and twists in terms of the unitary matrices of the normal vectors.
-/
import Canon.Lemmas.Walker.Turning.Argument
import Canon.Lemmas.Walker.Turning.Meet
import Canon.Lemmas.Walker.Turning.TwistProd

/-!
# Clean meetings and twists in coordinates

At a character with a given logarithm the normal vectors of two sets of representations are given by
two unitary matrices `V` and `W`.  Their common vectors are given by the fixed vectors of `W⁻¹ V`.
So the two sets meet cleanly if and only if this matrix has no other fixed vectors than the
multiples of one, which comes from conjugation.  A twist of the first set multiplies `W⁻¹ V` by a
transvection.

## Main results

* `ComparisonTheorems.Walker.HasMatrix.meetCleanly_iff`
* `ComparisonTheorems.Walker.HasMatrix.mulVec_transvection`
-/

open Matrix Complex
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {v : Additive F →+ ℝ}

/-- A crossed homomorphism is determined by its coordinates. -/
theorem eq_of_coordinate_eq {B : FreeGroupBasis (Fin g ⊕ Fin g) F} (ha : a = fun i => B (.inl i))
    (hb : b = fun i => B (.inr i)) {z w : F → ℂ} (hz : IsCrossed (character v) z)
    (hw : IsCrossed (character v) w) (h : coordinate a b v 1 z = coordinate a b v 1 w)
    (h' : coordinate a b v (-1) z = coordinate a b v (-1) w) : z = w := by
  subst ha hb
  have hzw : IsCrossed (character v) (z - w) := fun γ δ => by
    simp only [Pi.sub_apply, hz γ δ, hw γ δ]
    ring
  refine sub_eq_zero.1 (eq_zero_of_hermitianForm_eq_zero B hzw fun y hy => ?_)
  rw [hermitianForm_eq_coordinate hzw hy, map_sub, map_sub, h, h', sub_self, sub_self,
    dotProduct_zero, dotProduct_zero, sub_self]

/-- **Clean meetings** in terms of the matrices of the two spaces of normal vectors. -/
theorem HasMatrix.meetCleanly_iff {B : FreeGroupBasis (Fin g ⊕ Fin g) F}
    (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
    {Q Q' : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {V W : unitaryGroup (Fin g) ℂ}
    (hV : HasMatrix a b v V.1 (normalVectors Q (character v)))
    (hW : HasMatrix a b v W.1 (normalVectors Q' (character v)))
    (hQ : (fun γ => (character v γ : ℂ) ^ 2 - 1) ∈ normalVectors Q (character v))
    (hQ' : (fun γ => (character v γ : ℂ) ^ 2 - 1) ∈ normalVectors Q' (character v)) :
    MeetCleanly Q Q' (character v) ↔ IsFixedProjection (W⁻¹ * V).1
      (lineProjection (coordinate a b v 1 fun γ => (character v γ : ℂ) ^ 2 - 1)) := by
  set c : F → ℂ := fun γ => (character v γ : ℂ) ^ 2 - 1 with hc
  have hfix : ∀ y : Fin g → ℂ, (W⁻¹ * V).1 *ᵥ y = y ↔ V.1 *ᵥ y = W.1 *ᵥ y := fun y => by
    have h1 : (W⁻¹ * V).1 *ᵥ y = W⁻¹.1 *ᵥ (V.1 *ᵥ y) := (mulVec_mulVec _ _ _).symm
    have h2 : ∀ x : Fin g → ℂ, W⁻¹.1 *ᵥ (W.1 *ᵥ x) = x := fun x => by
      have h3 : W⁻¹.1 * W.1 = 1 := congrArg Subtype.val (inv_mul_cancel W)
      rw [mulVec_mulVec, h3, one_mulVec]
    have h4 : ∀ x : Fin g → ℂ, W.1 *ᵥ (W⁻¹.1 *ᵥ x) = x := fun x => by
      have h3 : W.1 * W⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel W)
      rw [mulVec_mulVec, h3, one_mulVec]
    rw [h1]
    exact ⟨fun h => by rw [← h4 (V.1 *ᵥ y), h], fun h => by rw [h, h2]⟩
  rw [isFixedProjection_lineProjection_iff ((hfix _).2 ((hV.2 c hQ).symm.trans (hW.2 c hQ')))]
  simp only [hfix]
  -- a function in one of the two spaces is determined by its first coordinates
  have hx : ∀ {Q V}, HasMatrix a b v V (normalVectors Q (character v)) →
      ∀ {z w}, z ∈ normalVectors Q (character v) → IsCrossed (character v) w →
        coordinate a b v 1 z = coordinate a b v 1 w →
          coordinate a b v (-1) w = V *ᵥ coordinate a b v 1 w → z = w := fun hV z w hz hw h h' =>
    eq_of_coordinate_eq ha hb (isCrossed_of_mem_normalVectors hz) hw h (by rw [hV.2 z hz, h', h])
  constructor
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ : y ∈ coordinate a b v 1 '' normalVectors Q (character v) := by
      rw [hV.1]; trivial
    obtain ⟨w, hw, hwz⟩ : coordinate a b v 1 z ∈
        coordinate a b v 1 '' normalVectors Q' (character v) := by
      rw [hW.1]; trivial
    obtain rfl : w = z := hx hW hw (isCrossed_of_mem_normalVectors hz) hwz (by rw [hV.2 z hz, hy])
    obtain ⟨r, rfl⟩ := (h.le ⟨hz, hw⟩ : w ∈ _)
    exact ⟨r, map_smul (coordinate a b v 1) r c⟩
  · intro h
    refine Set.Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hz'⟩
      obtain ⟨r, hr⟩ := h (coordinate a b v 1 z) (by rw [← hV.2 z hz, hW.2 z hz'])
      refine ⟨r, (hx hV hz ((isCrossed_sq_sub_one _).smul r)
        (hr.trans (map_smul _ r c).symm) ?_).symm⟩
      rw [map_smul, map_smul, hV.2 c hQ, mulVec_smul]
    · rintro _ ⟨r, rfl⟩
      have hr : IsCrossed (character v) (r • c) := (isCrossed_sq_sub_one _).smul r
      have hm : ∀ {Q V}, HasMatrix a b v V (normalVectors Q (character v)) →
          c ∈ normalVectors Q (character v) → r • c ∈ normalVectors Q (character v) :=
          fun {Q V} hV hc => by
        obtain ⟨z, hz, h1⟩ : coordinate a b v 1 (r • c) ∈
            coordinate a b v 1 '' normalVectors Q (character v) := by
          rw [hV.1]; trivial
        rwa [← hx hV hz hr h1 (by rw [map_smul, map_smul, hV.2 c hc, mulVec_smul])]
      exact ⟨hm hV hQ, hm hW hQ'⟩

/-- Unitary matrices keep the inner product. -/
theorem star_mulVec_dotProduct_mulVec (W : unitaryGroup (Fin g) ℂ) (x y : Fin g → ℂ) :
    star (W.1 *ᵥ x) ⬝ᵥ (W.1 *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    (mem_unitaryGroup_iff').1 W.2, one_mulVec]

/-- **Twists** in terms of the matrices: if a transvection along `e` moves the space `L` to `L'`,
the matrix of `L'` sends the first component of a moved vector to the second one. -/
theorem HasMatrix.mulVec_transvection {L L' : Set (F → ℂ)} {V V' : unitaryGroup (Fin g) ℂ}
    (hV : HasMatrix a b v V.1 L) (hV' : HasMatrix a b v V'.1 L')
    (hL : ∀ z ∈ L, IsCrossed (character v) z) {e : F → ℂ} (he : IsCrossed (character v) e) {r : ℝ}
    (h : ∀ z ∈ L, z + (I * r * hermitianForm a b (character v) z e) • e ∈ L')
    (W : unitaryGroup (Fin g) ℂ) {p q : Fin g → ℂ} (hp : p = coordinate a b v 1 e)
    (hq : q = W⁻¹.1 *ᵥ coordinate a b v (-1) e) (x : Fin g → ℂ) :
    (W⁻¹ * V').1 *ᵥ (x + (I * r * (star p ⬝ᵥ x - star q ⬝ᵥ ((W⁻¹ * V).1 *ᵥ x))) • p) =
      (W⁻¹ * V).1 *ᵥ x + (I * r * (star p ⬝ᵥ x - star q ⬝ᵥ ((W⁻¹ * V).1 *ᵥ x))) • q := by
  obtain ⟨z, hz, rfl⟩ : x ∈ coordinate a b v 1 '' L := by rw [hV.1]; trivial
  have hm : ∀ (V : unitaryGroup (Fin g) ℂ) x, (W⁻¹ * V).1 *ᵥ x = W⁻¹.1 *ᵥ (V.1 *ᵥ x) := fun V x =>
    (mulVec_mulVec _ _ _).symm
  have h1 := hV'.2 _ (h z hz)
  rw [hermitianForm_eq_coordinate (hL z hz) he, map_add, map_add, map_smul, map_smul, hV.2 z hz,
    ← star_mulVec_dotProduct_mulVec W⁻¹ (coordinate a b v (-1) e), ← hp, ← hq] at h1
  rw [hm V', hm V, ← h1, mulVec_add, mulVec_smul, hq]

end ComparisonTheorems.Walker

end
