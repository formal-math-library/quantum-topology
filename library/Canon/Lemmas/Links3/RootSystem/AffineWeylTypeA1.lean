/-
Sums over the affine Weyl group of type `A₁`.
-/
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Published3.RootSystem.AffineWeylGroup
import Canon.RootSystem.Alcove

/-!
# The affine Weyl group of type `A₁`

For the datum of `𝔰𝔩₂` a weight is one integer, the affine Weyl group at a root of unity of order
`2 ℓ` consists of the maps `x ↦ ± x + 2 ℓ c`, and its dot action on a weight `z` with
`0 ≤ z ≤ ℓ - 2` has exactly two images between `0` and `2 ℓ - 2`: the weight `z` itself and
`2 ℓ - 2 - z`.

## Main results

* `exists_forall_apply_eq`, `exists_reflection_mul`: the elements of the group.
* `finsum_eq`: a sum over the group whose terms vanish unless `w · z` lies between `0` and
  `2 ℓ - 2` has two terms.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Published3.Links.AffineWeylTypeA1

variable {ℓ : ℕ}

/-- A weight of type `A₁` is the vector of its coordinate. -/
theorem eq_vec (x : Fin 1 → ℤ) : x = ![x 0] := by
  funext i
  fin_cases i
  rfl

/-- At a root of unity of order `2 ℓ` the number `l′` is `ℓ`. -/
theorem signOrder_eq (ℓ : ℕ) (i : Fin 1) : RootOfUnity.signOrder (typeA 1) (2 * ℓ) i = ℓ := by
  rw [RootOfUnity.signOrder, show (typeA 1).d i = 1 from rfl, Nat.gcd_one_right, Nat.div_one,
    reducedOrder, if_neg (Nat.not_odd_iff_even.2 (even_two_mul ℓ)),
    Nat.mul_div_cancel_left ℓ two_pos]

/-- The value of a generating reflection. -/
theorem reflection_apply (ℓ : ℕ) (k : ℤ) (i : Fin 1) (x : Fin 1 → ℤ) :
    x - (x i - k * RootOfUnity.signOrder (typeA 1) (2 * ℓ) i) • (typeA 1).simpleRoot i =
      ![2 * ℓ * k - x 0] := by
  rw [signOrder_eq, eq_vec (_ - _), Subsingleton.elim i 0]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (typeA 1).simpleRoot 0 0 = 2 from rfl]
  ring_nf

/-- The elements of the affine Weyl group are the maps `x ↦ ± x + 2 ℓ c`. -/
theorem exists_forall_apply_eq {w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)}
    (hw : w ∈ RootOfUnity.affineWeylGroup (typeA 1) (2 * ℓ)) :
    ∃ c : ℤ, (∀ x, w x = ![x 0 + 2 * ℓ * c]) ∨ ∀ x, w x = ![-x 0 + 2 * ℓ * c] := by
  induction hw using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨i, k, hs⟩ := hs
    refine ⟨k, Or.inr fun x => ?_⟩
    rw [hs, reflection_apply, neg_add_eq_sub]
  | one => exact ⟨0, Or.inl fun x => by rw [mul_zero, add_zero]; exact eq_vec x⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨d, hb⟩ := hb
    have hab : ∀ x, (a * b) x = a (b x) := fun _ => rfl
    obtain ha | ha := ha <;> obtain hb | hb := hb
    · exact ⟨c + d, Or.inl fun x => by rw [hab, ha, hb, Matrix.cons_val_zero]; ring_nf⟩
    · exact ⟨c + d, Or.inr fun x => by rw [hab, ha, hb, Matrix.cons_val_zero]; ring_nf⟩
    · exact ⟨c - d, Or.inr fun x => by rw [hab, ha, hb, Matrix.cons_val_zero]; ring_nf⟩
    · exact ⟨c - d, Or.inl fun x => by rw [hab, ha, hb, Matrix.cons_val_zero]; ring_nf⟩
  | inv a _ ha =>
    obtain ⟨c, ha⟩ := ha
    have hinv : ∀ x y, a y = x → a⁻¹ x = y := fun x y h => (AffineEquiv.symm_apply_eq a).2 h.symm
    obtain ha | ha := ha
    · refine ⟨-c, Or.inl fun x => hinv _ _ ?_⟩
      rw [ha, Matrix.cons_val_zero, eq_vec x, Matrix.cons_val_zero]
      ring_nf
    · refine ⟨c, Or.inr fun x => hinv _ _ ?_⟩
      rw [ha, Matrix.cons_val_zero, eq_vec x, Matrix.cons_val_zero]
      ring_nf

/-- The reflections `x ↦ 2 ℓ n - x` belong to the affine Weyl group, and have the sign `-1`. -/
theorem exists_reflection_mul (ℓ : ℕ) (n : ℤ) : ∃ s : RootOfUnity.affineWeylGroup (typeA 1) (2 * ℓ),
    (∀ x, (s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) x = ![2 * ℓ * n - x 0]) ∧
      ((LinearEquiv.det (s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)).linear : ℤˣ) : ℤ) = -1 := by
  let s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ) :=
    (LinearEquiv.neg ℤ : (Fin 1 → ℤ) ≃ₗ[ℤ] (Fin 1 → ℤ)).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℤ (Fin 1 → ℤ) ![2 * ℓ * n])
  have hs : ∀ x, s x = ![2 * ℓ * n - x 0] := fun x => by
    rw [eq_vec (s x)]
    rfl
  refine ⟨⟨s, Subgroup.subset_closure ⟨0, n, fun x => ?_⟩⟩, hs, ?_⟩
  · rw [hs, reflection_apply]
  · have hlin : s.linear = LinearEquiv.neg ℤ := rfl
    rw [hlin, det_neg_of_unique]
    rfl

/-- The reflection `x ↦ 2 ℓ - x` belongs to the affine Weyl group, and has the sign `-1`. -/
theorem exists_reflection (ℓ : ℕ) : ∃ s : RootOfUnity.affineWeylGroup (typeA 1) (2 * ℓ),
    (∀ x, (s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) x = ![2 * ℓ - x 0]) ∧
      ((LinearEquiv.det (s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)).linear : ℤˣ) : ℤ) = -1 := by
  simpa using exists_reflection_mul ℓ 1

/-- For `ℓ = 0` the dot action of no element but the identity moves a weight `z ≥ 0` to such a
weight, so a sum over the group with no terms at the other images of `z` is its term at the
identity. -/
theorem finsum_eq_apply_one {z : ℤ} (h0 : 0 ≤ z)
    (F : RootOfUnity.affineWeylGroup (typeA 1) (2 * 0) → ℤ) (hF : ∀ w, F w ≠ 0 →
      0 ≤ (typeA 1).dotAction (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) ![z] 0) : ∑ᶠ w, F w = F 1 := by
  refine finsum_eq_single F 1 fun w hw => by_contra fun h => ?_
  obtain ⟨c, hc | hc⟩ := exists_forall_apply_eq w.2
  · refine hw (Subtype.ext (AffineEquiv.ext fun x => (hc x).trans ?_))
    simpa using (eq_vec x).symm
  · have h1 := hF w h
    rw [dotAction, hc] at h1
    simp [rho] at h1
    omega

/-- For `0 ≤ z ≤ ℓ - 2`, a sum over the affine Weyl group has the two terms at the identity and at
the reflection `x ↦ 2 ℓ - x`, if its other terms vanish outside `0 ≤ w · z ≤ 2 ℓ - 2`. -/
theorem finsum_eq {z : ℤ} (h0 : 0 ≤ z) (h1 : z + 2 ≤ ℓ)
    {s : RootOfUnity.affineWeylGroup (typeA 1) (2 * ℓ)}
    (hs : ∀ x, (s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) x = ![2 * ℓ - x 0])
    (F : RootOfUnity.affineWeylGroup (typeA 1) (2 * ℓ) → ℤ)
    (hF : ∀ w, F w ≠ 0 →
      0 ≤ (typeA 1).dotAction (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) ![z] 0 ∧
        (typeA 1).dotAction (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) ![z] 0 + 2 ≤ 2 * ℓ) :
    ∑ᶠ w, F w = F 1 + F s := by
  classical
  have hne : 1 ≠ s := fun h => by
    have h2 := congrFun (hs 0) 0
    rw [← h] at h2
    simp at h2
    omega
  rw [finsum_eq_sum_of_support_subset (s := {1, s}), Finset.sum_pair hne]
  intro w hw
  obtain ⟨h2, h3⟩ := hF w hw
  have hρ : (![z] + (typeA 1).rho) 0 = z + 1 := rfl
  have hd : ∀ y : ℤ, (![y] - (typeA 1).rho) 0 = y - 1 := fun _ => rfl
  have hℓ : (0 : ℤ) < ℓ := by omega
  obtain ⟨c, h | h⟩ := exists_forall_apply_eq w.2
  · rw [dotAction, h, hd, hρ] at h2 h3
    have hc : c = 0 := by
      have h4 : -1 < c := by nlinarith
      have h5 : c < 1 := by nlinarith
      omega
    have hw1 : w = 1 := Subtype.ext (AffineEquiv.ext fun x => by
      rw [h, hc, mul_zero, add_zero]
      exact (eq_vec x).symm)
    simp [hw1]
  · rw [dotAction, h, hd, hρ] at h2 h3
    have hc : c = 1 := by
      have h4 : 0 < c := by nlinarith
      have h5 : c < 2 := by nlinarith
      omega
    have hws : w = s := Subtype.ext (AffineEquiv.ext fun x => by
      rw [h, hs, hc, mul_one, neg_add_eq_sub])
    simp [hws]

end Published3.Links.AffineWeylTypeA1
