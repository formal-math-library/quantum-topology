/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.QuotientObj
import Canon.Lemmas.MatrixFactorization.Subquotient
import Canon.Lemmas.OblomkovRozansky.KoszulQuotient

/-!
# The bottom of a factorisation on the image of a map

A surjection of the space of a factorisation whose kernel is stable on the image of an equivariant
map carries it to a factorisation on the source of the map.  When the space is split along
monomials `θ^A` in whose degree the differential drops by at most the contraction with functions
vanishing on the image, the coefficient of `θ^∅` is such a surjection, and makes that factorisation
the quotient by the Koszul complex.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.quotientAlong`: the factorisation on the source.
* `MatrixFactorization.bottomObj`: the bottom of a split factorisation.

## Main results

* `MatrixFactorization.isKoszulQuotient_bottomObj`: it is the Koszul quotient.
-/

noncomputable section

open OblomkovRozansky (componentAt monomialAt koszulCoeff)

namespace MatrixFactorization

open BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S S' : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

namespace EquivariantFactorization

variable (P : MixedFactorization S F) {j : S'.Point → S.Point}
  (hequiv : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z)
  (hreg : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring)
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : P.carrier →ₗ[ℂ] V} (hπ : Function.Surjective π)
  (hrep : ∀ h w, π w = 0 → π (P.rep h w) = 0) (hsign : ∀ w, π w = 0 → π (P.sign w) = 0)
  (hdiff : ∀ T z w, π w = 0 → π (P.diff T (j z) w) = 0)

theorem isStableAlong_top : P.IsStableAlong j ⊤ :=
  ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩

include hrep hsign hdiff in
theorem isStableAlong_ker : P.IsStableAlong j (LinearMap.ker π) :=
  ⟨fun h w hw => hrep h w hw, fun w hw => hsign w hw, fun T z w hw => hdiff T z w hw⟩

variable (π) in
/-- A surjection as a map of the subquotient by its kernel. -/
def quotientMap :
    ((⊤ : Submodule ℂ P.carrier) ⧸ withinCarrier ⊤ (LinearMap.ker π)) →ₗ[ℂ] V :=
  (withinCarrier ⊤ (LinearMap.ker π)).liftQ (π ∘ₗ (⊤ : Submodule ℂ P.carrier).subtype) fun _ h => h

theorem eq_zero_of_quotientMap_eq_zero
    {q : (⊤ : Submodule ℂ P.carrier) ⧸ withinCarrier ⊤ (LinearMap.ker π)}
    (h : P.quotientMap π q = 0) : q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ a => exact (Submodule.Quotient.mk_eq_zero _).2 h

include hπ in
theorem quotientMap_surjective : Function.Surjective (P.quotientMap π) := fun v => by
  obtain ⟨w, rfl⟩ := hπ v
  exact ⟨Submodule.Quotient.mk ⟨w, trivial⟩, rfl⟩

/-- The target of a surjection with stable kernel as a factorisation on the source of `j`. -/
def quotientAlong : MixedFactorization S' fun z => F (j z) :=
  (subquotient hequiv hreg P.isStableAlong_top
    (P.isStableAlong_ker hrep hsign hdiff)).quotientObj (π := P.quotientMap π)
      (P.quotientMap_surjective hπ)
      (fun _ _ hq => (congrArg _ ((congrArg _ (P.eq_zero_of_quotientMap_eq_zero hq)).trans
        (map_zero _))).trans (map_zero _))
      (fun _ hq => (congrArg _ ((congrArg _ (P.eq_zero_of_quotientMap_eq_zero hq)).trans
        (map_zero _))).trans (map_zero _))
      (fun _ _ _ hq => (congrArg _ ((congrArg _ (P.eq_zero_of_quotientMap_eq_zero hq)).trans
        (map_zero _))).trans (map_zero _))

theorem quotientAlong_rep (h : EquivGroup G n ℓ) (w : P.carrier) :
    (P.quotientAlong hequiv hreg hπ hrep hsign hdiff).rep h (π w) = π (P.rep h w) :=
  quotientObj_rep (subquotient hequiv hreg P.isStableAlong_top
    (P.isStableAlong_ker hrep hsign hdiff)) (π := P.quotientMap π) _ _ _ _ h
    (Submodule.Quotient.mk (⟨w, trivial⟩ : (⊤ : Submodule ℂ P.carrier)))

theorem quotientAlong_sign (w : P.carrier) :
    (P.quotientAlong hequiv hreg hπ hrep hsign hdiff).sign (π w) = π (P.sign w) :=
  quotientObj_sign (subquotient hequiv hreg P.isStableAlong_top
    (P.isStableAlong_ker hrep hsign hdiff)) (π := P.quotientMap π) _ _ _ _
    (Submodule.Quotient.mk (⟨w, trivial⟩ : (⊤ : Submodule ℂ P.carrier)))

theorem quotientAlong_diff (T : Finset (Root n ℓ)) (z : S'.Point) (w : P.carrier) :
    (P.quotientAlong hequiv hreg hπ hrep hsign hdiff).diff T z (π w) = π (P.diff T (j z) w) :=
  quotientObj_diff (subquotient hequiv hreg P.isStableAlong_top
    (P.isStableAlong_ker hrep hsign hdiff)) (π := P.quotientMap π) _ _ _ _ T z
    (Submodule.Quotient.mk (⟨w, trivial⟩ : (⊤ : Submodule ℂ P.carrier)))

end EquivariantFactorization

/-! ### The bottom of a split factorisation -/

section Bottom

variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V]
  {P : MixedFactorization S F} (Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V))

omit [Fintype ι] in
theorem componentAt_empty_surjective : Function.Surjective (componentAt Φ (∅ : Finset ι)) :=
  fun v => ⟨monomialAt Φ ∅ v, OblomkovRozansky.componentAt_monomialAt_self Φ ∅ v⟩

theorem componentAt_empty_map_eq_zero {L : P.carrier →ₗ[ℂ] P.carrier}
    (hL : ∀ A : Finset ι, A.Nonempty → ∀ v, componentAt Φ ∅ (L (monomialAt Φ A v)) = 0)
    {w : P.carrier} (hw : componentAt Φ ∅ w = 0) : componentAt Φ ∅ (L w) = 0 := by
  rw [← OblomkovRozansky.sum_monomialAt_componentAt Φ w, map_sum, map_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [hw, map_zero, map_zero, map_zero]
  · exact hL A hA _

variable {Φ} {j : S'.Point → S.Point} {row : ι → S.leftInvariants}
  (hequiv : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z)
  (hreg : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring)
  (hrow : ∀ a z, (row a : S.Point → ℂ) (j z) = 0)
  (hgraded : ∀ h, ∀ A A' : Finset ι, A.card ≠ A'.card → ∀ v,
    componentAt Φ A' (P.rep h (monomialAt Φ A v)) = 0)
  (hgradedSign : ∀ A A' : Finset ι, A.card ≠ A'.card → ∀ v,
    componentAt Φ A' (P.sign (monomialAt Φ A v)) = 0)
  (hlow : ∀ T z, ∀ A A' : Finset ι, A'.card < A.card → (T ≠ ∅ ∨ A'.card + 1 < A.card) → ∀ v,
    componentAt Φ A' (P.diff T z (monomialAt Φ A v)) = 0)
  (hlead : ∀ z, ∀ A A' : Finset ι, A'.card + 1 = A.card → ∀ v,
    componentAt Φ A' (P.diff ∅ z (monomialAt Φ A v)) =
      koszulCoeff (fun a => (row a : S.Point → ℂ)) z A A' • v)

/-- The coefficient of `θ^∅` as a factorisation on the image. -/
def bottomObj : MixedFactorization S' fun z => F (j z) :=
  P.quotientAlong hequiv hreg (componentAt_empty_surjective Φ)
    (fun h _ hw => componentAt_empty_map_eq_zero Φ
      (fun A hA v => hgraded h A ∅ (by simpa using hA.ne_empty) v) hw)
    (fun _ hw => componentAt_empty_map_eq_zero Φ
      (fun A hA v => hgradedSign A ∅ (by simpa using hA.ne_empty) v) hw)
    (fun T z _ hw => componentAt_empty_map_eq_zero Φ (fun A hA v => by
      by_cases h : T ≠ ∅ ∨ (∅ : Finset ι).card + 1 < A.card
      · exact hlow T (j z) A ∅ hA.card_pos h v
      · rw [not_or, not_not] at h
        obtain ⟨rfl, h⟩ := h
        have := hA.card_pos
        rw [hlead (j z) A ∅ (by simp at h ⊢; omega)]
        simp [koszulCoeff, hrow]) hw)

theorem bottomObj_rep (h : EquivGroup G n ℓ) (w : P.carrier) :
    (bottomObj hequiv hreg hrow hgraded hgradedSign hlow hlead).rep h (componentAt Φ ∅ w) =
      componentAt Φ ∅ (P.rep h w) :=
  EquivariantFactorization.quotientAlong_rep _ _ _ _ _ _ _ h w

theorem bottomObj_sign (w : P.carrier) :
    (bottomObj hequiv hreg hrow hgraded hgradedSign hlow hlead).sign (componentAt Φ ∅ w) =
      componentAt Φ ∅ (P.sign w) :=
  EquivariantFactorization.quotientAlong_sign _ _ _ _ _ _ _ w

theorem bottomObj_diff (T : Finset (Root n ℓ)) (z : S'.Point) (w : P.carrier) :
    (bottomObj hequiv hreg hrow hgraded hgradedSign hlow hlead).diff T z (componentAt Φ ∅ w) =
      componentAt Φ ∅ (P.diff T (j z) w) :=
  EquivariantFactorization.quotientAlong_diff _ _ _ _ _ _ _ T z w

/-- **The bottom is the quotient by the Koszul complex.** -/
theorem isKoszulQuotient_bottomObj (hlift : ∀ a ∈ S'.ring, ∃ b ∈ S.ring, ∀ z, b (j z) = a z) :
    IsKoszulQuotient (Q := bottomObj hequiv hreg hrow hgraded hgradedSign hlow hlead) j Φ row
      (componentAt Φ ∅) 1 0 where
  equivariant := hequiv
  regular := hreg
  lift := hlift
  graded := hgraded
  graded_sign := hgradedSign
  low := hlow
  lead := hlead
  surjective := componentAt_empty_surjective Φ
  ker _ := Iff.rfl
  left _ := rfl
  rep h w := (bottomObj_rep hequiv hreg hrow hgraded hgradedSign hlow hlead h w).trans (by simp; rfl)
  sign w := (bottomObj_sign hequiv hreg hrow hgraded hgradedSign hlow hlead w).trans (by simp; rfl)
  diff T z w := (bottomObj_diff hequiv hreg hrow hgraded hgradedSign hlow hlead T z w).symm

end Bottom

end MatrixFactorization
