/-
First properties of Ore domains.
-/
import Canon.RingTheory.OreDomain
import Canon.RingTheory.SkewFieldOfFractions
import Canon.Lemmas.RingTheory.NoetherianOre
import Canon.Lemmas.RingTheory.OreCondition
import Canon.Lemmas.RingTheory.SkewPolynomialOre
import Mathlib.Algebra.Field.Opposite
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# First properties of Ore domains and of skew fields of fractions

* `rightOreCondition_op_iff`: the right Ore condition for `Rᵐᵒᵖ` is the left Ore condition
  for `R`, in terms of common left multiples.
* `isOreDomain_iff_nonempty_oreSet`: `IsOreDomain R` says that `R` is a domain such that the
  nonzero elements of `Rᵐᵒᵖ` form a (left) Ore set in the sense of Mathlib;
  `isOreDomain_op_iff_nonempty_oreSet` is the mirror statement.
* `IsOreDomain.of_isNoetherianRing`: a right Noetherian domain is an Ore domain
  (Goodearl–Warfield, Corollary 6.7), and `IsOreDomain.op_of_isNoetherianRing`: the opposite
  of a left Noetherian domain is one.
* `IsOreDomain.of_commRing`, `IsOreDomain.of_divisionRing`.
* `IsOreDomain.exists_injective_ringHom_divisionRing`: an Ore domain embeds in a division ring.
* `not_rightOreCondition_freeAlgebra`, `not_isOreDomain_skewPolynomial`: a free algebra on two
  generators has no common multiples, and a skew polynomial ring may have them on one side only:
  its opposite is an Ore domain and it is not.
* `IsSkewFieldOfFractions.isDomain`, `IsSkewFieldOfFractions.rightOreCondition`: a ring with a
  skew field of fractions is a domain with nonzero common right multiples, and
  `exists_isSkewFieldOfFractions_iff`: conversely such a domain has one; so a ring has a skew
  field of fractions exactly when it is an Ore domain
  (`exists_isSkewFieldOfFractions_iff_isOreDomain`).
* `IsSkewFieldOfFractions.exists_ringEquiv`, `IsSkewFieldOfFractions.ringHom_ext`: the skew field
  of fractions is unique up to a unique isomorphism.
* `IsSkewFieldOfFractions.exists_unique_ringHom`: an injective ring homomorphism to a division
  ring extends uniquely to the skew field of fractions.
* `IsSkewFieldOfFractions.mul_inv_eq_mul_inv_iff`, `IsSkewFieldOfFractions.mul_inv_add_mul_inv`,
  `IsSkewFieldOfFractions.mul_inv_mul_mul_inv`: equality, sum and product of right fractions.
* `IsSkewFieldOfFractions.of_isFractionRing`: fields of fractions of commutative domains.
-/

universe u

open scoped nonZeroDivisors

variable {R : Type*} [Ring R]

/-- The right Ore condition for the opposite ring says that any two nonzero elements of `R`
have a nonzero common left multiple. -/
theorem rightOreCondition_op_iff :
    RightOreCondition Rᵐᵒᵖ ↔
      ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ c d : R, c * a = d * b ∧ c * a ≠ 0 := by
  constructor
  · intro h a b ha hb
    obtain ⟨c, d, h1, h2⟩ := h (MulOpposite.op a) (MulOpposite.op b) (by simpa using ha)
      (by simpa using hb)
    refine ⟨c.unop, d.unop, ?_, ?_⟩
    · simpa using congrArg MulOpposite.unop h1
    · intro h0
      exact h2 (MulOpposite.unop_injective (by simpa using h0))
  · intro h a b ha hb
    obtain ⟨c, d, h1, h2⟩ := h a.unop b.unop (by simpa using ha) (by simpa using hb)
    refine ⟨MulOpposite.op c, MulOpposite.op d, ?_, ?_⟩
    · exact MulOpposite.unop_injective (by simpa using h1)
    · intro h0
      exact h2 (by simpa using congrArg MulOpposite.unop h0)

/-- The opposite ring of `R` is a domain exactly when `R` is. -/
theorem isDomain_op_iff : IsDomain Rᵐᵒᵖ ↔ IsDomain R := by
  constructor
  · intro h
    rw [isDomain_iff_noZeroDivisors_and_nontrivial]
    refine ⟨⟨fun {a b} hab => ?_⟩, ⟨0, 1, fun h01 => ?_⟩⟩
    · have h0 : MulOpposite.op b * MulOpposite.op a = 0 := by
        rw [← MulOpposite.op_mul, hab, MulOpposite.op_zero]
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inr ((MulOpposite.op_eq_zero_iff b).mp h0)
      · exact Or.inl ((MulOpposite.op_eq_zero_iff a).mp h0)
    · exact zero_ne_one (α := Rᵐᵒᵖ) (by rw [← MulOpposite.op_zero, h01, MulOpposite.op_one])
  · intro h
    exact inferInstance

/-- `IsOreDomain` for the opposite ring, unfolded in the ring itself: a domain with nonzero
common left multiples. -/
theorem isOreDomain_op_iff :
    IsOreDomain Rᵐᵒᵖ ↔ IsDomain R ∧
      ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ c d : R, c * a = d * b ∧ c * a ≠ 0 := by
  unfold IsOreDomain
  rw [rightOreCondition_op_iff, isDomain_op_iff]

/-- In a domain, common left multiples of nonzero elements are the same thing as a (left) Ore
set structure on the nonzero elements, in the sense of Mathlib. -/
theorem nonempty_oreSet_nonZeroDivisors_iff [IsDomain R] :
    Nonempty (OreLocalization.OreSet R⁰) ↔
      ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ c d : R, c * a = d * b ∧ c * a ≠ 0 := by
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  constructor
  · intro h a b ha hb
    obtain ⟨r', s', h1⟩ := h a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
    exact ⟨s', r', h1, mul_ne_zero (nonZeroDivisors.ne_zero s'.2) ha⟩
  · intro h r s
    by_cases hr : r = 0
    · exact ⟨0, 1, by simp [hr]⟩
    · obtain ⟨c, d, h1, h2⟩ := h r s hr (nonZeroDivisors.ne_zero s.2)
      have hc : c ≠ 0 := fun h0 => h2 (by simp [h0])
      exact ⟨d, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, h1⟩

/-- In a domain, common right multiples of nonzero elements are the same thing as an Ore set
structure, in the sense of Mathlib, on the nonzero elements of the opposite ring. -/
theorem nonempty_oreSet_nonZeroDivisors_op_iff [IsDomain R] :
    Nonempty (OreLocalization.OreSet (Rᵐᵒᵖ)⁰) ↔ RightOreCondition R := by
  rw [nonempty_oreSet_nonZeroDivisors_iff]
  constructor
  · intro h a b ha hb
    obtain ⟨c, d, h1, h2⟩ := h (MulOpposite.op a) (MulOpposite.op b) (by simpa using ha)
      (by simpa using hb)
    refine ⟨c.unop, d.unop, by simpa using congrArg MulOpposite.unop h1, fun h0 => h2 ?_⟩
    exact MulOpposite.unop_injective (by simpa using h0)
  · intro h a b ha hb
    obtain ⟨c, d, h1, h2⟩ := h a.unop b.unop (by simpa using ha) (by simpa using hb)
    refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.unop_injective (by simpa using h1),
      fun h0 => h2 ?_⟩
    simpa using congrArg MulOpposite.unop h0

/-- An Ore domain is a domain such that the nonzero elements of the opposite ring form an Ore
set in the sense of Mathlib, whose Ore sets are those of common left multiples. -/
theorem isOreDomain_iff_nonempty_oreSet :
    IsOreDomain R ↔ IsDomain R ∧ Nonempty (OreLocalization.OreSet (Rᵐᵒᵖ)⁰) := by
  constructor
  · rintro ⟨hd, hr⟩
    exact ⟨hd, nonempty_oreSet_nonZeroDivisors_op_iff.2 hr⟩
  · rintro ⟨hd, hO⟩
    exact ⟨hd, nonempty_oreSet_nonZeroDivisors_op_iff.1 hO⟩

/-- The opposite ring of `R` is an Ore domain exactly when `R` is a domain whose nonzero
elements form an Ore set in the sense of Mathlib. -/
theorem isOreDomain_op_iff_nonempty_oreSet :
    IsOreDomain Rᵐᵒᵖ ↔ IsDomain R ∧ Nonempty (OreLocalization.OreSet R⁰) := by
  rw [isOreDomain_op_iff]
  constructor
  · rintro ⟨hd, hl⟩
    exact ⟨hd, nonempty_oreSet_nonZeroDivisors_iff.2 hl⟩
  · rintro ⟨hd, hO⟩
    exact ⟨hd, nonempty_oreSet_nonZeroDivisors_iff.1 hO⟩

namespace IsOreDomain

/-- **Goodearl–Warfield, Corollary 6.7**: a right Noetherian domain is an Ore domain. Right
Noetherian is expressed as `IsNoetherianRing Rᵐᵒᵖ`. -/
theorem of_isNoetherianRing [IsDomain R] [IsNoetherianRing Rᵐᵒᵖ] : IsOreDomain R :=
  ⟨inferInstance, fun _ _ ha hb => NoetherianOre.exists_right_multiple ha hb⟩

/-- The opposite ring of a left Noetherian domain is an Ore domain: in a left Noetherian domain
nonzero elements have nonzero common left multiples. -/
theorem op_of_isNoetherianRing [IsDomain R] [IsNoetherianRing R] : IsOreDomain Rᵐᵒᵖ :=
  isOreDomain_op_iff.mpr ⟨inferInstance,
    fun _ _ ha hb => NoetherianOre.exists_left_multiple ha hb⟩

/-- A commutative domain is an Ore domain: `a * b = b * a` is a common multiple. -/
theorem of_commRing (S : Type*) [CommRing S] [IsDomain S] : IsOreDomain S :=
  ⟨inferInstance, fun a b ha hb => ⟨b, a, mul_comm a b, mul_ne_zero ha hb⟩⟩

/-- A division ring is an Ore domain: `a * a⁻¹ = b * b⁻¹`. -/
theorem of_divisionRing (D : Type*) [DivisionRing D] : IsOreDomain D :=
  ⟨inferInstance, fun a b ha hb => ⟨a⁻¹, b⁻¹, by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb],
    by rw [mul_inv_cancel₀ ha]; exact one_ne_zero⟩⟩

/-- An Ore domain is a domain. -/
theorem isDomain (h : IsOreDomain R) : IsDomain R := h.1

/-- In an Ore domain two nonzero elements have a nonzero common right multiple. -/
theorem exists_common_right_multiple (h : IsOreDomain R) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c d : R, a * c = b * d ∧ a * c ≠ 0 :=
  h.2 a b ha hb

/-- If the opposite ring of `R` is an Ore domain, two nonzero elements of `R` have a nonzero
common left multiple. -/
theorem exists_common_left_multiple (h : IsOreDomain Rᵐᵒᵖ) {a b : R} (ha : a ≠ 0)
    (hb : b ≠ 0) : ∃ c d : R, c * a = d * b ∧ c * a ≠ 0 :=
  (isOreDomain_op_iff.mp h).2 a b ha hb

end IsOreDomain

/-! ### Skew fields of fractions -/

namespace IsSkewFieldOfFractions

variable {A K : Type*} [Ring A] [DivisionRing K] {φ : A →+* K}

/-- The map to a skew field of fractions is injective. -/
theorem injective (h : IsSkewFieldOfFractions φ) : Function.Injective φ := h.1

/-- Every element of a skew field of fractions is a right fraction. -/
theorem exists_eq_mul_inv (h : IsSkewFieldOfFractions φ) (x : K) :
    ∃ a b : A, b ≠ 0 ∧ x = φ a * (φ b)⁻¹ := h.2 x

/-- A ring with a skew field of fractions is a domain. -/
theorem isDomain (h : IsSkewFieldOfFractions φ) : IsDomain A :=
  h.1.isDomain φ

/-- In a ring with a skew field of fractions, nonzero elements have nonzero common right
multiples: writing `(φ a)⁻¹ * φ b` as a right fraction `φ c * (φ d)⁻¹` gives `a * c = b * d`. -/
theorem rightOreCondition (h : IsSkewFieldOfFractions φ) : RightOreCondition A := by
  have hd := h.isDomain
  intro a b ha hb
  obtain ⟨c, d, hd0, hx⟩ := h.2 ((φ a)⁻¹ * φ b)
  have ha' : φ a ≠ 0 := (map_ne_zero_iff φ h.1).2 ha
  have hd' : φ d ≠ 0 := (map_ne_zero_iff φ h.1).2 hd0
  have key : φ (a * c) = φ (b * d) := by
    rw [map_mul, map_mul]
    have h1 : φ b = φ a * (φ c * (φ d)⁻¹) := by rw [← hx, mul_inv_cancel_left₀ ha']
    rw [h1, mul_assoc, inv_mul_cancel_right₀ hd']
  refine ⟨c, d, h.1 key, ?_⟩
  rw [h.1 key]
  exact mul_ne_zero hb hd0

/-- A division ring is its own skew field of fractions. -/
theorem id (K : Type*) [DivisionRing K] : IsSkewFieldOfFractions (RingHom.id K) :=
  ⟨Function.injective_id, fun x => ⟨x, 1, one_ne_zero, by simp⟩⟩

/-- The field of fractions of a commutative domain is a skew field of fractions. -/
theorem of_isFractionRing (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] : IsSkewFieldOfFractions (algebraMap A K) := by
  refine ⟨IsFractionRing.injective A K, fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, div_eq_mul_inv _ _⟩

/-- Two ring homomorphisms out of a skew field of fractions of `A`, into a division ring, that
agree on `A` are equal. -/
theorem ringHom_ext (h : IsSkewFieldOfFractions φ) {T : Type*} [DivisionRing T] {f g : K →+* T}
    (hfg : ∀ a, f (φ a) = g (φ a)) : f = g := by
  ext x
  obtain ⟨a, b, -, rfl⟩ := h.2 x
  rw [map_mul, map_mul, map_inv₀, map_inv₀, hfg, hfg]

end IsSkewFieldOfFractions

section Localization

variable {A : Type u} [Ring A] [IsDomain A] [OreLocalization.OreSet (Aᵐᵒᵖ)⁰]

/-- The opposite of the ring of left fractions of the opposite ring of a domain `A` with common
right multiples, with the map `a ↦ a / 1`, is a skew field of fractions of `A`. -/
theorem exists_isSkewFieldOfFractions_op_oreLocalization :
    ∃ φ : A →+* (OreLocalization (Aᵐᵒᵖ)⁰ Aᵐᵒᵖ)ᵐᵒᵖ,
      (∀ a, φ a = MulOpposite.op (OreLocalization.numeratorHom (MulOpposite.op a))) ∧
      IsSkewFieldOfFractions φ := by
  have hinj : Function.Injective
      (OreLocalization.numeratorHom : Aᵐᵒᵖ → OreLocalization (Aᵐᵒᵖ)⁰ Aᵐᵒᵖ) :=
    OreLocalization.numeratorHom_inj inf_le_left
  let φ : A →+* (OreLocalization (Aᵐᵒᵖ)⁰ Aᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op a))
      map_one' := by rw [MulOpposite.op_one, map_one, MulOpposite.op_one]
      map_mul' := fun a b => by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
      map_add' := fun a b => by rw [MulOpposite.op_add, map_add, MulOpposite.op_add] }
  refine ⟨φ, fun a => rfl, fun a b hab => ?_, fun x => ?_⟩
  · exact MulOpposite.op_injective (hinj (MulOpposite.op_injective hab))
  · obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    induction y using OreLocalization.ind with
    | _ r s =>
      have hs : (s : Aᵐᵒᵖ) ≠ 0 := nonZeroDivisors.ne_zero s.2
      have hs' : (OreLocalization.numeratorHom (s : Aᵐᵒᵖ) : OreLocalization (Aᵐᵒᵖ)⁰ Aᵐᵒᵖ) ≠ 0 := by
        intro h0
        exact hs (hinj (h0.trans (map_zero OreLocalization.numeratorRingHom).symm))
      have key : OreLocalization.numeratorHom (s : Aᵐᵒᵖ) * (r /ₒ s) =
          OreLocalization.numeratorHom r := by
        rw [OreLocalization.numeratorHom_apply, OreLocalization.numeratorHom_apply]
        exact OreLocalization.mul_cancel
      refine ⟨r.unop, (s : Aᵐᵒᵖ).unop, by simp [hs], ?_⟩
      change MulOpposite.op (r /ₒ s) = MulOpposite.op (OreLocalization.numeratorHom r) *
        (MulOpposite.op (OreLocalization.numeratorHom (s : Aᵐᵒᵖ)))⁻¹
      rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← key, inv_mul_cancel_left₀ hs']

end Localization

/-- A ring has a skew field of fractions exactly when it is a domain in which nonzero elements
have nonzero common right multiples. -/
theorem exists_isSkewFieldOfFractions_iff {A : Type u} [Ring A] :
    (∃ (K : Type u) (_ : DivisionRing K) (φ : A →+* K), IsSkewFieldOfFractions φ) ↔
      IsDomain A ∧ RightOreCondition A := by
  constructor
  · rintro ⟨K, _, φ, h⟩
    exact ⟨h.isDomain, h.rightOreCondition⟩
  · rintro ⟨hd, h⟩
    obtain ⟨hO⟩ := nonempty_oreSet_nonZeroDivisors_op_iff.2 h
    obtain ⟨φ, -, hφ⟩ := exists_isSkewFieldOfFractions_op_oreLocalization (A := A)
    exact ⟨_, inferInstance, φ, hφ⟩

/-- A ring has a skew field of fractions exactly when it is an Ore domain. -/
theorem exists_isSkewFieldOfFractions_iff_isOreDomain {A : Type u} [Ring A] :
    (∃ (K : Type u) (_ : DivisionRing K) (φ : A →+* K), IsSkewFieldOfFractions φ) ↔
      IsOreDomain A :=
  exists_isSkewFieldOfFractions_iff

/-- An Ore domain has a skew field of fractions. -/
theorem IsOreDomain.exists_isSkewFieldOfFractions {A : Type u} [Ring A] (h : IsOreDomain A) :
    ∃ (K : Type u) (_ : DivisionRing K) (φ : A →+* K), IsSkewFieldOfFractions φ :=
  exists_isSkewFieldOfFractions_iff.2 h

/-- An Ore domain embeds in a division ring, its skew field of right fractions. -/
theorem IsOreDomain.exists_injective_ringHom_divisionRing {R : Type u} [Ring R]
    (h : IsOreDomain R) :
    ∃ (D : Type u) (_ : DivisionRing D) (f : R →+* D), Function.Injective f := by
  obtain ⟨K, hK, φ, hφ⟩ := h.exists_isSkewFieldOfFractions
  exact ⟨K, hK, φ, hφ.injective⟩

namespace IsSkewFieldOfFractions

variable {A K K' : Type*} [Ring A] [DivisionRing K] [DivisionRing K'] {φ : A →+* K}
  {φ' : A →+* K'}

/-- A skew field of fractions of a domain `A` is, up to passing to opposite rings, the ring of
left fractions of the opposite ring of `A`. -/
theorem exists_ringEquiv_oreLocalization [IsDomain A] [OreLocalization.OreSet (Aᵐᵒᵖ)⁰]
    (h : IsSkewFieldOfFractions φ) :
    ∃ E : OreLocalization (Aᵐᵒᵖ)⁰ Aᵐᵒᵖ ≃+* Kᵐᵒᵖ,
      ∀ a : A, E (OreLocalization.numeratorHom (MulOpposite.op a)) = MulOpposite.op (φ a) := by
  have hinj : Function.Injective φ.op := fun x y hxy =>
    MulOpposite.unop_injective (h.1 (MulOpposite.op_injective hxy))
  have hne : ∀ s : (Aᵐᵒᵖ)⁰, φ.op (s : Aᵐᵒᵖ) ≠ 0 := fun s h0 =>
    nonZeroDivisors.ne_zero s.2 ((map_eq_zero_iff φ.op hinj).1 h0)
  let fS : (Aᵐᵒᵖ)⁰ →* (Kᵐᵒᵖ)ˣ :=
    { toFun := fun s => Units.mk0 (φ.op (s : Aᵐᵒᵖ)) (hne s)
      map_one' := Units.ext (by simp)
      map_mul' := fun s t => Units.ext (by simp) }
  let ψ : OreLocalization (Aᵐᵒᵖ)⁰ Aᵐᵒᵖ →+* Kᵐᵒᵖ :=
    OreLocalization.universalHom φ.op fS (fun s => rfl)
  have hψ : ∀ (r : Aᵐᵒᵖ) (s : (Aᵐᵒᵖ)⁰), ψ (r /ₒ s) = (φ.op (s : Aᵐᵒᵖ))⁻¹ * φ.op r := by
    intro r s
    exact (OreLocalization.universalHom_apply (f := φ.op) (fS := fS)
      (hf := fun s => rfl)).trans rfl
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨a, b, hb, hx⟩ := h.2 y.unop
    have hb' : MulOpposite.op b ∈ (Aᵐᵒᵖ)⁰ :=
      mem_nonZeroDivisors_of_ne_zero (by simpa using hb)
    refine ⟨MulOpposite.op a /ₒ ⟨MulOpposite.op b, hb'⟩, ?_⟩
    rw [hψ]
    apply MulOpposite.unop_injective
    rw [hx]
    simp
  refine ⟨RingEquiv.ofBijective ψ ⟨RingHom.injective ψ, hsurj⟩, fun a => ?_⟩
  exact OreLocalization.universalHom_commutes φ.op fS (fun s => rfl)

/-- **Uniqueness of the skew field of fractions.** Two skew fields of fractions of a ring `A`
are isomorphic by a ring isomorphism which is compatible with the maps from `A`. -/
theorem exists_ringEquiv (h : IsSkewFieldOfFractions φ) (h' : IsSkewFieldOfFractions φ') :
    ∃ e : K ≃+* K', ∀ a : A, e (φ a) = φ' a := by
  have hd := h.isDomain
  obtain ⟨hO⟩ := nonempty_oreSet_nonZeroDivisors_op_iff.2 h.rightOreCondition
  obtain ⟨E, hE⟩ := h.exists_ringEquiv_oreLocalization
  obtain ⟨E', hE'⟩ := h'.exists_ringEquiv_oreLocalization
  refine ⟨RingEquiv.unop (E.symm.trans E'), fun a => ?_⟩
  change MulOpposite.unop (E' (E.symm (MulOpposite.op (φ a)))) = φ' a
  rw [← hE a, RingEquiv.symm_apply_apply, hE' a, MulOpposite.unop_op]

end IsSkewFieldOfFractions

/-! ### Rings without common multiples -/

/-- The free algebra on two generators does not satisfy the right Ore condition: its two
generators have no nonzero common right multiple. -/
theorem not_rightOreCondition_freeAlgebra : ¬ RightOreCondition (FreeAlgebra ℚ (Fin 2)) := by
  intro h
  obtain ⟨c, d, h1, h2⟩ := h (FreeAlgebra.ι ℚ 0) (FreeAlgebra.ι ℚ 1)
    (FreeAlgebra.ι_ne_zero _) (FreeAlgebra.ι_ne_zero _)
  have := (FreeAlgebra.eq_zero_of_ι_mul_eq_ι_mul (by decide) h1).1
  exact h2 (by rw [this, mul_zero])

/-- In the free algebra on two generators, the generators have no nonzero common left
multiple either. -/
theorem not_rightOreCondition_freeAlgebra_op :
    ¬ RightOreCondition (FreeAlgebra ℚ (Fin 2))ᵐᵒᵖ := by
  rw [rightOreCondition_op_iff]
  intro h
  obtain ⟨c, d, h1, h2⟩ := h (FreeAlgebra.ι ℚ 0) (FreeAlgebra.ι ℚ 1)
    (FreeAlgebra.ι_ne_zero _) (FreeAlgebra.ι_ne_zero _)
  have := (FreeAlgebra.eq_zero_of_mul_ι_eq_mul_ι (by decide) h1).1
  exact h2 (by rw [this, zero_mul])

/-- Over a field `K` with an endomorphism `σ` (the action of `Multiplicative ℕ` in which
`ofAdd 1` acts as `σ`) that misses some element `t`, the skew polynomial ring `K[X; σ]`, with
`X * a = σ a * X`, is a domain whose opposite ring is an Ore domain, but it is not an Ore
domain: nonzero elements have nonzero common left multiples, and `X` and `t X` have no nonzero
common right multiple. -/
theorem not_isOreDomain_skewPolynomial (K : Type*) [Field K]
    [MulSemiringAction (Multiplicative ℕ) K] (t : K)
    (ht : ∀ a : K, Multiplicative.ofAdd 1 • a ≠ t) :
    IsDomain (SkewPolynomial K) ∧ IsOreDomain (SkewPolynomial K)ᵐᵒᵖ ∧
      ¬ IsOreDomain (SkewPolynomial K) := by
  have := SkewPolynomial.noZeroDivisors (K := K)
  have hd : IsDomain (SkewPolynomial K) := NoZeroDivisors.to_isDomain _
  refine ⟨hd, isOreDomain_op_iff.2
    ⟨hd, fun a b ha hb => SkewPolynomial.exists_left_common_multiple ha hb⟩, fun h => ?_⟩
  obtain ⟨c, d, hcd, hne⟩ := h.2 SkewPolynomial.X (SkewPolynomial.monomial 1 t)
    SkewPolynomial.X_ne_zero
    (fun h0 => ht 0 (by rw [smul_zero, (SkewPolynomial.monomial_eq_zero_iff (n := 1) t).1 h0]))
  rw [(SkewPolynomial.eq_zero_of_X_mul_eq_monomial_mul ht hcd).1, mul_zero] at hne
  exact hne rfl

/-- The skew polynomial ring `𝔽₂(T)[X; Frobenius]`, with `X * a = a ^ 2 * X`, is a domain whose
opposite ring is an Ore domain, but it is not an Ore domain: the notion is one-sided. -/
theorem exists_isOreDomain_op_not_isOreDomain_skewPolynomial :
    ∃ _ : MulSemiringAction (Multiplicative ℕ) (RatFunc (ZMod 2)),
      (∀ a : RatFunc (ZMod 2), Multiplicative.ofAdd 1 • a = a ^ 2) ∧
      IsDomain (SkewPolynomial (RatFunc (ZMod 2))) ∧
      IsOreDomain (SkewPolynomial (RatFunc (ZMod 2)))ᵐᵒᵖ ∧
      ¬ IsOreDomain (SkewPolynomial (RatFunc (ZMod 2))) :=
  ⟨SkewPolynomial.frobeniusAction, SkewPolynomial.frobeniusAction_ofAdd_one_smul,
    letI := SkewPolynomial.frobeniusAction
    not_isOreDomain_skewPolynomial (RatFunc (ZMod 2)) RatFunc.X fun a => by
      rw [SkewPolynomial.frobeniusAction_ofAdd_one_smul]
      exact RatFunc.sq_ne_X a⟩

/-! ### Fractions and the universal property -/

namespace IsSkewFieldOfFractions

variable {A K : Type*} [Ring A] [DivisionRing K] {φ : A →+* K}

/-- The image of a nonzero element is nonzero. -/
theorem map_ne_zero (h : IsSkewFieldOfFractions φ) {a : A} (ha : a ≠ 0) : φ a ≠ 0 :=
  fun h0 => ha (h.1 (h0.trans (map_zero φ).symm))

/-- Two right fractions are equal exactly when they become equal after multiplying numerators
and denominators on the right by suitable nonzero elements: `a b⁻¹ = c d⁻¹` if and only if
`a f = c g` and `b f = d g` for some nonzero `f`, `g`. -/
theorem mul_inv_eq_mul_inv_iff (h : IsSkewFieldOfFractions φ) {a b c d : A} (hb : b ≠ 0)
    (hd : d ≠ 0) :
    φ a * (φ b)⁻¹ = φ c * (φ d)⁻¹ ↔
      ∃ f g : A, f ≠ 0 ∧ g ≠ 0 ∧ a * f = c * g ∧ b * f = d * g := by
  have hdom := h.isDomain
  constructor
  · intro hab
    obtain ⟨f, g, hfg, hne⟩ := h.rightOreCondition b d hb hd
    have hf : f ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hg : g ≠ 0 := fun h0 => hne (by rw [hfg, h0, mul_zero])
    refine ⟨f, g, hf, hg, h.1 ?_, hfg⟩
    have h1 : φ (a * f) = φ a * (φ b)⁻¹ * φ (b * f) := by
      rw [map_mul, map_mul, mul_assoc, inv_mul_cancel_left₀ (h.map_ne_zero hb)]
    have h2 : φ (c * g) = φ c * (φ d)⁻¹ * φ (d * g) := by
      rw [map_mul, map_mul, mul_assoc, inv_mul_cancel_left₀ (h.map_ne_zero hd)]
    rw [h1, h2, hab, hfg]
  · rintro ⟨f, g, hf, hg, h1, h2⟩
    have hbf : φ b * φ f ≠ 0 := mul_ne_zero (h.map_ne_zero hb) (h.map_ne_zero hf)
    have hdg : φ d * φ g ≠ 0 := mul_ne_zero (h.map_ne_zero hd) (h.map_ne_zero hg)
    have e1 : φ a * (φ b)⁻¹ = φ (a * f) * (φ (b * f))⁻¹ := by
      rw [map_mul, map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ (h.map_ne_zero hf)]
    have e2 : φ c * (φ d)⁻¹ = φ (c * g) * (φ (d * g))⁻¹ := by
      rw [map_mul, map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ (h.map_ne_zero hg)]
    rw [e1, e2, h1, h2]

/-- The sum of two right fractions, brought to the common denominator `g = b e = d f`:
`a b⁻¹ + c d⁻¹ = (a e + c f) g⁻¹`. -/
theorem mul_inv_add_mul_inv (h : IsSkewFieldOfFractions φ) (a c : A) {b d e f g : A}
    (hg : g ≠ 0) (hbe : b * e = g) (hdf : d * f = g) :
    φ a * (φ b)⁻¹ + φ c * (φ d)⁻¹ = φ (a * e + c * f) * (φ g)⁻¹ := by
  have hdom := h.isDomain
  have hb : b ≠ 0 := fun h0 => hg (by rw [← hbe, h0, zero_mul])
  have he : e ≠ 0 := fun h0 => hg (by rw [← hbe, h0, mul_zero])
  have hd : d ≠ 0 := fun h0 => hg (by rw [← hdf, h0, zero_mul])
  have hf : f ≠ 0 := fun h0 => hg (by rw [← hdf, h0, mul_zero])
  have e1 : φ (a * e) * (φ g)⁻¹ = φ a * (φ b)⁻¹ := by
    rw [← hbe, map_mul, map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ (h.map_ne_zero he)]
  have e2 : φ (c * f) * (φ g)⁻¹ = φ c * (φ d)⁻¹ := by
    rw [← hdf, map_mul, map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ (h.map_ne_zero hf)]
  rw [map_add, add_mul, e1, e2]

/-- The product of two right fractions: if `c f = b e` then `a b⁻¹ · c d⁻¹ = (a e) (d f)⁻¹`. -/
theorem mul_inv_mul_mul_inv (h : IsSkewFieldOfFractions φ) (a : A) {b c d e f : A}
    (hb : b ≠ 0) (hf : f ≠ 0) (hcf : c * f = b * e) :
    φ a * (φ b)⁻¹ * (φ c * (φ d)⁻¹) = φ (a * e) * (φ (d * f))⁻¹ := by
  have key : (φ b)⁻¹ * φ c = φ e * (φ f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (h.map_ne_zero hf), mul_assoc, ← map_mul, hcf, map_mul,
      inv_mul_cancel_left₀ (h.map_ne_zero hb)]
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc (φ a), ← mul_assoc (φ b)⁻¹, key]
  simp only [mul_assoc]

/-- **Universal property of the skew field of fractions.** An injective ring homomorphism from
`A` to a division ring extends uniquely to a skew field of fractions of `A`. -/
theorem exists_unique_ringHom (h : IsSkewFieldOfFractions φ) {T : Type*} [DivisionRing T]
    (f : A →+* T) (hf : Function.Injective f) : ∃! F : K →+* T, ∀ a, F (φ a) = f a := by
  have hd := h.isDomain
  obtain ⟨hO⟩ := nonempty_oreSet_nonZeroDivisors_op_iff.2 h.rightOreCondition
  obtain ⟨E, hE⟩ := h.exists_ringEquiv_oreLocalization
  have hinj : Function.Injective f.op := fun x y hxy =>
    MulOpposite.unop_injective (hf (MulOpposite.op_injective hxy))
  have hne : ∀ s : (Aᵐᵒᵖ)⁰, f.op (s : Aᵐᵒᵖ) ≠ 0 := fun s h0 =>
    nonZeroDivisors.ne_zero s.2 ((map_eq_zero_iff f.op hinj).1 h0)
  let fS : (Aᵐᵒᵖ)⁰ →* (Tᵐᵒᵖ)ˣ :=
    { toFun := fun s => Units.mk0 (f.op (s : Aᵐᵒᵖ)) (hne s)
      map_one' := Units.ext (by simp)
      map_mul' := fun s t => Units.ext (by simp) }
  let ψ : OreLocalization (Aᵐᵒᵖ)⁰ Aᵐᵒᵖ →+* Tᵐᵒᵖ :=
    OreLocalization.universalHom f.op fS (fun s => rfl)
  have hψ : ∀ a : A, ψ (OreLocalization.numeratorHom (MulOpposite.op a)) = MulOpposite.op (f a) :=
    fun a => OreLocalization.universalHom_commutes f.op fS (fun s => rfl)
  refine ⟨RingHom.unop (ψ.comp E.symm.toRingHom), fun a => ?_, fun G hG => ?_⟩
  · change MulOpposite.unop (ψ (E.symm (MulOpposite.op (φ a)))) = f a
    rw [← hE a, RingEquiv.symm_apply_apply, hψ a, MulOpposite.unop_op]
  · refine h.ringHom_ext fun a => ?_
    rw [hG a]
    change f a = MulOpposite.unop (ψ (E.symm (MulOpposite.op (φ a))))
    rw [← hE a, RingEquiv.symm_apply_apply, hψ a, MulOpposite.unop_op]

/-- An injective ring homomorphism `A → B` extends uniquely to a ring homomorphism between skew
fields of fractions of `A` and of `B`. -/
theorem exists_unique_ringHom_comp (h : IsSkewFieldOfFractions φ) {B K' : Type*} [Ring B]
    [DivisionRing K'] {φ' : B →+* K'} (h' : IsSkewFieldOfFractions φ') (ψ : A →+* B)
    (hψ : Function.Injective ψ) : ∃! Ψ : K →+* K', ∀ a, Ψ (φ a) = φ' (ψ a) :=
  h.exists_unique_ringHom (φ'.comp ψ) (h'.1.comp hψ)

/-- The localisation of a ring at a multiplicative set of denominators inside a skew field of
fractions.  Let `D` be a submonoid of `A` without zero such that `a * d ∈ d * A` for all `a` in
`A` and `d` in `D`, as is the case when `d * A = A * d`.  Then the right fractions
`φ a * (φ d)⁻¹` with denominator in `D` form a subring of the skew field of fractions, which
contains the image of `A` and the inverses of the elements of `D`. -/
theorem exists_subring_eq_fractions (h : IsSkewFieldOfFractions φ) (D : Submonoid A)
    (hD0 : (0 : A) ∉ D) (hD : ∀ d ∈ D, ∀ a : A, ∃ b : A, a * d = d * b) :
    ∃ S : Subring K, (S : Set K) = {x | ∃ a : A, ∃ d ∈ D, x = φ a * (φ d)⁻¹} ∧
      (∀ a : A, φ a ∈ S) ∧ ∀ d ∈ D, (φ d)⁻¹ ∈ S := by
  have hne : ∀ d ∈ D, φ d ≠ 0 := fun d hd =>
    h.map_ne_zero fun h0 => hD0 (h0 ▸ hd)
  refine ⟨{ carrier := {x | ∃ a : A, ∃ d ∈ D, x = φ a * (φ d)⁻¹}
            mul_mem' := ?_
            one_mem' := ⟨1, 1, D.one_mem, by simp⟩
            add_mem' := ?_
            zero_mem' := ⟨0, 1, D.one_mem, by simp⟩
            neg_mem' := ?_ }, rfl, fun a => ⟨a, 1, D.one_mem, by simp⟩,
    fun d hd => ⟨1, d, hd, by simp⟩⟩
  · rintro _ _ ⟨a, d, hd, rfl⟩ ⟨b, e, he, rfl⟩
    obtain ⟨b', hb'⟩ := hD d hd b
    refine ⟨a * b', e * d, D.mul_mem he hd, ?_⟩
    have hd0 := hne d hd
    have key : (φ d)⁻¹ * φ b = φ b' * (φ d)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul₀ hd0, ← mul_assoc, ← map_mul, ← hb', map_mul,
        mul_inv_cancel_right₀ hd0]
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc (φ a), ← mul_assoc _ (φ b), key]
    simp only [mul_assoc]
  · rintro _ _ ⟨a, d, hd, rfl⟩ ⟨b, e, he, rfl⟩
    obtain ⟨e', he'⟩ := hD d hd e
    have hd0 := hne d hd
    have he'0 : φ e' ≠ 0 := by
      intro h0
      have : φ (e * d) = 0 := by rw [he', map_mul, h0, mul_zero]
      exact hne _ (D.mul_mem he hd) this
    refine ⟨a * e' + b * d, e * d, D.mul_mem he hd, ?_⟩
    rw [map_add, add_mul]
    congr 1
    · rw [he', map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (φ e'),
        mul_inv_cancel₀ he'0, one_mul]
    · rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (φ d), mul_inv_cancel₀ hd0,
        one_mul]
  · rintro _ ⟨a, d, hd, rfl⟩
    exact ⟨-a, d, hd, by simp⟩

end IsSkewFieldOfFractions
