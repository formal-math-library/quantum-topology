import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.ColourPairing
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The phase of a value between colourings

A component of a cobordism without ends has a degree of the parity of its boundary, so in the
colour of weight `i` it has an integer times the power of `i` counting its coloured circles. So
the value of a map between two colour cycles is an integer times a power of `i` whose exponent is
the number of their coloured circles. Such phases multiply along composites, and a value that is a
unit differs by a sign from the quotient of the phases of the ends.

## Main definitions

* `BarNatan.phaseSpan`: the integer multiples of a power of `i`;
* `BarNatan.ColourCycle.weight`: the number of coloured circles.

## Main results

* `BarNatan.colourPairing_mem_phaseSpan`;
* `BarNatan.exists_sign_of_mem_phaseSpan`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory Sum ComponentData Cobordism

/-- The integer multiples of a power of `i`. -/
def phaseSpan (k : ℕ) : Submodule ℤ GaussianInt :=
  Submodule.span ℤ {((gaussianI ^ k : GaussianIntˣ) : GaussianInt)}

theorem mem_phaseSpan_iff {k : ℕ} {z : GaussianInt} :
    z ∈ phaseSpan k ↔ ∃ m : ℤ, (m : GaussianInt) * (gaussianI : GaussianInt) ^ k = z := by
  simp [phaseSpan, Submodule.mem_span_singleton]

private theorem gaussianI_pow_two_mul (b : ℕ) :
    (gaussianI : GaussianInt) ^ (2 * b) = (((-1) ^ b : ℤ) : GaussianInt) := by
  have h : (gaussianI : GaussianInt) ^ 2 = -1 := by decide
  rw [pow_mul, h, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Phases multiply along composites. -/
theorem mul_mem_phaseSpan {a b c : ℕ} {z w : GaussianInt} (hz : z ∈ phaseSpan (a + b))
    (hw : w ∈ phaseSpan (b + c)) : z * w ∈ phaseSpan (a + c) := by
  obtain ⟨m, rfl⟩ := mem_phaseSpan_iff.1 hz
  obtain ⟨n, rfl⟩ := mem_phaseSpan_iff.1 hw
  refine mem_phaseSpan_iff.2 ⟨m * n * (-1) ^ b, ?_⟩
  rw [Int.cast_mul, Int.cast_mul, ← gaussianI_pow_two_mul]
  ring

theorem one_mem_phaseSpan (a : ℕ) : (1 : GaussianInt) ∈ phaseSpan (a + a) := by
  refine mem_phaseSpan_iff.2 ⟨(-1) ^ a, ?_⟩
  rw [← two_mul, gaussianI_pow_two_mul, ← Int.cast_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    Int.cast_one]

/-- A unit of a phase is a sign times that power of `i`. -/
theorem exists_sign_mul_of_isUnit {k : ℕ} {z : GaussianInt} (hz : z ∈ phaseSpan k)
    (hu : IsUnit z) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ z = (ε : GaussianInt) * (gaussianI : GaussianInt) ^ k := by
  obtain ⟨m, rfl⟩ := mem_phaseSpan_iff.1 hz
  refine ⟨m, Int.isUnit_iff.1 (isUnit_of_dvd_one ?_), rfl⟩
  exact (Zsqrtd.intCast_dvd_intCast m 1).1
    (by simpa using isUnit_iff_dvd_one.1 (IsUnit.mul_iff.1 hu).1)

/-- The inverse has the phase of the element. -/
theorem inverse_mem_phaseSpan {k : ℕ} {z : GaussianInt} (hz : z ∈ phaseSpan k) :
    Ring.inverse z ∈ phaseSpan k := by
  by_cases hu : IsUnit z
  · obtain ⟨ε, hε, rfl⟩ := exists_sign_mul_of_isUnit hz hu
    have he : (ε : GaussianInt) * ε = 1 := by rcases hε with rfl | rfl <;> simp
    have hs : (((-1) ^ k : ℤ) : GaussianInt) * (gaussianI : GaussianInt) ^ (2 * k) = 1 := by
      rw [gaussianI_pow_two_mul, ← Int.cast_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        Int.cast_one]
    refine mem_phaseSpan_iff.2 ⟨ε * (-1) ^ k, ?_⟩
    refine (left_inv_eq_right_inv (a := (ε : GaussianInt) * (gaussianI : GaussianInt) ^ k) ?_
      (Ring.mul_inverse_cancel _ hu))
    rw [Int.cast_mul]
    calc _ = ((ε : GaussianInt) * ε) *
          ((((-1) ^ k : ℤ) : GaussianInt) * (gaussianI : GaussianInt) ^ (2 * k)) := by ring
      _ = 1 := by rw [he, hs, one_mul]
  · rw [Ring.inverse_non_unit _ hu]
    exact zero_mem _

/-- A unit with the phase of two ends differs by a sign from the quotient of their phases. -/
theorem exists_sign_of_mem_phaseSpan {a b : ℕ} {z : GaussianInt} (hz : z ∈ phaseSpan (a + b))
    (hu : IsUnit z) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      z * (gaussianI : GaussianInt) ^ b = (ε : GaussianInt) * (gaussianI : GaussianInt) ^ a := by
  obtain ⟨ε, hε, rfl⟩ := exists_sign_mul_of_isUnit hz hu
  refine ⟨ε * (-1) ^ b, ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ b with h | h <;> simp [h]
  · rw [Int.cast_mul, ← gaussianI_pow_two_mul]
    ring

variable {S T : Smoothing 0}

open scoped Classical in
/-- The value of a component has the phase of its coloured circles. -/
theorem componentColourValue_mem_phaseSpan (κ : Atom S T → Bool)
    {p : ComponentData (Atom S T)} (hp : p.IsSurface) :
    componentColourValue κ p ∈ phaseSpan (p.boundary.filter fun a => κ a).card := by
  obtain ⟨-, g, hg⟩ := hp
  have hw : ComponentData.walls p = ∅ := Subsingleton.elim _ _
  have hcard : p.boundary.card = p.boundary.toLeft.card + p.boundary.toRight.toLeft.card := by
    have h1 := Finset.card_toLeft_add_card_toRight (u := p.boundary)
    have h2 := Finset.card_toLeft_add_card_toRight (u := p.boundary.toRight)
    have h3 : p.boundary.toRight.toRight.card = 0 := by
      rw [show p.boundary.toRight.toRight = ∅ from hw, Finset.card_empty]
    omega
  rw [hw] at hg
  simp only [ComponentData.boundaryCircles, hw, Finset.image_empty, Finset.card_empty, add_zero,
    Nat.cast_zero, ← hcard] at hg
  have hdeg : p.degree = 2 * (1 - (g : ℤ) - p.boundary.card) + p.boundary.card := by omega
  have hpow : ∀ n : ℕ, ((gaussianI ^ (2 * (1 - (g : ℤ) - p.boundary.card) + n) : GaussianIntˣ) :
      GaussianInt) = (((-1 : ℤˣ) ^ (1 - (g : ℤ) - p.boundary.card) : ℤˣ) : ℤ) *
        (gaussianI : GaussianInt) ^ n := by
    intro n
    have h2 : gaussianI ^ (2 : ℤ) = Units.map (Int.castRingHom GaussianInt).toMonoidHom (-1) := by
      refine Units.ext ?_
      show ((gaussianI ^ 2 : GaussianIntˣ) : GaussianInt) = _
      decide
    rw [zpow_add, zpow_mul, h2, ← map_zpow, zpow_natCast]
    rfl
  rcases p.boundary.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · refine mem_phaseSpan_iff.2
      ⟨(((-1 : ℤˣ) ^ (1 - (g : ℤ) - p.boundary.card) : ℤˣ) : ℤ) + 1, ?_⟩
    have h0 := hpow 0
    rw [pow_zero, mul_one, Nat.cast_zero, add_zero, he, Finset.card_empty, Nat.cast_zero,
      sub_zero] at h0
    simp [componentColourValue, colourWeight, he, hdeg, h0]
  rw [componentColourValue_of_mem κ ha]
  split_ifs with hall
  · cases hκ : κ a
    · rw [Finset.filter_false_of_mem fun x hx => by simp [hall x hx, hκ]]
      exact mem_phaseSpan_iff.2 ⟨1, by simp [colourWeight]⟩
    · rw [Finset.filter_true_of_mem fun x hx => by simp [hall x hx, hκ]]
      exact mem_phaseSpan_iff.2 ⟨_, (hpow _).symm.trans (by simp [colourWeight, hdeg])⟩
  · exact zero_mem _

open scoped Classical in
/-- The value of a cobordism has the phase of the coloured circles of both ends. -/
theorem cobordismColour_mem_phaseSpan (f : Cobordism S T) (x : S.Circle → Bool)
    (y : T.Circle → Bool) (e : Fin 0 → Bool) :
    cobordismColour f x y e ∈
      phaseSpan ((Finset.univ.filter fun C => x C).card +
          (Finset.univ.filter fun C => y C).card) := by
  have hsum : (f.components.map fun p => (p.boundary.filter fun a =>
      boundaryColour x y e a).card).sum =
      (Finset.univ.filter fun C => x C).card + (Finset.univ.filter fun C => y C).card := by
    have h1 : ∀ F : Multiset (ComponentData (Atom S T)),
        (F.map fun p => (p.boundary.filter fun a => boundaryColour x y e a).card).sum =
          ∑ a ∈ Finset.univ.filter (fun a => boundaryColour x y e a),
            F.countP (fun p => a ∈ p.boundary) := by
      intro F
      induction F using Multiset.induction with
      | empty => simp
      | cons p F ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, ih,
          Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        rw [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
        congr 1
        ext a
        simp [and_comm]
    rw [h1, Finset.sum_congr rfl fun a _ => f.countP_eq_one a, Finset.sum_const, smul_eq_mul,
      mul_one, ← Finset.card_toLeft_add_card_toRight,
      ← Finset.card_toLeft_add_card_toRight (u := (Finset.filter _ _).toRight)]
    have h0 : ∀ s : Finset (Fin 0), s.card = 0 := fun s => by simp [Subsingleton.elim s ∅]
    rw [h0, add_zero]
    congr 2 <;> ext a <;> simp
  rw [← hsum, cobordismColour, colourValue]
  have hF := f.isSurface
  generalize f.components = F at hF ⊢
  induction F using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    exact one_mem_phaseSpan 0
  | cons p F ih =>
    obtain ⟨m, hm⟩ := mem_phaseSpan_iff.1
      (componentColourValue_mem_phaseSpan (boundaryColour x y e)
          (hF p (Multiset.mem_cons_self _ _)))
    obtain ⟨n, hn⟩ := mem_phaseSpan_iff.1 (ih fun q hq => hF q (Multiset.mem_cons_of_mem hq))
    refine mem_phaseSpan_iff.2 ⟨m * n, ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ← hm, ← hn, Int.cast_mul,
      pow_add]
    ring

variable {K L : CochainComplex (Mat_ (UndottedCob ℤ 0)) ℤ}

/-- The number of coloured circles of a colour cycle. -/
def ColourCycle.weight {e : Fin 0 → Bool} (a : ColourCycle K e) : ℕ :=
  (Finset.univ.filter fun C => a.colour C).card

/-- The value of a map has the phase of the coloured circles of both colour cycles. -/
theorem colourPairing_mem_phaseSpan {e : Fin 0 → Bool} (a : ColourCycle K e) (b : ColourCycle L e)
    (φ : K ⟶ L) : colourPairing a b φ ∈ phaseSpan (a.weight + b.weight) := by
  show colourHom a.colour b.colour e (φ.f 0 a.index b.index).1 ∈ _
  generalize (φ.f 0 a.index b.index).1 = u
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [Submodule.Quotient.mk_add, _root_.map_add]
    exact add_mem hu hv
  | single f c =>
    show Finsupp.linearCombination ℤ (fun f => cobordismColour f a.colour b.colour e)
      (Finsupp.single f c) ∈ _
    rw [Finsupp.linearCombination_single]
    exact Submodule.smul_mem _ c (cobordismColour_mem_phaseSpan f a.colour b.colour e)

end Canon.BarNatan

end
