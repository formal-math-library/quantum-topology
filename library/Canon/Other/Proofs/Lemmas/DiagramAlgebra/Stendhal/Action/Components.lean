import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional
import Mathlib.Algebra.Algebra.Pi

/-!
# All colour contents at once

`Components P lam` is the product of the algebras `T^lam(ν)` over all `ν`. Adding a black strand of
colour `i` at the far right of every component is a multiplicative map of it to itself. Dots and
crossings at positions counted from the right end, and the sums of the triples with a given
property, are elements of it, and their behaviour under that map is elementary.

## Main definitions

* `Canon.Stendhal.Components`, `Canon.Stendhal.Components.shift`: the product and the added strand.
* `Canon.Stendhal.Components.predIdem`: the sum of the triples with a property.
* `Canon.Stendhal.Components.lastDot`, `Canon.Stendhal.Components.lastCross`: dots and crossings
  counted from the right.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- The product of the algebras `T^lam(ν)` over the colour contents `ν`. -/
abbrev Components : Type (max u v) := ∀ ν : I →₀ ℕ, TensorProductAlgebra P lam ν

namespace Components

open TensorProductAlgebra (ofStendhal addStrand addStrand_ofStendhal)

open scoped Classical

/-- The identification of the algebras of equal contents. -/
def castContent {ν ν' : I →₀ ℕ} (h : ν = ν') :
    TensorProductAlgebra P lam ν →ₐ[k] TensorProductAlgebra P lam ν' :=
  h ▸ AlgHom.id k _

lemma sub_single_add {i : I} {μ : I →₀ ℕ} (h : 0 < μ i) :
    μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := by
  ext j
  rcases eq_or_ne i j with rfl | hj
  · simp; omega
  · simp [hj]

/-- A black strand of colour `i` added at the far right, in every component. -/
def shift (i : I) : Components P lam →ₙₐ[k] Components P lam where
  toFun b μ := if h : 0 < μ i then
    castContent P lam (sub_single_add h) (addStrand _ P lam i (b (μ - Finsupp.single i 1))) else 0
  map_smul' c b := funext fun μ => by
    by_cases h : 0 < μ i <;> simp [h]
  map_zero' := funext fun μ => by
    by_cases h : 0 < μ i <;> simp [h]
  map_add' a b := funext fun μ => by
    by_cases h : 0 < μ i <;> simp [h]
  map_mul' a b := funext fun μ => by
    by_cases h : 0 < μ i <;> simp [h]

variable {P lam}

lemma shift_apply_add (i : I) (b : Components P lam) (ν : I →₀ ℕ) :
    shift P lam i b (ν + Finsupp.single i 1) = addStrand ν P lam i (b ν) := by
  have h : 0 < (ν + Finsupp.single i 1 : I →₀ ℕ) i := by simp
  show dite _ _ _ = _
  rw [dif_pos h]
  suffices key : ∀ ν' (e : ν' + Finsupp.single i 1 = ν + Finsupp.single i 1),
      castContent P lam e (addStrand ν' P lam i (b ν')) = addStrand ν P lam i (b ν) from key _ _
  intro ν' e
  obtain rfl := add_right_cancel e
  rfl

lemma shift_apply_eq_zero {i : I} {μ : I →₀ ℕ} (h : μ i = 0) (b : Components P lam) :
    shift P lam i b μ = 0 := dif_neg (by omega)

/-- Two elements that agree after a strand of colour `i` is added agree on all contents. -/
lemma ext_shift {i : I} {a b : Components P lam}
    (h0 : ∀ μ : I →₀ ℕ, μ i = 0 → a μ = b μ)
    (h : ∀ ν, a (ν + Finsupp.single i 1) = b (ν + Finsupp.single i 1)) : a = b := by
  funext μ
  rcases Nat.eq_zero_or_pos (μ i) with hμ | hμ
  · exact h0 μ hμ
  · rw [← sub_single_add hμ]
    exact h _

variable (P lam)

/-- The sum of the vertical strands of the triples with the property `p`. -/
def predIdem (p : List (Option I) → Prop) : Components P lam := fun ν =>
  ∑ w : Triple ν ℓ, if p w.1 then TensorProductAlgebra.e P lam w else 0

/-- The dot on the strand in position `c` from the right, `c = 1` being the last one. -/
def lastDot (c : ℕ) : Components P lam := fun ν =>
  if c ≤ KLR.size ν + ℓ then
    ofStendhal P lam ν (StendhalAlgebra.x P lam ν (KLR.size ν + ℓ - c)) else 0

/-- The crossing of the strands in positions `c` and `c - 1` from the right. -/
def lastCross (c : ℕ) : Components P lam := fun ν =>
  if c ≤ KLR.size ν + ℓ then
    ofStendhal P lam ν (StendhalAlgebra.tau P lam ν (KLR.size ν + ℓ - c)) else 0

variable {P lam}

lemma predIdem_congr {p q : List (Option I) → Prop}
    (h : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ), p w.1 ↔ q w.1) :
    predIdem P lam p = predIdem P lam q :=
  funext fun ν => Finset.sum_congr rfl fun w _ => by simp only [h ν w]

lemma e_mul_e {ν : I →₀ ℕ} (w z : Triple ν ℓ) :
    TensorProductAlgebra.e P lam w * TensorProductAlgebra.e P lam z =
      if w = z then TensorProductAlgebra.e P lam w else 0 := by
  rw [TensorProductAlgebra.e, TensorProductAlgebra.e, ← map_mul, StendhalAlgebra.e_mul_e]
  split_ifs <;> simp

lemma predIdem_apply_mul_e (p : List (Option I) → Prop) {ν : I →₀ ℕ} (w : Triple ν ℓ) :
    predIdem P lam p ν * TensorProductAlgebra.e P lam w =
      if p w.1 then TensorProductAlgebra.e P lam w else 0 := by
  rw [predIdem, Finset.sum_mul, Finset.sum_eq_single w]
  · split_ifs <;> simp [e_mul_e]
  · intro z _ hz
    split_ifs <;> simp [e_mul_e, hz]
  · simp

lemma sum_e {ν : I →₀ ℕ} : ∑ w : Triple ν ℓ, TensorProductAlgebra.e P lam w = 1 := by
  rw [← map_one (ofStendhal P lam ν), ← StendhalAlgebra.sum_e P lam, map_sum]
  rfl

/-- Equality is tested triple by triple. -/
lemma ext_triple {a b : Components P lam} (h : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ),
    a ν * TensorProductAlgebra.e P lam w = b ν * TensorProductAlgebra.e P lam w) : a = b :=
  funext fun ν => by
    rw [← mul_one (a ν), ← mul_one (b ν), ← sum_e, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => h ν w

/-- Equality on the triples with a property is tested triple by triple. -/
lemma mul_predIdem_congr {p : List (Option I) → Prop} {a b : Components P lam}
    (h : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ), p w.1 →
      a ν * TensorProductAlgebra.e P lam w = b ν * TensorProductAlgebra.e P lam w) :
    a * predIdem P lam p = b * predIdem P lam p := by
  refine ext_triple fun ν w => ?_
  rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, predIdem_apply_mul_e]
  split_ifs with hp
  exacts [h ν w hp, by simp]

lemma predIdem_mul_predIdem (p q : List (Option I) → Prop) :
    predIdem P lam p * predIdem P lam q = predIdem P lam fun l => p l ∧ q l := by
  refine ext_triple fun ν w => ?_
  rw [Pi.mul_apply, mul_assoc, predIdem_apply_mul_e q w, predIdem_apply_mul_e]
  split_ifs <;> simp_all [predIdem_apply_mul_e]

lemma commute_lastDot_e (c : ℕ) {ν : I →₀ ℕ} (w : Triple ν ℓ) :
    Commute (lastDot P lam c ν) (TensorProductAlgebra.e P lam w) := by
  rw [lastDot]
  split_ifs
  · exact (show Commute _ _ from StendhalAlgebra.x_mul_e P lam _ w).map (ofStendhal P lam ν)
  · exact Commute.zero_left _

lemma commute_lastDot_predIdem (c : ℕ) (p : List (Option I) → Prop) :
    Commute (lastDot P lam c) (predIdem P lam p) := by
  refine funext fun ν => ?_
  simp only [Pi.mul_apply, predIdem, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · exact (commute_lastDot_e c w).eq
  · simp

/-- A crossing counted from the right exchanges the two strands. -/
lemma lastCross_mul_predIdem (c : ℕ) {p q : List (Option I) → Prop}
    (h : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ), c ≤ KLR.size ν + ℓ →
      (p w.1 ↔ q (w.swap (KLR.size ν + ℓ - c)).1)) :
    lastCross P lam c * predIdem P lam p = predIdem P lam q * lastCross P lam c := by
  refine ext_triple fun ν w => ?_
  simp only [Pi.mul_apply, lastCross]
  split_ifs with hc
  swap
  · simp
  rw [mul_assoc, predIdem_apply_mul_e, mul_assoc]
  set a := KLR.size ν + ℓ - c
  have ht : ofStendhal P lam ν (StendhalAlgebra.tau P lam ν a) * TensorProductAlgebra.e P lam w =
      TensorProductAlgebra.e P lam (w.swap a) *
        ofStendhal P lam ν (StendhalAlgebra.tau P lam ν a) := by
    rw [TensorProductAlgebra.e, TensorProductAlgebra.e, ← map_mul, StendhalAlgebra.tau_mul_e,
      map_mul]
  rw [ht, ← mul_assoc, predIdem_apply_mul_e]
  simp only [h ν w hc]
  split_ifs with hq
  · exact ht
  · simp

lemma not_ends_of_eq_zero {i : I} {μ : I →₀ ℕ} (hμ : μ i = 0) (w : Triple μ ℓ)
    (l : List (Option I)) : w.1 ≠ l ++ [some i] := by
  intro hl
  have h : some i ∈ ((Finsupp.toMultiset μ).map some + Multiset.replicate ℓ none) := by
    rw [← w.2, hl]
    simp
  rcases Multiset.mem_add.1 h with h | h
  · obtain ⟨j, hj, hji⟩ := Multiset.mem_map.1 h
    obtain rfl := Option.some_injective _ hji
    exact Finsupp.mem_support_iff.1 ((Finsupp.mem_toMultiset μ j).1 hj) hμ
  · simpa using Multiset.eq_of_mem_replicate h

/-- There is one context for a strand at the far right. -/
lemma sum_lastBlack_context {A : Type*} [AddCommMonoid A] (i : I) (ν : I →₀ ℕ)
    (f : (Placement.lastBlack ν lam i).Context → A) : ∑ c, f c = f PUnit.unit :=
  Finset.sum_eq_single_of_mem (s := Finset.univ)
    (PUnit.unit : (Placement.lastBlack ν lam i).Context) (Finset.mem_univ _)
    fun _ _ h => absurd rfl h

lemma lastBlack_unit (i : I) (ν : I →₀ ℕ) :
    ofStendhal P lam _ ((Placement.lastBlack ν lam i).unit P) =
      predIdem P lam (fun l => ∃ l', l = l' ++ [some i]) (ν + Finsupp.single i 1) := by
  rw [Placement.unit, insertUnit, map_sum, sum_lastBlack_context, map_sum, predIdem,
      ← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ => w.appendBlack i) (fun w _ => ?_) (fun w _ z _ h => ?_)
    (fun z hz => ?_) fun w _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w.1, rfl⟩
  · exact Triple.ext (List.append_left_injective _ (congrArg Triple.val h))
  · obtain ⟨l, hl⟩ := (Finset.mem_filter.1 hz).2
    refine ⟨⟨l, ?_⟩, Finset.mem_univ _, Triple.ext hl.symm⟩
    have h := z.2
    rw [hl, ← Multiset.coe_add, map_add, Finsupp.toMultiset_single, one_nsmul, Multiset.map_add,
      Multiset.map_singleton, add_right_comm] at h
    exact add_right_cancel h

lemma shift_one (i : I) :
    shift P lam i 1 = predIdem P lam fun l => ∃ l', l = l' ++ [some i] := by
  refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
  · rw [shift_apply_eq_zero hμ]
    refine (Finset.sum_eq_zero fun w _ => if_neg ?_).symm
    rintro ⟨l, hl⟩
    exact not_ends_of_eq_zero hμ w l hl
  · rw [shift_apply_add, Pi.one_apply, ← map_one (ofStendhal P lam ν), addStrand_ofStendhal,
      Placement.hom_one, lastBlack_unit]

lemma shift_predIdem (i : I) (p : List (Option I) → Prop) :
    shift P lam i (predIdem P lam p) =
      predIdem P lam fun l => ∃ l', l = l' ++ [some i] ∧ p l' := by
  refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
  · rw [shift_apply_eq_zero hμ]
    refine (Finset.sum_eq_zero fun w _ => if_neg ?_).symm
    rintro ⟨l, hl, -⟩
    exact not_ends_of_eq_zero hμ w l hl
  rw [shift_apply_add, predIdem, map_sum, predIdem, ← Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun w _ => (apply_ite (addStrand ν P lam i) _ _ _).trans
    (by rw [map_zero])) ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ => w.appendBlack i) (fun w hw => ?_) (fun w _ z _ h => ?_)
    (fun z hz => ?_) fun w _ => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w.1, rfl, (Finset.mem_filter.1 hw).2⟩
  · exact Triple.ext (List.append_left_injective _ (congrArg Triple.val h))
  · obtain ⟨l, hl, hp⟩ := (Finset.mem_filter.1 hz).2
    refine ⟨⟨l, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, Triple.ext hl.symm⟩
    have h := z.2
    rw [hl, ← Multiset.coe_add, map_add, Finsupp.toMultiset_single, one_nsmul, Multiset.map_add,
      Multiset.map_singleton, add_right_comm] at h
    exact add_right_cancel h
  · rw [TensorProductAlgebra.e, addStrand_ofStendhal, Placement.hom_e, Placement.idem,
      sum_lastBlack_context]
    rfl

lemma size_add_single (ν : I →₀ ℕ) (i : I) :
    KLR.size (ν + Finsupp.single i 1) = KLR.size ν + 1 := by
  simp [KLR.size]

lemma shift_lastDot (i : I) {c : ℕ} (hc : 1 ≤ c) :
    shift P lam i (lastDot P lam c) = lastDot P lam (c + 1) * shift P lam i 1 := by
  refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
  · rw [Pi.mul_apply, shift_apply_eq_zero hμ, shift_apply_eq_zero hμ, mul_zero]
  rw [Pi.mul_apply, shift_apply_add, shift_apply_add, Pi.one_apply, ← map_one (ofStendhal P lam ν),
    addStrand_ofStendhal, Placement.hom_one, lastDot, lastDot, size_add_single]
  by_cases h : c ≤ KLR.size ν + ℓ
  · rw [if_pos h, if_pos (by omega), addStrand_ofStendhal,
      (Placement.lastBlack ν lam i).hom_x P (by omega), map_mul,
      show (Placement.lastBlack ν lam i).offset + (KLR.size ν + ℓ - c) =
        KLR.size ν + 1 + ℓ - (c + 1) by simp [Placement.lastBlack]; omega]
  · rw [if_neg h, if_neg (by omega), map_zero, zero_mul]

lemma shift_lastCross (i : I) {c : ℕ} (hc : 2 ≤ c) :
    shift P lam i (lastCross P lam c) = lastCross P lam (c + 1) * shift P lam i 1 := by
  refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
  · rw [Pi.mul_apply, shift_apply_eq_zero hμ, shift_apply_eq_zero hμ, mul_zero]
  rw [Pi.mul_apply, shift_apply_add, shift_apply_add, Pi.one_apply, ← map_one (ofStendhal P lam ν),
    addStrand_ofStendhal, Placement.hom_one, lastCross, lastCross, size_add_single]
  by_cases h : c ≤ KLR.size ν + ℓ
  · rw [if_pos h, if_pos (by omega), addStrand_ofStendhal,
      (Placement.lastBlack ν lam i).hom_tau P (by omega),
      map_mul, show (Placement.lastBlack ν lam i).offset + (KLR.size ν + ℓ - c) =
        KLR.size ν + 1 + ℓ - (c + 1) by simp [Placement.lastBlack]; omega]
  · rw [if_neg h, if_neg (by omega), map_zero, zero_mul]

end Components

end Canon.Stendhal

end
