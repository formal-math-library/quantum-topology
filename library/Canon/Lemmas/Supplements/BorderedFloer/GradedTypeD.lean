/-
Gradings of type D structures over the torus algebra by the integers.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Bands
import Mathlib.Tactic.Linarith

/-!
# Graded type D structures and bands

Let integers on the generators of a type D structure and on the four sides of the cut-open torus be
such that every entry of the structure matrix keeps their sum.  The strands of a homotopy
equivalent band structure then have weight zero: the integers of the sides that a closed strand
leaves and of those at which it arrives have the same sum.

## Main definitions

* `Supplements.TypeDGrading.IsGrading`: the integers are a grading.
* `Supplements.TypeDGrading.weight`: the weight of a strand.

## Main results

* `Supplements.TypeDGrading.weight_eq_zero`: the weight of a closed strand.
-/

open Finset BorderedFloer TorusAlgebra CurveUniqueness

namespace Supplements.TypeDGrading

variable {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G] [DecidableEq G']
  {N : TypeD G} {P : TypeD G'} {κ : Fin 4 → ℤ} {h : G → ℤ}

/-- The integers `h` on the generators and `κ` on the sides grade the type D structure `N`: every
entry of its structure matrix keeps their sum. -/
def IsGrading (N : TypeD G) (κ : Fin 4 → ℤ) (h : G → ℤ) : Prop :=
  ∀ a z i j, (N.δ a z).1 i j ≠ 0 → h a + κ i = h z + κ j

/-- The part of degree `d` of a vector. -/
def degreePart (h : G → ℤ) (d : ℤ) (x : G → ZMod 2) : G → ZMod 2 :=
  fun a => if h a = d then x a else 0

omit [DecidableEq G] in
/-- A vector is the sum of its parts. -/
theorem sum_degreePart (h : G → ℤ) (x : G → ZMod 2) :
    ∑ d ∈ univ.image h, degreePart h d x = x := by
  funext a
  simp [degreePart, Finset.sum_apply]

omit [DecidableEq G] [Fintype G] in
theorem isOnSide_degreePart {idem : G → ZMod 2} {s : Fin 4} {x : G → ZMod 2}
    (hx : IsOnSide idem s x) (d : ℤ) : IsOnSide idem s (degreePart h d x) := fun a ha =>
  hx a fun h0 => ha (by simp [degreePart, h0])

/-- The structure matrix carries parts of a degree to such parts. -/
theorem linkedUp_degreePart (hN : IsGrading N κ h) {s t : Fin 4} {x y : G → ZMod 2}
    (hxy : LinkedUp N s t x y) (d : ℤ) :
    LinkedUp N s t (degreePart h (d - κ s) x) (degreePart h (d - κ t) y) := by
  obtain ⟨v, hv, rfl, hw, rfl⟩ := hxy
  have key : ∀ l, push N.δ (fun k => degreePart h (d - κ k) (v k)) l =
      degreePart h (d - κ l) (push N.δ v l) := fun l => by
    funext z
    have : ∀ k a, degreePart h (d - κ k) (v k) a * (N.δ a z).1 k l =
        if h z = d - κ l then v k a * (N.δ a z).1 k l else 0 := fun k a => by
      by_cases h0 : (N.δ a z).1 k l = 0
      · simp [h0]
      · have := hN a z k l h0
        rw [degreePart, ite_mul, zero_mul]
        exact if_congr ⟨fun e => by linarith, fun e => by linarith⟩ rfl rfl
    refine (sum_congr rfl fun k _ => sum_congr rfl fun a _ => this k a).trans ?_
    show _ = if h z = d - κ l then ∑ k, ∑ a, v k a * (N.δ a z).1 k l else 0
    split_ifs <;> simp
  refine ⟨fun k => degreePart h (d - κ k) (v k), fun k hk => ?_, rfl, fun l hl => ?_, key t⟩
  · simp only [hv k hk]
    exact funext fun a => ite_self _
  · rw [key, hw l hl]
    exact funext fun a => ite_self _

/-- The relation of two sides relates parts of a degree. -/
theorem linked_degreePart (hN : IsGrading N κ h) {s t : Fin 4} {x y : G → ZMod 2}
    (hxy : Linked N s t x y) (d : ℤ) :
    Linked N s t (degreePart h (d - κ s) x) (degreePart h (d - κ t) y) := by
  refine ⟨isOnSide_degreePart hxy.1 _, isOnSide_degreePart hxy.2.1 _, ?_⟩
  have h' := hxy.2.2
  split_ifs at h' ⊢ <;> exact linkedUp_degreePart hN h' d

/-- The weight of the first `n` steps of a strand: the integers of the sides that it leaves less
those of the sides at which it arrives. -/
def weight (κ : Fin 4 → ℤ) (B : Bands P) (n : ℕ) (e : B.End) : ℤ :=
  ∑ j ∈ range n, (κ (B.side (B.next^[j] e)) - κ (B.route e j))

theorem weight_succ (B : Bands P) (n : ℕ) (e : B.End) :
    weight κ B (n + 1) e = κ (B.side e) - κ (B.route e 0) + weight κ B n (B.next e) := by
  rw [weight, sum_range_succ', add_comm]
  rfl

/-- A closed strand that is run through several times. -/
theorem weight_mul (B : Bands P) {p : ℕ} {e : B.End} (hp : B.next^[p] e = e) (m : ℕ) :
    weight κ B (p * m) e = m * weight κ B p e := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    have hm : B.next^[p * m] e = e := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hp m
    rw [mul_add, mul_one, weight, sum_range_add, ← weight, ih]
    have : ∀ j, B.next^[p * m + j] e = B.next^[j] e := fun j => by
      rw [add_comm, Function.iterate_add_apply, hm]
    simp only [Bands.route, this]
    push_cast
    rw [weight]
    simp only [Bands.route]
    ring

/-- The relation along a strand of another structure changes degrees by the weight. -/
theorem chain_degreePart (hN : IsGrading N κ h) (B : Bands P) : ∀ (n : ℕ) (e : B.End)
    {x y : G → ZMod 2}, Chain N n (B.side e) (B.route e) x y → ∀ d,
      Chain N n (B.side e) (B.route e) (degreePart h d x)
        (degreePart h (d + weight κ B n e) y)
  | 0, e, x, y, ⟨hx, hxy⟩, d => ⟨isOnSide_degreePart hx d, by simp [hxy, weight]⟩
  | n + 1, e, x, y, ⟨z, hz, hc⟩, d => by
    refine ⟨degreePart h (d + κ (B.side e) - κ (B.route e 0)) z, ?_, ?_⟩
    · simpa using linked_degreePart hN hz (d + κ (B.side e))
    · have hs : B.route e 0 + 2 = B.side (B.next e) := (B.side_next e).symm
      rw [hs] at hc ⊢
      have := chain_degreePart hN B n (B.next e) hc (d + κ (B.side e) - κ (B.route e 0))
      rwa [add_sub_assoc, add_assoc, ← weight_succ, ← add_sub_assoc] at this

/-- **Closed strands have weight zero.**  If a graded type D structure is homotopy equivalent to a
band structure, the integers of the sides that a closed strand leaves and of those at which it
arrives have the same sum. -/
theorem weight_eq_zero (hN : IsGrading N κ h) (B : Bands P) (hP : N.IsHomotopyEquivalent P)
    {e : B.End} (hdim : 0 < B.dim e.1) {p : ℕ} (hp : B.next^[p] e = e) :
    weight κ B p e = 0 := by
  obtain ⟨f, g, -, b, hf, hg, -, -, hdf, hdg, -, hgf⟩ := hP
  -- degrees of generators lie in an interval
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ a b, |h a - h b| < m := by
    refine ⟨∑ a, ∑ b, (h a - h b).natAbs + 1, fun a b => ?_⟩
    have h1 : (h a - h b).natAbs ≤ ∑ b, (h a - h b).natAbs :=
      single_le_sum (f := fun b => (h a - h b).natAbs) (fun _ _ => zero_le) (mem_univ b)
    have h2 : ∑ b, (h a - h b).natAbs ≤ ∑ a, ∑ b, (h a - h b).natAbs :=
      single_le_sum (f := fun a => ∑ b, (h a - h b).natAbs) (fun _ _ => zero_le) (mem_univ a)
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.lt_succ_of_le (h1.trans h2)
  by_contra hW
  set n := p * m
  have hV : (m : ℤ) ≤ |weight κ B n e| := by
    rw [weight_mul B hp, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (Nat.cast_nonneg m) (Int.one_le_abs hW)
  set s := B.side e
  let u : Fin (B.dim e.1) → ZMod 2 := fun _ => 1
  have h1 := chain_lead hg hdg (B.chain_single e (fun _ _ => rfl : B.Follows n (B.route e) e) u)
  set x := lead g s (B.single e.1 u)
  have hf0 : ∀ k, lead f k (0 : G → ZMod 2) = 0 := fun k => by funext z; simp [lead]
  -- a part of the vector is carried to a part of a degree that does not occur
  have h2 : ∀ d, B.part (lead f s (degreePart h d x)) e.1 = 0 := fun d => by
    by_cases hd : ∃ a, h a = d
    · obtain ⟨a, rfl⟩ := hd
      have h3 := chain_degreePart hN B n e h1 (h a)
      rw [show degreePart h (h a + weight κ B n e) _ = 0 from funext fun b => if_neg fun hb => by
        have := hm b a
        rw [hb, add_sub_cancel_left] at this
        exact hV.not_gt this] at h3
      have h4 := B.part_eq_carry (B.isPath_route n e) (chain_lead hf hdf h3) e rfl fun _ _ => rfl
      rw [hf0] at h4
      exact B.carry_eq_zero n e h4.symm
    · rw [show degreePart h d x = 0 from funext fun a => if_neg fun ha => hd ⟨a, ha⟩, hf0]
      rfl
  have h3 : B.part (lead f s x) e.1 = 0 := by
    rw [← sum_degreePart h x]
    funext i
    have : ∀ d, ∑ a, degreePart h d x a * (f a (B.gen ⟨e.1, i⟩)).1 s s = 0 := fun d =>
      congrFun (h2 d) i
    simp only [Bands.part, lead, Finset.sum_apply, Finset.sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun d _ => this d
  rw [← lead_mul, lead_eq_self_of_homotopic B.isStrictlyUpper b hgf (B.isOnSide_single e u),
    B.part_single_self] at h3
  exact one_ne_zero (congrFun h3 ⟨0, hdim⟩)

end Supplements.TypeDGrading
