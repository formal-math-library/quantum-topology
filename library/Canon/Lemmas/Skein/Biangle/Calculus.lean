/-
The biangle invariant of Bonahon and Wong on pictures: the State Sum Property, gluing, balance,
time switch and superposition.
-/
import Canon.Lemmas.Skein.Biangle.Basic

/-!
# The calculus of the biangle invariant on pictures

The biangle invariant `Skein.Biangle.eval` of a word of slices is a state sum.  This file proves
the properties of Section 4 of Bonahon and Wong, *Quantum traces*, that only use the shape of
the sum and not the values of the pieces.

## Main results

* `Skein.Biangle.eval_singleton`: the value of one slice.
* `Skein.Biangle.eval_append`, `Skein.Biangle.eval_append_finsum`: the State Sum Property of
  Proposition 13, for a picture cut into two.
* `Skein.Biangle.length_eq_of_eval_ne_zero`, `Skein.Biangle.sum_eq_of_eval_ne_zero`: a picture
  with a nonzero invariant changes the number of ends by its shift and keeps the sum of the
  states (Lemma 21).
* `Skein.Biangle.eval_cons_returnRight`, `Skein.Biangle.eval_cons_returnLeft`,
  `Skein.Biangle.eval_cons_cross`: gluing a piece to consecutive ends of the left edge.
* `Skein.Biangle.eval_concat_returnLeft`, `Skein.Biangle.eval_concat_returnRight`,
  `Skein.Biangle.eval_concat_cross`, `Skein.Biangle.eval_concat_crossInv`: gluing a piece to
  consecutive ends of the right edge.
* `Skein.Biangle.eval_time_switch`: two pieces at disjoint heights exchange (Figures 9 and 10).
* `Skein.Biangle.eval_append_raise`: the invariant of a superposition is the product of the
  invariants (Lemma 19).
-/

open Skein.IsQuantumTrace (returnValue)

noncomputable section

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-! ### The State Sum Property -/

/-- The operator of a word on a multiple of a state. -/
theorem op_single (w : Rˣ) (W : List Slice) (s : List ℤˣ) (c : R) :
    op w W (Finsupp.single s c) = c • op w W (Finsupp.single s 1) := by
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The coefficients of the operator of a word are the invariants of the word. -/
theorem op_apply (w : Rˣ) (W : List Slice) (f : List ℤˣ →₀ R) (t : List ℤˣ) :
    op w W f t = f.sum fun u c => c * eval w W u t := by
  conv_lhs => rw [← Finsupp.sum_single f]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [op_single, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- The State Sum Property for the first slice of a picture. -/
theorem eval_cons_eq_sum (w : Rˣ) (x : Slice) (W : List Slice) (s t : List ℤˣ) :
    eval w (x :: W) s t = (x.apply w s).sum fun u c => c * eval w W u t := by
  rw [eval_cons, op_apply]

/-- The invariant of one slice is a coefficient of the image of the state under the slice. -/
theorem eval_singleton_eq_apply (w : Rˣ) (x : Slice) (s t : List ℤˣ) :
    eval w [x] s t = x.apply w s t := by
  rw [eval_cons, op, LinearMap.id_apply]

/-- The image of a state under a slice as a sum over the set of the states of the right ends
of the piece. -/
theorem Slice.apply_append_eq_sum (w : Rˣ) (k : ℕ) (p : Piece) (a u b : List ℤˣ) (ha : a.length = k)
    (hu : u.length = p.source) :
    (⟨k, p⟩ : Slice).apply (R := R) w (a ++ u ++ b) =
      ∑ v ∈ p.outStates.toFinset, Finsupp.single (a ++ v ++ b) (p.weight w u v) := by
  rw [Slice.apply_append w k p a u b ha hu, List.sum_toFinset _ p.nodup_outStates]

/-- The Elementary Cases with through strands: the value of one slice. -/
theorem eval_singleton (w : Rˣ) (k : ℕ) (p : Piece) (a u v b : List ℤˣ) (ha : a.length = k)
    (hu : u.length = p.source) (hv : v.length = p.target) :
    eval (R := R) w [⟨k, p⟩] (a ++ u ++ b) (a ++ v ++ b) = p.weight w u v := by
  rw [eval_singleton_eq_apply, Slice.apply_append_eq_sum w k p a u b ha hu, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, List.append_left_inj, List.append_right_inj]
  rw [Finset.sum_ite_eq', if_pos (by simpa using (Piece.mem_outStates p v).mpr hv)]

/-- A slice sends a state only to states that differ from it in the ends of the piece. -/
theorem Slice.exists_of_apply_ne_zero (w : Rˣ) (x : Slice) (s t : List ℤˣ)
    (h : x.apply (R := R) w s t ≠ 0) :
    ∃ a u v b, a.length = x.below ∧ u.length = x.piece.source ∧ v.length = x.piece.target ∧
      s = a ++ u ++ b ∧ t = a ++ v ++ b ∧ x.piece.weight (R := R) w u v ≠ 0 := by
  obtain ⟨k, p⟩ := x
  by_cases hfit : k + p.source ≤ s.length
  · obtain ⟨a, u, b, rfl, ha, hu⟩ := exists_eq_append_of_le s k p.source hfit
    rw [Slice.apply_append_eq_sum w k p a u b ha hu, Finsupp.finsetSum_apply] at h
    obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finsupp.single_apply] at hne
    have ht : a ++ v ++ b = t := by
      by_contra hc
      exact hne (if_neg hc)
    rw [if_pos ht] at hne
    exact ⟨a, u, v, b, ha, hu, (Piece.mem_outStates p v).mp (by simpa using hv), rfl, ht.symm, hne⟩
  · exact absurd (by rw [Slice.apply_of_length_lt w _ s (by simpa using hfit)]; rfl) h

/-- State Sum Property of Proposition 13: cutting a picture into two. -/
theorem eval_append (w : Rˣ) (W₁ W₂ : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (W₁ ++ W₂) s t =
      (op w W₁ (Finsupp.single s 1)).sum fun u c => c * eval w W₂ u t := by
  rw [eval, op_append, LinearMap.comp_apply, op_apply]

/-- State Sum Property of Proposition 13, as a sum over all the states of the cut. -/
theorem eval_append_finsum (w : Rˣ) (W₁ W₂ : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (W₁ ++ W₂) s t = ∑ᶠ u, eval w W₁ s u * eval w W₂ u t := by
  rw [eval_append, Finsupp.sum]
  refine (finsum_eq_sum_of_support_subset _ fun u hu => ?_).symm
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact left_ne_zero_of_mul hu

/-- A picture with a nonzero invariant changes the number of ends by its shift. -/
theorem length_eq_of_eval_ne_zero (w : Rˣ) (W : List Slice) (s t : List ℤˣ)
    (h : eval (R := R) w W s t ≠ 0) : (t.length : ℤ) = s.length + shift W := by
  induction W generalizing s with
  | nil =>
    rw [eval_nil] at h
    obtain rfl : s = t := by
      by_contra hne
      exact h (if_neg hne)
    simp [shift]
  | cons x W ih =>
    rw [eval_cons_eq_sum, Finsupp.sum] at h
    obtain ⟨u, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a, m, v, b, -, hm, hv, rfl, rfl, -⟩ :=
      Slice.exists_of_apply_ne_zero w x s u (left_ne_zero_of_mul hne)
    rw [ih _ (right_ne_zero_of_mul hne)]
    simp only [shift, List.map_cons, List.sum_cons, List.length_append, hm, hv]
    push_cast
    ring

/-- A returning arc with a nonzero value has opposite states at its ends. -/
theorem add_eq_zero_of_returnValue_ne_zero (w : Rˣ) (ε₁ ε₂ : ℤˣ)
    (h : returnValue (R := R) w ε₁ ε₂ ≠ 0) : (ε₁ : ℤ) + ε₂ = 0 := by
  have hne : ε₁ ≠ ε₂ := by
    rintro rfl
    exact h (if_pos rfl)
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    simp_all

/-- A crossing with a nonzero value is balanced. -/
theorem add_eq_add_of_crossValue_ne_zero (w : Rˣ) (ε₁ ε₂ ε₁' ε₂' : ℤˣ)
    (h : crossValue (R := R) w ε₁ ε₂ ε₁' ε₂' ≠ 0) : (ε₁ : ℤ) + ε₂ = ε₁' + ε₂' := by
  by_cases h1 : ε₁ = ε₁' ∧ ε₂ = ε₂'
  · rw [h1.1, h1.2]
  · rw [crossValue, if_neg h1, zero_add] at h
    have h2 := right_ne_zero_of_mul h
    rw [add_eq_zero_of_returnValue_ne_zero w ε₁ ε₂ (left_ne_zero_of_mul h2),
      add_eq_zero_of_returnValue_ne_zero w ε₁' ε₂' (right_ne_zero_of_mul (right_ne_zero_of_mul h2))]

/-- The opposite crossing with a nonzero value is balanced. -/
theorem add_eq_add_of_crossInvValue_ne_zero (w : Rˣ) (ε₁ ε₂ ε₁' ε₂' : ℤˣ)
    (h : crossInvValue (R := R) w ε₁ ε₂ ε₁' ε₂' ≠ 0) : (ε₁ : ℤ) + ε₂ = ε₁' + ε₂' := by
  by_cases h1 : ε₁ = ε₁' ∧ ε₂ = ε₂'
  · rw [h1.1, h1.2]
  · rw [crossInvValue, if_neg h1, zero_add] at h
    have h2 := right_ne_zero_of_mul h
    rw [add_eq_zero_of_returnValue_ne_zero w ε₁ ε₂ (left_ne_zero_of_mul h2),
      add_eq_zero_of_returnValue_ne_zero w ε₁' ε₂' (right_ne_zero_of_mul (right_ne_zero_of_mul h2))]

/-- A piece with a nonzero value is balanced. -/
theorem Piece.sum_eq_of_weight_ne_zero (w : Rˣ) (p : Piece) (u v : List ℤˣ)
    (h : p.weight (R := R) w u v ≠ 0) :
    (u.map fun ε : ℤˣ => (ε : ℤ)).sum = (v.map fun ε : ℤˣ => (ε : ℤ)).sum := by
  cases p <;> rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, u⟩⟩⟩ <;>
    rcases v with _ | ⟨x', _ | ⟨y', _ | ⟨z', v⟩⟩⟩ <;>
    simp only [Piece.weight, ne_eq, not_true_eq_false] at h
  · have := add_eq_zero_of_returnValue_ne_zero w y x h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · have := add_eq_zero_of_returnValue_ne_zero w y' x' (right_ne_zero_of_mul h)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · have := add_eq_add_of_crossValue_ne_zero w y x y' x' h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · have := add_eq_add_of_crossInvValue_ne_zero w y x y' x' h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- Lemma 21 of Bonahon–Wong: a picture with a nonzero invariant is balanced. -/
theorem sum_eq_of_eval_ne_zero (w : Rˣ) (W : List Slice) (s t : List ℤˣ)
    (h : eval (R := R) w W s t ≠ 0) :
    (s.map fun ε : ℤˣ => (ε : ℤ)).sum = (t.map fun ε : ℤˣ => (ε : ℤ)).sum := by
  induction W generalizing s with
  | nil =>
    rw [eval_nil] at h
    obtain rfl : s = t := by
      by_contra hne
      exact h (if_neg hne)
    rfl
  | cons x W ih =>
    rw [eval_cons_eq_sum, Finsupp.sum] at h
    obtain ⟨u, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a, m, v, b, -, -, -, rfl, rfl, hw⟩ :=
      Slice.exists_of_apply_ne_zero w x s u (left_ne_zero_of_mul hne)
    rw [← ih _ (right_ne_zero_of_mul hne)]
    simp only [List.map_append, List.sum_append, Piece.sum_eq_of_weight_ne_zero w _ m v hw]

/-! ### Gluing a slice on the left -/

/-- Gluing a slice to the left edge of a picture, at the ends `u` of the state `a ++ u ++ b`. -/
theorem eval_cons_append (w : Rˣ) (p : Piece) (W : List Slice) (a u b t : List ℤˣ)
    (hu : u.length = p.source) :
    eval (R := R) w (⟨a.length, p⟩ :: W) (a ++ u ++ b) t =
      (p.outStates.map fun v => p.weight w u v * eval w W (a ++ v ++ b) t).sum := by
  rw [eval_cons, Slice.apply_append w _ p a u b rfl hu, map_list_sum, List.map_map,
    ← Finsupp.applyAddHom_apply, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, Finsupp.applyAddHom_apply]
  rw [op_single, Finsupp.smul_apply, smul_eq_mul]
  rfl

private theorem sum_units (f : ℤˣ → R) : ∑ ε : ℤˣ, f ε = f 1 + f (-1) := by
  rw [UnitsInt.univ]
  exact Finset.sum_pair (by decide)

/-- Gluing a returning arc to two consecutive ends of the left edge. -/
theorem eval_cons_returnRight (w : Rˣ) (W : List Slice) (a b t : List ℤˣ) :
    eval (R := R) w (⟨a.length, .returnRight⟩ :: W) (a ++ b) t =
      ∑ ε₁ : ℤˣ, ∑ ε₂ : ℤˣ, returnRightValue w ε₁ ε₂ * eval w W (a ++ ε₂ :: ε₁ :: b) t := by
  have h := eval_cons_append w .returnRight W a [] b t rfl
  rw [List.append_nil] at h
  rw [h]
  simp only [Piece.outStates, Piece.weight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, sum_units, List.append_assoc, List.cons_append, List.nil_append]
  abel

/-- A returning arc beside the left edge, between the ends of a picture. -/
theorem eval_cons_returnLeft (w : Rˣ) (W : List Slice) (a b t : List ℤˣ) (ε₁ ε₂ : ℤˣ) :
    eval (R := R) w (⟨a.length, .returnLeft⟩ :: W) (a ++ ε₂ :: ε₁ :: b) t =
      returnValue w ε₁ ε₂ * eval w W (a ++ b) t := by
  have h := eval_cons_append w .returnLeft W a [ε₂, ε₁] b t rfl
  rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at h
  rw [h]
  simp [Piece.outStates, Piece.weight]

/-- A crossing of two consecutive ends beside the left edge. -/
theorem eval_cons_cross (w : Rˣ) (W : List Slice) (a b t : List ℤˣ) (ε₁ ε₂ : ℤˣ) :
    eval (R := R) w (⟨a.length, .cross⟩ :: W) (a ++ ε₂ :: ε₁ :: b) t =
      ∑ ε₁' : ℤˣ, ∑ ε₂' : ℤˣ, crossValue w ε₁ ε₂ ε₁' ε₂' * eval w W (a ++ ε₂' :: ε₁' :: b) t := by
  have h := eval_cons_append w .cross W a [ε₂, ε₁] b t rfl
  rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at h
  rw [h]
  simp only [Piece.outStates, Piece.weight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, sum_units, List.append_assoc, List.cons_append, List.nil_append]
  abel

/-! ### Gluing a slice on the right -/

/-- If one slice only sends the states `g i` to the state `t`, with the coefficients `c i`, then
gluing it to the right edge of a picture sums the invariants of the picture at the `g i`. -/
theorem eval_concat_of_apply (w : Rˣ) {ι : Type*} [Fintype ι] (g : ι → List ℤˣ) (c : ι → R)
    (x : Slice) (t : List ℤˣ) (h : ∀ u, x.apply w u t = ∑ i, if u = g i then c i else 0)
    (W : List Slice) (s : List ℤˣ) :
    eval w (W ++ [x]) s t = ∑ i, eval w W s (g i) * c i := by
  rw [eval_append, Finsupp.sum]
  simp only [eval_singleton_eq_apply, h, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [show eval w W s (g i) = 0 from Finsupp.notMem_support_iff.mp hmem, zero_mul]

/-- One slice sends to `a ++ v ++ b` only states of the form `a ++ u ++ b`. -/
theorem Slice.exists_of_apply_append_ne_zero (w : Rˣ) (p : Piece) (s a v b : List ℤˣ)
    (hv : v.length = p.target)
    (h : (⟨a.length, p⟩ : Slice).apply (R := R) w s (a ++ v ++ b) ≠ 0) :
    ∃ u, u.length = p.source ∧ s = a ++ u ++ b := by
  obtain ⟨a', u, v', b', ha', hu, hv', rfl, ht, -⟩ := Slice.exists_of_apply_ne_zero w _ s _ h
  rw [List.append_assoc, List.append_assoc] at ht
  obtain ⟨rfl, ht'⟩ := List.append_inj ht ha'.symm
  obtain ⟨-, rfl⟩ := List.append_inj ht' (hv.trans hv'.symm)
  exact ⟨u, hu, rfl⟩

/-- Gluing a piece with two ends on the left to two consecutive ends of the right edge of a
picture. -/
theorem eval_concat_append (w : Rˣ) (p : Piece) (hp : p.source = 2) (W : List Slice)
    (s a v b : List ℤˣ) (hv : v.length = p.target) :
    eval (R := R) w (W ++ [⟨a.length, p⟩]) s (a ++ v ++ b) =
      ∑ ε₁ : ℤˣ, ∑ ε₂ : ℤˣ, eval w W s (a ++ ε₂ :: ε₁ :: b) * p.weight w [ε₂, ε₁] v := by
  rw [eval_concat_of_apply w (fun ε : ℤˣ × ℤˣ => a ++ ε.2 :: ε.1 :: b)
    (fun ε => p.weight w [ε.2, ε.1] v) ⟨a.length, p⟩ (a ++ v ++ b) ?_ W s, Fintype.sum_prod_type]
  intro u
  by_cases hu : ∃ m, m.length = p.source ∧ u = a ++ m ++ b
  · obtain ⟨m, hm, rfl⟩ := hu
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hm.trans hp)
    rw [← eval_singleton_eq_apply, eval_singleton w _ p a [x, y] v b rfl hm hv,
      Finset.sum_eq_single (y, x)]
    · simp
    · rintro ⟨ε₁, ε₂⟩ - hne
      refine if_neg fun h => hne ?_
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_right_inj,
        List.cons.injEq, and_true] at h
      rw [h.1, h.2]
    · simp
  · rw [show (⟨a.length, p⟩ : Slice).apply (R := R) w u (a ++ v ++ b) = 0 from
      by_contra fun h => hu (Slice.exists_of_apply_append_ne_zero w p u a v b hv h)]
    refine (Finset.sum_eq_zero fun ε _ => if_neg ?_).symm
    rintro rfl
    exact hu ⟨[ε.2, ε.1], hp.symm, by simp⟩

/-- Gluing a returning arc to two consecutive ends of the right edge. -/
theorem eval_concat_returnLeft (w : Rˣ) (W : List Slice) (s a b : List ℤˣ) :
    eval (R := R) w (W ++ [⟨a.length, .returnLeft⟩]) s (a ++ b) =
      ∑ ε₁ : ℤˣ, ∑ ε₂ : ℤˣ, eval w W s (a ++ ε₂ :: ε₁ :: b) * returnValue w ε₁ ε₂ := by
  have h := eval_concat_append w .returnLeft rfl W s a [] b rfl
  rwa [List.append_nil] at h

/-- A crossing of two consecutive ends beside the right edge. -/
theorem eval_concat_cross (w : Rˣ) (W : List Slice) (s a b : List ℤˣ) (ε₁' ε₂' : ℤˣ) :
    eval (R := R) w (W ++ [⟨a.length, .cross⟩]) s (a ++ ε₂' :: ε₁' :: b) =
      ∑ ε₁ : ℤˣ, ∑ ε₂ : ℤˣ, eval w W s (a ++ ε₂ :: ε₁ :: b) * crossValue w ε₁ ε₂ ε₁' ε₂' := by
  have h := eval_concat_append w .cross rfl W s a [ε₂', ε₁'] b rfl
  rwa [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at h

/-- The opposite crossing of two consecutive ends beside the right edge. -/
theorem eval_concat_crossInv (w : Rˣ) (W : List Slice) (s a b : List ℤˣ) (ε₁' ε₂' : ℤˣ) :
    eval (R := R) w (W ++ [⟨a.length, .crossInv⟩]) s (a ++ ε₂' :: ε₁' :: b) =
      ∑ ε₁ : ℤˣ, ∑ ε₂ : ℤˣ, eval w W s (a ++ ε₂ :: ε₁ :: b) * crossInvValue w ε₁ ε₂ ε₁' ε₂' := by
  have h := eval_concat_append w .crossInv rfl W s a [ε₂', ε₁'] b rfl
  rwa [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at h

/-- A returning arc beside the right edge, between the ends of a picture. -/
theorem eval_concat_returnRight (w : Rˣ) (W : List Slice) (s a b : List ℤˣ) (ε₁ ε₂ : ℤˣ) :
    eval (R := R) w (W ++ [⟨a.length, .returnRight⟩]) s (a ++ ε₂ :: ε₁ :: b) =
      eval w W s (a ++ b) * returnRightValue w ε₁ ε₂ := by
  have h := eval_concat_of_apply w (fun _ : Unit => a ++ b)
    (fun _ => returnRightValue (R := R) w ε₁ ε₂) ⟨a.length, .returnRight⟩
    (a ++ [ε₂, ε₁] ++ b) ?_ W s
  · simpa using h
  intro u
  rw [Fintype.sum_unique]
  split_ifs with hu
  · subst hu
    have h := eval_singleton (R := R) w a.length .returnRight a [] [ε₂, ε₁] b rfl rfl rfl
    rwa [List.append_nil, eval_singleton_eq_apply] at h
  · by_contra h
    obtain ⟨m, hm, rfl⟩ := Slice.exists_of_apply_append_ne_zero w .returnRight u a [ε₂, ε₁] b rfl h
    obtain rfl : m = [] := List.eq_nil_of_length_eq_zero hm
    exact hu (by simp)

/-! ### Time switch -/

/-- Time Switch Move (Figures 9 and 10): two pieces at disjoint heights exchange. -/
theorem eval_time_switch (w : Rˣ) (k j : ℕ) (p q : Piece) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, p⟩ :: ⟨k + p.target + j, q⟩ :: W) s t =
      eval w (⟨k + p.source + j, q⟩ :: ⟨k, p⟩ :: W) s t := by
  suffices key : (⟨k + p.target + j, q⟩ : Slice).op (R := R) w ((⟨k, p⟩ : Slice).apply w s) =
      (⟨k, p⟩ : Slice).op w ((⟨k + p.source + j, q⟩ : Slice).apply w s) by
    simp only [eval, op, LinearMap.comp_apply, Slice.op_single, one_smul, key]
  by_cases h1 : k + p.source + j + q.source ≤ s.length
  · obtain ⟨a, u, b₁, rfl, ha, hu⟩ := exists_eq_append_of_le s k p.source (by omega)
    obtain ⟨c, u', b, rfl, hc, hu'⟩ := exists_eq_append_of_le b₁ j q.source
      (by simp only [List.length_append] at h1; omega)
    have e1 : a ++ u ++ (c ++ u' ++ b) = (a ++ u ++ c) ++ u' ++ b := by
      simp only [List.append_assoc]
    have L : ∀ v ∈ p.outStates.toFinset,
        (⟨k + p.target + j, q⟩ : Slice).apply (R := R) w (a ++ v ++ (c ++ u' ++ b)) =
          ∑ v' ∈ q.outStates.toFinset,
            Finsupp.single (a ++ v ++ c ++ v' ++ b) (q.weight w u' v') := by
      intro v hv
      have hv' : v.length = p.target := (Piece.mem_outStates p v).mp (by simpa using hv)
      have e2 : a ++ v ++ (c ++ u' ++ b) = (a ++ v ++ c) ++ u' ++ b := by
        simp only [List.append_assoc]
      rw [e2, Slice.apply_append_eq_sum w _ q (a ++ v ++ c) u' b
        (by simp only [List.length_append, ha, hv', hc]) hu']
    have Rr : ∀ v' : List ℤˣ,
        (⟨k, p⟩ : Slice).apply (R := R) w ((a ++ u ++ c) ++ v' ++ b) =
          ∑ v ∈ p.outStates.toFinset,
            Finsupp.single (a ++ v ++ c ++ v' ++ b) (p.weight w u v) := by
      intro v'
      have e3 : (a ++ u ++ c) ++ v' ++ b = a ++ u ++ (c ++ v' ++ b) := by
        simp only [List.append_assoc]
      rw [e3, Slice.apply_append_eq_sum w k p a u _ ha hu]
      simp only [List.append_assoc]
    rw [Slice.apply_append_eq_sum w k p a u (c ++ u' ++ b) ha hu, e1,
      Slice.apply_append_eq_sum w (k + p.source + j) q (a ++ u ++ c) u' b
        (by simp only [List.length_append, ha, hu, hc]) hu']
    simp only [map_sum, Slice.op_single]
    rw [Finset.sum_congr rfl fun v hv => by rw [L v hv]]
    simp only [Rr, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · rw [Slice.apply_of_length_lt w ⟨k + p.source + j, q⟩ s (by simpa using h1), map_zero]
    by_cases h2 : k + p.source ≤ s.length
    · obtain ⟨a, u, b, rfl, ha, hu⟩ := exists_eq_append_of_le s k p.source h2
      rw [Slice.apply_append_eq_sum w k p a u b ha hu, map_sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv' : v.length = p.target := (Piece.mem_outStates p v).mp (by simpa using hv)
      rw [Slice.op_single, Slice.apply_of_length_lt, smul_zero]
      simp only [List.length_append, ha, hu, hv'] at h1 ⊢
      omega
    · rw [Slice.apply_of_length_lt w ⟨k, p⟩ s (by simpa using h2), map_zero]

/-! ### Superposition -/

/-- A picture that fits on the lower ends of an edge does not touch the ends above them. -/
theorem op_single_append_of_fits (w : Rˣ) (W : List Slice) (s s' : List ℤˣ)
    (hW : Fits s.length W) :
    op (R := R) w W (Finsupp.single (s ++ s') 1) =
      Finsupp.lmapDomain R R (· ++ s') (op w W (Finsupp.single s 1)) := by
  induction W generalizing s with
  | nil => simp [op]
  | cons x W ih =>
    obtain ⟨k, p⟩ := x
    obtain ⟨hfit, hW'⟩ := hW
    obtain ⟨a, u, b, rfl, ha, hu⟩ := exists_eq_append_of_le s k p.source hfit
    have e : a ++ u ++ b ++ s' = a ++ u ++ (b ++ s') := by simp only [List.append_assoc]
    simp only [op, LinearMap.comp_apply, Slice.op_single, one_smul]
    rw [e, Slice.apply_append_eq_sum w k p a u _ ha hu, Slice.apply_append_eq_sum w k p a u _ ha hu]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : v.length = p.target := (Piece.mem_outStates p v).mp (by simpa using hv)
    rw [op_single w W (a ++ v ++ b), op_single w W (a ++ v ++ (b ++ s')), map_smul,
      ← List.append_assoc, ih (a ++ v ++ b)]
    convert hW' using 1
    simp only [List.length_append, ha, hu, hv']
    omega

/-- A raised picture does not touch the ends below it. -/
theorem op_raise_single_append (w : Rˣ) (W : List Slice) (t s : List ℤˣ) :
    op (R := R) w (raise t.length W) (Finsupp.single (t ++ s) 1) =
      Finsupp.lmapDomain R R (t ++ ·) (op w W (Finsupp.single s 1)) := by
  induction W generalizing s with
  | nil => simp [raise, op]
  | cons x W ih =>
    obtain ⟨k, p⟩ := x
    rw [raise, List.map_cons, ← raise]
    simp only [op, LinearMap.comp_apply, Slice.op_single, one_smul]
    by_cases hfit : k + p.source ≤ s.length
    · obtain ⟨a, u, b, rfl, ha, hu⟩ := exists_eq_append_of_le s k p.source hfit
      have e : t ++ (a ++ u ++ b) = (t ++ a) ++ u ++ b := by simp only [List.append_assoc]
      rw [e, Slice.apply_append_eq_sum w (k + t.length) p (t ++ a) u b (by simp [ha]; omega) hu,
        Slice.apply_append_eq_sum w k p a u b ha hu]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [op_single w W (a ++ v ++ b), op_single w _ (t ++ a ++ v ++ b), map_smul,
        ← ih (a ++ v ++ b)]
      simp only [List.append_assoc]
    · rw [Slice.apply_of_length_lt w ⟨k + t.length, p⟩ (t ++ s) (by simp at hfit ⊢; omega),
        Slice.apply_of_length_lt w ⟨k, p⟩ s (by simpa using hfit)]
      simp only [map_zero]

/-- Lemma 19 of Bonahon–Wong: the invariant of a superposition, one picture above the other on
the page, is the product of the invariants. -/
theorem eval_append_raise (w : Rˣ) (W W' : List Slice) (s t s' t' : List ℤˣ)
    (hW : Fits s.length W) (ht : (t.length : ℤ) = s.length + shift W) :
    eval (R := R) w (W ++ raise t.length W') (s ++ s') (t ++ t') =
      eval w W s t * eval w W' s' t' := by
  have key : ∀ t₀ ∈ (op (R := R) w W (Finsupp.single s 1)).support,
      op (R := R) w (raise t.length W') (Finsupp.single (t₀ ++ s') 1) (t ++ t') =
        if t₀ = t then eval w W' s' t' else 0 := by
    intro t₀ ht₀
    have hlen : t₀.length = t.length := by
      have := length_eq_of_eval_ne_zero w W s t₀ (Finsupp.mem_support_iff.mp ht₀)
      omega
    rw [← hlen, op_raise_single_append, Finsupp.lmapDomain_apply]
    split_ifs with h
    · subst h
      rw [Finsupp.mapDomain_apply (List.append_right_injective _)]
      rfl
    · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨x, hx⟩
      exact h (List.append_inj hx hlen).1
  rw [eval, op_append, LinearMap.comp_apply, op_single_append_of_fits w W s s' hW]
  conv_lhs => rw [← Finsupp.sum_single (op w W (Finsupp.single s 1))]
  simp only [Finsupp.sum, map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun t₀ ht₀ => by
    rw [op_single, Finsupp.smul_apply, key t₀ ht₀]]
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [show eval w W s t = 0 from Finsupp.notMem_support_iff.mp hmem, zero_mul]

end Biangle

end Skein
