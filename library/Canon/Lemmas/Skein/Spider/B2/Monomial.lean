/-
Decidable identities between sums of monomials in q and [2].
-/
import Canon.Lemmas.WebCategory.StateSum
import Canon.QuantumGroup.QNumber
import Mathlib.Tactic.Ring

/-!
# Sums of monomials in `q` and `[2]`

The coefficients of the model of the B2 spider are monomials `c q ^ a [2] ^ b`, `a` and `b`
integers.  A sum of monomials vanishes when it cancels formally after multiplication by a power
of `[2]` and expansion, which is decided by evaluation.

* `Skein.B2.Mono`: monomials, `Skein.B2.Mono.eval` their values.
* `Skein.B2.Mono.cancels`: the formal test, sound by `Skein.B2.Mono.sum_eq_zero`.
* `Skein.B2.Mono.vec`: the combination of a list of weighted states.
* `Skein.B2.Mono.vec_eq_zero`: a combination all whose coefficients cancel is zero.
-/

open QuantumGroup

namespace Skein.B2

/-- A monomial `c q ^ a [2] ^ b`. -/
structure Mono where
  /-- The coefficient. -/
  c : ℤ
  /-- The exponent of `q`. -/
  a : ℤ
  /-- The exponent of `[2]`. -/
  b : ℤ
  deriving DecidableEq

namespace Mono

/-- The monomial one. -/
instance : One Mono := ⟨⟨1, 0, 0⟩⟩

/-- The product of monomials. -/
instance : Mul Mono := ⟨fun x y => ⟨x.c * y.c, x.a + y.a, x.b + y.b⟩⟩

/-- The negative of a monomial. -/
instance : Neg Mono := ⟨fun x => ⟨-x.c, x.a, x.b⟩⟩

variable {K : Type*} [Field K] (q : Kˣ)

/-- The value of a monomial. -/
def eval (m : Mono) : K :=
  (m.c : K) * ((q ^ m.a : Kˣ) : K) * qInt q 2 ^ m.b

/-- The value of one. -/
@[simp] theorem eval_one : eval q 1 = 1 := by
  change eval q ⟨1, 0, 0⟩ = 1
  simp [eval]

/-- The value of a negative. -/
@[simp] theorem eval_neg (x : Mono) : eval q (-x) = -eval q x := by
  change eval q ⟨-x.c, x.a, x.b⟩ = _
  simp [eval, neg_mul]

/-- The value of an explicit monomial. -/
theorem eval_mk (c a b : ℤ) :
    eval q ⟨c, a, b⟩ = (c : K) * ((q ^ a : Kˣ) : K) * qInt q 2 ^ b := rfl

/-- The value of a product. -/
theorem eval_mul (h : qInt q 2 ≠ 0) (x y : Mono) : eval q (x * y) = eval q x * eval q y := by
  change eval q ⟨x.c * y.c, x.a + y.a, x.b + y.b⟩ = _
  simp only [eval, Int.cast_mul, zpow_add, Units.val_mul, zpow_add₀ h]
  ring

/-- The exponents of `q` in `q ^ a [2] ^ n`, with repetitions. -/
def expand : ℕ → ℤ → List ℤ
  | 0, a => [a]
  | n + 1, a => expand n (a + 1) ++ expand n (a - 1)

/-- The sum of the terms `c q ^ a` of a list of pairs. -/
def termSum (l : List (ℤ × ℤ)) : K :=
  (l.map fun p => (p.1 : K) * ((q ^ p.2 : Kˣ) : K)).sum

/-- The expansion of `c q ^ a [2] ^ n`. -/
theorem termSum_expand (c : ℤ) (n : ℕ) (a : ℤ) :
    termSum q ((expand n a).map fun e => (c, e)) =
      (c : K) * ((q ^ a : Kˣ) : K) * qInt q 2 ^ n := by
  induction n generalizing a with
  | zero => simp [termSum, expand]
  | succ n ih =>
    have h2 : qInt q 2 = (q : K) + ((q⁻¹ : Kˣ) : K) := by
      rw [qInt, Int.sign_eq_one_of_pos two_pos]
      simp [Finset.sum_range_succ]
    simp only [termSum, expand, List.map_append, List.sum_append] at ih ⊢
    rw [ih, ih, pow_succ, zpow_add, zpow_sub, zpow_one, h2]
    push_cast
    ring

/-- A list of pairs whose coefficients cancel at every exponent. -/
def Balanced (l : List (ℤ × ℤ)) : Prop :=
  ∀ p ∈ l, ((l.filter fun r => r.2 = p.2).map Prod.fst).sum = 0

/-- A balanced list sums to zero. -/
theorem termSum_eq_zero {l : List (ℤ × ℤ)} (h : Balanced l) : termSum q l = 0 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨p, l⟩
    · simp [termSum]
    · have hs : ∀ l' : List (ℤ × ℤ), termSum q l' =
          termSum q (l'.filter fun r => r.2 = p.2) +
            termSum q (l'.filter fun r => ¬ r.2 = p.2) := fun l' => by
        induction l' with
        | nil => simp [termSum]
        | cons r l' ih' =>
          simp only [termSum] at ih' ⊢
          rw [List.map_cons, List.sum_cons, ih']
          by_cases hr : r.2 = p.2 <;>
            simp [hr, add_assoc, add_left_comm, -Units.val_zpow_eq_zpow_val]
      have h₁ : termSum q ((p :: l).filter fun r => r.2 = p.2) = 0 := by
        have hc := congrArg (fun z : ℤ => (z : K) * ((q ^ p.2 : Kˣ) : K))
          (h p List.mem_cons_self)
        simp only [Int.cast_zero, zero_mul] at hc
        rw [← hc]
        generalize hl : (p :: l).filter (fun r => r.2 = p.2) = f
        have hf : ∀ r ∈ f, r.2 = p.2 := fun r hr => by
          subst hl
          simpa using (List.mem_filter.1 hr).2
        clear hl hc
        induction f with
        | nil => simp [termSum]
        | cons r f ih' =>
          simp only [termSum] at ih' ⊢
          rw [List.map_cons, List.sum_cons, ih' fun x hx => hf x (List.mem_cons_of_mem _ hx)]
          simp [hf r List.mem_cons_self, add_mul, -Units.val_zpow_eq_zpow_val]
      rw [hs, h₁, zero_add]
      refine ih _ ?_ ?_ rfl
      · subst hn
        simp only [decide_true, List.filter_cons, decide_not, Bool.not_true]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · intro r hr
        obtain ⟨hr, hne⟩ := List.mem_filter.1 hr
        rw [List.filter_filter]
        convert h r hr using 4 with x
        simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hne
        grind

/-- The largest power of `[2]` in a denominator of the list. -/
def denom (l : List Mono) : ℕ :=
  l.foldr (fun m n => max ((-m.b).toNat) n) 0

/-- The formal test for a vanishing sum. -/
def cancels (l : List Mono) : Bool :=
  let t := l.flatMap fun m => (expand (m.b + (denom l : ℤ)).toNat m.a).map fun e => (m.c, e)
  t.all fun p => ((t.filter fun r => r.2 = p.2).map Prod.fst).sum == 0

/-- A denominator bounds every negative power. -/
theorem neg_le_denom {l : List Mono} {m : Mono} (h : m ∈ l) : -m.b ≤ denom l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [denom, List.foldr_cons, Nat.cast_max]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_of_le_left (Int.self_le_toNat _)
    · exact le_max_of_le_right (ih h)

/-- A cancelling list sums to zero. -/
theorem sum_eq_zero (h2 : qInt q 2 ≠ 0) {l : List Mono} (h : cancels l = true) :
    (l.map (eval q)).sum = 0 := by
  set d := denom l with hd
  have hb : Balanced
      (l.flatMap fun m => (expand (m.b + (d : ℤ)).toNat m.a).map fun e => (m.c, e)) := by
    intro p hp
    simpa [Balanced] using List.all_eq_true.1 h p hp
  have key : ∀ l' : List Mono, (∀ m ∈ l', -m.b ≤ d) →
      termSum q (l'.flatMap fun m => (expand (m.b + (d : ℤ)).toNat m.a).map fun e => (m.c, e)) =
        (l'.map (eval q)).sum * qInt q 2 ^ (d : ℤ) := fun l' hl' => by
    induction l' with
    | nil => simp [termSum]
    | cons m l' ih =>
      have e : ∀ x y : List (ℤ × ℤ), termSum q (x ++ y) = termSum q x + termSum q y :=
        fun x y => by simp [termSum]
      rw [List.flatMap_cons, e, ih fun x hx => hl' x (List.mem_cons_of_mem _ hx), termSum_expand,
        List.map_cons, List.sum_cons, add_mul, eval]
      congr 1
      have := hl' m List.mem_cons_self
      rw [mul_assoc, mul_assoc, mul_assoc, ← zpow_add₀ h2, ← zpow_natCast (qInt q 2),
        Int.toNat_of_nonneg (by omega)]
  have h0 := (key l fun m hm => neg_le_denom hm).symm.trans (termSum_eq_zero q hb)
  exact (mul_eq_zero.1 h0).resolve_right (zpow_ne_zero _ h2)

variable {Λ : Type*}

/-- The combination of a list of weighted states. -/
noncomputable def vec (l : List (Mono × List Λ)) : List Λ →₀ K :=
  StateSum.toFinsupp (l.map fun p => (eval q p.1, p.2))

/-- The combination of a concatenation. -/
theorem vec_append (l l' : List (Mono × List Λ)) : vec q (l ++ l') = vec q l + vec q l' := by
  simp [vec, StateSum.toFinsupp_append]

/-- The combination of one weighted state. -/
theorem vec_singleton (m : Mono) (s : List Λ) : vec q [(m, s)] = Finsupp.single s (eval q m) := by
  simp [vec, StateSum.toFinsupp]

/-- The combination of an empty list. -/
@[simp] theorem vec_nil : vec q ([] : List (Mono × List Λ)) = 0 := by
  simp [vec, StateSum.toFinsupp]

/-- The weights of a list scaled by a monomial. -/
theorem vec_map_mul (h2 : qInt q 2 ≠ 0) (m : Mono) (l : List (Mono × List Λ)) :
    vec q (l.map fun p => (m * p.1, p.2)) = eval q m • vec q l := by
  simp only [vec, List.map_map, Function.comp_def, eval_mul q h2]
  rw [← StateSum.toFinsupp_map_mul, List.map_map]
  rfl

/-- The combination of a list with a weighted state in front. -/
theorem vec_cons (m : Mono) (s : List Λ) (l : List (Mono × List Λ)) :
    vec q ((m, s) :: l) = Finsupp.single s (eval q m) + vec q l := by
  rw [← List.singleton_append, vec_append, vec_singleton]

/-- A combination all whose coefficients cancel is zero. -/
theorem vec_eq_zero [DecidableEq Λ] (h2 : qInt q 2 ≠ 0) {l : List (Mono × List Λ)}
    (h : (l.all fun p => cancels ((l.filter fun r => r.2 = p.2).map Prod.fst)) = true) :
    vec q l = 0 := by
  ext o
  rw [vec, StateSum.toFinsupp_apply, Finsupp.coe_zero, Pi.zero_apply]
  have e : StateSum.coeffOf (l.map fun p => (eval q p.1, p.2)) o =
      (((l.filter fun r => r.2 = o).map Prod.fst).map (eval q)).sum := by
    clear h
    induction l with
    | nil => simp [StateSum.coeffOf]
    | cons r l ih =>
      simp only [StateSum.coeffOf, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
      by_cases hr : r.2 = o <;> simp_all [Function.comp_def]
  rw [e]
  by_cases ho : ∃ p ∈ l, p.2 = o
  · obtain ⟨p, hp, rfl⟩ := ho
    exact sum_eq_zero q h2 (List.all_eq_true.1 h p hp)
  · rw [List.filter_eq_nil_iff.2 fun r hr => by simpa using fun hro => ho ⟨r, hr, hro⟩]
    simp

end Mono

end Skein.B2
