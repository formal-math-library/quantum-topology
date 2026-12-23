import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Spanning
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Fintype.Pi

/-!
# The KLR algebra of a fixed number of strands

For a finite set of colours, `SizeAlgebra P n` is the product of the algebras `R(ν)` over the
weights `ν` of size `n`. Its elements `X a`, `T a`, `E l` and the colour idempotents `colour a i`
obey the defining relations with all colours at once, and adding a strand on the right is an
algebra map `addStrand : SizeAlgebra P n → SizeAlgebra P (n + 1)`.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped TensorProduct Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

/-- The weights of size `n`. -/
abbrev SizeWeight (I : Type u) (n : ℕ) : Type u := {ν : I →₀ ℕ // size ν = n}

variable {n : ℕ}

instance [Finite I] : Finite (SizeWeight I n) := by
  refine Finite.of_injective
    (fun (ν : SizeWeight I n) (i : I) => (⟨ν.1 i, ?_⟩ : Fin (n + 1)))
    fun μ ν h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  have h := Multiset.count_le_card i (Finsupp.toMultiset ν.1)
  rw [Finsupp.count_toMultiset] at h
  exact Nat.lt_succ_of_le (h.trans_eq ν.2)

/-- The product of the algebras `R(ν)` over the weights of size `n`. -/
abbrev SizeAlgebra (n : ℕ) : Type (max u v) := ∀ ν : SizeWeight I n, KLRAlgebra P ν.1

namespace SizeAlgebra

/-- The dot on the strand in position `a`, in every weight. -/
def X (a : ℕ) : SizeAlgebra P n := fun ν => x P ν.1 a

/-- The crossing in position `a`, in every weight. -/
def T (a : ℕ) : SizeAlgebra P n := fun ν => tau P ν.1 a

/-- The idempotent of a sequence of colours, zero outside its weight. -/
def E (l : List I) : SizeAlgebra P n :=
  fun ν => if h : (l : Multiset I) = Finsupp.toMultiset ν.1 then e P ⟨l, h⟩ else 0

/-- The sum of the idempotents of the sequences with the colour `i` in position `a`. -/
def colour (a : ℕ) (i : I) : SizeAlgebra P n :=
  fun ν => ∑ s : Seq ν.1, if s.1[a]? = some i then e P s else 0

variable {P}

lemma E_apply (ν : SizeWeight I n) (s : Seq ν.1) : E (n := n) P s.1 ν = e P s := dif_pos s.2

lemma E_apply_of_ne (ν : SizeWeight I n) {l : List I}
    (h : (l : Multiset I) ≠ Finsupp.toMultiset ν.1) : E (n := n) P l ν = 0 := dif_neg h

lemma colour_mul_e (a : ℕ) (i : I) (ν : SizeWeight I n) (s : Seq ν.1) :
    colour (n := n) P a i ν * e P s = if s.1[a]? = some i then e P s else 0 := by
  rw [colour, Finset.sum_mul, Finset.sum_eq_single s]
  · split_ifs <;> simp [e_mul_self]
  · intro t _ h
    split_ifs <;> simp [e_mul_of_ne P h]
  · simp

lemma e_mul_colour (a : ℕ) (i : I) (ν : SizeWeight I n) (s : Seq ν.1) :
    e P s * colour (n := n) P a i ν = if s.1[a]? = some i then e P s else 0 := by
  rw [colour, Finset.mul_sum, Finset.sum_eq_single s]
  · split_ifs <;> simp [e_mul_self]
  · intro t _ h
    split_ifs <;> simp [e_mul_of_ne P h.symm]
  · simp

/-- Two elements are equal when they agree on the idempotent of every sequence. -/
lemma ext_e {r r' : SizeAlgebra P n} (h : ∀ ν s, r ν * e P s = r' ν * e P s) : r = r' := by
  funext ν
  rw [← mul_one (r ν), ← mul_one (r' ν), ← sum_e P, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => h ν s

/-- The dots commute. -/
lemma commute_X (a b : ℕ) : Commute (X (n := n) P a) (X P b) :=
  funext fun _ => x_mul_x P a b

lemma X_out {a : ℕ} (h : n ≤ a) : X (n := n) P a = 0 :=
  funext fun ν => x_out P (ν.2.trans_le h)

lemma T_out {a : ℕ} (h : n ≤ a + 1) : T (n := n) P a = 0 :=
  funext fun ν => tau_out P (ν.2.trans_le h)

/-- Crossings far from each other commute. -/
lemma commute_T {a b : ℕ} (h : a + 1 < b) : Commute (T (n := n) P a) (T P b) :=
  funext fun _ => tau_mul_tau P h

/-- A crossing commutes with the dots on other strands. -/
lemma commute_T_X {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) : Commute (T (n := n) P a) (X P b) :=
  funext fun _ => tau_mul_x P h h'

/-- A dot commutes with the colour idempotents. -/
lemma commute_X_colour (a b : ℕ) (i : I) : Commute (X (n := n) P a) (colour P b i) :=
  funext fun ν => by
    show x P ν.1 a * colour (n := n) P b i ν = colour (n := n) P b i ν * x P ν.1 a
    rw [colour, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [x_mul_e]

/-- The colour idempotents commute. -/
lemma commute_colour (a b : ℕ) (i j : I) :
    Commute (colour (n := n) P a i) (colour P b j) := ext_e fun ν s => by
  show colour (n := n) P a i ν * colour (n := n) P b j ν * e P s =
    colour (n := n) P b j ν * colour (n := n) P a i ν * e P s
  rw [mul_assoc, mul_assoc, colour_mul_e, colour_mul_e, mul_ite, mul_ite, mul_zero, mul_zero,
    colour_mul_e, colour_mul_e]
  split_ifs <;> rfl

/-- The colour idempotents of one position are orthogonal. -/
lemma colour_mul_colour (a : ℕ) (i j : I) :
    colour (n := n) P a i * colour P a j = if i = j then colour P a i else 0 :=
  ext_e fun ν s => by
    show colour (n := n) P a i ν * colour (n := n) P a j ν * e P s = _
    rw [mul_assoc, colour_mul_e, apply_ite (fun r : SizeAlgebra P n => r ν * e P s),
      Pi.zero_apply, zero_mul, mul_ite, mul_zero, colour_mul_e]
    split_ifs with h1 h2 <;> simp_all

lemma colour_mul_self (a : ℕ) (i : I) :
    colour (n := n) P a i * colour P a i = colour P a i := by
  rw [colour_mul_colour, if_pos rfl]

/-- The colour idempotents of a position sum to `1`. -/
lemma sum_colour [Fintype I] {a : ℕ} (h : a < n) : ∑ i, colour (n := n) P a i = 1 :=
  ext_e fun ν s => by
    have hl : a < s.1.length := by rw [s.length_eq, ν.2]; exact h
    rw [Finset.sum_apply, Finset.sum_mul, Pi.one_apply, one_mul,
      Finset.sum_eq_single s.1[a]]
    · rw [colour_mul_e, if_pos (List.getElem?_eq_getElem hl)]
    · intro i _ hi
      rw [colour_mul_e, if_neg]
      rw [List.getElem?_eq_getElem hl]
      exact fun e => hi (Option.some.inj e).symm
    · simp

/-- A crossing permutes the colour idempotents. -/
lemma T_mul_colour {a : ℕ} (h : a + 1 < n) (b : ℕ) (i : I) :
    T (n := n) P a * colour P b i = colour P (Equiv.swap a (a + 1) b) i * T P a :=
  ext_e fun ν s => by
    show tau P ν.1 a * colour (n := n) P b i ν * e P s =
      colour (n := n) P (Equiv.swap a (a + 1) b) i ν * tau P ν.1 a * e P s
    rw [mul_assoc, mul_assoc, colour_mul_e, tau_mul_e, ← mul_assoc, colour_mul_e, mul_ite,
      mul_zero, tau_mul_e, ite_mul, zero_mul]
    obtain ⟨l₁, l₂, p, q, hs, ha⟩ := s.exists_split₂ (a := a) (ν.2.symm ▸ h)
    have hw := Seq.swap_val_append hs ha
    suffices (s.swap a).1[Equiv.swap a (a + 1) b]? = s.1[b]? by rw [this]
    rw [hw, hs]
    subst ha
    rcases eq_or_ne b l₁.length with rfl | hb
    · rw [Equiv.swap_apply_left]; simp
    rcases eq_or_ne b (l₁.length + 1) with rfl | hb'
    · rw [Equiv.swap_apply_right]; simp
    rw [Equiv.swap_apply_of_ne_of_ne hb hb']
    rcases lt_or_ge b l₁.length with hlt | hge
    · simp [List.getElem?_append_left hlt]
    · obtain ⟨m, rfl⟩ : ∃ m, b = l₁.length + (m + 2) := ⟨b - l₁.length - 2, by omega⟩
      simp [List.getElem?_append_right]

/-- A crossing commutes with the colours of other strands. -/
lemma commute_T_colour {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) (i : I) :
    Commute (T (n := n) P a) (colour P b i) := by
  rcases lt_or_ge (a + 1) n with ha | ha
  · show T (n := n) P a * colour P b i = colour P b i * T P a
    rw [T_mul_colour ha, Equiv.swap_apply_of_ne_of_ne h h']
  · rw [T_out ha]
    exact Commute.zero_left _

/-- The relations between a crossing and a dot on one of its strands. -/
lemma T_mul_X_sub {a : ℕ} (h : a + 1 < n) (i j : I) :
    (T (n := n) P a * X P a - X P (a + 1) * T P a) * (colour P a i * colour P (a + 1) j) =
        (if i = j then colour P a i * colour P (a + 1) j else 0) ∧
      (X (n := n) P a * T P a - T P a * X P (a + 1)) * (colour P a i * colour P (a + 1) j) =
        if i = j then colour P a i * colour P (a + 1) j else 0 := by
  constructor <;>
  · refine ext_e fun ν s => ?_
    obtain ⟨l₁, l₂, p, q, hs, ha⟩ := s.exists_split₂ (a := a) (ν.2.symm ▸ h)
    have hp : s.1[a]? = some p := by simp [hs, ha]
    have hq : s.1[a + 1]? = some q := by simp [hs, ha]
    rw [apply_ite (fun r : SizeAlgebra P n => r ν * e P s)]
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, zero_mul, mul_assoc, colour_mul_e,
      hp, hq, Option.some.injEq, X, T, mul_ite, mul_zero]
    by_cases hqj : q = j <;> by_cases hpi : p = i
    · subst hqj hpi
      simp only [if_true]
      first
        | exact tau_mul_x_left P hs ha
        | exact x_mul_tau_left P hs ha
    all_goals simp [hqj, hpi]

variable (P) in
/-- The sum of the idempotents of the sequences with equal colours in positions `a`, `a + 1`. -/
def sameColour [Fintype I] (a : ℕ) : SizeAlgebra P n :=
  ∑ i, colour P a i * colour P (a + 1) i

lemma commute_X_sameColour [Fintype I] (a b : ℕ) :
    Commute (X (n := n) P a) (sameColour P b) :=
  Commute.sum_right _ _ _ fun i _ =>
    (commute_X_colour a b i).mul_right (commute_X_colour a (b + 1) i)

/-- A dot on the upper strand moves past a crossing. -/
lemma X_succ_mul_T [Fintype I] {a : ℕ} (h : a + 1 < n) :
    X (n := n) P (a + 1) * T P a = T P a * X P a - sameColour P a := by
  have key : (T (n := n) P a * X P a - X P (a + 1) * T P a) *
      ((∑ i, colour P a i) * ∑ j, colour P (a + 1) j) = sameColour P a := by
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, (T_mul_X_sub h _ _).1, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      sameColour]
  rw [sum_colour (by omega), sum_colour h, one_mul, mul_one] at key
  rw [← key, sub_sub_cancel]

/-- A dot on the lower strand moves past a crossing. -/
lemma X_mul_T [Fintype I] {a : ℕ} (h : a + 1 < n) :
    X (n := n) P a * T P a = T P a * X P (a + 1) + sameColour P a := by
  have key : (X (n := n) P a * T P a - T P a * X P (a + 1)) *
      ((∑ i, colour P a i) * ∑ j, colour P (a + 1) j) = sameColour P a := by
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, (T_mul_X_sub h _ _).2, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      sameColour]
  rw [sum_colour (by omega), sum_colour h, one_mul, mul_one] at key
  rw [← key, add_sub_cancel]

/-- A crossing permutes the idempotents of sequences. -/
lemma T_mul_E (a : ℕ) (l : List I) :
    T (n := n) P a * E P l = E P (swapAt l a) * T P a := by
  funext ν
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h : (l : Multiset I) = Finsupp.toMultiset ν.1
  · rw [show E (n := n) P l ν = e P ⟨l, h⟩ from dif_pos h,
      show E (n := n) P (swapAt l a) ν = e P (Seq.swap ⟨l, h⟩ a) from
        dif_pos ((Seq.swap ⟨l, h⟩ a).2)]
    exact tau_mul_e P a _
  · rw [E_apply_of_ne _ h, E_apply_of_ne _ fun h' =>
      h ((Multiset.coe_eq_coe.2 (swapAt_perm l a)).symm.trans h'), mul_zero, zero_mul]

/-- The square of a crossing. -/
lemma T_mul_T {a : ℕ} (h : a + 1 < n) (i j : I) :
    T (n := n) P a * T P a * (colour P a i * colour P (a + 1) j) =
      evalPair (P.Q i j) (X P a) (X P (a + 1)) * (colour P a i * colour P (a + 1) j) := by
  refine ext_e fun ν s => ?_
  obtain ⟨l₁, l₂, p, q, hs, ha⟩ := s.exists_split₂ (a := a) (ν.2.symm ▸ h)
  have hp : s.1[a]? = some p := by simp [hs, ha]
  have hq : s.1[a + 1]? = some q := by simp [hs, ha]
  simp only [Pi.mul_apply, mul_assoc, colour_mul_e, hp, hq, Option.some.injEq, T, mul_ite,
    mul_zero]
  by_cases hqj : q = j <;> by_cases hpi : p = i
  · subst hqj hpi
    simp only [if_true]
    rw [← mul_assoc, tau_sq P hs ha]
    congr 1
    exact map_evalPair (Pi.evalAlgHom k (fun μ : SizeWeight I n => KLRAlgebra P μ.1) ν)
      (P.Q p q) (X P a) (X P (a + 1)) |>.symm
  all_goals simp [hqj, hpi]

/-- The braid relation. -/
lemma braid {a : ℕ} (h : a + 2 < n) (i j l : I) :
    (T (n := n) P a * T P (a + 1) * T P a - T P (a + 1) * T P a * T P (a + 1)) *
        (colour P a i * colour P (a + 1) j * colour P (a + 2) l) =
      if i = l then dividedDiff (P.Q i j) (X P a) (X P (a + 1)) (X P (a + 2)) *
        (colour P a i * colour P (a + 1) j * colour P (a + 2) l) else 0 := by
  refine ext_e fun ν s => ?_
  obtain ⟨l₁, l₂, p, q, hs, ha⟩ := s.exists_split₂ (a := a) (ν.2.symm ▸ (by omega : a + 1 < n))
  obtain ⟨r, l₃, rfl⟩ : ∃ r l₃, l₂ = r :: l₃ := by
    cases l₂ with
    | cons r l₃ => exact ⟨r, l₃, rfl⟩
    | nil =>
      have hlen := s.length_eq
      rw [hs, ν.2] at hlen
      simp at hlen
      omega
  have hp : s.1[a]? = some p := by simp [hs, ha]
  have hq : s.1[a + 1]? = some q := by simp [hs, ha]
  have hr : s.1[a + 2]? = some r := by simp [hs, ha]
  have hC : (colour P a i * colour P (a + 1) j * colour P (a + 2) l : SizeAlgebra P n) ν * e P s =
      if (p = i ∧ q = j) ∧ r = l then e P s else 0 := by
    simp only [Pi.mul_apply, mul_assoc, colour_mul_e, mul_ite, mul_zero, hp, hq, hr,
      Option.some.injEq]
    split_ifs <;> simp_all
  rw [apply_ite (fun z : SizeAlgebra P n => z ν * e P s)]
  simp only [Pi.mul_apply, Pi.zero_apply, zero_mul, mul_assoc] at hC ⊢
  rw [hC, mul_ite, mul_zero, mul_ite, mul_zero]
  by_cases hc : (p = i ∧ q = j) ∧ r = l
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    simp only [and_self, if_true]
    rw [← mul_assoc, ← mul_assoc]
    refine (KLR.braid P hs ha).trans ?_
    split_ifs with hpr
    · exact congrArg (· * e P s) (map_dividedDiff
        (Pi.evalAlgHom k (fun μ : SizeWeight I n => KLRAlgebra P μ.1) ν)
        (P.Q p q) (X P a) (X P (a + 1)) (X P (a + 2))).symm
    · rfl
  · rw [if_neg hc, if_neg hc, ite_self]

/-- An element is the sum of its weight components, and each of these is in the algebra generated
by dots, crossings and idempotents of sequences. -/
lemma induction [Finite I] {motive : SizeAlgebra P n → Prop}
    (algebraMap : ∀ r, motive (algebraMap k _ r)) (E : ∀ l : List I, motive (E P l))
    (X : ∀ a < n, motive (X P a)) (T : ∀ a, a + 1 < n → motive (T P a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) (r : SizeAlgebra P n) : motive r := by
  have hzero : motive 0 := by simpa using algebraMap 0
  have : Fintype (SizeWeight I n) := Fintype.ofFinite _
  have hsum : ∀ {ι : Type u} (S : Finset ι) (f : ι → SizeAlgebra P n),
      (∀ p ∈ S, motive (f p)) → motive (∑ p ∈ S, f p) := fun S f hf =>
    Finset.sum_induction f motive add hzero hf
  have hone (ν : SizeWeight I n) : motive (Pi.single ν 1) := by
    have h1 : (Pi.single ν 1 : SizeAlgebra P n) = ∑ s : Seq ν.1, SizeAlgebra.E P s.1 := by
      funext μ
      rw [Finset.sum_apply]
      rcases eq_or_ne μ ν with rfl | h
      · simp [E_apply, sum_e]
      · rw [Pi.single_eq_of_ne h]
        refine (Finset.sum_eq_zero fun s _ => E_apply_of_ne μ fun e => ?_).symm
        exact h (Subtype.ext ((Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp)
            (e.symm.trans s.2)))
    rw [h1]
    exact hsum _ _ fun s _ => E _
  have hcomp (ν : SizeWeight I n) (z : KLRAlgebra P ν.1) : motive (Pi.single ν z) := by
    have key : ∀ {q : SizeAlgebra P n}, motive q → motive (Pi.single ν (q ν)) := fun {q} hq => by
      rw [show (Pi.single ν (q ν) : SizeAlgebra P n) = Pi.single ν 1 * q from by
        funext μ
        rcases eq_or_ne μ ν with rfl | h <;> simp [*]]
      exact mul _ _ (hone ν) hq
    induction z using KLR.induction with
    | algebraMap r => exact key (algebraMap r)
    | e s => simpa [E_apply] using key (E s.1)
    | x a =>
      rcases lt_or_ge a n with h | h
      · exact key (X a h)
      · rw [x_out P (ν.2.trans_le h), Pi.single_zero]; exact hzero
    | tau a =>
      rcases lt_or_ge (a + 1) n with h | h
      · exact key (T a h)
      · rw [tau_out P (ν.2.trans_le h), Pi.single_zero]; exact hzero
    | add a b ha hb => rw [Pi.single_add]; exact add _ _ ha hb
    | mul a b ha hb =>
      rw [Pi.single_mul]
      exact mul _ _ ha hb
  rw [← Finset.univ_sum_single r]
  exact hsum _ _ fun ν _ => hcomp ν _

/-! ### Adding a strand on the right -/

/-- A weight of size `n` and a colour that together make `ν`. -/
abbrev Prev (ν : SizeWeight I (n + 1)) : Type u :=
  {p : SizeWeight I n × I // p.1.1 + Finsupp.single p.2 1 = ν.1}

lemma Prev.ext_colour {ν : SizeWeight I (n + 1)} {p q : Prev ν} (h : p.1.2 = q.1.2) : p = q := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) h)
  have := p.2.trans q.2.symm
  rw [h] at this
  exact add_right_cancel this

lemma Prev.toMultiset_eq {ν : SizeWeight I (n + 1)} (p : Prev ν) :
    Finsupp.toMultiset p.1.1.1 + {p.1.2} = Finsupp.toMultiset ν.1 := by
  simpa using congrArg Finsupp.toMultiset p.2

/-- The weight of a sequence with a last colour removed. -/
def Prev.ofList {ν : SizeWeight I (n + 1)} (l : List I) (i : I) (hl : l.length = n)
    (h : ((l ++ [i] : List I) : Multiset I) = Finsupp.toMultiset ν.1) : Prev ν :=
  ⟨(⟨Multiset.toFinsupp (l : Multiset I),
      (congrArg Multiset.card (Multiset.toFinsupp_toMultiset _)).trans hl⟩, i),
    Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp (by
      show Finsupp.toMultiset (Multiset.toFinsupp (l : Multiset I) + Finsupp.single i 1) = _
      rw [map_add, ← h, Multiset.toFinsupp_toMultiset, ← Multiset.coe_add]
      simp)⟩

lemma Prev.toMultiset_ofList {ν : SizeWeight I (n + 1)} (l : List I) (i : I) (hl : l.length = n)
    (h : ((l ++ [i] : List I) : Multiset I) = Finsupp.toMultiset ν.1) :
    Finsupp.toMultiset (Prev.ofList l i hl h).1.1.1 = (l : Multiset I) :=
  Multiset.toFinsupp_toMultiset _

instance [Finite I] (ν : SizeWeight I (n + 1)) : Fintype (Prev ν) := Fintype.ofFinite _

variable (P) in
/-- A diagram of weight `p` with one more strand on the right. -/
def addColour (ν : SizeWeight I (n + 1)) (p : Prev ν) :
    KLRAlgebra P p.1.1.1 →ₙₐ[k] KLRAlgebra P ν.1 where
  toFun r := weightCast P p.2 (juxtapose P _ _ (r ⊗ₜ 1))
  map_smul' c r := by
    rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl
  map_zero' := by rw [TensorProduct.zero_tmul, map_zero, map_zero]
  map_add' r s := by rw [TensorProduct.add_tmul, map_add, map_add]
  map_mul' r s := by rw [← map_mul, ← juxtapose_mul_mul, one_mul]

lemma addColour_apply (ν : SizeWeight I (n + 1)) (p : Prev ν) (r : KLRAlgebra P p.1.1.1) :
    addColour P ν p r = weightCast P p.2 (juxtapose P _ _ (r ⊗ₜ 1)) := rfl

/-- The sequence of a strand of colour `i`. -/
def oneSeq (i : I) : Seq (Finsupp.single i 1) := ⟨[i], by simp⟩

lemma e_oneSeq (i : I) : e P (oneSeq i) = 1 := by
  rw [← sum_e P, Fintype.sum_eq_single (oneSeq i) fun t ht => absurd ?_ ht]
  refine Seq.ext (List.perm_singleton.1 (Multiset.coe_eq_coe.1 ?_))
  rw [t.2, ← (oneSeq i).2]
  rfl

lemma addColour_e (ν : SizeWeight I (n + 1)) (p : Prev ν) (s : Seq p.1.1.1) :
    addColour P ν p (e P s) = E (n := n + 1) P (s.1 ++ [p.1.2]) ν := by
  rw [addColour_apply, ← e_oneSeq, juxtapose_e, weightCast_e, ← E_apply ν]
  rfl

lemma addColour_one (ν : SizeWeight I (n + 1)) (p : Prev ν) :
    addColour P ν p 1 = colour (n := n + 1) P n p.1.2 ν := by
  rw [← sum_e P, map_sum, colour, ← Finset.sum_filter]
  simp only [addColour_e]
  refine Finset.sum_bij (fun s _ => ⟨s.1 ++ [p.1.2], ?_⟩) ?_ ?_ ?_ ?_
  · rw [← Multiset.coe_add, s.2, Multiset.coe_singleton]; exact p.toMultiset_eq
  · intro s _
    have hl : s.1.length = n := s.length_eq.trans p.1.1.2
    simp [← hl]
  · intro s _ s' _ h
    exact Seq.ext (List.append_cancel_right (congrArg Seq.val h))
  · intro t ht
    have hl : t.1.length = n + 1 := t.length_eq.trans ν.2
    rw [Finset.mem_filter, List.getElem?_eq_getElem (by omega)] at ht
    have hsplit : t.1.take n ++ [p.1.2] = t.1 := by
      rw [← Option.some.inj ht.2, ← List.take_succ_eq_append_getElem (by omega),
        List.take_of_length_le (by omega)]
    refine ⟨⟨t.1.take n, ?_⟩, Finset.mem_univ _, Seq.ext hsplit⟩
    have e1 := (congrArg (fun u : List I => (u : Multiset I)) hsplit).trans
      (t.2.trans p.toMultiset_eq.symm)
    rw [← Multiset.coe_add] at e1
    simpa using e1
  · intro s _
    exact dif_pos _

lemma addColour_mul_addColour_of_ne (ν : SizeWeight I (n + 1)) {p q : Prev ν} (h : p ≠ q)
    (r : KLRAlgebra P p.1.1.1) (s : KLRAlgebra P q.1.1.1) :
    addColour P ν p r * addColour P ν q s = 0 := by
  rw [← mul_one r, ← one_mul s, map_mul, map_mul, addColour_one, addColour_one, mul_assoc,
    ← mul_assoc (colour (n := n + 1) P n p.1.2 ν)]
  rw [← Pi.mul_apply, colour_mul_colour, if_neg fun e => h (Prev.ext_colour e), Pi.zero_apply,
    zero_mul, mul_zero]

variable [Fintype I]

variable (P n) in
/-- Adding a strand of any colour on the right. -/
def addStrand : SizeAlgebra P n →ₐ[k] SizeAlgebra P (n + 1) := AlgHom.ofLinearMap
  { toFun := fun r ν => ∑ p : Prev ν, addColour P ν p (r p.1.1)
    map_add' := fun r s => funext fun ν => by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := fun c r => funext fun ν => by
      simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  (funext fun ν => by
    show ∑ p : Prev ν, addColour P ν p 1 = 1
    simp only [addColour_one]
    have h := congrFun (sum_colour (P := P) (Nat.lt_succ_self n)) ν
    rw [Finset.sum_apply] at h
    refine Eq.trans ?_ h
    refine Finset.sum_bij_ne_zero (fun p _ _ => p.1.2) (fun _ _ _ => Finset.mem_univ _)
      (fun p _ _ q _ _ e => Prev.ext_colour e) (fun i _ hi => ?_) fun _ _ _ => rfl
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hs
    obtain ⟨hs, -⟩ := hs
    have hl : s.1.length = n + 1 := s.length_eq.trans ν.2
    rw [List.getElem?_eq_getElem (by omega)] at hs
    have hsplit : s.1.take n ++ [i] = s.1 := by
      rw [← Option.some.inj hs, ← List.take_succ_eq_append_getElem (by omega),
        List.take_of_length_le (by omega)]
    exact ⟨Prev.ofList (s.1.take n) i (by rw [List.length_take]; omega) (by rw [hsplit, s.2]),
      Finset.mem_univ _, hi, rfl⟩)
  fun r s => funext fun ν => by
    show ∑ p : Prev ν, addColour P ν p (r p.1.1 * s p.1.1) =
      (∑ p : Prev ν, addColour P ν p (r p.1.1)) * ∑ p : Prev ν, addColour P ν p (s p.1.1)
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, Finset.sum_eq_single p]
    · intro q _ h
      exact addColour_mul_addColour_of_ne ν h.symm _ _
    · simp

lemma addStrand_apply (r : SizeAlgebra P n) (ν : SizeWeight I (n + 1)) :
    addStrand P n r ν = ∑ p : Prev ν, addColour P ν p (r p.1.1) := rfl

/-- Adding a strand commutes with a generator given in both weights by the same formula. -/
lemma addStrand_eq_of_addColour {r : SizeAlgebra P n} {r' : SizeAlgebra P (n + 1)}
    (h : ∀ ν p, addColour P ν p (r p.1.1) = r' ν * addColour P ν p 1) :
    addStrand P n r = r' := funext fun ν => by
  rw [addStrand_apply, Finset.sum_congr rfl fun p _ => h ν p, ← Finset.mul_sum]
  have := congrFun (map_one (addStrand P n)) ν
  rw [addStrand_apply] at this
  simp only [Pi.one_apply] at this
  rw [this, mul_one]

@[simp] lemma addStrand_X {a : ℕ} (h : a < n) : addStrand P n (X P a) = X P a :=
  addStrand_eq_of_addColour fun ν p => by
    rw [addColour_apply, addColour_apply, X, juxtapose_x_one P (p.1.1.2.symm ▸ h), map_mul,
      weightCast_x, juxtapose_one]
    rfl

@[simp] lemma addStrand_T {a : ℕ} (h : a + 1 < n) : addStrand P n (T P a) = T P a :=
  addStrand_eq_of_addColour fun ν p => by
    rw [addColour_apply, addColour_apply, T, juxtapose_tau_one P (p.1.1.2.symm ▸ h), map_mul,
      weightCast_tau, juxtapose_one]
    rfl

lemma addStrand_E (l : List I) :
    addStrand P n (E P l) = if l.length = n then ∑ i, E (n := n + 1) P (l ++ [i]) else 0 := by
  funext ν
  rw [addStrand_apply, apply_ite (fun r : SizeAlgebra P (n + 1) => r ν), Finset.sum_apply,
    Pi.zero_apply]
  have hsub : ∀ p : Prev ν, addColour P ν p (E (n := n) P l p.1.1) =
      if (l : Multiset I) = Finsupp.toMultiset p.1.1.1 then E (n := n + 1) P (l ++ [p.1.2]) ν
      else 0 := fun p => by
    split_ifs with h
    · exact (congrArg _ (dif_pos h)).trans (addColour_e ν p ⟨l, h⟩)
    · rw [E_apply_of_ne _ h, map_zero]
  simp only [hsub]
  split_ifs with hl
  · refine Finset.sum_bij_ne_zero (fun p _ _ => p.1.2) (fun _ _ _ => Finset.mem_univ _)
      (fun p _ _ q _ _ e => Prev.ext_colour e) (fun i _ hi => ?_) fun p _ hp => ?_
    · have hm : ((l ++ [i] : List I) : Multiset I) = Finsupp.toMultiset ν.1 := by
        by_contra h
        exact hi (E_apply_of_ne _ h)
      refine ⟨Prev.ofList l i hl hm, Finset.mem_univ _, ?_, rfl⟩
      rw [if_pos (Prev.toMultiset_ofList l i hl hm).symm]
      exact hi
    · exact if_pos (by by_contra h; exact hp (if_neg h))
  · refine Finset.sum_eq_zero fun p _ => if_neg fun h => hl ?_
    have := congrArg Multiset.card h
    rw [Multiset.coe_card] at this
    exact this.trans p.1.1.2

/-- The colour idempotents of the old strands are kept. -/
@[simp] lemma addStrand_colour {a : ℕ} (h : a < n) (i : I) :
    addStrand P n (colour P a i) = colour P a i :=
  addStrand_eq_of_addColour fun ν p => by
    rw [colour, map_sum, ← sum_e P (ν := p.1.1.1), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [addColour_e, apply_ite (addColour P ν p), map_zero, addColour_e]
    have hm : ((s.1 ++ [p.1.2] : List I) : Multiset I) = Finsupp.toMultiset ν.1 := by
      rw [← Multiset.coe_add, s.2, Multiset.coe_singleton]; exact p.toMultiset_eq
    rw [show E (n := n + 1) P (s.1 ++ [p.1.2]) ν = e P ⟨_, hm⟩ from dif_pos hm, colour_mul_e,
      List.getElem?_append_left (by rw [s.length_eq, p.1.1.2]; exact h)]

/-- The dot, the colour and the crossings of the new strand commute with the old diagram. -/
lemma commute_addStrand_X (r : SizeAlgebra P n) : Commute (addStrand P n r) (X P n) := by
  induction r using SizeAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes c _
  | E l =>
    rw [addStrand_E]
    split_ifs
    · exact Commute.sum_left _ _ _ fun i _ => funext fun ν => by
        show E (n := n + 1) P _ ν * x P ν.1 n = x P ν.1 n * E (n := n + 1) P _ ν
        rw [E]
        split_ifs <;> simp [x_mul_e]
    · exact Commute.zero_left _
  | X a h => rw [addStrand_X h]; exact commute_X a n
  | T a h => rw [addStrand_T h]; exact commute_T_X (by omega) (by omega)
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

/-- The colour of the new strand commutes with the old diagram. -/
lemma commute_addStrand_colour (r : SizeAlgebra P n) (i : I) :
    Commute (addStrand P n r) (colour P n i) := by
  induction r using SizeAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes c _
  | E l =>
    rw [addStrand_E]
    split_ifs
    · exact Commute.sum_left _ _ _ fun j _ => funext fun ν => by
        show E (n := n + 1) P _ ν * colour (n := n + 1) P n i ν =
          colour (n := n + 1) P n i ν * E (n := n + 1) P _ ν
        rw [E]
        split_ifs
        · rw [colour_mul_e, e_mul_colour]
        · simp
    · exact Commute.zero_left _
  | X a h => rw [addStrand_X h]; exact commute_X_colour a n i
  | T a h => rw [addStrand_T h]; exact commute_T_colour (by omega) (by omega) i
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

/-- A diagram with two strands added commutes with their crossing. -/
lemma commute_addStrand_addStrand_T (r : SizeAlgebra P n) :
    Commute (addStrand P (n + 1) (addStrand P n r)) (T P n) := by
  induction r using SizeAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commutes c _
  | E l =>
    rw [addStrand_E]
    split_ifs with hl
    · simp only [map_sum, addStrand_E, List.length_append, List.length_singleton, hl, if_true]
      have hT (i j : I) : T P n * E (n := n + 2) P (l ++ [i] ++ [j]) =
          E P (l ++ [j] ++ [i]) * T P n := by
        rw [T_mul_E]
        congr 2
        subst hl
        rw [List.append_assoc, List.singleton_append]
        exact (swapAt_append _ _ _ _).trans (by simp)
      show (∑ i, ∑ j, E P (l ++ [i] ++ [j])) * T P n = T P n * ∑ i, ∑ j, E P (l ++ [i] ++ [j])
      simp only [Finset.sum_mul, Finset.mul_sum, hT]
      exact Finset.sum_comm
    · rw [map_zero]; exact Commute.zero_left _
  | X a h =>
    rw [addStrand_X h, addStrand_X (by omega)]
    exact (commute_T_X (by omega) (by omega)).symm
  | T a h =>
    rw [addStrand_T h, addStrand_T (by omega)]
    exact commute_T (by omega)
  | add a b ha hb => rw [map_add, map_add]; exact ha.add_left hb
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_left hb

end SizeAlgebra

end Canon.KLR

end
