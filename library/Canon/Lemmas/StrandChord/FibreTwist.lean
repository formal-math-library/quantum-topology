/-
Powers of a series on two strands, placed on the pairs of strands over single strands.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.GlueSupport
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Twists of doubled strands

Let strands `κ` lie over strands `ι`, and let `χ` be an invertible series on two strands that does
not change when they are exchanged. Wherever two strands lie over one strand `x`, a power of `χ`
can be put on the two. These powers commute with each other and with every series cabled from `ι`.

## Main definitions and results

* `StrandChord.CompletedChordAlgebra.fibreTwist`: the product of these powers.
* `StrandChord.CompletedChordAlgebra.commute_fibreTwist_pull`: it commutes with cabled series.
-/

noncomputable section

namespace StrandChord.CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- The strands `a` and `b` are the two strands over `x`. -/
structure IsFibrePair (f : κ → ι) (x : ι) (a b : κ) : Prop where
  /-- There are two of them. -/
  ne : a ≠ b
  /-- No other strand lies over `x`. -/
  iff : ∀ c, f c = x ↔ c = a ∨ c = b

theorem IsFibrePair.symm {f : κ → ι} {x : ι} {a b : κ} (h : IsFibrePair f x a b) :
    IsFibrePair f x b a :=
  ⟨h.ne.symm, fun c => (h.iff c).trans or_comm⟩

variable [DecidableEq κ]

/-- The strand `a` has the number `0` and the strand `b` the number `1`. -/
def pairPlace (a b c : κ) : Option (Fin 2) :=
  if c = a then some 0 else if c = b then some 1 else none

theorem pairPlace_eq_none {f : κ → ι} {x : ι} {a b c : κ} (h : IsFibrePair f x a b) :
    pairPlace a b c = none ↔ f c ≠ x := by
  unfold pairPlace
  rw [ne_eq, h.iff]
  split_ifs with h1 h2 <;> simp_all

theorem pairPlace_eq_some {a b : κ} (hab : a ≠ b) (c : κ) (i : Fin 2) :
    pairPlace a b c = some i ↔ ![a, b] i = c := by
  unfold pairPlace
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs with h1 h2 <;> simp_all [eq_comm]

variable [Fintype κ]

open Classical in
/-- The powers of `χ` on the two strands over `x`, and no chord if there are not two. -/
def fibrePowers (χ : (CompletedChordAlgebra R (Fin 2))ˣ) (f : κ → ι) (x : ι) :
    Multiplicative ℤ →* (CompletedChordAlgebra R κ)ˣ :=
  if h : ∃ q : κ × κ, IsFibrePair f x q.1 q.2 then
    (pullU R (pairPlace h.choose.1 h.choose.2)).comp (zpowersHom _ χ)
  else 1

variable {χ : (CompletedChordAlgebra R (Fin 2))ˣ} {f : κ → ι}

/-- The powers of `χ` on the two strands over a strand do not depend on their order. -/
theorem fibrePowers_eq (hχ : pullU R ![some 1, some 0] χ = χ) {x : ι} {a b : κ}
    (h : IsFibrePair f x a b) (k : Multiplicative ℤ) :
    fibrePowers χ f x k = pullU R (pairPlace a b) (χ ^ k.toAdd) := by
  have hex : ∃ q : κ × κ, IsFibrePair f x q.1 q.2 := ⟨(a, b), h⟩
  rw [fibrePowers, dif_pos hex, MonoidHom.comp_apply, zpowersHom_apply]
  generalize hq : hex.choose = q
  have hq' := hex.choose_spec
  rw [hq] at hq'
  obtain ⟨a', b'⟩ := q
  have ha := (h.iff a').mp ((hq'.iff a').mpr (Or.inl rfl))
  have hb := (h.iff b').mp ((hq'.iff b').mpr (Or.inr rfl))
  have hne := hq'.ne
  simp only at ha hb hne ⊢
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · have e : χ ^ k.toAdd = pullU R ![some 1, some 0] (χ ^ k.toAdd) := by rw [map_zpow, hχ]
    conv_lhs => rw [e]
    refine pullU_pullU_eq R _ _ _ (fun c => ?_) _
    unfold pairPlace
    split_ifs with h1 h2 <;> simp_all
  · exact absurd rfl hne

theorem fibrePowers_of_not {x : ι} (h : ¬ ∃ a b, IsFibrePair f x a b) (k : Multiplicative ℤ) :
    fibrePowers χ f x k = 1 := by
  rw [fibrePowers, dif_neg fun ⟨q, hq⟩ => h ⟨q.1, q.2, hq⟩]
  rfl

/-- What lies over different strands commutes. -/
theorem commute_fibrePowers (χ : (CompletedChordAlgebra R (Fin 2))ˣ) (f : κ → ι) :
    Pairwise fun x y => ∀ k l, Commute (fibrePowers χ f x k) (fibrePowers χ f y l) := by
  intro x y hxy k l
  unfold fibrePowers
  split_ifs with h h'
  · refine commute_pullU_pullU_of_disjoint R _ _ (fun c => ?_) _ _
    rw [pairPlace_eq_none h.choose_spec, pairPlace_eq_none h'.choose_spec]
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hxy (hc.1.symm.trans hc.2)
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

variable [Fintype ι]

/-- The product over the strands `x` of the power `e x` of `χ` on the two strands over `x`, where
there are two. -/
def fibreTwist (χ : (CompletedChordAlgebra R (Fin 2))ˣ) (f : κ → ι) (e : ι → ℤ) :
    (CompletedChordAlgebra R κ)ˣ :=
  MonoidHom.noncommPiCoprod (fibrePowers χ f) (commute_fibrePowers χ f)
    fun x => Multiplicative.ofAdd (e x)

theorem fibreTwist_zero : fibreTwist χ f 0 = 1 :=
  map_one (MonoidHom.noncommPiCoprod (fibrePowers χ f) (commute_fibrePowers χ f))

theorem fibreTwist_add (e e' : ι → ℤ) :
    fibreTwist χ f (e + e') = fibreTwist χ f e * fibreTwist χ f e' :=
  map_mul (MonoidHom.noncommPiCoprod (fibrePowers χ f) (commute_fibrePowers χ f))
    (fun x => Multiplicative.ofAdd (e x)) fun x => Multiplicative.ofAdd (e' x)

variable [DecidableEq ι]

theorem fibreTwist_single (x : ι) (k : ℤ) :
    fibreTwist χ f (Pi.single x k) = fibrePowers χ f x (Multiplicative.ofAdd k) := by
  have e : (fun y => Multiplicative.ofAdd ((Pi.single x k : ι → ℤ) y)) =
      Pi.mulSingle x (Multiplicative.ofAdd k) := by
    funext y
    rcases eq_or_ne y x with rfl | h
    · rw [Pi.single_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
      rfl
  rw [fibreTwist, e]
  exact MonoidHom.noncommPiCoprod_mulSingle _ _ _

omit [Fintype κ] [DecidableEq κ] in
/-- Exponents are sums of exponents at single strands. -/
theorem exponent_induction {P : (ι → ℤ) → Prop} (h0 : P 0)
    (h1 : ∀ x k e, P e → P (Pi.single x k + e)) (e : ι → ℤ) : P e := by
  rw [← Finset.univ_sum_single e]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact h0
  | insert x s hx ih => rw [Finset.sum_insert hx]; exact h1 _ _ _ ih

/-- A twist of the copies commutes with every series cabled from below. -/
theorem commute_fibreTwist_pull (χ : (CompletedChordAlgebra R (Fin 2))ˣ) (f : κ → ι) (e : ι → ℤ)
    (u : CompletedChordAlgebra R ι) :
    Commute (fibreTwist χ f e).val (pull R (fun c => some (f c)) u) := by
  induction e using exponent_induction with
  | h0 => rw [fibreTwist_zero]; exact Commute.one_left _
  | h1 x n e ih =>
    rw [fibreTwist_add, fibreTwist_single, Units.val_mul]
    refine Commute.mul_left ?_ ih
    by_cases h : ∃ q : κ × κ, IsFibrePair f x q.1 q.2
    · rw [fibrePowers, dif_pos h]
      exact (commute_pull_pull_of_fibre R _ _ x (fun c hc =>
        congrArg some (not_not.mp (mt (pairPlace_eq_none h.choose_spec).mpr hc))) _ _).symm
    · rw [fibrePowers, dif_neg h]
      exact Commute.one_left _

end StrandChord.CompletedChordAlgebra

end
