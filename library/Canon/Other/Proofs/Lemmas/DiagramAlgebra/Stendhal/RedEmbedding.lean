import Canon.Other.Proofs.Lemmas.Algebra.CornerAlgebra
import Canon.Other.Proofs.DiagramAlgebra.KLR.Concat
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Faithful
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.PolynomialRepresentation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedExtension
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Stendhal diagrams in a KLR algebra of the extended datum

Reading red strands as strands of their own colours, kept in their order and with dots on them set
to zero, sends `T̃^lam` to a corner of a quotient of a KLR algebra of the extended datum. The dots
on one red strand form a central element there, so that the quotient is by a central ideal.

## Main definitions

* `Canon.Stendhal.redDot`, `Canon.Stendhal.redIdeal`: the dots on red strands and their ideal.
* `Canon.Stendhal.redEmbedding`: the map from `T̃^lam`.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace Canon.KLR

universe u v

variable {k : Type v} [CommRing k] {A : Type*} [Semiring A] [Algebra k A]

lemma evalPair_eq_sum {p : MvPolynomial (Fin 2) k} {S : Finset (Fin 2 →₀ ℕ)} (h : p.support ⊆ S)
    (a b : A) : evalPair p a b = ∑ m ∈ S, MvPolynomial.coeff m p • (a ^ m 0 * b ^ m 1) :=
  Finset.sum_subset h fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

lemma dividedDiff_eq_sum {p : MvPolynomial (Fin 2) k} {S : Finset (Fin 2 →₀ ℕ)} (h : p.support ⊆ S)
    (a b c : A) : dividedDiff p a b c = ∑ m ∈ S, MvPolynomial.coeff m p •
      ((∑ n ∈ Finset.range (m 0), a ^ n * c ^ (m 0 - 1 - n)) * b ^ m 1) :=
  Finset.sum_subset h fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

/-- The value of a sum of two powers of the variables. -/
lemma evalPair_X_pow_add_X_pow {n m : ℕ} (a b : A) :
    evalPair (MvPolynomial.X 0 ^ n + MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) k) a b =
      a ^ n + b ^ m := by
  classical
  rw [evalPair_eq_sum (S := {Finsupp.single 0 n} ∪ {Finsupp.single 1 m})]
  swap
  · exact MvPolynomial.support_add.trans (Finset.union_subset_union (by
      rw [MvPolynomial.X_pow_eq_monomial]; exact MvPolynomial.support_monomial_subset) (by
      rw [MvPolynomial.X_pow_eq_monomial]; exact MvPolynomial.support_monomial_subset))
  simp only [MvPolynomial.coeff_add, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (Finsupp.single 0 n)]
    · simp [MvPolynomial.coeff_X_pow]
    · intro x _ hx
      simp [MvPolynomial.coeff_X_pow, Ne.symm hx]
    · simp
  · rw [Finset.sum_eq_single (Finsupp.single 1 m)]
    · simp [MvPolynomial.coeff_X_pow]
    · intro x _ hx
      simp [MvPolynomial.coeff_X_pow, Ne.symm hx]
    · simp

/-- The divided difference of a sum of two powers of the variables. -/
lemma dividedDiff_X_pow_add_X_pow {n m : ℕ} (a b c : A) :
    dividedDiff (MvPolynomial.X 0 ^ n + MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) k) a b c =
      ∑ j ∈ Finset.range n, a ^ j * c ^ (n - 1 - j) := by
  classical
  rw [dividedDiff_eq_sum (S := {Finsupp.single 0 n} ∪ {Finsupp.single 1 m})]
  swap
  · exact MvPolynomial.support_add.trans (Finset.union_subset_union (by
      rw [MvPolynomial.X_pow_eq_monomial]; exact MvPolynomial.support_monomial_subset) (by
      rw [MvPolynomial.X_pow_eq_monomial]; exact MvPolynomial.support_monomial_subset))
  simp only [MvPolynomial.coeff_add, add_smul, Finset.sum_add_distrib]
  rw [← add_zero (∑ j ∈ Finset.range n, _)]
  congr 1
  · rw [Finset.sum_eq_single (Finsupp.single 0 n)]
    · simp [MvPolynomial.coeff_X_pow]
    · intro x _ hx
      simp [MvPolynomial.coeff_X_pow, Ne.symm hx]
    · simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : Finsupp.single 1 m = x
    · simp [← hx]
    · simp [MvPolynomial.coeff_X_pow, hx]

@[simp] lemma evalPair_one (a b : A) : evalPair (1 : MvPolynomial (Fin 2) k) a b = 1 := by
  classical
  rw [evalPair_eq_sum (S := {0})]
  · simp
  · simpa using MvPolynomial.support_monomial_subset (s := (0 : Fin 2 →₀ ℕ)) (a := (1 : k))

@[simp] lemma dividedDiff_one (a b c : A) :
    dividedDiff (1 : MvPolynomial (Fin 2) k) a b c = 0 := by
  classical
  rw [dividedDiff_eq_sum (S := {0})]
  · simp
  · simpa using MvPolynomial.support_monomial_subset (s := (0 : Fin 2 →₀ ℕ)) (a := (1 : k))

end Canon.KLR

namespace Canon.Stendhal

universe u v

open KLR (swapAt)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The parameters of the extended datum for the weights `lam`. -/
abbrev extParams : KLRParameters (redDatum D (redValue lam)) k :=
  redParameters P (redValue lam)

/-- The KLR algebra in which the red strands are strands of new colours. -/
abbrev RedAlgebra : Type (max u v) :=
  KLR.KLRAlgebra (extParams P lam) (redContent ν ℓ)

open scoped Classical in
/-- The dot on the `m`-th red strand. -/
def redDot (m : ℕ) : RedAlgebra P lam ν :=
  ∑ s : KLR.Seq (redContent ν ℓ),
    KLR.x (extParams P lam) _ (s.1.idxOf (Sum.inr m)) *
      KLR.e (extParams P lam) s

/-- The ideal generated by the dots on red strands. -/
def redIdeal : Ideal (RedAlgebra P lam ν) :=
  Ideal.span (Set.range fun m : Fin ℓ => redDot P lam ν m)

/-- The sum of the idempotents of the colour sequences of triples. -/
def redUnit : RedAlgebra P lam ν :=
  ∑ w : Triple ν ℓ, KLR.e (extParams P lam) w.toSeq

variable {P lam ν}

lemma count_inr_redContent (s : KLR.Seq (redContent ν ℓ)) (m : ℕ) :
    s.1.count (Sum.inr m) ≤ 1 := by
  have h : ((s.1 : List _) : Multiset (I ⊕ ℕ)).count (Sum.inr m) ≤ 1 := by
    rw [s.2, toMultiset_redContent, Multiset.count_add,
      Multiset.count_eq_zero.2 (by simp), zero_add]
    exact Multiset.nodup_iff_count_le_one.1 ((Multiset.nodup_range ℓ).map Sum.inr_injective) _
  simpa using h

/-- The dots on a red strand commute with everything. -/
lemma commute_redDot (m : ℕ) (r : RedAlgebra P lam ν) : Commute (redDot P lam ν m) r := by
  refine (Commute.symm ?_)
  induction r using KLR.induction with
  | algebraMap c => exact Algebra.commutes c _
  | add a b ha hb => exact ha.add_left hb
  | mul a b ha hb => exact ha.mul_left hb
  | e s =>
    refine Commute.sum_right _ _ _ fun t _ => ?_
    rw [commute_iff_eq, ← mul_assoc, ← KLR.x_mul_e, mul_assoc, mul_assoc]
    by_cases h : s = t
    · subst h
      rfl
    · rw [KLR.e_mul_of_ne _ h, KLR.e_mul_of_ne _ (Ne.symm h)]
  | x a =>
    refine Commute.sum_right _ _ _ fun t _ => ?_
    rw [commute_iff_eq, ← mul_assoc, KLR.x_mul_x, mul_assoc, mul_assoc, KLR.x_mul_e]
  | tau a =>
    rw [commute_iff_eq, redDot, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_bijective (fun s : KLR.Seq (redContent ν ℓ) => s.swap a)
      (Function.Involutive.bijective fun s => KLR.Seq.swap_swap s a) _ _ fun s => ?_
    rw [mul_assoc (KLR.x _ _ _), ← KLR.tau_mul_e, ← mul_assoc, ← mul_assoc]
    rcases lt_or_ge (a + 1) (KLR.size (redContent ν ℓ)) with h | h
    swap
    · simp [KLR.tau_out _ h]
    obtain ⟨l₁, l₂, i, j, hs, ha⟩ := KLR.Seq.exists_split₂ s h
    have hs' : (s.swap a).1 = l₁ ++ j :: i :: l₂ := by
      show swapAt s.1 a = _
      rw [hs, ha, KLR.swapAt_append]
    have hcount := count_inr_redContent s m
    rw [hs] at hcount
    simp only [List.count_append, List.count_cons] at hcount
    by_cases hl : Sum.inr m ∈ l₁
    · have hlt := List.idxOf_lt_length_of_mem hl
      rw [hs', hs, List.idxOf_append_of_mem hl, List.idxOf_append_of_mem hl,
        KLR.tau_mul_x _ (by omega) (by omega)]
    rw [hs', hs, List.idxOf_append_of_notMem hl, List.idxOf_append_of_notMem hl]
    by_cases hi : i = Sum.inr m
    · have hj : j ≠ Sum.inr m := fun hj => by simp [hi, hj] at hcount; omega
      subst hi
      have e := KLR.tau_mul_x_left (extParams P lam) (s := s) hs ha
      rw [if_neg (Ne.symm hj), sub_mul, sub_eq_zero] at e
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hj, List.idxOf_cons_self, add_zero,
        ← ha, e]
    by_cases hj : j = Sum.inr m
    · subst hj
      have e := KLR.x_mul_tau_left (extParams P lam) (s := s) hs ha
      rw [if_neg hi, sub_mul, sub_eq_zero] at e
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hi, List.idxOf_cons_self, add_zero,
        ← ha, e]
    rw [List.idxOf_cons_ne _ hi, List.idxOf_cons_ne _ hj, List.idxOf_cons_ne _ hj,
      List.idxOf_cons_ne _ hi, KLR.tau_mul_x _ (by omega) (by omega)]

instance : (redIdeal P lam ν).IsTwoSided := ⟨fun {a} b ha => by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    rw [(commute_redDot (m : ℕ) b).eq]
    exact Ideal.mul_mem_left _ b (Ideal.subset_span ⟨m, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hy⟩

/-- The idempotent of a triple absorbs the sum of all. -/
lemma redUnit_mul_toSeq (w : Triple ν ℓ) :
    redUnit P lam ν * KLR.e (extParams P lam) w.toSeq =
      KLR.e (extParams P lam) w.toSeq := by
  rw [redUnit, Finset.sum_mul, Finset.sum_eq_single w]
  · exact KLR.e_mul_self _ _
  · exact fun z _ h => KLR.e_mul_of_ne _ fun e => h (Triple.toSeq_injective e)
  · simp

/-- The idempotent of a triple absorbs the sum of all. -/
lemma toSeq_mul_redUnit (w : Triple ν ℓ) :
    KLR.e (extParams P lam) w.toSeq * redUnit P lam ν =
      KLR.e (extParams P lam) w.toSeq := by
  rw [redUnit, Finset.mul_sum, Finset.sum_eq_single w]
  · exact KLR.e_mul_self _ _
  · exact fun z _ h => KLR.e_mul_of_ne _ fun e => h (Triple.toSeq_injective e).symm
  · simp

variable (P lam ν)

lemma isIdempotentElem_redUnit : IsIdempotentElem (redUnit P lam ν) := by
  show redUnit P lam ν * redUnit P lam ν = redUnit P lam ν
  conv_lhs => arg 2; rw [redUnit]
  rw [Finset.mul_sum]
  simp only [redUnit_mul_toSeq]
  rfl

/-- The quotient by the dots on red strands. -/
abbrev redQuotientMap : RedAlgebra P lam ν →ₐ[k] RedAlgebra P lam ν ⧸ redIdeal P lam ν :=
  Ideal.Quotient.mkₐ k _

lemma isIdempotentElem_quotient_redUnit :
    IsIdempotentElem (redQuotientMap P lam ν (redUnit P lam ν)) := by
  show _ * _ = _
  rw [← map_mul, (isIdempotentElem_redUnit P lam ν).eq]

/-- The corner of triples in the quotient. -/
abbrev RedCorner : Type (max u v) := (isIdempotentElem_quotient_redUnit P lam ν).Corner

/-- The images of the generators. -/
def redGen : Gen ν ℓ → RedCorner P lam ν
  | .e w => .mk' _ (redQuotientMap P lam ν (KLR.e _ w.toSeq))
  | .x a => .mk' _ (redQuotientMap P lam ν (KLR.x _ _ a))
  | .tau a => .mk' _ (redQuotientMap P lam ν (KLR.tau _ _ a))

variable {P lam ν}

lemma val_redGen_e (w : Triple ν ℓ) : (redGen P lam ν (.e w)).val =
    redQuotientMap P lam ν (KLR.e _ w.toSeq) := by
  rw [redGen, IsIdempotentElem.Corner.val_mk', ← map_mul, ← map_mul, redUnit_mul_toSeq,
    toSeq_mul_redUnit]

/-- The element `r` realises `X` on the triple `w` and takes it to `z`. -/
def Realises (X : RedCorner P lam ν) (r : RedAlgebra P lam ν) (w z : Triple ν ℓ) : Prop :=
  (X * redGen P lam ν (.e w)).val = redQuotientMap P lam ν (r * KLR.e _ w.toSeq) ∧
    KLR.e _ z.toSeq * (r * KLR.e _ w.toSeq) = r * KLR.e _ w.toSeq

/-- A generator whose realisation is zero is zero. -/
lemma redGen_eq_zero {g : Gen ν ℓ} (h : match g with
    | .e w => KLR.e (extParams P lam) w.toSeq = 0
    | .x a => KLR.x (extParams P lam) (redContent ν ℓ) a = 0
    | .tau a => KLR.tau (extParams P lam) (redContent ν ℓ) a = 0) :
    redGen P lam ν g = 0 := by
  refine IsIdempotentElem.Corner.val_injective ?_
  rcases g with w | a | a <;>
    · simp only at h
      rw [redGen, h, map_zero, IsIdempotentElem.Corner.val_mk', mul_zero, zero_mul]
      rfl

/-- There are no crossings outside the strands. -/
lemma redGen_tau_out {a : ℕ} (h : KLR.size ν + ℓ ≤ a + 1) : redGen P lam ν (.tau a) = 0 :=
  redGen_eq_zero (g := .tau a) (KLR.tau_out _ (by rwa [size_redContent]))

namespace Realises

variable {X Y : RedCorner P lam ν} {r r' : RedAlgebra P lam ν} {w z y : Triple ν ℓ}

lemma mul (hY : Realises Y r' z y) (hX : Realises X r w z) : Realises (Y * X) (r' * r) w y := by
  have e1 : (Y * X * redGen P lam ν (.e w)).val =
      Y.val * (redQuotientMap P lam ν (r * KLR.e _ w.toSeq)) := by
    rw [mul_assoc, IsIdempotentElem.Corner.val_mul, hX.1]
  have e2 : r' * r * KLR.e _ w.toSeq =
      r' * KLR.e _ z.toSeq * (r * KLR.e _ w.toSeq) := by
    conv_lhs => rw [mul_assoc (r' : RedAlgebra P lam ν), ← hX.2]
    rw [← mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [e1, e2, map_mul _ (r' * _), ← hY.1, IsIdempotentElem.Corner.val_mul, val_redGen_e,
      mul_assoc, ← map_mul, hX.2]
  · rw [e2, ← mul_assoc, hY.2]

lemma add (hY : Realises Y r' w z) (hX : Realises X r w z) : Realises (Y + X) (r' + r) w z :=
  ⟨by simp only [add_mul, IsIdempotentElem.Corner.val_add, hX.1, hY.1, map_add],
    by rw [add_mul, mul_add, hX.2, hY.2]⟩

lemma sub (hY : Realises Y r' w z) (hX : Realises X r w z) : Realises (Y - X) (r' - r) w z :=
  ⟨by simp only [sub_mul, IsIdempotentElem.Corner.val_sub, hX.1, hY.1, map_sub],
    by rw [sub_mul, mul_sub, hX.2, hY.2]⟩

lemma smul (c : k) (hX : Realises X r w z) : Realises (c • X) (c • r) w z :=
  ⟨by simp only [smul_mul_assoc, IsIdempotentElem.Corner.val_smul, hX.1, map_smul],
    by rw [smul_mul_assoc, mul_smul_comm, hX.2]⟩

lemma one : Realises (1 : RedCorner P lam ν) 1 w w :=
  ⟨by rw [one_mul, one_mul, val_redGen_e], by rw [one_mul, KLR.e_mul_self]⟩

lemma zero : Realises (0 : RedCorner P lam ν) 0 w z :=
  ⟨by rw [zero_mul, zero_mul, map_zero]; rfl, by simp⟩

lemma sum {ι : Type*} (S : Finset ι) {F : ι → RedCorner P lam ν} {f : ι → RedAlgebra P lam ν}
    (h : ∀ a ∈ S, Realises (F a) (f a) w z) : Realises (∑ a ∈ S, F a) (∑ a ∈ S, f a) w z := by
  classical
  induction S using Finset.induction with
  | empty => simpa using zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma pow (hX : Realises X r w w) : ∀ n : ℕ, Realises (X ^ n) (r ^ n) w w
  | 0 => by simpa using one
  | n + 1 => by simpa [pow_succ] using (pow hX n).mul hX

lemma dot (a : ℕ) : Realises (redGen P lam ν (.x a)) (KLR.x _ _ a) w w := by
  refine ⟨?_, by rw [KLR.x_mul_e, ← mul_assoc, KLR.e_mul_self]⟩
  rw [IsIdempotentElem.Corner.val_mul, val_redGen_e, redGen, IsIdempotentElem.Corner.val_mk',
    ← map_mul, ← map_mul, ← map_mul]
  congr 1
  rw [mul_assoc (redUnit P lam ν * _), redUnit_mul_toSeq, mul_assoc, KLR.x_mul_e, ← mul_assoc,
    redUnit_mul_toSeq]

lemma idem (v : Triple ν ℓ) : Realises (redGen P lam ν (.e v)) (KLR.e _ v.toSeq) w w := by
  refine ⟨by rw [IsIdempotentElem.Corner.val_mul, val_redGen_e, val_redGen_e, map_mul], ?_⟩
  rcases eq_or_ne v w with rfl | h
  · rw [KLR.e_mul_self, KLR.e_mul_self]
  · rw [KLR.e_mul_of_ne _ fun e => h (Triple.toSeq_injective e), mul_zero]

lemma evalPair (p : MvPolynomial (Fin 2) k) {A B : RedCorner P lam ν} {a b : RedAlgebra P lam ν}
    (hA : Realises A a w w) (hB : Realises B b w w) :
    Realises (KLR.evalPair p A B) (KLR.evalPair p a b) w w :=
  sum _ fun _ _ => ((hA.pow _).mul (hB.pow _)).smul _

lemma dividedDiff (p : MvPolynomial (Fin 2) k) {A B C : RedCorner P lam ν}
    {a b c : RedAlgebra P lam ν} (hA : Realises A a w w) (hB : Realises B b w w)
    (hC : Realises C c w w) :
    Realises (KLR.dividedDiff p A B C) (KLR.dividedDiff p a b c) w w :=
  sum _ fun _ _ => ((sum _ fun _ _ => (hA.pow _).mul (hC.pow _)).mul (hB.pow _)).smul _

/-- Two realised elements agree on the triple when their realisations agree in the quotient. -/
lemma congr (hX : Realises X r w z) (hY : Realises Y r' w y)
    (h : r * KLR.e _ w.toSeq - r' * KLR.e _ w.toSeq ∈ redIdeal P lam ν) :
    X * redGen P lam ν (.e w) = Y * redGen P lam ν (.e w) :=
  IsIdempotentElem.Corner.val_injective <| by
    rw [hX.1, hY.1]
    exact Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.2 h

end Realises

/-- The colours at two neighbouring positions of a triple. -/
lemma Triple.toSeq_split {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I}
    (hw : w.1 = l₁ ++ p :: q :: l₂) :
    w.toSeq.1 = colours 0 l₁ ++ (colours (redCount l₁) [p, q] ++
      colours (redCount l₁ + redCount [p, q]) l₂) := by
  show colours 0 w.1 = _
  rw [hw, colours_append, zero_add, show p :: q :: l₂ = [p, q] ++ l₂ from rfl, colours_append]

/-- The colours of two neighbouring strands of a triple. -/
lemma Triple.toSeq_pair {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I}
    (hw : w.1 = l₁ ++ p :: q :: l₂) :
    w.toSeq.1 = colours 0 l₁ ++ colourOf (redCount l₁) p ::
      colourOf (redCount l₁ + redCount [p]) q :: colours (redCount l₁ + redCount [p, q]) l₂ := by
  show colours 0 w.1 = _
  rw [hw, colours_append, zero_add]
  rcases p with _ | i <;> rcases q with _ | j <;>
    simp [colours, colourOf, redCount, Nat.add_assoc]

/-- Exchanging neighbours other than two red strands exchanges their colours. -/
lemma Triple.toSeq_swap {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I} {a : ℕ}
    (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) (h : p ≠ none ∨ q ≠ none) :
    (w.swap a).toSeq = w.toSeq.swap a := by
  refine KLR.Seq.ext ?_
  show colours 0 (w.swap a).1 = swapAt w.toSeq.1 a
  rw [w.swap_val_append hw ha, Triple.toSeq_split hw, colours_append, zero_add, ha,
    show q :: p :: l₂ = [q, p] ++ l₂ from rfl, colours_append]
  rw [← length_colours 0 l₁]
  rcases p with _ | i <;> rcases q with _ | j <;>
    simp [colours, redCount, KLR.swapAt_append, -length_colours] at h ⊢

namespace Realises

variable {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I} {a : ℕ}

/-- A crossing not of two red strands realises the crossing. -/
lemma crossing (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) (h : p ≠ none ∨ q ≠ none) :
    Realises (redGen P lam ν (.tau a)) (KLR.tau _ _ a) w (w.swap a) := by
  have e : KLR.tau _ _ a * KLR.e (extParams P lam) w.toSeq =
      KLR.e _ (w.swap a).toSeq * KLR.tau _ _ a := by
    rw [KLR.tau_mul_e, Triple.toSeq_swap hw ha h]
  refine ⟨?_, by rw [e, ← mul_assoc, KLR.e_mul_self]⟩
  rw [IsIdempotentElem.Corner.val_mul, val_redGen_e, redGen, IsIdempotentElem.Corner.val_mk',
    ← map_mul, ← map_mul, ← map_mul]
  congr 1
  rw [mul_assoc (redUnit P lam ν * _), redUnit_mul_toSeq, mul_assoc, e, ← mul_assoc,
    redUnit_mul_toSeq]

end Realises

/-- A crossing of two red strands vanishes. -/
lemma redGen_tau_mul_e_eq_zero {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {a : ℕ}
    (hw : w.1 = l₁ ++ none :: none :: l₂) (ha : a = l₁.length) :
    redGen P lam ν (.tau a) * redGen P lam ν (.e w) = 0 := by
  refine IsIdempotentElem.Corner.val_injective ?_
  rw [IsIdempotentElem.Corner.val_mul, val_redGen_e, redGen, IsIdempotentElem.Corner.val_mk',
    ← map_mul, ← map_mul, ← map_mul, mul_assoc (redUnit P lam ν * _), redUnit_mul_toSeq,
    mul_assoc, KLR.tau_mul_e, IsIdempotentElem.Corner.val_zero, ← mul_assoc]
  refine (congrArg _ ?_).trans (map_zero _)
  rw [redUnit, Finset.sum_mul, Finset.sum_eq_zero, zero_mul]
  refine fun z _ => KLR.e_mul_of_ne _ fun e => ?_
  have hz : colours 0 z.1 = swapAt w.toSeq.1 a := congrArg KLR.Seq.val e
  rw [Triple.toSeq_split hw, ha, ← length_colours 0 l₁] at hz
  simp [colours, KLR.swapAt_append, redCount, -length_colours] at hz
  have key : ∀ (l : List (Option I)) (m : ℕ) (A B : List (I ⊕ ℕ)) (c c' : ℕ),
      colours m l = A ++ Sum.inr c :: Sum.inr c' :: B → c < c' := by
    intro l
    induction l with
    | nil => intro m A B c c' h; simp [colours] at h
    | cons p l ih =>
      intro m A B c c' h
      rcases p with _ | i
      · rcases A with _ | ⟨x, A⟩
        · simp only [colours, List.nil_append, List.cons.injEq, Sum.inr.injEq] at h
          obtain ⟨rfl, h⟩ := h
          rcases l with _ | ⟨(_ | i), l⟩ <;> simp [colours] at h
          omega
        · simp only [colours, List.cons_append, List.cons.injEq] at h
          exact ih _ _ _ _ _ h.2
      · rcases A with _ | ⟨x, A⟩
        · simp [colours] at h
        · simp only [colours, List.cons_append, List.cons.injEq] at h
          exact ih _ _ _ _ _ h.2
  have := key _ _ _ _ _ _ hz
  omega

/-- Elements of the corner are equal when they agree on every triple. -/
lemma redCorner_ext {X Y : RedCorner P lam ν}
    (h : ∀ w : Triple ν ℓ, X * redGen P lam ν (.e w) = Y * redGen P lam ν (.e w)) : X = Y := by
  have h1 : ∑ w : Triple ν ℓ, redGen P lam ν (.e w) = 1 := by
    refine IsIdempotentElem.Corner.val_injective ?_
    rw [IsIdempotentElem.Corner.val_sum, IsIdempotentElem.Corner.val_one]
    refine (Finset.sum_congr rfl fun w _ => val_redGen_e w).trans ?_
    rw [← map_sum]
    rfl
  rw [← mul_one X, ← mul_one Y, ← h1, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => h w

variable (P lam ν) in
/-- The vertical strands of a triple multiply as the idempotents of the colour sequences. -/
lemma redGen_e_mul_e (w z : Triple ν ℓ) :
    redGen P lam ν (.e w) * redGen P lam ν (.e z) =
      if w = z then redGen P lam ν (.e w) else 0 := by
  refine IsIdempotentElem.Corner.val_injective ?_
  rw [IsIdempotentElem.Corner.val_mul, val_redGen_e, val_redGen_e, ← map_mul, KLR.e_mul_e]
  split_ifs with h h' h'
  · rw [val_redGen_e]
  · exact absurd (Triple.toSeq_injective h) h'
  · exact absurd (congrArg Triple.toSeq h') h
  · rw [map_zero, IsIdempotentElem.Corner.val_zero]

/-- A crossing passes vertical strands. -/
lemma redGen_tau_mul_e (a : ℕ) (w : Triple ν ℓ) :
    redGen P lam ν (.tau a) * redGen P lam ν (.e w) =
      redGen P lam ν (.e (w.swap a)) * redGen P lam ν (.tau a) := by
  refine redCorner_ext fun u => ?_
  rw [mul_assoc, mul_assoc, redGen_e_mul_e]
  rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with h | h
  swap
  · simp [redGen_tau_out (P := P) (lam := lam) h]
  obtain ⟨l₁, l₂, p, q, hu, ha⟩ := u.exists_split₂ h
  by_cases hpq : p = none ∧ q = none
  · obtain ⟨rfl, rfl⟩ := hpq
    rw [redGen_tau_mul_e_eq_zero hu ha, mul_zero]
    split_ifs with hwu
    · subst hwu
      exact redGen_tau_mul_e_eq_zero hu ha
    · simp
  have hX := Realises.crossing (P := P) (lam := lam) hu ha (not_and_or.1 hpq)
  have hv : (redGen P lam ν (.tau a) * redGen P lam ν (.e u)) =
      redGen P lam ν (.e (u.swap a)) * (redGen P lam ν (.tau a) * redGen P lam ν (.e u)) := by
    refine IsIdempotentElem.Corner.val_injective ?_
    rw [IsIdempotentElem.Corner.val_mul (redGen P lam ν (.e (u.swap a))), hX.1, val_redGen_e,
      ← map_mul, hX.2]
  rw [hv, ← mul_assoc (redGen P lam ν (.e (w.swap a))), redGen_e_mul_e]
  by_cases hwu : w = u
  · subst hwu
    rw [if_pos rfl, if_pos rfl]
    exact hv
  · rw [if_neg hwu, if_neg fun e => hwu ?_]
    · simp
    · have := congrArg (fun t => Triple.swap t a) e
      simpa only [Triple.swap_swap] using this

/-- A red dot lies in the ideal. -/
lemma x_mul_toSeq_mem_redIdeal {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {a : ℕ}
    (hw : w.1 = l₁ ++ none :: l₂) (ha : a = l₁.length) :
    KLR.x (extParams P lam) _ a * KLR.e _ w.toSeq ∈ redIdeal P lam ν := by
  obtain ⟨m, hm⟩ := w.exists_label hw
  have hs : w.toSeq.1 = colours 0 l₁ ++ Sum.inr (m : ℕ) :: colours ((m : ℕ) + 1) l₂ := by
    show colours 0 w.1 = _
    rw [hw, colours_append, zero_add, hm]
    rfl
  have hc := count_inr_redContent w.toSeq (m : ℕ)
  rw [hs] at hc
  simp [List.count_append] at hc
  have hl : Sum.inr (m : ℕ) ∉ colours 0 l₁ := fun h => by
    have := List.count_pos_iff.2 h
    omega
  have hidx : w.toSeq.1.idxOf (Sum.inr (m : ℕ)) = a := by
    rw [hs, List.idxOf_append_of_notMem hl, List.idxOf_cons_self, length_colours, ha, add_zero]
  have h := Ideal.mul_mem_left (redIdeal P lam ν) (KLR.e _ w.toSeq)
    (Ideal.subset_span ⟨m, rfl⟩)
  rw [← (commute_redDot (m : ℕ) _).eq, redDot, Finset.sum_mul, Finset.sum_eq_single w.toSeq] at h
  · rwa [mul_assoc, KLR.e_mul_self, hidx] at h
  · intro t _ ht
    rw [mul_assoc, KLR.e_mul_of_ne _ ht, mul_zero]
  · simp

/-- A red dot vanishes in the corner. -/
lemma redGen_x_mul_e_eq_zero {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {a : ℕ}
    (hw : w.1 = l₁ ++ none :: l₂) (ha : a = l₁.length) :
    redGen P lam ν (.x a) * redGen P lam ν (.e w) = 0 := by
  refine IsIdempotentElem.Corner.val_injective ?_
  rw [(Realises.dot _).1, IsIdempotentElem.Corner.val_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (x_mul_toSeq_mem_redIdeal hw ha)

/-- A positive power of a red dot lies in the ideal. -/
lemma x_pow_mul_toSeq_mem_redIdeal {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {a n : ℕ}
    (hw : w.1 = l₁ ++ none :: l₂) (ha : a = l₁.length) (hn : n ≠ 0) :
    KLR.x (extParams P lam) _ a ^ n * KLR.e _ w.toSeq ∈ redIdeal P lam ν := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, mul_assoc]
  exact Ideal.mul_mem_left _ _ (x_mul_toSeq_mem_redIdeal hw ha)

/-- Equal colours at neighbouring positions that are not both red come from equal strands. -/
lemma colourOf_eq_iff (m : ℕ) {p q : Option I} (h : p ≠ none ∨ q ≠ none) :
    colourOf m p = colourOf (m + redCount [p]) q ↔ p = q ∧ p ≠ none := by
  rcases p with _ | i <;> rcases q with _ | j <;> simp [colourOf] at h ⊢

/-- A relation with a case distinction on two colours passes to the corner. -/
lemma realises_ite {X : RedCorner P lam ν} {r : RedAlgebra P lam ν} {w z : Triple ν ℓ} {b c : Prop}
    {_ : Decidable b} {_ : Decidable c} (hX : Realises X r w z) (hbc : b ↔ c)
    (e : r * KLR.e _ w.toSeq = if b then KLR.e _ w.toSeq else 0) :
    X * redGen P lam ν (.e w) = if c then redGen P lam ν (.e w) else 0 := by
  refine IsIdempotentElem.Corner.val_injective ?_
  by_cases hc : c
  · rw [if_pos hc, hX.1, e, if_pos (hbc.2 hc), val_redGen_e]
  · rw [if_neg hc, hX.1, e, if_neg (mt hbc.1 hc), map_zero, IsIdempotentElem.Corner.val_zero]

/-- The colours of three neighbouring strands of a triple. -/
lemma Triple.toSeq_triple {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q r : Option I}
    (hw : w.1 = l₁ ++ p :: q :: r :: l₂) :
    w.toSeq.1 = colours 0 l₁ ++ colourOf (redCount l₁) p ::
      colourOf (redCount l₁ + redCount [p]) q :: colourOf (redCount l₁ + redCount [p, q]) r ::
        colours (redCount l₁ + redCount [p, q, r]) l₂ := by
  show colours 0 w.1 = _
  rw [hw, colours_append, zero_add]
  rcases p with _ | i <;> rcases q with _ | j <;> rcases r with _ | l <;>
    simp [colours, colourOf, redCount, Nat.add_assoc]

/-- A double crossing of strands that are not both red. -/
lemma realises_tau_sq {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I} {a : ℕ}
    (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) (h : p ≠ none ∨ q ≠ none) :
    Realises (redGen P lam ν (.tau a) * redGen P lam ν (.tau a))
      (KLR.tau _ _ a * KLR.tau _ _ a) w w := by
  have h' := (Realises.crossing (P := P) (lam := lam) (w.swap_val_append hw ha) ha h.symm).mul
    (Realises.crossing hw ha h)
  rwa [Triple.swap_swap] at h'

section braid

variable {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q r : Option I} {a : ℕ}

/-- The triples along the braid that starts with the crossing at `a`. -/
lemma swap_left_val (hw : w.1 = l₁ ++ p :: q :: r :: l₂) (ha : a = l₁.length) :
    (w.swap a).1 = (l₁ ++ [q]) ++ p :: r :: l₂ ∧
      ((w.swap a).swap (a + 1)).1 = l₁ ++ q :: r :: p :: l₂ ∧
      (((w.swap a).swap (a + 1)).swap a).1 = l₁ ++ r :: q :: p :: l₂ := by
  have h1 : (w.swap a).1 = (l₁ ++ [q]) ++ p :: r :: l₂ := by simp [w.swap_val_append hw ha]
  have h2 : ((w.swap a).swap (a + 1)).1 = l₁ ++ q :: r :: p :: l₂ := by
    simp [(w.swap a).swap_val_append h1 (a := a + 1) (by simp [ha])]
  exact ⟨h1, h2, by simp [((w.swap a).swap (a + 1)).swap_val_append h2 ha]⟩

/-- The triples along the braid that starts with the crossing at `a + 1`. -/
lemma swap_right_val (hw : w.1 = l₁ ++ p :: q :: r :: l₂) (ha : a = l₁.length) :
    (w.swap (a + 1)).1 = l₁ ++ p :: r :: q :: l₂ ∧
      ((w.swap (a + 1)).swap a).1 = (l₁ ++ [r]) ++ p :: q :: l₂ ∧
      (((w.swap (a + 1)).swap a).swap (a + 1)).1 = l₁ ++ r :: q :: p :: l₂ := by
  have h0 : w.1 = (l₁ ++ [p]) ++ q :: r :: l₂ := by simp [hw]
  have h1 : (w.swap (a + 1)).1 = l₁ ++ p :: r :: q :: l₂ := by
    simp [w.swap_val_append h0 (a := a + 1) (by simp [ha])]
  have h2 : ((w.swap (a + 1)).swap a).1 = (l₁ ++ [r]) ++ p :: q :: l₂ := by
    simp [(w.swap (a + 1)).swap_val_append h1 ha]
  exact ⟨h1, h2, by simp [((w.swap (a + 1)).swap a).swap_val_append h2 (a := a + 1)
    (by simp [ha])]⟩

/-- The two sides of the braid relation when no two of the strands are red. -/
lemma realises_braid (hw : w.1 = l₁ ++ p :: q :: r :: l₂) (ha : a = l₁.length)
    (hpq : p ≠ none ∨ q ≠ none) (hqr : q ≠ none ∨ r ≠ none) (hpr : p ≠ none ∨ r ≠ none) :
    Realises (redGen P lam ν (.tau a) * redGen P lam ν (.tau (a + 1)) * redGen P lam ν (.tau a) -
        redGen P lam ν (.tau (a + 1)) * redGen P lam ν (.tau a) * redGen P lam ν (.tau (a + 1)))
      (KLR.tau _ _ a * KLR.tau _ _ (a + 1) * KLR.tau _ _ a -
        KLR.tau _ _ (a + 1) * KLR.tau _ _ a * KLR.tau _ _ (a + 1))
      w (((w.swap a).swap (a + 1)).swap a) := by
  obtain ⟨h1, h2, h3⟩ := swap_left_val hw ha
  obtain ⟨g1, g2, g3⟩ := swap_right_val hw ha
  have e : ((w.swap (a + 1)).swap a).swap (a + 1) = ((w.swap a).swap (a + 1)).swap a :=
    Triple.ext (g3.trans h3.symm)
  have hl : a + 1 = (l₁ ++ [q]).length := by simp [ha]
  refine (((Realises.crossing h2 ha hqr).mul (Realises.crossing h1 hl hpr)).mul
    (Realises.crossing hw ha hpq)).sub ?_
  rw [← e]
  exact ((Realises.crossing g2 (by simp [ha]) hpq).mul (Realises.crossing g1 ha hpr)).mul
    (Realises.crossing (show w.1 = (l₁ ++ [p]) ++ q :: r :: l₂ by simp [hw]) (by simp [ha]) hqr)

/-- A braid through a crossing of red strands vanishes. -/
lemma braid_left_eq_zero (hw : w.1 = l₁ ++ p :: q :: r :: l₂) (ha : a = l₁.length)
    (h : (p = none ∧ q = none) ∨ (q = none ∧ r = none) ∨ (p = none ∧ r = none)) :
    redGen P lam ν (.tau a) * redGen P lam ν (.tau (a + 1)) * redGen P lam ν (.tau a) *
      redGen P lam ν (.e w) = 0 := by
  obtain ⟨h1, h2, -⟩ := swap_left_val hw ha
  rw [mul_assoc _ _ (redGen P lam ν (.e w))]
  by_cases hpq : p = none ∧ q = none
  · obtain ⟨rfl, rfl⟩ := hpq
    rw [redGen_tau_mul_e_eq_zero hw ha, mul_zero]
  rw [redGen_tau_mul_e, ← mul_assoc, mul_assoc _ _ (redGen P lam ν (.e _))]
  by_cases hpr : p = none ∧ r = none
  · obtain ⟨rfl, rfl⟩ := hpr
    rw [redGen_tau_mul_e_eq_zero h1 (by simp [ha]), mul_zero, zero_mul]
  obtain ⟨rfl, rfl⟩ : q = none ∧ r = none := (h.resolve_left hpq).resolve_right hpr
  rw [redGen_tau_mul_e, ← mul_assoc, redGen_tau_mul_e_eq_zero h2 ha, zero_mul, zero_mul]

/-- A braid through a crossing of red strands vanishes. -/
lemma braid_right_eq_zero (hw : w.1 = l₁ ++ p :: q :: r :: l₂) (ha : a = l₁.length)
    (h : (p = none ∧ q = none) ∨ (q = none ∧ r = none) ∨ (p = none ∧ r = none)) :
    redGen P lam ν (.tau (a + 1)) * redGen P lam ν (.tau a) * redGen P lam ν (.tau (a + 1)) *
      redGen P lam ν (.e w) = 0 := by
  obtain ⟨g1, g2, -⟩ := swap_right_val hw ha
  rw [mul_assoc _ _ (redGen P lam ν (.e w))]
  by_cases hqr : q = none ∧ r = none
  · obtain ⟨rfl, rfl⟩ := hqr
    rw [redGen_tau_mul_e_eq_zero (show w.1 = (l₁ ++ [p]) ++ none :: none :: l₂ by simp [hw])
      (by simp [ha]), mul_zero]
  rw [redGen_tau_mul_e, ← mul_assoc, mul_assoc _ _ (redGen P lam ν (.e _))]
  by_cases hpr : p = none ∧ r = none
  · obtain ⟨rfl, rfl⟩ := hpr
    rw [redGen_tau_mul_e_eq_zero g1 ha, mul_zero, zero_mul]
  obtain ⟨rfl, rfl⟩ : p = none ∧ q = none :=
    h.resolve_right fun h' => h'.elim hqr hpr
  rw [redGen_tau_mul_e, ← mul_assoc, redGen_tau_mul_e_eq_zero g2 (by simp [ha]), zero_mul,
    zero_mul]

end braid

/-- The generators in the corner satisfy the relations of Stendhal diagrams. -/
lemma redGen_rel {b c : FreeAlgebra k (Gen ν ℓ)} (h : Rel P lam ν b c) :
    FreeAlgebra.lift k (redGen P lam ν) b = FreeAlgebra.lift k (redGen P lam ν) c := by
  have sz := size_redContent ν ℓ
  cases h with
  | e_mul_e w z =>
    simp only [map_mul, apply_ite (FreeAlgebra.lift k (redGen P lam ν)), map_zero,
      FreeAlgebra.lift_ι_apply]
    exact redGen_e_mul_e P lam ν w z
  | sum_e =>
    refine redCorner_ext fun u => ?_
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, one_mul, Finset.sum_mul,
      redGen_e_mul_e]
    simp
  | x_out a h =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply]
    exact redGen_eq_zero (g := .x a) (KLR.x_out _ (by omega))
  | tau_out a h =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply]
    exact redGen_tau_out h
  | x_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    refine redCorner_ext fun u => Realises.congr ((Realises.dot a).mul (Realises.idem w))
      ((Realises.idem w).mul (Realises.dot a)) ?_
    rw [KLR.x_mul_e, sub_self]
    exact zero_mem _
  | tau_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact redGen_tau_mul_e a w
  | x_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    refine IsIdempotentElem.Corner.val_injective ?_
    rw [(Realises.dot _).1, IsIdempotentElem.Corner.val_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (x_mul_toSeq_mem_redIdeal hw rfl)
  | tau_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    exact redGen_tau_mul_e_eq_zero hw rfl
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    refine redCorner_ext fun u => Realises.congr ((Realises.dot a).mul (Realises.dot b))
      ((Realises.dot b).mul (Realises.dot a)) ?_
    rw [KLR.x_mul_x, sub_self]
    exact zero_mem _
  | tau_mul_tau a b hab =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge (b + 1) (KLR.size ν + ℓ) with hb | hb
    swap
    · simp [redGen_tau_out (P := P) (lam := lam) hb]
    refine redCorner_ext fun u => ?_
    obtain ⟨l₁, l₂, p, q, hu, ha⟩ := u.exists_split₂ (a := a) (by omega)
    obtain ⟨m₁, m₂, r, s, hu', hb'⟩ := u.exists_split₂ hb
    have hsa : ∃ n₁ n₂, (u.swap a).1 = n₁ ++ r :: s :: n₂ ∧ b = n₁.length := by
      refine ⟨KLR.swapAt m₁ a, m₂, ?_, by rw [(KLR.swapAt_perm m₁ a).length_eq, hb']⟩
      show KLR.swapAt u.1 a = _
      rw [hu', KLR.swapAt_append_left _ _ (by omega)]
    have hsb : ∃ n₂, (u.swap b).1 = l₁ ++ p :: q :: n₂ ∧ a = l₁.length := by
      refine ⟨KLR.swapAt l₂ (b - (a + 2)), ?_, ha⟩
      show KLR.swapAt u.1 b = _
      obtain ⟨c, rfl⟩ : ∃ c, b = (l₁ ++ [p, q]).length + c := ⟨b - (a + 2), by simp; omega⟩
      rw [hu, show l₁ ++ p :: q :: l₂ = (l₁ ++ [p, q]) ++ l₂ by simp, KLR.swapAt_append_right]
      simp [ha]
    obtain ⟨n₁, n₂, hn, hbn⟩ := hsa
    obtain ⟨n₃, hn', -⟩ := hsb
    by_cases hA : p = none ∧ q = none <;> by_cases hB : r = none ∧ s = none
    · obtain ⟨rfl, rfl⟩ := hA
      obtain ⟨rfl, rfl⟩ := hB
      rw [mul_assoc, mul_assoc, redGen_tau_mul_e_eq_zero hu ha,
        redGen_tau_mul_e_eq_zero hu' hb', mul_zero, mul_zero]
    · obtain ⟨rfl, rfl⟩ := hA
      rw [mul_assoc, mul_assoc, redGen_tau_mul_e_eq_zero hu ha, redGen_tau_mul_e b u,
        ← mul_assoc, redGen_tau_mul_e_eq_zero hn' ha, zero_mul, mul_zero]
    · obtain ⟨rfl, rfl⟩ := hB
      rw [mul_assoc, mul_assoc, redGen_tau_mul_e_eq_zero hu' hb', redGen_tau_mul_e a u,
        ← mul_assoc, redGen_tau_mul_e_eq_zero hn hbn, zero_mul, mul_zero]
    · refine Realises.congr ((Realises.crossing hn' ha (not_and_or.1 hA)).mul
        (Realises.crossing hu' hb' (not_and_or.1 hB)))
        ((Realises.crossing hn hbn (not_and_or.1 hB)).mul
          (Realises.crossing hu ha (not_and_or.1 hA))) ?_
      rw [KLR.tau_mul_tau _ hab, sub_self]
      exact zero_mem _
  | tau_mul_x a b hb hb' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with h | h
    swap
    · simp [redGen_tau_out (P := P) (lam := lam) h]
    refine redCorner_ext fun u => ?_
    obtain ⟨l₁, l₂, p, q, hu, ha⟩ := u.exists_split₂ h
    by_cases hA : p = none ∧ q = none
    · obtain ⟨rfl, rfl⟩ := hA
      have hc : redGen P lam ν (.x b) * redGen P lam ν (.e u) =
          redGen P lam ν (.e u) * redGen P lam ν (.x b) := by
        refine redCorner_ext fun v => Realises.congr ((Realises.dot b).mul (Realises.idem u))
          ((Realises.idem u).mul (Realises.dot b)) ?_
        rw [KLR.x_mul_e, sub_self]
        exact zero_mem _
      rw [mul_assoc, mul_assoc, hc, ← mul_assoc, redGen_tau_mul_e_eq_zero hu ha, zero_mul,
        mul_zero]
    · refine Realises.congr ((Realises.crossing hu ha (not_and_or.1 hA)).mul (Realises.dot b))
        ((Realises.dot b).mul (Realises.crossing hu ha (not_and_or.1 hA))) ?_
      rw [KLR.tau_mul_x _ hb hb', sub_self]
      exact zero_mem _
  | tau_mul_x_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (redGen P lam ν)), map_zero]
    by_cases hA : p = none ∧ q = none
    · obtain ⟨rfl, rfl⟩ := hA
      rw [sub_mul, mul_assoc, mul_assoc, redGen_x_mul_e_eq_zero hw rfl,
        redGen_tau_mul_e_eq_zero hw rfl]
      simp
    refine realises_ite (z := w.swap l₁.length) ?_ (colourOf_eq_iff _ (not_and_or.1 hA))
      (KLR.tau_mul_x_left (extParams P lam) (Triple.toSeq_pair hw)
        (length_colours 0 l₁).symm)
    exact ((Realises.crossing hw rfl (not_and_or.1 hA)).mul (Realises.dot _)).sub
      ((Realises.dot _).mul (Realises.crossing hw rfl (not_and_or.1 hA)))
  | x_mul_tau_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (redGen P lam ν)), map_zero]
    by_cases hA : p = none ∧ q = none
    · obtain ⟨rfl, rfl⟩ := hA
      have h2 := redGen_x_mul_e_eq_zero (P := P) (lam := lam) (w := w) (l₁ := l₁ ++ [none])
        (l₂ := l₂) (a := l₁.length + 1) (by simp [hw]) (by simp)
      rw [sub_mul, mul_assoc, mul_assoc, h2, redGen_tau_mul_e_eq_zero hw rfl]
      simp
    refine realises_ite (z := w.swap l₁.length) ?_ (colourOf_eq_iff _ (not_and_or.1 hA))
      (KLR.x_mul_tau_left (extParams P lam) (Triple.toSeq_pair hw)
        (length_colours 0 l₁).symm)
    exact ((Realises.dot _).mul (Realises.crossing hw rfl (not_and_or.1 hA))).sub
      ((Realises.crossing hw rfl (not_and_or.1 hA)).mul (Realises.dot _))
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, KLR.map_evalPair]
    refine Realises.congr (realises_tau_sq hw rfl (by simp))
      ((Realises.dot _).evalPair _ (Realises.dot _)) ?_
    rw [KLR.tau_sq (extParams P lam) (Triple.toSeq_pair hw)
      (length_colours 0 l₁).symm]
    exact (sub_self (G := RedAlgebra P lam ν) _).symm ▸ zero_mem _
  | tau_sq_black_red w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    refine Realises.congr (realises_tau_sq hw rfl (by simp)) ((Realises.dot _).pow _) ?_
    rw [KLR.tau_sq (extParams P lam) (Triple.toSeq_pair hw)
      (length_colours 0 l₁).symm]
    have hQ : (extParams P lam).Q (colourOf (redCount l₁) (some i))
        (colourOf (redCount l₁ + redCount [some i]) none) = if lam m i = 0 then 1
          else MvPolynomial.X 0 ^ lam m i + MvPolynomial.X 1 ^ (D.d i * lam m i) := by
      simp [redParameters, colourOf, redCount, redValue_fin hm]
    rw [hQ]
    split_ifs with h0
    · simp [h0]
    · rw [KLR.evalPair_X_pow_add_X_pow, add_mul, add_sub_cancel_left]
      exact x_pow_mul_toSeq_mem_redIdeal (l₁ := l₁ ++ [some i]) (l₂ := l₂) (by simp [hw])
        (by simp) (Nat.mul_ne_zero (D.d_pos i).ne' h0)
  | tau_sq_red_black w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    refine Realises.congr (realises_tau_sq hw rfl (by simp)) ((Realises.dot _).pow _) ?_
    rw [KLR.tau_sq (extParams P lam) (Triple.toSeq_pair hw)
      (length_colours 0 l₁).symm]
    have hQ : (extParams P lam).Q (colourOf (redCount l₁) none)
        (colourOf (redCount l₁ + redCount [none (α := I)]) (some i)) = if lam m i = 0 then 1
          else MvPolynomial.X 0 ^ (D.d i * lam m i) + MvPolynomial.X 1 ^ lam m i := by
      simp [redParameters, colourOf, redValue_fin hm, add_comm]
    rw [hQ]
    split_ifs with h0
    · simp [h0]
    · rw [KLR.evalPair_X_pow_add_X_pow, add_mul, add_sub_cancel_right]
      exact x_pow_mul_toSeq_mem_redIdeal hw rfl (Nat.mul_ne_zero (D.d_pos i).ne' h0)
  | braid_black w l₁ l₂ i j l hw =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, KLR.map_dividedDiff,
      apply_ite (FreeAlgebra.lift k (redGen P lam ν)), map_zero]
    have hb := realises_braid (P := P) (lam := lam) hw rfl (by simp) (by simp) (by simp)
    have e := KLR.braid (extParams P lam) (Triple.toSeq_triple hw)
      (length_colours 0 l₁).symm
    by_cases hil : i = l
    · subst hil
      rw [if_pos rfl]
      rw [if_pos (show colourOf (redCount l₁) (some i) =
        colourOf (redCount l₁ + redCount [some i, some j]) (some i) from rfl)] at e
      refine Realises.congr hb ((Realises.dot _).dividedDiff _ (Realises.dot _)
        (Realises.dot _)) ?_
      rw [e]
      exact (sub_self (G := RedAlgebra P lam ν) _).symm ▸ zero_mem _
    · rw [if_neg hil]
      rw [if_neg (by simp [colourOf, hil])] at e
      refine (Realises.congr hb (Realises.zero (z := w)) ?_).trans (zero_mul _)
      simp [e]
  | braid_red_middle w l₁ l₂ i l m hw hm =>
    simp only [map_mul, map_sub, map_sum, map_pow, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (redGen P lam ν)), map_zero]
    have hb := realises_braid (P := P) (lam := lam) hw rfl (by simp) (by simp) (by simp)
    have e := KLR.braid (extParams P lam) (Triple.toSeq_triple hw)
      (length_colours 0 l₁).symm
    by_cases hil : i = l
    · subst hil
      rw [if_pos rfl]
      rw [if_pos (show colourOf (redCount l₁) (some i) =
        colourOf (redCount l₁ + redCount [some i, none]) (some i) from rfl)] at e
      refine Realises.congr hb
        (Realises.sum _ fun c _ => ((Realises.dot _).pow _).mul ((Realises.dot _).pow _)) ?_
      have hQ : (extParams P lam).Q (colourOf (redCount l₁) (some i))
          (colourOf (redCount l₁ + redCount [some i]) none) = if lam m i = 0 then 1
            else MvPolynomial.X 0 ^ lam m i + MvPolynomial.X 1 ^ (D.d i * lam m i) := by
        simp [redParameters, colourOf, redCount, redValue_fin hm]
      rw [hQ] at e
      rw [e]
      split_ifs with h0
      · simp [h0]
      · simp [KLR.dividedDiff_X_pow_add_X_pow]
    · rw [if_neg hil]
      rw [if_neg (by simp [colourOf, hil])] at e
      refine (Realises.congr hb (Realises.zero (z := w)) ?_).trans (zero_mul _)
      simp [e]
  | braid_red_outer w l₁ l₂ p q r hw hpr =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, map_zero]
    by_cases hrr : (p = none ∧ q = none) ∨ (q = none ∧ r = none) ∨ (p = none ∧ r = none)
    · exact sub_mul _ _ (redGen P lam ν (.e w)) |>.trans
        (by rw [braid_left_eq_zero hw rfl hrr, braid_right_eq_zero hw rfl hrr, sub_zero])
    simp only [not_or, not_and_or] at hrr
    refine (Realises.congr (realises_braid hw rfl hrr.1 hrr.2.1 hrr.2.2) (Realises.zero (z := w))
        ?_).trans
      (zero_mul _)
    have e := KLR.braid (extParams P lam) (Triple.toSeq_triple hw)
      (length_colours 0 l₁).symm
    rw [if_neg] at e
    · simp [e]
    · rcases hpr with rfl | rfl
      · rcases r with _ | i
        · simp at hrr
        · simp [colourOf]
      · rcases p with _ | i
        · simp at hrr
        · simp [colourOf]

variable (P lam ν) in
/-- The map from `T̃^lam` to the corner of triples in the quotient of the KLR algebra of the
extended datum. -/
def redEmbedding : StendhalAlgebra P lam ν →ₐ[k] RedCorner P lam ν :=
  StendhalAlgebra.lift (redGen P lam ν) fun _ _ => redGen_rel

end Canon.Stendhal

end
