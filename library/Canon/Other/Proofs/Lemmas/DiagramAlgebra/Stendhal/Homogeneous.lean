import Canon.Other.Proofs.DiagramAlgebra.KLR.Grading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.PolynomialRepresentation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Relations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The relations of Stendhal diagrams are homogeneous

There is an algebra map from `T̃^lam` to Laurent polynomials over it that multiplies every diagram
by `T` to the power of its degree. So the homogeneous parts form an internal direct sum, in
`T̃^lam` and in `T^lam`.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open AddMonoidAlgebra (single)
open StendhalAlgebra (e x tau)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

/-- The element `∑ w, (g * e P lam w) T ^ d w` attached to a degree function on triples. -/
def weighted (d : Triple ν ℓ → ℤ) (g : StendhalAlgebra P lam ν) : 
    AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ :=
  ∑ w : Triple ν ℓ, single (d w) (g * e P lam w)

variable (P lam ν) in
/-- The values of `Stendhal.degreeMap` on the generators. -/
def degreeGen : Gen ν ℓ → AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ
  | .e w => single 0 (e P lam w)
  | .x a => weighted (fun w => dotDegree D w.1 a) (x P lam ν a)
  | .tau a => weighted (fun w => crossingDegree D lam w.1 a) (tau P lam ν a)

/-- `Y` multiplies the diagrams `r` with bottom `w` and top `z` by `T ^ n`. -/
def Lifts (Y : AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ) (r : StendhalAlgebra P lam ν)
    (n : ℤ) (w z : Triple ν ℓ) : Prop :=
  Y * single 0 (e P lam w) = single n (r * e P lam w) ∧
    e P lam z * (r * e P lam w) = r * e P lam w

namespace Lifts

variable {Y Y' : AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ} {r r' : StendhalAlgebra P lam ν}
  {n n' : ℤ} {u w z z' : Triple ν ℓ}

/-- Lifts compose, and their degrees add. -/
lemma mul (h : Lifts Y r n z u) (h' : Lifts Y' r' n' w z) :
    Lifts (Y * Y') (r * r') (n + n') w u := by
  have hr : r * e P lam z * (r' * e P lam w) = r * r' * e P lam w := by
    rw [mul_assoc, h'.2, ← mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, h'.1, ← h'.2,
      show single n' (e P lam z * (r' * e P lam w)) =
          single 0 (e P lam z) * single n' (r' * e P lam w) by
        rw [AddMonoidAlgebra.single_mul_single, zero_add],
      ← mul_assoc, h.1, AddMonoidAlgebra.single_mul_single, hr]
  · rw [← hr, ← mul_assoc, h.2]

/-- One lifts to one in degree zero. -/
protected lemma one (w : Triple ν ℓ) :
    Lifts (1 : AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ) 1 0 w w :=
  ⟨by rw [one_mul, one_mul], by rw [one_mul, StendhalAlgebra.e_mul_self]⟩

/-- Powers of a lift that keeps the triple. -/
lemma pow (h : Lifts Y r n w w) : ∀ m : ℕ, Lifts (Y ^ m) (r ^ m) (m * n) w w
  | 0 => by simpa using Lifts.one (P := P) (lam := lam) w
  | m + 1 => by
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (h.pow m).mul h

/-- Lifts of one degree add. -/
lemma add (h : Lifts Y r n w z) (h' : Lifts Y' r' n w z) : Lifts (Y + Y') (r + r') n w z :=
  ⟨by rw [add_mul, h.1, h'.1, add_mul, AddMonoidAlgebra.single_add],
    by rw [add_mul, mul_add, h.2, h'.2]⟩

/-- Zero lifts in every degree. -/
protected lemma zero (n : ℤ) (w z : Triple ν ℓ) :
    Lifts (0 : AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ) 0 n w z :=
  ⟨by simp, by simp⟩

/-- Lifts may be scaled. -/
lemma smul (c : k) (h : Lifts Y r n w z) : Lifts (c • Y) (c • r) n w z :=
  ⟨by rw [smul_mul_assoc, h.1, AddMonoidAlgebra.smul_single, smul_mul_assoc],
    by rw [smul_mul_assoc, mul_smul_comm, h.2]⟩

/-- Lifts of one degree may be summed. -/
lemma sum {ι : Type*} (S : Finset ι) (Y : ι → AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ)
    (r : ι → StendhalAlgebra P lam ν) (h : ∀ b ∈ S, Lifts (Y b) (r b) n w z) :
    Lifts (∑ b ∈ S, Y b) (∑ b ∈ S, r b) n w z := by
  classical
  induction S using Finset.induction with
  | empty => simpa using Lifts.zero (P := P) (lam := lam) n w z
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b S)).add (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

/-- Two lifts of one element in the same degree agree on the bottom triple. -/
lemma eq (h : Lifts Y r n w z) (h' : Lifts Y' r' n w z') (hr : r * e P lam w = r' * e P lam w) :
    Y * single 0 (e P lam w) = Y' * single 0 (e P lam w) := by
  rw [h.1, h'.1, hr]

/-- The difference of two lifts in one degree, when it is a given element. -/
lemma sub_eq {Z : AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ} {t : StendhalAlgebra P lam ν}
    (h : Lifts Y r n w z) (h' : Lifts Y' r' n w z')
    (ht : Lifts Z t n w w) (hr : (r - r') * e P lam w = t * e P lam w) :
    (Y - Y') * single 0 (e P lam w) = Z * single 0 (e P lam w) := by
  rw [sub_mul, h.1, h'.1, ht.1, ← AddMonoidAlgebra.single_sub, ← sub_mul, hr]

/-- A lift of an element that vanishes on the bottom triple vanishes there. -/
lemma eq_zero (h : Lifts Y r n w z) (hr : r * e P lam w = 0) : Y * single 0 (e P lam w) = 0 := by
  rw [h.1, hr, AddMonoidAlgebra.single_zero]

/-- A weighted generator lifts it. -/
lemma of_weighted (d : Triple ν ℓ → ℤ) (g : StendhalAlgebra P lam ν)
    (h : e P lam z * (g * e P lam w) = g * e P lam w) :
    Lifts (weighted d g) g (d w) w z := by
  refine ⟨?_, h⟩
  rw [weighted, Finset.sum_mul, Finset.sum_eq_single w]
  · rw [AddMonoidAlgebra.single_mul_single, mul_assoc, StendhalAlgebra.e_mul_self, add_zero]
  · intro u _ huw
    simp [AddMonoidAlgebra.single_mul_single, mul_assoc, StendhalAlgebra.e_mul_of_ne P lam huw]
  · simp

/-- A dot has its degree. -/
lemma dot (a : ℕ) (w : Triple ν ℓ) :
    Lifts (degreeGen P lam ν (Gen.x a)) (x P lam ν a) (dotDegree D w.1 a) w w :=
  of_weighted _ _ (by
    rw [← mul_assoc, ← StendhalAlgebra.x_mul_e, mul_assoc, StendhalAlgebra.e_mul_self])

/-- A crossing has its degree. -/
lemma crossing (a : ℕ) (w : Triple ν ℓ) :
    Lifts (degreeGen P lam ν (Gen.tau a)) (tau P lam ν a) (crossingDegree D lam w.1 a) w
      (w.swap a) :=
  of_weighted _ _ (by
    rw [← mul_assoc, ← StendhalAlgebra.tau_mul_e, mul_assoc, StendhalAlgebra.e_mul_self])

/-- Vertical strands have degree zero. -/
lemma idem (u w : Triple ν ℓ) : Lifts (degreeGen P lam ν (Gen.e u)) (e P lam u) 0 w w := by
  refine ⟨by rw [degreeGen.eq_1, AddMonoidAlgebra.single_mul_single, add_zero], ?_⟩
  rcases eq_or_ne u w with rfl | h
  · simp [StendhalAlgebra.e_mul_self]
  · simp [StendhalAlgebra.e_mul_of_ne P lam h]

/-- A weighted homogeneous polynomial in two dots has its weight as degree. -/
lemma evalPair (p : MvPolynomial (Fin 2) k) (a b : ℕ) {N : ℤ}
    (hN : ∀ m ∈ p.support, (m 0 : ℤ) * dotDegree D w.1 a + m 1 * dotDegree D w.1 b = N) :
    Lifts (KLR.evalPair p (degreeGen P lam ν (Gen.x a)) (degreeGen P lam ν (Gen.x b)))
      (KLR.evalPair p (x P lam ν a) (x P lam ν b)) N w w := by
  refine Lifts.sum _ _ _ fun m hm => Lifts.smul _ ?_
  rw [← hN m hm]
  exact ((dot a w).pow _).mul ((dot b w).pow _)

/-- The divided difference of a weighted homogeneous polynomial has one dot less. -/
lemma dividedDiff (p : MvPolynomial (Fin 2) k) (a b c : ℕ) {N : ℤ}
    (hac : dotDegree D w.1 c = dotDegree D w.1 a)
    (hN : ∀ m ∈ p.support,
      ((m 0 : ℤ) - 1) * dotDegree D w.1 a + m 1 * dotDegree D w.1 b = N) :
    Lifts (KLR.dividedDiff p (degreeGen P lam ν (Gen.x a)) (degreeGen P lam ν (Gen.x b))
        (degreeGen P lam ν (Gen.x c)))
      (KLR.dividedDiff p (x P lam ν a) (x P lam ν b) (x P lam ν c)) N w w := by
  refine Lifts.sum _ _ _ fun m hm => Lifts.smul _ ?_
  rw [← hN m hm]
  refine Lifts.mul (z := w) (Lifts.sum _ _ _ fun l hl => ?_) ((dot b w).pow _)
  have h := ((dot (P := P) (lam := lam) a w).pow l).mul ((dot c w).pow (m 0 - 1 - l))
  rw [Finset.mem_range] at hl
  convert h using 1
  rw [hac, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

end Lifts

/-- Two elements agree when they do so on every bottom triple. -/
lemma ext_right {Y Z : AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ}
    (h : ∀ w : Triple ν ℓ, Y * single 0 (e P lam w) = Z * single 0 (e P lam w)) : Y = Z := by
  have h1 : ∑ w : Triple ν ℓ, single (0 : ℤ) (e P lam w) =
      (1 : AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ) := by
    rw [AddMonoidAlgebra.one_def, ← StendhalAlgebra.sum_e P lam]
    exact (map_sum (AddMonoidAlgebra.singleAddHom (0 : ℤ)) _ _).symm
  rw [← mul_one Y, ← mul_one Z, ← h1, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => h w

/-- The number of red strands does not depend on their order. -/
lemma redCount_perm {l l' : List (Option I)} (h : l.Perm l') : redCount l = redCount l' := by
  induction h with
  | nil => rfl
  | cons p _ ih => cases p <;> simp [redCount, ih]
  | swap p q l => cases p <;> cases q <;> simp [redCount]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- An exchange of neighbours only permutes an initial segment that does not end
between them. -/
lemma take_swapAt_perm (l : List (Option I)) {a b : ℕ} (h : b ≠ a + 1) :
    ((KLR.swapAt l a).take b).Perm (l.take b) := by
  induction l generalizing a b with
  | nil => cases a <;> simp [KLR.swapAt]
  | cons i l ih =>
    cases a with
    | zero =>
      cases l with
      | nil => simp [KLR.swapAt]
      | cons j l =>
        rcases b with _ | _ | b
        · simp
        · omega
        · simpa [KLR.swapAt] using List.Perm.swap i j (l.take b)
    | succ a =>
      cases b with
      | zero => simp
      | succ b => simpa [KLR.swapAt] using (ih (by omega : b ≠ a + 1)).cons i

/-- An exchange of neighbours keeps the degree of a dot elsewhere. -/
lemma dotDegree_swap (w : Triple ν ℓ) {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) :
    dotDegree D (w.swap a).1 b = dotDegree D w.1 b := by
  rw [dotDegree, dotDegree, Triple.swap, KLR.swapAt_getElem? _ h h']

/-- An exchange of neighbours keeps the degree of a distant crossing. -/
lemma crossingDegree_swap (w : Triple ν ℓ) {a b : ℕ} (h : a + 1 < b ∨ b + 1 < a) :
    crossingDegree D lam (w.swap a).1 b = crossingDegree D lam w.1 b := by
  rw [crossingDegree, crossingDegree, Triple.swap,
    KLR.swapAt_getElem? _ (by omega) (by omega), KLR.swapAt_getElem? _ (by omega) (by omega),
    redCount_perm (take_swapAt_perm w.1 (a := a) (b := b) (by omega))]

variable (P lam ν) in
open scoped Classical in
/-- The generators' lifts satisfy the relations. -/
lemma degreeGen_rel {p q : FreeAlgebra k (Gen ν ℓ)} (h : Rel P lam ν p q) :
    FreeAlgebra.lift k (degreeGen P lam ν) p = FreeAlgebra.lift k (degreeGen P lam ν) q := by
  have hsc {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I}
      (hw : w.1 = l₁ ++ p :: q :: l₂) : (w.swap l₁.length).1 = l₁ ++ q :: p :: l₂ :=
    Triple.swap_val_append hw rfl
  cases h with
  | e_mul_e w z =>
    rw [map_mul, apply_ite (FreeAlgebra.lift k (degreeGen P lam ν))]
    simp [degreeGen, AddMonoidAlgebra.single_mul_single, StendhalAlgebra.e_mul_e]
    split_ifs <;> simp
  | sum_e =>
    refine ext_right fun z => ?_
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply]
    exact (Lifts.sum _ _ _ fun u _ => Lifts.idem u z).eq (Lifts.one z)
      (by rw [StendhalAlgebra.sum_e])
  | x_out a h =>
    simp [degreeGen, StendhalAlgebra.x_out P lam h, weighted]
  | tau_out a h =>
    simp [degreeGen, StendhalAlgebra.tau_out P lam h, weighted]
  | x_mul_e a w =>
    refine ext_right fun z => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    have h := (Lifts.idem (P := P) (lam := lam) w z).mul (Lifts.dot a z)
    have h' := (Lifts.dot (P := P) (lam := lam) a z).mul (Lifts.idem w z)
    rw [zero_add] at h
    rw [add_zero] at h'
    exact h'.eq h (by rw [StendhalAlgebra.x_mul_e])
  | tau_mul_e a w =>
    refine ext_right fun z => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    have h := (Lifts.idem (P := P) (lam := lam) (w.swap a) (z.swap a)).mul (Lifts.crossing a z)
    have h' := (Lifts.crossing (P := P) (lam := lam) a z).mul (Lifts.idem w z)
    rw [zero_add] at h
    rw [add_zero] at h'
    exact h'.eq h (by rw [StendhalAlgebra.tau_mul_e])
  | x_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    exact (Lifts.dot _ w).eq_zero (StendhalAlgebra.x_red P lam hw rfl)
  | tau_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    exact (Lifts.crossing _ w).eq_zero (StendhalAlgebra.tau_red P lam hw rfl)
  | x_mul_x a b =>
    refine ext_right fun z => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    have h := (Lifts.dot (P := P) (lam := lam) b z).mul (Lifts.dot a z)
    rw [add_comm] at h
    exact ((Lifts.dot a z).mul (Lifts.dot b z)).eq h (by rw [StendhalAlgebra.x_mul_x])
  | tau_mul_tau a b h =>
    refine ext_right fun z => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    have h₁ := (Lifts.crossing (P := P) (lam := lam) a (z.swap b)).mul (Lifts.crossing b z)
    have h₂ := (Lifts.crossing (P := P) (lam := lam) b (z.swap a)).mul (Lifts.crossing a z)
    rw [crossingDegree_swap z (Or.inr h)] at h₁
    rw [crossingDegree_swap z (Or.inl h), add_comm] at h₂
    exact h₁.eq h₂ (by rw [StendhalAlgebra.tau_mul_tau P lam h])
  | tau_mul_x a b h h' =>
    refine ext_right fun z => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    have h₁ := (Lifts.crossing (P := P) (lam := lam) a z).mul (Lifts.dot b z)
    have h₂ := (Lifts.dot (P := P) (lam := lam) b (z.swap a)).mul (Lifts.crossing a z)
    rw [dotDegree_swap z h h', add_comm] at h₂
    exact h₁.eq h₂ (by rw [StendhalAlgebra.tau_mul_x P lam h h'])
  | tau_mul_x_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero]
    have h₁ := (Lifts.crossing (P := P) (lam := lam) l₁.length w).mul (Lifts.dot l₁.length w)
    have h₂ := (Lifts.dot (P := P) (lam := lam) (l₁.length + 1) (w.swap l₁.length)).mul
      (Lifts.crossing l₁.length w)
    rw [show dotDegree D (w.swap l₁.length).1 (l₁.length + 1) = dotDegree D w.1 l₁.length by
      simp [dotDegree, hsc hw, hw], add_comm (dotDegree D w.1 l₁.length)] at h₂
    have hr := StendhalAlgebra.tau_mul_x_left P lam hw rfl
    rw [degreeGen.eq_1]
    split_ifs at hr ⊢ with hpq
    · obtain ⟨rfl, hp⟩ := hpq
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hp
      have h0 : crossingDegree D lam w.1 l₁.length + dotDegree D w.1 l₁.length = 0 := by
        simp [crossingDegree, dotDegree, hw]
      rw [h0] at h₁ h₂
      rw [h₁.sub_eq h₂ (Lifts.one w) (by rw [hr, one_mul]), one_mul]
    · rw [h₁.sub_eq h₂ (Lifts.zero _ w w) (by rw [hr, zero_mul]), zero_mul]
  | x_mul_tau_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero]
    have h₁ := (Lifts.dot (P := P) (lam := lam) l₁.length (w.swap l₁.length)).mul
      (Lifts.crossing l₁.length w)
    have h₂ := (Lifts.crossing (P := P) (lam := lam) l₁.length w).mul
      (Lifts.dot (l₁.length + 1) w)
    rw [show dotDegree D (w.swap l₁.length).1 l₁.length = dotDegree D w.1 (l₁.length + 1) by
      simp [dotDegree, hsc hw, hw], add_comm (dotDegree D w.1 (l₁.length + 1))] at h₁
    have hr := StendhalAlgebra.x_mul_tau_left P lam hw rfl
    rw [degreeGen.eq_1]
    split_ifs at hr ⊢ with hpq
    · obtain ⟨rfl, hp⟩ := hpq
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hp
      have h0 : crossingDegree D lam w.1 l₁.length + dotDegree D w.1 (l₁.length + 1) = 0 := by
        simp [crossingDegree, dotDegree, hw]
      rw [h0] at h₁ h₂
      rw [h₁.sub_eq h₂ (Lifts.one w) (by rw [hr, one_mul]), one_mul]
    · rw [h₁.sub_eq h₂ (Lifts.zero _ w w) (by rw [hr, zero_mul]), zero_mul]
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply]
    have h₁ := (Lifts.crossing (P := P) (lam := lam) l₁.length (w.swap l₁.length)).mul
      (Lifts.crossing l₁.length w)
    rw [show crossingDegree D lam (w.swap l₁.length).1 l₁.length +
        crossingDegree D lam w.1 l₁.length = -2 * D.dot i j by
      simp [crossingDegree, hsc hw, hw, D.dot_comm j i]; ring] at h₁
    refine h₁.eq (Lifts.evalPair (w := w) _ _ _ fun m hm => ?_)
      (StendhalAlgebra.tau_sq_black P lam hw rfl)
    simpa [dotDegree, hw] using KLR.weight_of_mem_support hm
  | tau_sq_black_red w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    have h₁ := (Lifts.crossing (P := P) (lam := lam) l₁.length (w.swap l₁.length)).mul
      (Lifts.crossing l₁.length w)
    rw [show crossingDegree D lam (w.swap l₁.length).1 l₁.length +
        crossingDegree D lam w.1 l₁.length = lam m i * dotDegree D w.1 l₁.length by
      simp [crossingDegree, dotDegree, hsc hw, hw, redValue_fin hm]; ring] at h₁
    exact h₁.eq ((Lifts.dot _ w).pow _) (StendhalAlgebra.tau_sq_black_red P lam hw hm rfl)
  | tau_sq_red_black w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    have h₁ := (Lifts.crossing (P := P) (lam := lam) l₁.length (w.swap l₁.length)).mul
      (Lifts.crossing l₁.length w)
    rw [show crossingDegree D lam (w.swap l₁.length).1 l₁.length +
        crossingDegree D lam w.1 l₁.length = lam m i * dotDegree D w.1 (l₁.length + 1) by
      simp [crossingDegree, dotDegree, hsc hw, hw, redValue_fin hm]; ring] at h₁
    exact h₁.eq ((Lifts.dot _ w).pow _) (StendhalAlgebra.tau_sq_red_black P lam hw hm rfl)
  | braid_black w l₁ l₂ i j l hw =>
    have hw₁ := hsc (l₂ := some l :: l₂) hw
    have hw₂ := Triple.swap_val_append (l₁ := l₁ ++ [some i]) (a := l₁.length + 1)
      (by simp [hw] : w.1 = (l₁ ++ [some i]) ++ some j :: some l :: l₂) (by simp)
    have hw₁₂ := Triple.swap_val_append (l₁ := l₁ ++ [some j]) (a := l₁.length + 1)
      (by simp [hw₁] : (w.swap l₁.length).1 = (l₁ ++ [some j]) ++ some i :: some l :: l₂)
      (by simp)
    have hw₂₁ := hsc (l₂ := some j :: l₂)
      (by simp [hw₂] : (w.swap (l₁.length + 1)).1 = l₁ ++ some i :: some l :: some j :: l₂)
    have hr := StendhalAlgebra.braid_black P lam hw rfl
    simp only [map_mul, map_sub, KLR.map_dividedDiff, FreeAlgebra.lift_ι_apply, apply_ite,
      map_zero]
    have h₁ := ((Lifts.crossing (P := P) (lam := lam) l₁.length
      ((w.swap l₁.length).swap (l₁.length + 1))).mul
        (Lifts.crossing (l₁.length + 1) (w.swap l₁.length))).mul (Lifts.crossing l₁.length w)
    have h₂ := ((Lifts.crossing (P := P) (lam := lam) (l₁.length + 1)
      ((w.swap (l₁.length + 1)).swap l₁.length)).mul
        (Lifts.crossing l₁.length (w.swap (l₁.length + 1)))).mul
          (Lifts.crossing (l₁.length + 1) w)
    simp [crossingDegree, hw₁, hw₂, hw₁₂, hw₂₁, hw, Nat.add_assoc] at h₁ h₂
    rw [show -D.dot j l + -D.dot i l + -D.dot i j = -D.dot i j + -D.dot i l + -D.dot j l by
      ring] at h₁
    rw [degreeGen.eq_1]
    split_ifs at hr ⊢ with hil
    · subst hil
      refine h₁.sub_eq h₂ (Lifts.dividedDiff (w := w) _ _ _ _ ?_ fun m hm => ?_) hr
      · simp [dotDegree, hw, -CartanDatum.dot_self]
      · have := KLR.weight_of_mem_support hm
        simp [dotDegree, hw, -CartanDatum.dot_self]
        rw [D.dot_comm j i]
        linarith
    · rw [h₁.sub_eq h₂ (Lifts.zero _ w w) (by rw [hr, zero_mul]), zero_mul]
  | braid_red_middle w l₁ l₂ i l m hw hm =>
    have hw₁ := hsc (l₂ := some l :: l₂) hw
    have hw₂ := Triple.swap_val_append (l₁ := l₁ ++ [some i]) (a := l₁.length + 1)
      (by simp [hw] : w.1 = (l₁ ++ [some i]) ++ none :: some l :: l₂) (by simp)
    have hw₁₂ := Triple.swap_val_append (l₁ := l₁ ++ [none]) (a := l₁.length + 1)
      (by simp [hw₁] : (w.swap l₁.length).1 = (l₁ ++ [none]) ++ some i :: some l :: l₂)
      (by simp)
    have hw₂₁ := hsc (l₂ := none :: l₂)
      (by simp [hw₂] : (w.swap (l₁.length + 1)).1 = l₁ ++ some i :: some l :: none :: l₂)
    have hr := StendhalAlgebra.braid_red_middle P lam hw hm rfl
    simp only [map_mul, map_sub, map_sum, map_pow, FreeAlgebra.lift_ι_apply, apply_ite,
      map_zero]
    have h₁ := ((Lifts.crossing (P := P) (lam := lam) l₁.length
      ((w.swap l₁.length).swap (l₁.length + 1))).mul
        (Lifts.crossing (l₁.length + 1) (w.swap l₁.length))).mul (Lifts.crossing l₁.length w)
    have h₂ := ((Lifts.crossing (P := P) (lam := lam) (l₁.length + 1)
      ((w.swap (l₁.length + 1)).swap l₁.length)).mul
        (Lifts.crossing l₁.length (w.swap (l₁.length + 1)))).mul
          (Lifts.crossing (l₁.length + 1) w)
    simp [crossingDegree, hw₁, hw₂, hw₁₂, hw₂₁, hw, Nat.add_assoc, redValue_fin hm,
      List.take_append, List.take_of_length_le] at h₁ h₂
    rw [degreeGen.eq_1]
    split_ifs at hr ⊢ with hil
    · subst hil
      refine (h₁.sub_eq h₂ (Lifts.sum _ _ _ fun c hc => ?_) hr)
      have h := ((Lifts.dot (P := P) (lam := lam) l₁.length w).pow c).mul
        ((Lifts.dot (l₁.length + 2) w).pow (lam m i - 1 - c))
      rw [Finset.mem_range] at hc
      convert h using 1
      simp [dotDegree, hw]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    · have h : crossingDegree D lam w.1 0 = crossingDegree D lam w.1 0 := rfl
      rw [h₁.sub_eq (by convert h₂ using 1 ; ring) (Lifts.zero _ w w) (by rw [hr, zero_mul]),
        zero_mul]
  | braid_red_outer w l₁ l₂ p q r hw h =>
    have hw₁ := hsc (l₂ := r :: l₂) hw
    have hw₂ := Triple.swap_val_append (l₁ := l₁ ++ [p]) (a := l₁.length + 1)
      (by simp [hw] : w.1 = (l₁ ++ [p]) ++ q :: r :: l₂) (by simp)
    have hw₁₂ := Triple.swap_val_append (l₁ := l₁ ++ [q]) (a := l₁.length + 1)
      (by simp [hw₁] : (w.swap l₁.length).1 = (l₁ ++ [q]) ++ p :: r :: l₂) (by simp)
    have hw₂₁ := hsc (l₂ := q :: l₂)
      (by simp [hw₂] : (w.swap (l₁.length + 1)).1 = l₁ ++ p :: r :: q :: l₂)
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply]
    rw [degreeGen.eq_1]
    have hr := StendhalAlgebra.braid_red_outer P lam hw h rfl
    have h₁ := ((Lifts.crossing (P := P) (lam := lam) l₁.length
      ((w.swap l₁.length).swap (l₁.length + 1))).mul
        (Lifts.crossing (l₁.length + 1) (w.swap l₁.length))).mul (Lifts.crossing l₁.length w)
    have h₂ := ((Lifts.crossing (P := P) (lam := lam) (l₁.length + 1)
      ((w.swap (l₁.length + 1)).swap l₁.length)).mul
        (Lifts.crossing l₁.length (w.swap (l₁.length + 1)))).mul
          (Lifts.crossing (l₁.length + 1) w)
    by_cases hpr : p = none ∧ r = none
    · obtain ⟨rfl, rfl⟩ := hpr
      have hA : tau P lam ν (l₁.length + 1) * (tau P lam ν l₁.length * e P lam w) = 0 := by
        rw [← StendhalAlgebra.e_mul_self P lam w, ← mul_assoc (tau P lam ν l₁.length),
          StendhalAlgebra.tau_mul_e, mul_assoc, ← mul_assoc (tau P lam ν (l₁.length + 1)),
          StendhalAlgebra.tau_red P lam (a := l₁.length + 1)
            (by simp [hw₁] : (w.swap l₁.length).1 = (l₁ ++ [q]) ++ none :: none :: l₂)
            (by simp),
          zero_mul]
      have hB : tau P lam ν l₁.length * (tau P lam ν (l₁.length + 1) * e P lam w) = 0 := by
        rw [← StendhalAlgebra.e_mul_self P lam w, ← mul_assoc (tau P lam ν (l₁.length + 1)),
          StendhalAlgebra.tau_mul_e, mul_assoc, ← mul_assoc (tau P lam ν l₁.length),
          StendhalAlgebra.tau_red P lam (a := l₁.length)
            (by simp [hw₂] : (w.swap (l₁.length + 1)).1 = l₁ ++ none :: none :: q :: l₂)
            rfl,
          zero_mul]
      rw [sub_mul, h₁.eq_zero (by rw [mul_assoc, mul_assoc, hA, mul_zero]),
        h₂.eq_zero (by rw [mul_assoc, mul_assoc, hB, mul_zero]), sub_zero]
    · rcases p with _ | i <;> rcases q with _ | j <;> rcases r with _ | l <;>
        simp at h hpr <;>
        simp [crossingDegree, hw₁, hw₂, hw₁₂, hw₂₁, hw, Nat.add_assoc, List.take_append,
          List.take_of_length_le] at h₁ h₂ <;>
        rw [h₁.sub_eq (by convert h₂ using 1 <;> ring) (Lifts.zero _ w w)
          (by rw [hr, zero_mul]), zero_mul]

variable (P lam ν) in
/-- The algebra map to Laurent polynomials over `T̃^lam` that multiplies every diagram by `T` to
the power of its degree. -/
def degreeMap : StendhalAlgebra P lam ν →ₐ[k]
    AddMonoidAlgebra (StendhalAlgebra P lam ν) ℤ :=
  StendhalAlgebra.lift (degreeGen P lam ν) fun _ _ => degreeGen_rel P lam ν

/-- The degree map multiplies an element of `StendhalAlgebra.degreePiece` by the power of `T`. -/
lemma degreeMap_of_mem {n : ℤ} {r : StendhalAlgebra P lam ν}
    (h : r ∈ StendhalAlgebra.degreePiece P lam ν n) :
    degreeMap P lam ν r = single n r := by
  have key {s : StendhalAlgebra P lam ν} {m : ℤ} (hs : HasDegree ν P lam s m) :
      degreeMap P lam ν s = single m s := by
    induction hs with
    | e w => exact StendhalAlgebra.lift_mk _ _ _
    | x a w =>
      rw [map_mul]
      exact (Eq.trans (by rw [degreeMap, StendhalAlgebra.x, StendhalAlgebra.e,
        StendhalAlgebra.lift_mk, StendhalAlgebra.lift_mk]; rfl) (Lifts.dot a w).1)
    | tau a w =>
      rw [map_mul]
      exact (Eq.trans (by rw [degreeMap, StendhalAlgebra.tau, StendhalAlgebra.e,
        StendhalAlgebra.lift_mk, StendhalAlgebra.lift_mk]; rfl) (Lifts.crossing a w).1)
    | mul _ _ h₁ h₂ => rw [map_mul, h₁, h₂, AddMonoidAlgebra.single_mul_single]
  refine Submodule.span_induction (p := fun s _ => degreeMap P lam ν s = single n s)
    (fun s hs => key hs) (by simp) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, AddMonoidAlgebra.single_add]) (fun c a _ ha => by
      rw [map_smul, ha, AddMonoidAlgebra.smul_single]) h

variable (P lam ν)

/-- The homogeneous parts span `T̃^lam`. -/
lemma iSup_degreePiece : ⨆ n, StendhalAlgebra.degreePiece P lam ν n = ⊤ := by
  rw [eq_top_iff]
  intro r _
  induction r using StendhalAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0
      (SetLike.GradedOne.one_mem (A := StendhalAlgebra.degreePiece P lam ν)))
  | e w => exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (HasDegree.e w))
  | x a =>
    rw [← mul_one (x P lam ν a), ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
    exact sum_mem fun w _ =>
      Submodule.mem_iSup_of_mem _ (Submodule.subset_span (HasDegree.x a w))
  | tau a =>
    rw [← mul_one (tau P lam ν a), ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
    exact sum_mem fun w _ =>
      Submodule.mem_iSup_of_mem _ (Submodule.subset_span (HasDegree.tau a w))
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | mul a b ha hb =>
    refine Submodule.iSup_induction _
      (motive := (· * b ∈ ⨆ n, StendhalAlgebra.degreePiece P lam ν n)) (ha trivial)
      (fun i a' ha' => ?_) (by simp) (fun y z hy hz => by simpa [add_mul] using add_mem hy hz)
    refine Submodule.iSup_induction _
      (motive := (a' * · ∈ ⨆ n, StendhalAlgebra.degreePiece P lam ν n)) (hb trivial)
      (fun j b' hb' => Submodule.mem_iSup_of_mem _ (SetLike.GradedMul.mul_mem ha' hb'))
      (by simp) fun y z hy hz => by simpa [mul_add] using add_mem hy hz

/-- `T̃^lam` is the internal direct sum of its homogeneous parts. -/
theorem isInternal_degreePiece :
    DirectSum.IsInternal (StendhalAlgebra.degreePiece P lam ν) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun n => ?_, iSup_degreePiece P lam ν⟩
  rw [Submodule.disjoint_def]
  intro r hr hr'
  let c : (StendhalAlgebra P lam ν) →ₗ[k] (StendhalAlgebra P lam ν) :=
    { toFun := fun y => (degreeMap P lam ν y).coeff n
      map_add' := fun y z => by simp
      map_smul' := fun a y => by simp }
  have hc : r = c r := by
    show r = (degreeMap P lam ν r).coeff n
    rw [degreeMap_of_mem hr]
    simp
  have : (⨆ j, ⨆ (_ : j ≠ n), StendhalAlgebra.degreePiece P lam ν j) ≤
      LinearMap.ker c := by
    refine iSup₂_le fun j hj y hy => ?_
    show (degreeMap P lam ν y).coeff n = 0
    rw [degreeMap_of_mem hy]
    simp [hj.symm]
  rw [hc]
  exact LinearMap.mem_ker.1 (this hr')

/-- The degree map of `T^lam`. -/
def quotientDegreeMap : TensorProductAlgebra P lam ν →ₐ[k]
    AddMonoidAlgebra (TensorProductAlgebra P lam ν) ℤ :=
  TensorProductAlgebra.descend
    ((AddMonoidAlgebra.mapAlgHom ℤ (TensorProductAlgebra.ofStendhal P lam ν)).comp
      (degreeMap P lam ν)) fun w hw => by
    rw [AlgHom.comp_apply,
      degreeMap_of_mem (Submodule.subset_span (HasDegree.e w))]
    simp only [AddMonoidAlgebra.mapAlgHom_single]
    rw [show TensorProductAlgebra.ofStendhal P lam ν (e P lam w) = 0 from
      TensorProductAlgebra.e_eq_zero_of_isViolated P lam hw, AddMonoidAlgebra.single_zero]

/-- `T^lam` is the internal direct sum of its homogeneous parts. -/
theorem isInternal_quotient_degreePiece :
    DirectSum.IsInternal (TensorProductAlgebra.degreePiece P lam ν) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun n => ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro r hr hr'
    let c : TensorProductAlgebra P lam ν →ₗ[k] TensorProductAlgebra P lam ν :=
      { toFun := fun y => (quotientDegreeMap P lam ν y).coeff n
        map_add' := fun y z => by simp
        map_smul' := fun a y => by simp }
    have hq {m : ℤ} {y : TensorProductAlgebra P lam ν}
        (hy : y ∈ TensorProductAlgebra.degreePiece P lam ν m) :
        quotientDegreeMap P lam ν y = single m y := by
      obtain ⟨y, hy, rfl⟩ := hy
      simp [quotientDegreeMap, degreeMap_of_mem hy]
    have hc : r = c r := by
      show r = (quotientDegreeMap P lam ν r).coeff n
      rw [hq hr]
      simp
    have : (⨆ j, ⨆ (_ : j ≠ n), TensorProductAlgebra.degreePiece P lam ν j) ≤
        LinearMap.ker c := by
      refine iSup₂_le fun j hj y hy => ?_
      show (quotientDegreeMap P lam ν y).coeff n = 0
      rw [hq hy]
      simp [hj.symm]
    rw [hc]
    exact LinearMap.mem_ker.1 (this hr')
  · show ⨆ n, (StendhalAlgebra.degreePiece P lam ν n).map _ = ⊤
    rw [← Submodule.map_iSup, iSup_degreePiece, Submodule.map_top, LinearMap.range_eq_top]
    exact TensorProductAlgebra.ofStendhal_surjective P lam

end Canon.Stendhal

end
