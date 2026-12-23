import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.PolynomialRepresentation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Spanning
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Words of crossings in the polynomial representation

A word of crossings acts on polynomials as a combination of the permutations of variables given by
its subwords. Hence an evaluation that kills a polynomial under all proper subwords sees only the
permutation of the whole word, with a non-zero factor.

## Main statements

* `Canon.KLR.eval_wordAction_eq_zero`: evaluations killing all subwords kill the word.
* `Canon.KLR.exists_eval_wordAction_eq`: evaluations killing all proper subwords see the
  permutation of the word.
-/

noncomputable section

namespace Canon.KLR

universe u v

open MvPolynomial DividedDifference

variable {I : Type u} {D : CartanDatum I} {k : Type v}

/-- The permutation of a word in the simple transpositions `(a, a + 1)`, the first letter acting
last. -/
def wordPerm : List ℕ → Equiv.Perm ℕ
  | [] => 1
  | a :: c => Equiv.swap a (a + 1) * wordPerm c

lemma wordPerm_append (c c' : List ℕ) : wordPerm (c ++ c') = wordPerm c * wordPerm c' := by
  induction c with
  | nil => simp [wordPerm]
  | cons a c ih => simp [wordPerm, ih, mul_assoc]

/-- The colours on top of a word of crossings with colours `s` at the bottom. -/
def wordSeq {ν : I →₀ ℕ} : List ℕ → Seq ν → Seq ν
  | [], s => s
  | a :: c, s => (wordSeq c s).swap a

lemma wordSeq_append {ν : I →₀ ℕ} (c c' : List ℕ) (s : Seq ν) :
    wordSeq (c ++ c') s = wordSeq c (wordSeq c' s) := by
  induction c with
  | nil => rfl
  | cons a c ih => simp [wordSeq, ih]

section ring

variable [CommRing k] (P : KLRParameters D k) {ν : I →₀ ℕ}

variable (ν) in
/-- The product of the crossings of a word. -/
def crossingWord (c : List ℕ) : KLRAlgebra P ν := (c.map (tau P ν)).prod

lemma crossingWord_mul_e (c : List ℕ) (s : Seq ν) :
    crossingWord P ν c * e P s = e P (wordSeq c s) * crossingWord P ν c := by
  induction c with
  | nil => simp [crossingWord, wordSeq]
  | cons a c ih =>
    simp only [crossingWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_assoc, ih, ← mul_assoc, tau_mul_e, mul_assoc, wordSeq]

/-- The action of a word of crossings on the polynomials at the colours `s`. -/
def wordAction : List ℕ → Seq ν → MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k
  | [], _ => LinearMap.id
  | a :: c, s => tauEntry P a (wordSeq (a :: c) s).1 ∘ₗ wordAction c s

open scoped Classical in
lemma polynomialRepresentation_crossingWord (c : List ℕ) (s : Seq ν) (f : MvPolynomial ℕ k) :
    polynomialRepresentation P ν (crossingWord P ν c) (Pi.single s f) =
      Pi.single (wordSeq c s) (wordAction P c s f) := by
  induction c with
  | nil => simp [crossingWord, wordSeq, wordAction]
  | cons a c ih =>
    simp only [crossingWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, Module.End.mul_apply, ih]
    funext t
    simp only [polynomialRepresentation, tau, lift_mk]
    show tauEntry P a t.1 ((Pi.single (wordSeq c s) (wordAction P c s f) : PolySpace k ν)
      (t.swap a)) = _
    rcases eq_or_ne t (wordSeq (a :: c) s) with rfl | h
    · simp [wordSeq, wordAction, Seq.swap_swap]
    · have h' : t.swap a ≠ wordSeq c s := fun e => h (by rw [wordSeq, ← e, Seq.swap_swap])
      simp [h, h']

lemma pairEval_eq_rename (Q : MvPolynomial (Fin 2) k) (p q : ℕ) :
    pairEval Q p q = rename ![p, q] Q := by
  rw [pairEval, rename_eq_aeval]
  refine congrArg (fun v => aeval v Q) (funext fun n => ?_)
  fin_cases n <;> simp

/-- An evaluation that kills no non-zero polynomial in two of the first `L` variables. -/
def IsGeneric (L : ℕ) (ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k) : Prop :=
  ∀ p q, p < L → q < L → p ≠ q → ∀ Q : MvPolynomial (Fin 2) k, Q ≠ 0 → ev (pairEval Q p q) ≠ 0

lemma IsGeneric.sub_ne_zero [Nontrivial k] {L : ℕ} {ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k}
    (hev : IsGeneric L ev) {p q : ℕ} (hp : p < L) (hq : q < L) (h : p ≠ q) :
    ev (X p) - ev (X q) ≠ 0 := by
  have h01 : (X 0 - X 1 : MvPolynomial (Fin 2) k) ≠ 0 := _root_.sub_ne_zero.2 fun he =>
    absurd (X_injective he) (by decide)
  simpa [pairEval] using hev p q hp hq h _ h01

lemma IsGeneric.comp_swapVars {L : ℕ} {ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k}
    (hev : IsGeneric L ev) {a : ℕ} (ha : a + 1 < L) :
    IsGeneric L (ev.comp (swapVars a (a + 1))) := by
  intro p q hp hq h Q hQ
  have hlt : ∀ r < L, Equiv.swap a (a + 1) r < L := fun r hr => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [AlgHom.comp_apply, swapVars, rename_pairEval]
  exact hev _ _ (hlt p hp) (hlt q hq) (fun e => h ((Equiv.swap a (a + 1)).injective e)) Q hQ

lemma rename_wordPerm_cons (a : ℕ) (u : List ℕ) (g : MvPolynomial ℕ k) :
    rename (wordPerm (a :: u)) g = swapVars a (a + 1) (rename (wordPerm u) g) := by
  rw [swapVars, rename_rename]
  rfl

end ring

variable [Field k] (P : KLRParameters D k) {ν : I →₀ ℕ}

lemma orientedFactor_ne_zero {i j : I} (h : i ≠ j) : orientedFactor P i j ≠ 0 := by
  classical
  rw [orientedFactor]
  split_ifs
  · intro hQ
    have := P.isUnit_coeff h
    simp [hQ] at this
  · exact one_ne_zero

variable {ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k}

/-- An evaluation that kills a polynomial moved by every subword kills it moved by the word. -/
theorem eval_wordAction_eq_zero :
    ∀ (c : List ℕ) (s : Seq ν) {ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k}
      (g : MvPolynomial ℕ k), IsGeneric (size ν) ev → (∀ a ∈ c, a + 1 < size ν) →
      (∀ u, u.Sublist c → ev (rename (wordPerm u) g) = 0) → ev (wordAction P c s g) = 0
  | [], s, ev, g, _, _, h => by simpa [wordAction, wordPerm] using h [] (List.Sublist.refl _)
  | a :: c, s, ev, g, hev, hc, h => by
    have ha : a + 1 < size ν := hc a (List.mem_cons_self ..)
    have hc' : ∀ b ∈ c, b + 1 < size ν := fun b hb => hc b (List.mem_cons_of_mem _ hb)
    have h1 := eval_wordAction_eq_zero c s g hev hc' fun u hu => h u (hu.cons a)
    have h2 : ev (swapVars a (a + 1) (wordAction P c s g)) = 0 :=
      eval_wordAction_eq_zero c s g (hev.comp_swapVars ha) hc' fun u hu => by
        rw [AlgHom.comp_apply, ← rename_wordPerm_cons]
        exact h _ (hu.cons_cons a)
    obtain ⟨l₁, l₂, i, j, hs, hl⟩ := (wordSeq c s).exists_split₂ ha
    have hw := Seq.swap_val_append hs hl
    have hentry : tauEntry P a (wordSeq (a :: c) s).1 = tauLocal P a i j := by
      subst hl
      simp [tauEntry, wordSeq, hw]
    rw [wordAction, LinearMap.comp_apply, hentry]
    rcases eq_or_ne i j with rfl | hij
    · refine (mul_eq_zero.1 (?_ : (ev (X a) - ev (X (a + 1))) * _ = 0)).resolve_left
        (hev.sub_ne_zero (by omega) ha (by omega))
      have e := congrArg ev (eq_swapVars_add a (a + 1) (wordAction P c s g))
      rw [map_add, map_mul, map_sub, h1, h2, zero_add] at e
      simpa [tauLocal] using e.symm
    · simp [tauLocal, hij, h2]

/-- An evaluation that kills a polynomial moved by every proper subword sees the permutation of
the whole word, up to non-zero factors. -/
theorem exists_eval_wordAction_eq :
    ∀ (c : List ℕ) (s : Seq ν) {ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k},
      IsGeneric (size ν) ev → (∀ a ∈ c, a + 1 < size ν) →
      ∃ F G : MvPolynomial ℕ k, ev F ≠ 0 ∧ ev G ≠ 0 ∧ ∀ g,
        (∀ u, u.Sublist c → u ≠ c → ev (rename (wordPerm u) g) = 0) →
        ev F * ev (wordAction P c s g) = ev G * ev (rename (wordPerm c) g)
  | [], s, ev, _, _ => ⟨1, 1, by simp, by simp, fun g _ => by simp [wordAction, wordPerm]⟩
  | a :: c, s, ev, hev, hc => by
    have ha : a + 1 < size ν := hc a (List.mem_cons_self ..)
    have hc' : ∀ b ∈ c, b + 1 < size ν := fun b hb => hc b (List.mem_cons_of_mem _ hb)
    obtain ⟨F, G, hF, hG, hFG⟩ := exists_eval_wordAction_eq c s (hev.comp_swapVars ha) hc'
    simp only [AlgHom.comp_apply] at hF hG hFG
    have key : ∀ g, (∀ u, u.Sublist (a :: c) → u ≠ a :: c → ev (rename (wordPerm u) g) = 0) →
        ev (swapVars a (a + 1) F) * ev (swapVars a (a + 1) (wordAction P c s g)) =
          ev (swapVars a (a + 1) G) * ev (rename (wordPerm (a :: c)) g) := fun g hg => by
      rw [rename_wordPerm_cons]
      refine hFG g fun u hu hne => ?_
      rw [← rename_wordPerm_cons]
      exact hg _ (hu.cons_cons a) fun e => hne (List.cons.inj e).2
    obtain ⟨l₁, l₂, i, j, hs, hl⟩ := (wordSeq c s).exists_split₂ ha
    have hw := Seq.swap_val_append hs hl
    have hentry : tauEntry P a (wordSeq (a :: c) s).1 = tauLocal P a i j := by
      subst hl
      simp [tauEntry, wordSeq, hw]
    rw [wordAction, hentry]
    rcases eq_or_ne i j with rfl | hij
    · refine ⟨(X (a + 1) - X a) * swapVars a (a + 1) F, swapVars a (a + 1) G, ?_, hG,
        fun g hg => ?_⟩
      · rw [map_mul, map_sub]
        exact mul_ne_zero (hev.sub_ne_zero ha (by omega) (by omega)) hF
      · have h1 : ev (wordAction P c s g) = 0 := eval_wordAction_eq_zero P c s g hev hc'
          fun u hu => hg u (hu.cons a) fun e => by
            have := hu.length_le
            simp [e] at this
        have e := congrArg ev (eq_swapVars_add a (a + 1) (wordAction P c s g))
        rw [map_add, map_mul, map_sub, h1] at e
        simp only [tauLocal, if_true, LinearMap.comp_apply, map_mul, map_sub]
        rw [← key g hg]
        linear_combination ev (swapVars a (a + 1) F) * e
    · refine ⟨swapVars a (a + 1) F,
        pairEval (orientedFactor P i j) (a + 1) a * swapVars a (a + 1) G, hF, ?_, fun g hg => ?_⟩
      · rw [map_mul]
        exact mul_ne_zero (hev _ _ ha (by omega) (by omega) _ (orientedFactor_ne_zero P hij)) hG
      · simp only [tauLocal, if_neg hij, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply, map_mul]
        rw [mul_assoc, ← key g hg]
        ring

end Canon.KLR

end
