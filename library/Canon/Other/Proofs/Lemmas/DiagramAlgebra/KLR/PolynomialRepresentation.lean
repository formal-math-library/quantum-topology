import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection
import Canon.Other.Proofs.Lemmas.Algebra.DividedDifference
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.SetTheory.Ordinal.Basic

/-!
# The polynomial representation of a KLR algebra

`R(ν)` acts on a sum of copies of a polynomial ring, one for each colour sequence: dots multiply by
variables, and a crossing of equal colours acts by a divided difference, one of different colours by
the interchange of two variables times a factor. For a well-ordering of the colours the factor is
`Q i j` or `1`.
-/

noncomputable section

namespace Canon.KLR

universe u v

open MvPolynomial DividedDifference

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

lemma evalPair_eq_aeval {A : Type*} [CommRing A] [Algebra k A] (p : MvPolynomial (Fin 2) k)
    (a b : A) : evalPair p a b = aeval ![a, b] p := by
  rw [evalPair, aeval_def, eval₂_eq']
  simp [Algebra.smul_def, Fin.prod_univ_two]

/-- The factor of a crossing of a strand of colour `i` with one of colour `j`. -/
def orientedFactor (i j : I) : MvPolynomial (Fin 2) k :=
  open scoped Classical in if WellOrderingRel i j then P.Q i j else 1

/-- A swap beyond the end does nothing. -/
lemma swapAt_of_length_le {α : Type*} : ∀ {l : List α} {a : ℕ}, l.length ≤ a + 1 →
    swapAt l a = l
  | [], a, _ => by cases a <;> rfl
  | [i], 0, _ => rfl
  | i :: j :: l, 0, h => by simp at h
  | i :: l, a + 1, h => by simp [swapAt, swapAt_of_length_le (l := l) (by simpa using h)]

lemma swapAt_getElem?_comm (l : List I) {a b : ℕ} (h : a + 1 < b) (hb : a ≠ b) (n : ℕ) :
    (swapAt (swapAt l b) a)[n]? = (swapAt (swapAt l a) b)[n]? := by
  induction l generalizing a b n with
  | nil => cases a <;> cases b <;> rfl
  | cons i l ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    cases a with
    | zero =>
      cases l with
      | nil => rfl
      | cons j l =>
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp [swapAt]
    | succ a =>
      cases n with
      | zero => simp [swapAt]
      | succ n => simpa [swapAt] using ih (by omega : a + 1 < b) (by omega) n

/-- The value of a polynomial in two variables at two of the variables. -/
def pairEval (p : MvPolynomial (Fin 2) k) (a b : ℕ) : MvPolynomial ℕ k := aeval ![X a, X b] p

lemma rename_pairEval (e : ℕ → ℕ) (p : MvPolynomial (Fin 2) k) (a b : ℕ) :
    rename e (pairEval p a b) = pairEval p (e a) (e b) := by
  rw [pairEval, pairEval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext n
  fin_cases n <;> simp

lemma pairEval_orientedFactor_mul {i j : I} (h : i ≠ j) (a b : ℕ) :
    pairEval (orientedFactor P i j) a b * pairEval (orientedFactor P j i) b a =
      pairEval (P.Q i j) a b := by
  classical
  have hs : pairEval (P.Q j i) b a = pairEval (P.Q i j) a b := by
    rw [pairEval, pairEval, ← P.Q_swap i j, aeval_rename]
    congr 2
    funext n
    fin_cases n <;> simp
  rcases trichotomous_of WellOrderingRel i j with hij | hij | hij
  · have hji : ¬ WellOrderingRel j i := fun hji => asymm_of WellOrderingRel hij hji
    simp [orientedFactor, hij, hji, pairEval]
  · exact absurd hij h
  · have hji : ¬ WellOrderingRel i j := fun hji => asymm_of WellOrderingRel hij hji
    simp only [orientedFactor, hij, hji, if_false, if_true]
    simp [pairEval] at hs ⊢
    exact hs

open scoped Classical in
/-- The action of a crossing in position `a` with colours `i`, `j` at the bottom. -/
def tauLocal (a : ℕ) (i j : I) : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k :=
  if i = j then del a (a + 1)
  else LinearMap.mulLeft k (pairEval (orientedFactor P i j) (a + 1) a) ∘ₗ
    (swapVars a (a + 1)).toLinearMap

/-- The action of a crossing in position `a` whose top colours are those of `l`. -/
def tauEntry (a : ℕ) (l : List I) : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k :=
  match l[a]?, l[a + 1]? with
  | some j, some i => tauLocal P a i j
  | _, _ => 0

/-- The space of the representation. -/
abbrev PolySpace (k : Type v) [CommRing k] (ν : I →₀ ℕ) : Type (max u v) :=
  Seq ν → MvPolynomial ℕ k

open scoped Classical in
/-- The values of the representation on the generators. -/
def polyGen : Gen ν → Module.End k (PolySpace k ν)
  | .e s => LinearMap.single k _ s ∘ₗ LinearMap.proj s
  | .x a => if a < size ν then Algebra.lsmul k k (PolySpace k ν) (X a : MvPolynomial ℕ k) else 0
  | .tau a => LinearMap.pi fun t => tauEntry P a t.1 ∘ₗ LinearMap.proj (t.swap a)

section generators

open scoped Classical

@[simp] lemma polyGen_e_single (s t : Seq ν) (f : MvPolynomial ℕ k) :
    polyGen P (.e s) (Pi.single t f) = if s = t then Pi.single t f else 0 := by
  rcases eq_or_ne s t with rfl | h
  · simp [polyGen]
  · simp [polyGen, h]

lemma polyGen_x_single {a : ℕ} (ha : a < size ν) (s : Seq ν) (f : MvPolynomial ℕ k) :
    polyGen P (.x a) (Pi.single s f) = Pi.single s (X a * f) := by
  simp only [polyGen, if_pos ha]
  exact funext fun t => by rcases eq_or_ne t s with rfl | h <;> simp [*]

lemma polyGen_x_out {a : ℕ} (ha : size ν ≤ a) : polyGen (ν := ν) P (.x a) = 0 := by
  simp [polyGen, ha.not_gt]

lemma polyGen_tau_out {a : ℕ} (ha : size ν ≤ a + 1) : polyGen (ν := ν) P (.tau a) = 0 := by
  refine LinearMap.ext fun v => funext fun t => ?_
  have h : t.1[a + 1]? = none := List.getElem?_eq_none (by simpa using ha)
  rcases h' : t.1[a]? with _ | j <;> simp [polyGen, tauEntry, h, h']

lemma polyGen_tau_single {a : ℕ} {s : Seq ν} {l₁ l₂ : List I} {i j : I}
    (hs : s.1 = l₁ ++ i :: j :: l₂) (ha : a = l₁.length) (f : MvPolynomial ℕ k) :
    polyGen P (.tau a) (Pi.single s f) = Pi.single (s.swap a) (tauLocal P a i j f) := by
  have hw := Seq.swap_val_append hs ha
  funext t
  show tauEntry P a t.1 ((Pi.single s f : PolySpace k ν) (t.swap a)) = _
  rcases eq_or_ne t (s.swap a) with rfl | h
  · subst ha
    simp [Seq.swap_swap, tauEntry, hw]
  · have h' : t.swap a ≠ s := fun e => h (by rw [← e, Seq.swap_swap])
    simp [h, h']

lemma polyGen_ext {F G : Module.End k (PolySpace k ν)}
    (h : ∀ (s : Seq ν) f, F (Pi.single s f) = G (Pi.single s f)) : F = G :=
  LinearMap.pi_ext h

lemma mul_polyGen_e_ext {F G : Module.End k (PolySpace k ν)} {s : Seq ν}
    (h : ∀ f, F (Pi.single s f) = G (Pi.single s f)) :
    F * polyGen P (.e s) = G * polyGen P (.e s) := by
  refine polyGen_ext fun t f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_e_single]
  split_ifs with hst
  · subst hst; exact h f
  · simp

lemma mul_polyGen_e_eq_ite {F : Module.End k (PolySpace k ν)} {s : Seq ν} {c : Prop} [Decidable c]
    (h : ∀ f, F (Pi.single s f) = if c then Pi.single s f else 0) :
    F * polyGen P (.e s) = if c then polyGen P (.e s) else 0 := by
  rw [mul_polyGen_e_ext P (G := if c then 1 else 0) fun f => by rw [h f]; split_ifs <;> simp]
  split_ifs <;> simp

lemma tauLocal_X_left (a : ℕ) (i j : I) (f : MvPolynomial ℕ k) :
    tauLocal P a i j (X a * f) - X (a + 1) * tauLocal P a i j f = if i = j then f else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp [tauLocal, del_X_left_mul]
  · simp [tauLocal, h]
    ring

lemma X_tauLocal_left (a : ℕ) (i j : I) (f : MvPolynomial ℕ k) :
    X a * tauLocal P a i j f - tauLocal P a i j (X (a + 1) * f) = if i = j then f else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp [tauLocal, del_X_right_mul (show a ≠ a + 1 by omega)]
  · simp [tauLocal, h]
    ring

lemma tauLocal_tauLocal (a : ℕ) (i j : I) (f : MvPolynomial ℕ k) :
    tauLocal P a j i (tauLocal P a i j f) = pairEval (P.Q i j) a (a + 1) * f := by
  rcases eq_or_ne i j with rfl | h
  · simp [tauLocal, del_del (show a ≠ a + 1 by omega), P.Q_self, pairEval]
  · simp only [tauLocal, if_neg h, if_neg h.symm, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, map_mul, swapVars_swapVars]
    rw [swapVars, rename_pairEval, Equiv.swap_apply_left, Equiv.swap_apply_right, ← mul_assoc,
      mul_comm (pairEval (orientedFactor P j i) _ _), pairEval_orientedFactor_mul P h]

lemma tauLocal_X_of_ne {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) (i j : I) (f : MvPolynomial ℕ k) :
    tauLocal P a i j (X b * f) = X b * tauLocal P a i j f := by
  rcases eq_or_ne i j with rfl | hij
  · simp [tauLocal, del_X_mul_of_ne h h']
  · simp [tauLocal, hij, Equiv.swap_apply_of_ne_of_ne h h']
    ring

/-- A permutation of the variables fixing those of a crossing commutes with its action. -/
lemma rename_tauLocal (e : ℕ ≃ ℕ) (a : ℕ) (h : e a = a) (h' : e (a + 1) = a + 1) (i j : I)
    (f : MvPolynomial ℕ k) :
    rename e (tauLocal P a i j f) = tauLocal P a i j (rename e f) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [tauLocal, rename_del, h, h']
  · simp [tauLocal, hij, swapVars, rename_pairEval, h, h', rename_rename]
    congr 1
    refine congrArg (fun g => rename g f) (funext fun m => ?_)
    have ea : e m = a ↔ m = a :=
      ⟨fun hm => e.injective (hm.trans h.symm), fun hm => hm ▸ h⟩
    have eb : e m = a + 1 ↔ m = a + 1 :=
      ⟨fun hm => e.injective (hm.trans h'.symm), fun hm => hm ▸ h'⟩
    simp [Equiv.swap_apply_def, apply_ite e, h, h', ea, eb]

lemma tauLocal_pairEval_mul {a u w : ℕ} (hu : u ≠ a) (hu' : u ≠ a + 1) (hw : w ≠ a)
    (hw' : w ≠ a + 1) (p : MvPolynomial (Fin 2) k) (i j : I) (f : MvPolynomial ℕ k) :
    tauLocal P a i j (pairEval p u w * f) = pairEval p u w * tauLocal P a i j f := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C r => simp [pairEval, ← MvPolynomial.smul_eq_C_mul]
  | add p q hp hq => simp only [pairEval, map_add, add_mul] at *; rw [hp, hq]
  | mul_X p n hp =>
    simp only [pairEval, map_mul, aeval_X] at *
    fin_cases n
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [mul_assoc, hp, tauLocal_X_of_ne P hu hu', mul_assoc]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_assoc, hp, tauLocal_X_of_ne P hw hw', mul_assoc]

lemma tauLocal_comm {a b : ℕ} (h : a + 1 < b) (i j i' j' : I) (f : MvPolynomial ℕ k) :
    tauLocal P a i j (tauLocal P b i' j' f) = tauLocal P b i' j' (tauLocal P a i j f) := by
  rcases eq_or_ne i' j' with rfl | h'
  · rcases eq_or_ne i j with rfl | hij
    · simp only [tauLocal, if_true]
      exact del_comm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f
    · have e (g : MvPolynomial ℕ k) : tauLocal P a i j g =
          pairEval (orientedFactor P i j) (a + 1) a * (swapVars a (a + 1)).toLinearMap g := by
        simp [tauLocal, hij]
      rw [e, e, tauLocal_pairEval_mul P (by omega) (by omega) (by omega) (by omega),
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, swapVars, ← rename_tauLocal P _ b
          (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
          (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))]
  · have e (g : MvPolynomial ℕ k) : tauLocal P b i' j' g =
        pairEval (orientedFactor P i' j') (b + 1) b * (swapVars b (b + 1)).toLinearMap g := by
      simp [tauLocal, h']
    rw [e, e, tauLocal_pairEval_mul P (by omega) (by omega) (by omega) (by omega),
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, swapVars, ← rename_tauLocal P _ a
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))]

lemma del_pairEval_dividedDiff {a b c : ℕ} (hab : a ≠ b) (hcb : c ≠ b)
    (p : MvPolynomial (Fin 2) k) :
    del a c (pairEval p a b) = dividedDiff p (X a) (X b) (X c : MvPolynomial ℕ k) := by
  have hb (n : ℕ) : swapVars (k := k) a c (X b ^ n) = X b ^ n ∧
      del (k := k) a c (X b ^ n) = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨by simp [Equiv.swap_apply_of_ne_of_ne hab.symm hcb.symm], ?_⟩
      rw [pow_succ', del_X_mul_of_ne hab.symm hcb.symm, ih.2, mul_zero]
  rw [pairEval, ← evalPair_eq_aeval, evalPair, dividedDiff, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, mul_comm, del_mul, (hb _).1, (hb _).2, zero_mul, add_zero, del_X_pow, mul_comm]

/-- The braid relation of the polynomial action. -/
lemma tauLocal_braid (a : ℕ) (i j l : I) (f : MvPolynomial ℕ k) :
    tauLocal P a j l (tauLocal P (a + 1) i l (tauLocal P a i j f)) -
        tauLocal P (a + 1) i j (tauLocal P a i l (tauLocal P (a + 1) j l f)) =
      if i = l then
        dividedDiff (P.Q i j) (X a) (X (a + 1)) (X (a + 2) : MvPolynomial ℕ k) * f
      else 0 := by
  have hab : a ≠ a + 1 := by omega
  have hbc : a + 1 ≠ a + 2 := by omega
  have hac : a ≠ a + 2 := by omega
  have e1 : Equiv.swap a (a + 1) (a + 2) = a + 2 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e2 : Equiv.swap (a + 1) (a + 2) a = a :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have perm : (Equiv.swap a (a + 1) : ℕ → ℕ) ∘ Equiv.swap (a + 1) (a + 2) ∘ Equiv.swap a (a + 1) =
      Equiv.swap (a + 1) (a + 2) ∘ Equiv.swap a (a + 1) ∘ Equiv.swap (a + 1) (a + 2) := by
    funext m
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> omega
  rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne i l with rfl | hil
  · simp [tauLocal, P.Q_self, del_braid hab hbc hac]
  · set p : MvPolynomial (Fin 2) k := orientedFactor P i l with hp
    have hs : swapVars (a + 1) (a + 2) (pairEval p (a + 1) a : MvPolynomial ℕ k) =
        pairEval p (a + 2) a := by
      simp [swapVars, rename_pairEval, e2]
    simp only [tauLocal, if_neg hil, if_true, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, map_mul, sub_eq_zero, swapVars, show a + 1 + 1 = a + 2 from rfl,
      rename_pairEval, Equiv.swap_apply_right, e1, ← hp]
    rw [← mul_assoc, ← mul_assoc, ← hs, del_mul_swapVars_mul hbc, rename_del, rename_del,
      Equiv.swap_apply_left, e1, e2, Equiv.swap_apply_left]
  · set p : MvPolynomial (Fin 2) k := orientedFactor P i j with hp
    set q : MvPolynomial (Fin 2) k := orientedFactor P j i with hq
    have hQ : pairEval (P.Q i j) a (a + 1) =
        (pairEval p a (a + 1) * pairEval q (a + 1) a : MvPolynomial ℕ k) :=
      (pairEval_orientedFactor_mul P hij a (a + 1)).symm
    have hpc : swapVars a (a + 2) (pairEval p a (a + 1) : MvPolynomial ℕ k) =
        pairEval p (a + 2) (a + 1) := by
      simp [swapVars, rename_pairEval, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    have hqc : swapVars a (a + 2) (pairEval q (a + 1) a : MvPolynomial ℕ k) =
        pairEval q (a + 1) (a + 2) := by
      simp [swapVars, rename_pairEval, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    simp only [tauLocal, if_neg hij, if_neg hij.symm, if_true, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, show a + 1 + 1 = a + 2 from rfl,
      ← hp, ← hq]
    have hL (g : MvPolynomial ℕ k) : swapVars a (a + 1) (del (a + 1) (a + 2) g) =
        del a (a + 2) (swapVars a (a + 1) g) := by
      rw [swapVars, rename_del, Equiv.swap_apply_right, e1]
    have hR (g : MvPolynomial ℕ k) : swapVars (a + 1) (a + 2) (del a (a + 1) g) =
        del a (a + 2) (swapVars (a + 1) (a + 2) g) := by
      rw [swapVars, rename_del, e2, Equiv.swap_apply_left]
    have h1 : swapVars a (a + 1) (pairEval p (a + 1) a : MvPolynomial ℕ k) =
        pairEval p a (a + 1) := by simp [swapVars, rename_pairEval]
    have h2 : swapVars (a + 1) (a + 2) (pairEval q (a + 2) (a + 1) : MvPolynomial ℕ k) =
        pairEval q (a + 1) (a + 2) := by simp [swapVars, rename_pairEval]
    have hdq : del a (a + 2) (pairEval q (a + 1) (a + 2) : MvPolynomial ℕ k) =
        -del a (a + 2) (pairEval q (a + 1) a) := by
      rw [← hqc, del_swapVars hac]
    rw [hL, hR, map_mul (swapVars a (a + 1)), map_mul (swapVars (a + 1) (a + 2)), h1, h2,
      swapVars_swapVars, swapVars_swapVars,
      ← del_pairEval_dividedDiff hab hbc.symm, hQ, del_mul, del_mul, del_mul, hpc, hdq,
      ← hqc, swapVars_swapVars]
    ring
  · rcases eq_or_ne j l with rfl | hjl
    · set p : MvPolynomial (Fin 2) k := orientedFactor P i j with hp
      have hs : swapVars a (a + 1) (pairEval p (a + 2) (a + 1) : MvPolynomial ℕ k) =
          pairEval p (a + 2) a := by
        simp [swapVars, rename_pairEval, e1]
      simp only [tauLocal, if_neg hij, if_true, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, map_mul, sub_eq_zero, swapVars, show a + 1 + 1 = a + 2 from rfl,
        rename_pairEval, Equiv.swap_apply_left, e2, ← hp]
      rw [← mul_assoc, ← mul_assoc, ← hs, del_mul_swapVars_mul hab, rename_del, rename_del,
        Equiv.swap_apply_right, e1, e2, Equiv.swap_apply_right]
    · simp only [tauLocal, if_neg hij, if_neg hil, if_neg hjl, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, sub_eq_zero, swapVars,
        show a + 1 + 1 = a + 2 from rfl, rename_pairEval, Equiv.swap_apply_left,
        Equiv.swap_apply_right, e1, e2, rename_rename, perm]
      ring

lemma lsmul_single (g : MvPolynomial ℕ k) (s : Seq ν) (f : MvPolynomial ℕ k) :
    Algebra.lsmul k k (PolySpace k ν) g (Pi.single s f) = Pi.single s (g * f) :=
  funext fun t => by rcases eq_or_ne t s with rfl | h <;> simp [*]

lemma polyGen_x_eq_lsmul {a : ℕ} (ha : a < size ν) :
    polyGen (ν := ν) P (.x a) = Algebra.lsmul k k (PolySpace k ν) (X a : MvPolynomial ℕ k) :=
  if_pos ha

lemma polyGen_rel {p q : FreeAlgebra k (Gen ν)} (h : Rel P ν p q) :
    FreeAlgebra.lift k (polyGen P) p = FreeAlgebra.lift k (polyGen P) q := by
  cases h with
  | e_mul_e s t =>
    simp only [map_mul, apply_ite (FreeAlgebra.lift k (polyGen P)), map_zero,
      FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    rw [Module.End.mul_apply, polyGen_e_single]
    split_ifs <;> simp_all
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    simp
  | x_out a h => simp [polyGen_x_out P h]
  | tau_out a h => simp [polyGen_tau_out P h]
  | x_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    rcases lt_or_ge a (size ν) with ha | ha
    · simp [polyGen_x_single P ha, apply_ite (polyGen P (.x a))]
    · simp [polyGen_x_out P ha]
  | tau_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    rcases lt_or_ge (a + 1) (size ν) with ha | ha
    · obtain ⟨l₁, l₂, i, j, hu, hl⟩ : ∃ l₁ l₂ i j, u.1 = l₁ ++ i :: j :: l₂ ∧ a = l₁.length := by
        have h' : a + 1 < u.1.length := by simpa using ha
        exact ⟨u.1.take a, u.1.drop (a + 2), u.1[a], u.1[a + 1], by
          rw [← List.drop_eq_getElem_cons h', ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt h'),
            List.take_append_drop], by simp; omega⟩
      rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_e_single,
        polyGen_tau_single P hu hl, polyGen_e_single]
      rcases eq_or_ne s u with rfl | hsu
      · simp [polyGen_tau_single P hu hl]
      · have h' : s.swap a ≠ u.swap a := fun e => hsu (by
          rw [← Seq.swap_swap s a, e, Seq.swap_swap])
        simp [hsu, h']
    · simp [polyGen_tau_out P ha]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge a (size ν) with ha | ha
    · rcases lt_or_ge b (size ν) with hb | hb
      · rw [polyGen_x_eq_lsmul P ha, polyGen_x_eq_lsmul P hb, ← map_mul, ← map_mul, mul_comm]
      · simp [polyGen_x_out P hb]
    · simp [polyGen_x_out P ha]
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge (b + 1) (size ν) with hb | hb
    swap
    · simp [polyGen_tau_out P hb]
    refine polyGen_ext fun u f => ?_
    have h' : b + 1 < u.1.length := by simpa using hb
    have hu : u.1 = u.1.take a ++ u.1[a] :: u.1[a + 1] :: u.1.drop (a + 2) := by
      rw [← List.drop_eq_getElem_cons (show a + 1 < u.1.length by omega),
        ← List.drop_eq_getElem_cons (show a < u.1.length by omega), List.take_append_drop]
    have hu' : u.1 = u.1.take b ++ u.1[b] :: u.1[b + 1] :: u.1.drop (b + 2) := by
      rw [← List.drop_eq_getElem_cons h', ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt h'),
        List.take_append_drop]
    have hub : (u.swap b).1 = (u.swap b).1.take a ++ u.1[a] :: u.1[a + 1] ::
        (u.swap b).1.drop (a + 2) := by
      have hlen : a + 1 < (u.swap b).1.length := by simpa using (show a + 1 < size ν by omega)
      have e1 : (u.swap b).1[a]? = u.1[a]? := swapAt_getElem? _ (by omega) (by omega)
      have e2 : (u.swap b).1[a + 1]? = u.1[a + 1]? := swapAt_getElem? _ (by omega) (by omega)
      rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlen),
        List.getElem?_eq_getElem (show a < u.1.length by omega), Option.some.injEq] at e1
      rw [List.getElem?_eq_getElem hlen,
        List.getElem?_eq_getElem (show a + 1 < u.1.length by omega), Option.some.injEq] at e2
      rw [← e1, ← e2, ← List.drop_eq_getElem_cons hlen,
        ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hlen), List.take_append_drop]
    have hua : (u.swap a).1 = (u.swap a).1.take b ++ u.1[b] :: u.1[b + 1] ::
        (u.swap a).1.drop (b + 2) := by
      have hlen : b + 1 < (u.swap a).1.length := by simpa using hb
      have e1 : (u.swap a).1[b]? = u.1[b]? := swapAt_getElem? _ (by omega) (by omega)
      have e2 : (u.swap a).1[b + 1]? = u.1[b + 1]? := swapAt_getElem? _ (by omega) (by omega)
      rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlen),
        List.getElem?_eq_getElem (Nat.lt_of_succ_lt h'), Option.some.injEq] at e1
      rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem h', Option.some.injEq] at e2
      rw [← e1, ← e2, ← List.drop_eq_getElem_cons hlen,
        ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hlen), List.take_append_drop]
    have lenA (s : Seq ν) : a = (s.1.take a).length := by simp; omega
    have lenB (s : Seq ν) : b = (s.1.take b).length := by simp; omega
    rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_tau_single P hu' (lenB u),
      polyGen_tau_single P hub (lenA _), polyGen_tau_single P hu (lenA u),
      polyGen_tau_single P hua (lenB _), tauLocal_comm P h]
    congr 1
    refine Seq.ext (List.ext_getElem? fun n => ?_)
    exact swapAt_getElem?_comm u.1 h (by omega) n
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge b (size ν) with hb | hb
    swap
    · simp [polyGen_x_out P hb]
    rcases lt_or_ge (a + 1) (size ν) with ha | ha
    swap
    · simp [polyGen_tau_out P ha]
    refine polyGen_ext fun u f => ?_
    have hl : a + 1 < u.1.length := by simpa using ha
    have hu : u.1 = u.1.take a ++ u.1[a] :: u.1[a + 1] :: u.1.drop (a + 2) := by
      rw [← List.drop_eq_getElem_cons hl, ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hl),
        List.take_append_drop]
    have lenA : a = (u.1.take a).length := by simp; omega
    rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_x_single P hb,
      polyGen_tau_single P hu lenA, polyGen_tau_single P hu lenA, polyGen_x_single P hb,
      tauLocal_X_of_ne P h h']
  | tau_mul_x_left s l₁ l₂ i j hs =>
    have hl : l₁.length + 1 < size ν := by rw [← s.length_eq, hs]; simp
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (polyGen P)), map_zero,
      FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_eq_ite P fun f => ?_
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      polyGen_x_single P (Nat.lt_of_succ_lt hl), polyGen_tau_single P hs rfl,
      polyGen_tau_single P hs rfl, polyGen_x_single P hl, ← Pi.single_sub, tauLocal_X_left]
    rcases eq_or_ne i j with rfl | hij
    · simp [Seq.ext ((Seq.swap_val_append hs rfl).trans hs.symm)]
    · simp [hij]
  | x_mul_tau_left s l₁ l₂ i j hs =>
    have hl : l₁.length + 1 < size ν := by rw [← s.length_eq, hs]; simp
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (polyGen P)), map_zero,
      FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_eq_ite P fun f => ?_
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      polyGen_x_single P hl, polyGen_tau_single P hs rfl,
      polyGen_tau_single P hs rfl, polyGen_x_single P (Nat.lt_of_succ_lt hl), ← Pi.single_sub,
      X_tauLocal_left]
    rcases eq_or_ne i j with rfl | hij
    · simp [Seq.ext ((Seq.swap_val_append hs rfl).trans hs.symm)]
    · simp [hij]
  | tau_sq s l₁ l₂ i j hs =>
    have hl : l₁.length + 1 < size ν := by rw [← s.length_eq, hs]; simp
    simp only [map_mul, map_evalPair, FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_ext P fun f => ?_
    rw [Module.End.mul_apply, polyGen_tau_single P hs rfl,
      polyGen_tau_single P (Seq.swap_val_append hs rfl) rfl, Seq.swap_swap,
      tauLocal_tauLocal P, polyGen_x_eq_lsmul P hl,
      polyGen_x_eq_lsmul P (Nat.lt_of_succ_lt hl), ← map_evalPair, lsmul_single,
      evalPair_eq_aeval]
    rfl
  | braid s l₁ l₂ i j l hs =>
    have hl : l₁.length + 2 < size ν := by rw [← s.length_eq, hs]; simp
    have hw₁ := Seq.swap_val_append (l₂ := l :: l₂) hs rfl
    have hs' : s.1 = (l₁ ++ [i]) ++ j :: l :: l₂ := by simp [hs]
    have hw₂ := Seq.swap_val_append hs' (a := l₁.length + 1) (by simp)
    have hw₁' : (s.swap l₁.length).1 = (l₁ ++ [j]) ++ i :: l :: l₂ := by simp [hw₁]
    have hw₁₂ := Seq.swap_val_append hw₁' (a := l₁.length + 1) (by simp)
    have hw₂' : (s.swap (l₁.length + 1)).1 = l₁ ++ i :: l :: j :: l₂ := by simp [hw₂]
    have hw₁₂' : ((s.swap l₁.length).swap (l₁.length + 1)).1 = l₁ ++ j :: l :: i :: l₂ := by
      simp [hw₁₂]
    have hw₂₁ := Seq.swap_val_append hw₂' rfl
    have hw₂₁' : ((s.swap (l₁.length + 1)).swap l₁.length).1 =
        (l₁ ++ [l]) ++ i :: j :: l₂ := by simp [hw₂₁]
    have hu := Seq.swap_val_append hw₁₂' rfl
    have hu' := Seq.swap_val_append hw₂₁' (a := l₁.length + 1) (by simp)
    have huu : ((s.swap (l₁.length + 1)).swap l₁.length).swap (l₁.length + 1) =
        ((s.swap l₁.length).swap (l₁.length + 1)).swap l₁.length :=
      Seq.ext (by simp [hu, hu'])
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (polyGen P)), map_zero,
      map_dividedDiff, FreeAlgebra.lift_ι_apply]
    have key (f : MvPolynomial ℕ k) : ((polyGen (ν := ν) P (.tau l₁.length) *
          polyGen P (.tau (l₁.length + 1)) * polyGen P (.tau l₁.length) -
        polyGen P (.tau (l₁.length + 1)) * polyGen P (.tau l₁.length) *
          polyGen P (.tau (l₁.length + 1))) : Module.End k (PolySpace k ν)) (Pi.single s f) =
        Pi.single (((s.swap l₁.length).swap (l₁.length + 1)).swap l₁.length)
          (if i = l then dividedDiff (P.Q i j) (X l₁.length) (X (l₁.length + 1))
            (X (l₁.length + 2) : MvPolynomial ℕ k) * f else 0) := by
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, polyGen_tau_single P (l₂ := l :: l₂) hs rfl,
        polyGen_tau_single P hw₁' (by simp), polyGen_tau_single P hw₁₂' rfl,
        polyGen_tau_single P hs' (by simp), polyGen_tau_single P hw₂' rfl,
        polyGen_tau_single P hw₂₁' (by simp), huu, ← Pi.single_sub, tauLocal_braid]
    rcases eq_or_ne i l with rfl | hil
    · rw [if_pos rfl]
      refine mul_polyGen_e_ext P fun f => ?_
      rw [key f, if_pos rfl, polyGen_x_eq_lsmul P hl,
        polyGen_x_eq_lsmul P (show l₁.length + 1 < size ν by omega),
        polyGen_x_eq_lsmul P (show l₁.length < size ν by omega), ← map_dividedDiff, lsmul_single,
        Seq.ext (hu.trans hs.symm)]
    · rw [if_neg hil]
      rw [mul_polyGen_e_ext P (G := 0) fun f => by
        rw [key f, if_neg hil, Pi.single_zero, LinearMap.zero_apply], zero_mul]

variable (ν) in
/-- The polynomial representation of `R(ν)`. -/
def polynomialRepresentation : KLRAlgebra P ν →ₐ[k] Module.End k (PolySpace k ν) :=
  lift (polyGen P) fun _ _ => polyGen_rel P

@[simp] lemma polynomialRepresentation_e (s t : Seq ν) (f : MvPolynomial ℕ k) :
    polynomialRepresentation P ν (e P s) (Pi.single t f) =
      if s = t then Pi.single t f else 0 := by
  simp [polynomialRepresentation, e]

lemma polynomialRepresentation_x {a : ℕ} (ha : a < size ν) (s : Seq ν) (f : MvPolynomial ℕ k) :
    polynomialRepresentation P ν (x P ν a) (Pi.single s f) = Pi.single s (X a * f) := by
  simp [polynomialRepresentation, x, polyGen_x_single P ha]

lemma polynomialRepresentation_tau {a : ℕ} {s : Seq ν} {l₁ l₂ : List I} {i j : I}
    (hs : s.1 = l₁ ++ i :: j :: l₂) (ha : a = l₁.length) (f : MvPolynomial ℕ k) :
    polynomialRepresentation P ν (tau P ν a) (Pi.single s f) =
      Pi.single (s.swap a) (tauLocal P a i j f) := by
  simp [polynomialRepresentation, tau, polyGen_tau_single P hs ha]

/-- The idempotent of a colour sequence is non-zero over a non-trivial ring. -/
lemma e_ne_zero [Nontrivial k] (s : Seq ν) : e P s ≠ 0 := fun h => by
  have h1 := congrFun (LinearMap.congr_fun (congrArg (polynomialRepresentation P ν) h)
    (Pi.single s (1 : MvPolynomial ℕ k))) s
  simp at h1

end generators

end Canon.KLR
