import Canon.Other.Proofs.DiagramAlgebra.Stendhal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.PolynomialRepresentation

/-!
# The local action of crossings of Stendhal diagrams on polynomials

A crossing of black strands acts as in the polynomial representation of the KLR algebra. A black
strand moves to the right past a red one by exchanging variables, and to the left past one
labelled by `r` by exchanging variables and multiplying by `X ^ r i`.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open MvPolynomial DividedDifference

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

/-- The action of a crossing in position `a` with strands `p`, `q` at the bottom, where `r` gives
the values of the label of the red strand among them. -/
def tauLocal (r : I → ℕ) (a : ℕ) :
    Option I → Option I → (MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k)
  | some i, some j => KLR.tauLocal P a i j
  | some _, none => (swapVars a (a + 1)).toLinearMap
  | none, some i => LinearMap.mulLeft k (X a ^ r i) ∘ₗ (swapVars a (a + 1)).toLinearMap
  | none, none => 0

variable {P} {r : I → ℕ} {a : ℕ}

@[simp] lemma tauLocal_black (i j : I) :
    tauLocal P r a (some i) (some j) = KLR.tauLocal P a i j := rfl

@[simp] lemma tauLocal_black_red (i : I) (f : MvPolynomial ℕ k) :
    tauLocal P r a (some i) none f = swapVars a (a + 1) f := rfl

@[simp] lemma tauLocal_red_black (i : I) (f : MvPolynomial ℕ k) :
    tauLocal P r a none (some i) f = X a ^ r i * swapVars a (a + 1) f := rfl

@[simp] lemma tauLocal_red : tauLocal P r a none none = 0 := rfl

variable (P)

/-- A relabelling of the variables moves the action of a crossing of two black strands. -/
lemma rename_blackLocal (e : ℕ ≃ ℕ) {a' : ℕ} (h : e a = a') (h' : e (a + 1) = a' + 1) (i j : I)
    (f : MvPolynomial ℕ k) :
    rename e (KLR.tauLocal P a i j f) = KLR.tauLocal P a' i j (rename e f) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [KLR.tauLocal, rename_del, h, h']
  · simp [KLR.tauLocal, hij, swapVars, KLR.rename_pairEval, h, h', rename_rename]
    congr 1
    refine congrArg (fun g => rename g f) (funext fun m => ?_)
    simp [← e.injective.swap_apply, h, h']

/-- The action of a crossing commutes with a variable away from it. -/
lemma tauLocal_X_of_ne {b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) (p q : Option I)
    (f : MvPolynomial ℕ k) :
    tauLocal P r a p q (X b * f) = X b * tauLocal P r a p q f := by
  rcases p with _ | i <;> rcases q with _ | j
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne h h']; ring
  · simp [Equiv.swap_apply_of_ne_of_ne h h']
  · exact KLR.tauLocal_X_of_ne P h h' i j f

/-- The action of a crossing commutes with powers of a variable away from it. -/
lemma tauLocal_X_pow_of_ne {b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) (p q : Option I) (n : ℕ)
    (f : MvPolynomial ℕ k) :
    tauLocal P r a p q (X b ^ n * f) = X b ^ n * tauLocal P r a p q f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, tauLocal_X_of_ne P h h', ih, mul_assoc]

/-- A relabelling of the variables that fixes those of a crossing commutes with its action. -/
lemma rename_tauLocal (e : ℕ ≃ ℕ) (h : e a = a) (h' : e (a + 1) = a + 1) (p q : Option I)
    (f : MvPolynomial ℕ k) :
    rename e (tauLocal P r a p q f) = tauLocal P r a p q (rename e f) := by
  have hs : rename e (swapVars a (a + 1) f) = swapVars a (a + 1) (rename e f) := by
    rw [swapVars, rename_rename, rename_rename]
    refine congrArg (fun g => rename g f) (funext fun m => ?_)
    simp [← e.injective.swap_apply, h, h']
  rcases p with _ | i <;> rcases q with _ | j
  · simp
  · simp [hs, h]
  · simp [hs]
  · exact KLR.rename_tauLocal P e a h h' i j f

/-- Distant crossings act by commuting maps. -/
lemma tauLocal_comm {b : ℕ} (h : a + 1 < b) (r' : I → ℕ) (p q p' q' : Option I)
    (f : MvPolynomial ℕ k) :
    tauLocal P r a p q (tauLocal P r' b p' q' f) =
      tauLocal P r' b p' q' (tauLocal P r a p q f) := by
  rcases p' with _ | i' <;> rcases q' with _ | j'
  · simp
  · simp only [tauLocal_red_black]
    rw [tauLocal_X_pow_of_ne P (by omega) (by omega)]
    congr 1
    exact (rename_tauLocal P _ (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) _ _ _).symm
  · simp only [tauLocal_black_red]
    exact (rename_tauLocal P _ (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) _ _ _).symm
  · rcases p with _ | i <;> rcases q with _ | j
    · simp
    · simp only [tauLocal_red_black, tauLocal_black]
      have hK := tauLocal_X_pow_of_ne P (r := r) (a := b) (b := a) (by omega) (by omega)
        (some i') (some j') (r j) (swapVars a (a + 1) f)
      rw [tauLocal_black] at hK
      rw [hK]
      congr 1
      exact KLR.rename_tauLocal P _ b (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) _ _ _
    · simp only [tauLocal_black_red, tauLocal_black]
      exact KLR.rename_tauLocal P _ b (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) _ _ _
    · exact KLR.tauLocal_comm P h i j i' j' f

open scoped Classical in
/-- Dots pass through crossings, up to one term for two black strands of one colour: the dot
starts at the bottom left. The values `c`, `c'` say whether a black strand is there. -/
lemma tauLocal_X_left (p q : Option I) (f : MvPolynomial ℕ k) :
    (p.elim 0 fun _ => tauLocal P r a p q (X a * f)) -
        (p.elim 0 fun _ => X (a + 1) * tauLocal P r a p q f) =
      if p = q ∧ p ≠ none then f else 0 := by
  rcases p with _ | i <;> rcases q with _ | j
  · simp
  · simp
  · simp
  · simp [KLR.tauLocal_X_left]

open scoped Classical in
/-- Dots pass through crossings, up to one term for two black strands of one colour: the dot ends
at the top left. -/
lemma X_tauLocal_left (p q : Option I) (f : MvPolynomial ℕ k) :
    (q.elim 0 fun _ => X a * tauLocal P r a p q f) -
        (q.elim 0 fun _ => tauLocal P r a p q (X (a + 1) * f)) =
      if p = q ∧ p ≠ none then f else 0 := by
  rcases p with _ | i <;> rcases q with _ | j
  · simp
  · simp; ring
  · simp
  · simp [KLR.X_tauLocal_left]

/-- A red strand on the left of two black ones slides over their crossing. -/
lemma tauLocal_braid_left (j l : I) (f : MvPolynomial ℕ k) :
    tauLocal P r a (some j) (some l)
        (tauLocal P r (a + 1) none (some l) (tauLocal P r a none (some j) f)) =
      tauLocal P r (a + 1) none (some j)
        (tauLocal P r a none (some l) (tauLocal P r (a + 1) (some j) (some l) f)) := by
  have hc (g : MvPolynomial ℕ k) :
      swapVars (a + 1) (a + 2) (swapVars a (a + 1) (KLR.tauLocal P (a + 1) j l g)) =
        KLR.tauLocal P a j l (swapVars (a + 1) (a + 2) (swapVars a (a + 1) g)) := by
    simp only [swapVars, rename_rename, ← Equiv.coe_trans]
    apply rename_blackLocal <;> simp [Equiv.swap_apply_def] <;> (try split_ifs) <;> omega
  simp only [tauLocal_red_black, tauLocal_black, map_mul, map_pow, swapVars_X,
    Equiv.swap_apply_of_ne_of_ne (show a ≠ a + 1 by omega) (show a ≠ a + 1 + 1 by omega),
    show a + 1 + 1 = a + 2 from rfl, hc]
  rcases eq_or_ne j l with rfl | hjl
  · simp only [KLR.tauLocal, if_true]
    have hs : swapVars a (a + 1) (X a ^ r j : MvPolynomial ℕ k) = X (a + 1) ^ r j := by simp
    rw [← mul_assoc, ← mul_assoc, mul_comm (X (a + 1) ^ r j) (X a ^ r j), ← hs,
      del_mul_swapVars_mul (by omega)]
  · simp [KLR.tauLocal, hjl]
    ring

/-- A red strand on the right of two black ones slides over their crossing. -/
lemma tauLocal_braid_right (i j : I) (f : MvPolynomial ℕ k) :
    tauLocal P r a (some j) none
        (tauLocal P r (a + 1) (some i) none (tauLocal P r a (some i) (some j) f)) =
      tauLocal P r (a + 1) (some i) (some j)
        (tauLocal P r a (some i) none (tauLocal P r (a + 1) (some j) none f)) := by
  simp only [tauLocal_black_red, tauLocal_black, swapVars, rename_rename, ← Equiv.coe_trans]
  apply rename_blackLocal <;> simp [Equiv.swap_apply_def] <;> (try split_ifs) <;> omega

/-- Neighbouring transpositions satisfy the braid relation. -/
lemma swap_braid (a : ℕ) : (Equiv.swap a (a + 1) : ℕ → ℕ) ∘ Equiv.swap (a + 1) (a + 2) ∘
      Equiv.swap a (a + 1) =
      Equiv.swap (a + 1) (a + 2) ∘ Equiv.swap a (a + 1) ∘ Equiv.swap (a + 1) (a + 2) := by
  funext m
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

open scoped Classical in
/-- The correction for a red strand between two black strands. -/
lemma tauLocal_braid_middle (i l : I) (f : MvPolynomial ℕ k) :
    tauLocal P r a none (some l)
          (tauLocal P r (a + 1) (some i) (some l) (tauLocal P r a (some i) none f)) -
        tauLocal P r (a + 1) (some i) none
          (tauLocal P r a (some i) (some l) (tauLocal P r (a + 1) none (some l) f)) =
      if i = l then
        (∑ c ∈ Finset.range (r i), X a ^ c * X (a + 2) ^ (r i - 1 - c) : MvPolynomial ℕ k) * f
      else 0 := by
  have e1 : Equiv.swap a (a + 1) (a + 2) = a + 2 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e2 : Equiv.swap (a + 1) (a + 2) a = a :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [tauLocal_red_black, tauLocal_black_red, tauLocal_black,
    show a + 1 + 1 = a + 2 from rfl]
  rcases eq_or_ne i l with rfl | hil
  · have hL (g : MvPolynomial ℕ k) : swapVars a (a + 1) (del (a + 1) (a + 2) g) =
        del a (a + 2) (swapVars a (a + 1) g) := by
      rw [swapVars, rename_del, Equiv.swap_apply_right, e1]
    have hR (g : MvPolynomial ℕ k) : swapVars (a + 1) (a + 2) (del a (a + 1) g) =
        del a (a + 2) (swapVars (a + 1) (a + 2) g) := by
      rw [swapVars, rename_del, e2, Equiv.swap_apply_left]
    simp only [KLR.tauLocal, if_true, show a + 1 + 1 = a + 2 from rfl, hL, hR, map_mul,
      map_pow, swapVars_X, Equiv.swap_apply_left, swapVars_swapVars]
    have hd : del a (a + 2) (X (a + 2) ^ r i : MvPolynomial ℕ k) =
        -∑ c ∈ Finset.range (r i), X a ^ c * X (a + 2) ^ (r i - 1 - c) := by
      have h := del_swapVars (k := k) (show a ≠ a + 2 by omega) (X a ^ r i)
      rw [map_pow, swapVars_X, Equiv.swap_apply_left] at h
      rw [h, del_X_pow]
    rw [del_mul, map_pow, swapVars_X, Equiv.swap_apply_right, hd]
    ring
  · simp only [KLR.tauLocal, if_neg hil, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, map_mul, map_pow, swapVars, rename_X, KLR.rename_pairEval,
      Equiv.swap_apply_left, Equiv.swap_apply_right, e1, e2, rename_rename,
      show a + 1 + 1 = a + 2 from rfl]
    rw [swap_braid a]
    ring

/-- A double crossing of a red and a black strand is multiplication by a power of the variable of
the black one. -/
lemma tauLocal_tauLocal_black_red (i : I) (f : MvPolynomial ℕ k) :
    tauLocal P r a none (some i) (tauLocal P r a (some i) none f) = X a ^ r i * f := by
  simp [swapVars_swapVars]

/-- A double crossing of a red and a black strand, the red one to the left. -/
lemma tauLocal_tauLocal_red_black (i : I) (f : MvPolynomial ℕ k) :
    tauLocal P r a (some i) none (tauLocal P r a none (some i) f) = X (a + 1) ^ r i * f := by
  simp [swapVars_swapVars]

end Canon.Stendhal
