import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Grading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LocalAction

/-!
# The polynomial representation of the algebra of Stendhal diagrams

`T̃^lam` acts on one copy of a polynomial ring for each Stendhal triple, with one variable for each
position of a strand. Dots multiply by the variable of their strand, and crossings act by the
maps of `Canon.Stendhal.tauLocal`.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open MvPolynomial DividedDifference

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ}

@[simp] lemma redCount_append (l l' : List (Option I)) :
    redCount (l ++ l') = redCount l + redCount l' := by
  induction l with
  | nil => simp [redCount]
  | cons p l ih =>
    cases p <;> simp [redCount, ih]
    omega

@[simp] lemma redCount_cons_some (i : I) (l : List (Option I)) :
    redCount (some i :: l) = redCount l := rfl

@[simp] lemma redCount_cons_none (l : List (Option I)) :
    redCount (none :: l) = redCount l + 1 := rfl

@[simp] lemma redCount_nil : redCount ([] : List (Option I)) = 0 := rfl

/-- The value of a label that is in range. -/
lemma redValue_fin {lam : Fin ℓ → I → ℕ} {m : ℕ} {m' : Fin ℓ} (h : m = m') (i : I) :
    redValue lam m i = lam m' i := by
  subst h
  simp [redValue]

namespace Triple

@[simp] lemma swap_swap (w : Triple ν ℓ) (a : ℕ) : (w.swap a).swap a = w :=
  Triple.ext (KLR.swapAt_swapAt w.1 a)

/-- A triple splits at any pair of neighbouring positions. -/
lemma exists_split₂ (w : Triple ν ℓ) {a : ℕ} (ha : a + 1 < KLR.size ν + ℓ) :
    ∃ l₁ l₂ p q, w.1 = l₁ ++ p :: q :: l₂ ∧ a = l₁.length := by
  have h' : a + 1 < w.1.length := by simpa using ha
  exact ⟨w.1.take a, w.1.drop (a + 2), w.1[a], w.1[a + 1], by
    rw [← List.drop_eq_getElem_cons h', ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt h'),
      List.take_append_drop], by simp; omega⟩

end Triple

/-- The space of the polynomial representation. -/
abbrev PolySpace (k : Type v) [CommRing k] (ν : I →₀ ℕ) (ℓ : ℕ) : Type (max u v) :=
  Triple ν ℓ → MvPolynomial ℕ k

/-- The action of a dot in position `a` on the component of a triple. -/
def dotEntry (a : ℕ) (l : List (Option I)) : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k :=
  match l[a]? with
  | some (some _) => LinearMap.mulLeft k (X a)
  | _ => 0

/-- The action of a crossing in position `a` whose top strands are those of `l`. -/
def tauEntry (a : ℕ) (l : List (Option I)) : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k :=
  match l[a]?, l[a + 1]? with
  | some q, some p => tauLocal P (redValue lam (redCount (l.take a))) a p q
  | _, _ => 0

open scoped Classical in
/-- The values of the representation on the generators. -/
def polyGen : Gen ν ℓ → Module.End k (PolySpace k ν ℓ)
  | .e w => LinearMap.single k _ w ∘ₗ LinearMap.proj w
  | .x a => LinearMap.pi fun w => dotEntry a w.1 ∘ₗ LinearMap.proj w
  | .tau a => LinearMap.pi fun z => tauEntry P lam a z.1 ∘ₗ LinearMap.proj (z.swap a)

section generators

open scoped Classical

@[simp] lemma polyGen_e_single (w z : Triple ν ℓ) (f : MvPolynomial ℕ k) :
    polyGen P lam (.e w) (Pi.single z f) = if w = z then Pi.single z f else 0 := by
  rcases eq_or_ne w z with rfl | h
  · simp [polyGen]
  · simp [polyGen, h]

lemma polyGen_x_single (a : ℕ) (w : Triple ν ℓ) (f : MvPolynomial ℕ k) :
    polyGen P lam (.x a) (Pi.single w f) = Pi.single w (dotEntry a w.1 f) := by
  simp only [polyGen]
  exact funext fun z => by rcases eq_or_ne z w with rfl | h <;> simp [*]

lemma polyGen_tau_single {a : ℕ} {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I}
    (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) (f : MvPolynomial ℕ k) :
    polyGen P lam (.tau a) (Pi.single w f) =
      Pi.single (w.swap a) (tauLocal P (redValue lam (redCount l₁)) a p q f) := by
  have hz := Triple.swap_val_append hw ha
  funext z
  show tauEntry P lam a z.1 ((Pi.single w f : PolySpace k ν ℓ) (z.swap a)) = _
  rcases eq_or_ne z (w.swap a) with rfl | h
  · subst ha
    simp [tauEntry, hz]
  · have h' : z.swap a ≠ w := fun e => h (by rw [← e, Triple.swap_swap])
    simp [h, h']

lemma polyGen_tau_out {a : ℕ} (ha : KLR.size ν + ℓ ≤ a + 1) :
    polyGen (ν := ν) P lam (.tau a) = 0 := by
  refine LinearMap.ext fun v => funext fun z => ?_
  have h : z.1[a + 1]? = none := List.getElem?_eq_none (by simpa using ha)
  rcases h' : z.1[a]? with _ | q <;> simp [polyGen, tauEntry, h, h']

lemma polyGen_x_out {a : ℕ} (ha : KLR.size ν + ℓ ≤ a) :
    polyGen (ν := ν) P lam (.x a) = 0 := by
  refine LinearMap.ext fun v => funext fun z => ?_
  have h : z.1[a]? = none := List.getElem?_eq_none (by simpa using ha)
  simp [polyGen, dotEntry, h]

lemma polyGen_ext {F G : Module.End k (PolySpace k ν ℓ)}
    (h : ∀ (w : Triple ν ℓ) f, F (Pi.single w f) = G (Pi.single w f)) : F = G :=
  LinearMap.pi_ext h

lemma mul_polyGen_e_ext {F G : Module.End k (PolySpace k ν ℓ)} {w : Triple ν ℓ}
    (h : ∀ f, F (Pi.single w f) = G (Pi.single w f)) :
    F * polyGen P lam (.e w) = G * polyGen P lam (.e w) := by
  refine polyGen_ext fun z f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_e_single]
  split_ifs with hwz
  · subst hwz; exact h f
  · simp

lemma mul_polyGen_e_eq_ite {F : Module.End k (PolySpace k ν ℓ)} {w : Triple ν ℓ} {c : Prop}
    [Decidable c] (h : ∀ f, F (Pi.single w f) = if c then Pi.single w f else 0) :
    F * polyGen P lam (.e w) = if c then polyGen P lam (.e w) else 0 := by
  rw [mul_polyGen_e_ext P lam (G := if c then 1 else 0) fun f => by
    rw [h f]; split_ifs <;> simp]
  split_ifs <;> simp

variable {P lam}

lemma polyGen_x_pow_single {a : ℕ} {w : Triple ν ℓ} {i : I} (h : w.1[a]? = some (some i))
    (c : ℕ) (f : MvPolynomial ℕ k) :
    (polyGen P lam (.x a) ^ c) (Pi.single w f) = Pi.single w (X a ^ c * f) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', Module.End.mul_apply, ih, polyGen_x_single]
    simp [dotEntry, h, pow_succ', mul_assoc]

lemma evalPair_polyGen_single {a b : ℕ} {w : Triple ν ℓ} {i j : I}
    (ha : w.1[a]? = some (some i)) (hb : w.1[b]? = some (some j)) (p : MvPolynomial (Fin 2) k)
    (f : MvPolynomial ℕ k) :
    KLR.evalPair p (polyGen P lam (.x a)) (polyGen P lam (.x b)) (Pi.single w f) =
      Pi.single w (KLR.evalPair p (X a) (X b : MvPolynomial ℕ k) * f) := by
  simp only [KLR.evalPair, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    polyGen_x_pow_single hb, polyGen_x_pow_single ha, ← Pi.single_smul, Finset.sum_mul,
    smul_mul_assoc, mul_assoc]
  exact (map_sum (LinearMap.single k (fun _ : Triple ν ℓ => MvPolynomial ℕ k) w) _ _).symm

lemma dividedDiff_polyGen_single {a b c : ℕ} {w : Triple ν ℓ} {i j l : I}
    (ha : w.1[a]? = some (some i)) (hb : w.1[b]? = some (some j)) (hc : w.1[c]? = some (some l))
    (p : MvPolynomial (Fin 2) k) (f : MvPolynomial ℕ k) :
    KLR.dividedDiff p (polyGen P lam (.x a)) (polyGen P lam (.x b)) (polyGen P lam (.x c))
        (Pi.single w f) =
      Pi.single w (KLR.dividedDiff p (X a) (X b) (X c : MvPolynomial ℕ k) * f) := by
  simp only [KLR.dividedDiff, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    Module.End.mul_apply, polyGen_x_pow_single hb, polyGen_x_pow_single hc,
    polyGen_x_pow_single ha, smul_mul_assoc, mul_assoc]
  simp only [← LinearMap.single_apply (R := k) (φ := fun _ : Triple ν ℓ => MvPolynomial ℕ k),
    ← map_sum, ← map_smul]

variable (P lam)

lemma polyGen_rel {x y : FreeAlgebra k (Gen ν ℓ)} (h : Rel P lam ν x y) :
    FreeAlgebra.lift k (polyGen P lam) x = FreeAlgebra.lift k (polyGen P lam) y := by
  cases h with
  | e_mul_e w z =>
    simp only [map_mul, apply_ite (FreeAlgebra.lift k (polyGen P lam)), map_zero,
      FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    rw [Module.End.mul_apply, polyGen_e_single]
    split_ifs <;> simp_all
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply]
    exact polyGen_ext fun u f => by simp
  | x_out a h => simp [polyGen_x_out P lam h]
  | tau_out a h => simp [polyGen_tau_out P lam h]
  | x_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    simp [polyGen_x_single, apply_ite (polyGen P lam (.x a))]
  | tau_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with ha | ha
    · obtain ⟨l₁, l₂, p, q, hu, hl⟩ := u.exists_split₂ ha
      rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_e_single,
        polyGen_tau_single P lam hu hl, polyGen_e_single]
      rcases eq_or_ne w u with rfl | hwu
      · simp [polyGen_tau_single P lam hu hl]
      · have h' : w.swap a ≠ u.swap a := fun e => hwu (by
          rw [← Triple.swap_swap w a, e, Triple.swap_swap])
        simp [hwu, h']
    · simp [polyGen_tau_out P lam ha]
  | x_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    refine (mul_polyGen_e_ext P lam (G := 0) fun f => ?_).trans (zero_mul _)
    simp [polyGen_x_single, dotEntry, hw]
  | tau_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    refine (mul_polyGen_e_ext P lam (G := 0) fun f => ?_).trans (zero_mul _)
    simp [polyGen_tau_single P lam hw rfl]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    refine polyGen_ext fun u f => ?_
    simp only [Module.End.mul_apply, polyGen_x_single, dotEntry]
    rcases u.1[a]? with _ | _ | i <;> rcases u.1[b]? with _ | _ | j <;> simp
    ring_nf
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge (b + 1) (KLR.size ν + ℓ) with hb | hb
    swap
    · simp [polyGen_tau_out P lam hb]
    refine polyGen_ext fun u f => ?_
    obtain ⟨A, l, p, q, hu, hl⟩ := u.exists_split₂ (show a + 1 < KLR.size ν + ℓ by omega)
    obtain ⟨B, C, p', q', hl', hB⟩ : ∃ B C p' q', l = B ++ p' :: q' :: C ∧
        b = a + 2 + B.length := by
      have hlen := u.length_eq
      rw [hu] at hlen
      simp at hlen
      have h' : b - a - 2 + 1 < l.length := by omega
      exact ⟨l.take (b - a - 2), l.drop (b - a - 2 + 2), l[b - a - 2], l[b - a - 2 + 1], by
        rw [← List.drop_eq_getElem_cons h', ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt h'),
          List.take_append_drop], by simp; omega⟩
    subst hl'
    have hu' : u.1 = (A ++ p :: q :: B) ++ p' :: q' :: C := by simp [hu]
    have lb (p q : Option I) : b = (A ++ p :: q :: B).length := by simp; omega
    have hub : (u.swap b).1 = A ++ p :: q :: (B ++ q' :: p' :: C) := by
      rw [Triple.swap_val_append hu' (lb p q)]; simp
    have hua : (u.swap a).1 = (A ++ q :: p :: B) ++ p' :: q' :: C := by
      rw [Triple.swap_val_append hu hl]; simp
    have hcount : redCount (A ++ q :: p :: B) = redCount (A ++ p :: q :: B) := by
      cases p <;> cases q <;> simp
    rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_tau_single P lam hu' (lb p q),
      polyGen_tau_single P lam hub hl, polyGen_tau_single P lam hu hl,
      polyGen_tau_single P lam hua (lb q p), hcount, tauLocal_comm P h]
    congr 1
    refine Triple.ext (List.ext_getElem? fun n => ?_)
    exact KLR.swapAt_getElem?_comm u.1 h (by omega) n
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with ha | ha
    swap
    · simp [polyGen_tau_out P lam ha]
    refine polyGen_ext fun u f => ?_
    obtain ⟨l₁, l₂, p, q, hu, hl⟩ := u.exists_split₂ ha
    have e : (u.swap a).1[b]? = u.1[b]? := KLR.swapAt_getElem? _ h h'
    rw [Module.End.mul_apply, Module.End.mul_apply, polyGen_x_single,
      polyGen_tau_single P lam hu hl, polyGen_tau_single P lam hu hl, polyGen_x_single]
    simp only [dotEntry, e]
    rcases u.1[b]? with _ | _ | i <;> simp [tauLocal_X_of_ne P h h']
  | tau_mul_x_left w l₁ l₂ p q hw =>
    have hz := Triple.swap_val_append hw rfl
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (polyGen P lam)), map_zero,
      FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_eq_ite P lam fun f => ?_
    have h := tauLocal_X_left P (r := redValue lam (redCount l₁)) (a := l₁.length) p q f
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, polyGen_x_single,
      polyGen_tau_single P lam hw rfl, polyGen_tau_single P lam hw rfl, polyGen_x_single,
      ← Pi.single_sub]
    simp only [dotEntry, hz, hw, List.getElem?_append_right, le_refl, Nat.sub_self,
      List.getElem?_cons_zero, Nat.le_add_right, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ]
    rcases p with _ | i
    · simp
    · simp only [Option.elim_some] at h
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, h]
      split_ifs with hc
      · obtain ⟨rfl, -⟩ := hc
        simp [Triple.ext (hz.trans hw.symm)]
      · simp
  | x_mul_tau_left w l₁ l₂ p q hw =>
    have hz := Triple.swap_val_append hw rfl
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (polyGen P lam)), map_zero,
      FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_eq_ite P lam fun f => ?_
    have h := X_tauLocal_left P (r := redValue lam (redCount l₁)) (a := l₁.length) p q f
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, polyGen_x_single,
      polyGen_tau_single P lam hw rfl, polyGen_tau_single P lam hw rfl, polyGen_x_single,
      ← Pi.single_sub]
    simp only [dotEntry, hz, hw, List.getElem?_append_right, le_refl, Nat.sub_self,
      List.getElem?_cons_zero, Nat.le_add_right, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ]
    rcases q with _ | j
    · rw [if_neg]
      · simp
      · rintro ⟨rfl, hp⟩
        exact hp rfl
    · simp only [Option.elim_some] at h
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, h]
      split_ifs with hc
      · obtain ⟨rfl, -⟩ := hc
        simp [Triple.ext (hz.trans hw.symm)]
      · simp
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_ext P lam fun f => ?_
    rw [Module.End.mul_apply, polyGen_tau_single P lam hw rfl,
      polyGen_tau_single P lam (Triple.swap_val_append hw rfl) rfl, Triple.swap_swap,
      tauLocal_black, tauLocal_black, KLR.tauLocal_tauLocal P,
      evalPair_polyGen_single (i := i) (j := j) (by simp [hw]) (by simp [hw]),
      KLR.evalPair_eq_aeval]
    rfl
  | tau_sq_black_red w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_ext P lam fun f => ?_
    rw [Module.End.mul_apply, polyGen_tau_single P lam hw rfl,
      polyGen_tau_single P lam (Triple.swap_val_append hw rfl) rfl, Triple.swap_swap,
      tauLocal_tauLocal_black_red, polyGen_x_pow_single (i := i) (by simp [hw])]
    simp [redValue, hm]
  | tau_sq_red_black w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    refine mul_polyGen_e_ext P lam fun f => ?_
    rw [Module.End.mul_apply, polyGen_tau_single P lam hw rfl,
      polyGen_tau_single P lam (Triple.swap_val_append hw rfl) rfl, Triple.swap_swap,
      tauLocal_tauLocal_red_black, polyGen_x_pow_single (i := i) (by simp [hw])]
    simp [redValue, hm]
  | braid_black w l₁ l₂ i j l hw =>
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (polyGen P lam)), map_zero,
      KLR.map_dividedDiff, FreeAlgebra.lift_ι_apply]
    have key := braid_single hw
    rcases eq_or_ne i l with rfl | hil
    · rw [if_pos rfl]
      refine mul_polyGen_e_ext P lam fun f => ?_
      rw [key f, dividedDiff_polyGen_single (i := i) (j := j) (l := i) (by simp [hw])
        (by simp [hw]) (by simp [hw])]
      refine congrArg₂ Pi.single (Triple.ext ((braid_swap hw).trans hw.symm)) ?_
      simp [KLR.tauLocal_braid]
    · rw [if_neg hil]
      refine (mul_polyGen_e_ext P lam (G := 0) fun f => ?_).trans (zero_mul _)
      rw [key f]
      simp [KLR.tauLocal_braid, hil]
  | braid_red_middle w l₁ l₂ i l m hw hm =>
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (polyGen P lam)), map_zero,
      map_sum, map_pow, FreeAlgebra.lift_ι_apply]
    have key := braid_single hw
    rcases eq_or_ne i l with rfl | hil
    · rw [if_pos rfl]
      refine mul_polyGen_e_ext P lam fun f => ?_
      rw [key f]
      simp only [LinearMap.sum_apply, Module.End.mul_apply, redCount_append, redCount_cons_some,
        redCount_nil, add_zero]
      have hb := tauLocal_braid_middle P (r := redValue lam (redCount l₁)) (a := l₁.length) i i f
      simp only [tauLocal_black] at hb ⊢
      rw [hb, if_pos trivial, Triple.ext ((braid_swap hw).trans hw.symm)]
      simp only [polyGen_x_pow_single (i := i) (a := l₁.length) (show w.1[l₁.length]? =
          some (some i) by simp [hw]),
        polyGen_x_pow_single (i := i) (a := l₁.length + 2) (show w.1[l₁.length + 2]? =
          some (some i) by simp [hw]), redValue, hm, Fin.is_lt, dite_true, Finset.sum_mul,
        mul_assoc]
      exact map_sum (LinearMap.single k (fun _ : Triple ν ℓ => MvPolynomial ℕ k) w) _ _
    · rw [if_neg hil]
      refine (mul_polyGen_e_ext P lam (G := 0) fun f => ?_).trans (zero_mul _)
      have hb := tauLocal_braid_middle P (r := redValue lam (redCount l₁)) (a := l₁.length) i l f
      rw [key f]
      simp only [redCount_append, redCount_cons_some, redCount_nil, add_zero, tauLocal_black,
        if_neg hil] at hb ⊢
      simp only [hb, Pi.single_zero, LinearMap.zero_apply]
  | braid_red_outer w l₁ l₂ p q r hw h =>
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply]
    refine (mul_polyGen_e_ext P lam (G := 0) fun f => ?_).trans (zero_mul _)
    rw [braid_single hw]
    rcases h with rfl | rfl
    · rcases q with _ | j <;> rcases r with _ | l
      all_goals try simp
      have hb := tauLocal_braid_left P (r := redValue lam (redCount l₁)) (a := l₁.length) j l f
      simp at hb
      rw [sub_eq_zero, hb]
    · rcases p with _ | i <;> rcases q with _ | j
      all_goals try simp
      have hb := tauLocal_braid_right P (r := redValue lam (redCount l₁)) (a := l₁.length) i j f
      simp at hb
      rw [sub_eq_zero, hb]
where
  /-- The three crossings on either side of the braid relation reverse three strands. -/
  braid_swap {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q r : Option I}
      (hw : w.1 = l₁ ++ p :: q :: r :: l₂) :
      (((w.swap l₁.length).swap (l₁.length + 1)).swap l₁.length).1 =
        l₁ ++ r :: q :: p :: l₂ := by
    have h₁ : (w.swap l₁.length).1 = (l₁ ++ [q]) ++ p :: r :: l₂ := by
      rw [Triple.swap_val_append hw rfl]; simp
    have h₂ : ((w.swap l₁.length).swap (l₁.length + 1)).1 = l₁ ++ q :: r :: p :: l₂ := by
      rw [Triple.swap_val_append h₁ (by simp)]; simp
    exact Triple.swap_val_append h₂ rfl
  /-- Both sides of the braid relation, applied to one component. -/
  braid_single {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q r : Option I}
      (hw : w.1 = l₁ ++ p :: q :: r :: l₂) (f : MvPolynomial ℕ k) :
      (polyGen P lam (.tau l₁.length) * polyGen P lam (.tau (l₁.length + 1)) *
            polyGen P lam (.tau l₁.length) -
          polyGen P lam (.tau (l₁.length + 1)) * polyGen P lam (.tau l₁.length) *
            polyGen P lam (.tau (l₁.length + 1)) : Module.End k (PolySpace k ν ℓ))
          (Pi.single w f) =
        Pi.single (((w.swap l₁.length).swap (l₁.length + 1)).swap l₁.length)
          (tauLocal P (redValue lam (redCount l₁)) l₁.length q r
              (tauLocal P (redValue lam (redCount (l₁ ++ [q]))) (l₁.length + 1) p r
                (tauLocal P (redValue lam (redCount l₁)) l₁.length p q f)) -
            tauLocal P (redValue lam (redCount (l₁ ++ [r]))) (l₁.length + 1) p q
              (tauLocal P (redValue lam (redCount l₁)) l₁.length p r
                (tauLocal P (redValue lam (redCount (l₁ ++ [p]))) (l₁.length + 1) q r f))) := by
    have h₁ : (w.swap l₁.length).1 = (l₁ ++ [q]) ++ p :: r :: l₂ := by
      rw [Triple.swap_val_append hw rfl]; simp
    have h₁₂ : ((w.swap l₁.length).swap (l₁.length + 1)).1 = l₁ ++ q :: r :: p :: l₂ := by
      rw [Triple.swap_val_append h₁ (by simp)]; simp
    have hw' : w.1 = (l₁ ++ [p]) ++ q :: r :: l₂ := by simp [hw]
    have h₂ : (w.swap (l₁.length + 1)).1 = l₁ ++ p :: r :: q :: l₂ := by
      rw [Triple.swap_val_append hw' (by simp)]; simp
    have h₂₁ : ((w.swap (l₁.length + 1)).swap l₁.length).1 =
        (l₁ ++ [r]) ++ p :: q :: l₂ := by
      rw [Triple.swap_val_append h₂ rfl]; simp
    have huu : ((w.swap (l₁.length + 1)).swap l₁.length).swap (l₁.length + 1) =
        ((w.swap l₁.length).swap (l₁.length + 1)).swap l₁.length := by
      refine Triple.ext ?_
      rw [Triple.swap_val_append h₂₁ (by simp), Triple.swap_val_append h₁₂ rfl]
      simp
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, polyGen_tau_single P lam hw rfl,
      polyGen_tau_single P lam h₁ (by simp), polyGen_tau_single P lam h₁₂ rfl,
      polyGen_tau_single P lam hw' (by simp), polyGen_tau_single P lam h₂ rfl,
      polyGen_tau_single P lam h₂₁ (by simp), huu, ← Pi.single_sub]

end generators

variable (ν) in
/-- The polynomial representation of `T̃^lam`. -/
def polynomialRepresentation :
    StendhalAlgebra P lam ν →ₐ[k] Module.End k (PolySpace k ν ℓ) :=
  StendhalAlgebra.lift (polyGen P lam) fun _ _ => polyGen_rel P lam

open scoped Classical in
@[simp] lemma polynomialRepresentation_e (w z : Triple ν ℓ) (f : MvPolynomial ℕ k) :
    polynomialRepresentation P lam ν (StendhalAlgebra.e P lam w) (Pi.single z f) =
      if w = z then Pi.single z f else 0 := by
  simp [polynomialRepresentation, StendhalAlgebra.e]

open scoped Classical in
lemma polynomialRepresentation_x (a : ℕ) (w : Triple ν ℓ) (f : MvPolynomial ℕ k) :
    polynomialRepresentation P lam ν (StendhalAlgebra.x P lam ν a) (Pi.single w f) =
      Pi.single w (dotEntry a w.1 f) := by
  simp [polynomialRepresentation, StendhalAlgebra.x, polyGen_x_single]

open scoped Classical in
lemma polynomialRepresentation_tau {a : ℕ} {w : Triple ν ℓ} {l₁ l₂ : List (Option I)}
    {p q : Option I} (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length)
    (f : MvPolynomial ℕ k) :
    polynomialRepresentation P lam ν (StendhalAlgebra.tau P lam ν a) (Pi.single w f) =
      Pi.single (w.swap a) (tauLocal P (redValue lam (redCount l₁)) a p q f) := by
  simp [polynomialRepresentation, StendhalAlgebra.tau, polyGen_tau_single P lam hw ha]

open scoped Classical in
/-- The idempotent of a Stendhal triple is non-zero over a non-trivial ring. -/
lemma e_ne_zero [Nontrivial k] (w : Triple ν ℓ) : StendhalAlgebra.e P lam w ≠ 0 := fun h => by
  have h1 := congrFun (LinearMap.congr_fun (congrArg (polynomialRepresentation P lam ν) h)
    (Pi.single w (1 : MvPolynomial ℕ k))) w
  simp at h1

end Canon.Stendhal
