import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Density

/-!
# Pointwise vanishing in every genus

A function on the representations of a closed surface group that vanishes at the twisted
handlebody representations vanishes at every representation. For genus at least two it is zero.
In genus one the twists of the handlebody reach the commuting pairs whose first trace is free of
torsion, and every commuting pair is a limit of these along a line; the sphere is trivial.
-/

open Matrix Canon.SurfaceWord
open scoped MatrixGroups

namespace Canon.CharacterVariety.HandlebodyDensity

open LaurentPolynomial (C T)

variable {A B : Type*} [CommRing A] [CommRing B]

/-- An upper triangular matrix of `SL₂`. -/
def upper (l : Aˣ) (a : A) : SL(2, A) :=
  ⟨!![(l : A), a; 0, (l⁻¹ : Aˣ)], by simp [Matrix.det_fin_two]⟩

/-- The matrix of an upper triangular element. -/
lemma coe_upper (l : Aˣ) (a : A) : (upper l a).1 = !![(l : A), a; 0, (l⁻¹ : Aˣ)] := rfl

/-- The trace of an upper triangular element. -/
lemma sTr_upper (l : Aˣ) (a : A) : sTr (upper l a) = l + (l⁻¹ : Aˣ) := by
  simp [sTr_eq, coe_upper]

/-- Products of upper triangular elements. -/
lemma upper_mul (l l' : Aˣ) (a a' : A) :
    upper l a * upper l' a' = upper (l * l') (l * a' + a * (l'⁻¹ : Aˣ)) := by
  ext i j
  rw [mul_entry, coe_upper, coe_upper, coe_upper]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Upper triangular elements commute with maps of rings. -/
lemma map_upper (f : A →+* B) (l : Aˣ) (a : A) :
    Matrix.SpecialLinearGroup.map f (upper l a) = upper (Units.map (f : A →* B) l) (f a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_upper]

/-- A scalar `±1` commutes with every upper triangular element. -/
lemma commute_upper_scalar {c : Aˣ} (hc : c * c = 1) (l : Aˣ) (a : A) :
    Commute (upper c 0) (upper l a) := by
  show _ = _
  rw [upper_mul, upper_mul, inv_eq_of_mul_eq_one_right hc, mul_comm c]
  simp [mul_comm]

/-- A commuting pair as a tuple of genus one. -/
def pairTuple {G : Type*} (x m : G) : Tuple G := ⟨fun _ => x, fun _ => m⟩

/-- Evaluation of Laurent polynomials at a unit, as a map of algebras. -/
noncomputable def laurentEval (w : ℂˣ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ :=
  { LaurentPolynomial.eval₂ (RingHom.id ℂ) w with
    commutes' := fun c => by
      show LaurentPolynomial.eval₂ (RingHom.id ℂ) w (LaurentPolynomial.C c) = _
      simp }

/-- Evaluation of the variable. -/
lemma laurentEval_T (w : ℂˣ) : laurentEval w (T 1) = w := by
  show LaurentPolynomial.eval₂ (RingHom.id ℂ) w (T 1) = _
  simp

/-- Evaluation of a constant. -/
lemma laurentEval_C (w : ℂˣ) (c : ℂ) : laurentEval w (C c) = c := (laurentEval w).commutes c

/-- Evaluation of a matrix of Laurent polynomials. -/
noncomputable def atUnit (w : ℂˣ) : SL(2, LaurentPolynomial ℂ) →* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map (laurentEval w : LaurentPolynomial ℂ →+* ℂ)

/-- Evaluation of a matrix of polynomials. -/
noncomputable def atPoint (s : ℂ) : SL(2, Polynomial ℂ) →* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map
    ((Polynomial.aeval s : Polynomial ℂ →ₐ[ℂ] ℂ) : Polynomial ℂ →+* ℂ)

variable {p : representationRing (FreeGroup (Fin 1 × Fin 2))}

/-- A complex number off the unit circle gives a trace free of torsion. -/
private lemma torsionFree_of_one_lt_norm {t : ℂ} (ht : 1 < ‖t‖) :
    IsTorsionFreeTrace (t + t⁻¹) := by
  intro z hz n hn hzn
  have hn1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hzn hn.ne'
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero)
  have ht0 : t ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have : (z - t) * (z - t⁻¹) = 0 := by
    linear_combination z * hz - mul_inv_cancel₀ hz0 + mul_inv_cancel₀ ht0
  rcases mul_eq_zero.1 this with e | e <;> rw [sub_eq_zero] at e <;> subst e
  · linarith
  · rw [norm_inv, inv_eq_one] at hn1; linarith

/-- The parameters pushing a given eigenvalue off the unit circle are infinite in number. -/
private lemma infinite_one_lt_norm_mul (u : ℂˣ) :
    {w : ℂˣ | 1 < ‖((w * u : ℂˣ) : ℂ)‖}.Infinite := by
  have hne : ∀ n : ℕ, ((n + 2 : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (by omega)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => Units.mk0 _ (hne n) * u⁻¹) ?_ fun n => ?_
  · intro a b e
    simpa [Units.ext_iff] using e
  · show 1 < ‖((Units.mk0 _ (hne n) * u⁻¹ * u : ℂˣ) : ℂ)‖
    rw [inv_mul_cancel_right, Units.val_mk0, Complex.norm_natCast]
    exact_mod_cast (show 1 < n + 2 by omega)

/-- A Laurent family of tuples vanishing for infinitely many parameters vanishes for all. -/
private lemma value_eq_zero_of_laurent (P : Tuple SL(2, LaurentPolynomial ℂ))
    (h : {w : ℂˣ | value p (P.map (atUnit w)) = 0}.Infinite) (w : ℂˣ) :
    value p (P.map (atUnit w)) = 0 := by
  have e : ∀ v, value p (P.map (atUnit v)) = laurentEval v (value p P) := fun v =>
    value_map p (laurentEval v) P
  obtain ⟨N, f, hf⟩ := LaurentPolynomial.exists_T_pow (value p P)
  have hf0 : f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot f
      ((h.image Units.val_injective.injOn).mono ?_)
    rintro _ ⟨v, hv, rfl⟩
    have hv' : laurentEval v (value p P) = 0 := (e v).symm.trans hv
    have := congrArg (laurentEval v) hf
    rw [map_mul, hv', zero_mul] at this
    simpa [laurentEval, Polynomial.eval₂_id] using this
  rw [hf0, map_zero] at hf
  rw [e, (LaurentPolynomial.isUnit_T (N : ℤ)).mul_left_eq_zero.1 hf.symm, map_zero]

/-- A polynomial family of tuples vanishing for infinitely many parameters vanishes for all. -/
private lemma value_eq_zero_of_polynomial (P : Tuple SL(2, Polynomial ℂ))
    (h : {c : ℂ | value p (P.map (atPoint c)) = 0}.Infinite) (c : ℂ) :
    value p (P.map (atPoint c)) = 0 := by
  have e : ∀ d, value p (P.map (atPoint d)) = Polynomial.aeval d (value p P) := fun d =>
    value_map p (Polynomial.aeval d) P
  have h0 : value p P = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (h.mono fun d hd => by
      have : Polynomial.aeval d (value p P) = 0 := (e d).symm.trans hd
      simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using this)
  rw [e, h0, map_zero]

variable (base : ∀ X : ℕ → SL(2, ℂ), VanishesOnTwists p (Tuple.handlebody X))
include base

/-- Commuting pairs with the first trace free of torsion are twisted handlebody pairs. -/
private lemma value_eq_zero_of_torsionFree {x m : SL(2, ℂ)} (hm : Commute m x)
    (hx : IsTorsionFreeTrace (sTr x)) : value p (pairTuple x m) = 0 := by
  have h0 : VanishesOnTwists p (Tuple.handlebody fun _ : ℕ => x) := base _
  have hm' : Commute m ((Twist.handle 0).center 1 (Tuple.handlebody fun _ : ℕ => x)) := hm
  have hx' : IsTorsionFreeTrace
      (sTr ((Twist.handle 0).center 1 (Tuple.handlebody fun _ : ℕ => x))) := hx
  have hv : (Twist.handle 0).Valid 1 := Nat.one_pos
  have h := VanishesOnTwists.act (K := ℂ) (g := 1) (q := p) hv hm' hx' h0
  have h1 : VanishesOnTwists p (pairTuple x m) := VanishesOnTwists.congr
    (P := (Twist.handle 0).act m (Tuple.handlebody fun _ : ℕ => x)) (fun i _ => rfl)
    (fun i hi => by simp [Twist.act, pairTuple, Tuple.handlebody, Nat.lt_one_iff.1 hi]) h
  exact h1 [] (by simp)

/-- Pairs in one torus. -/
private lemma value_eq_zero_torus (k : SL(2, ℂ)) (u v : ℂˣ) :
    value p (pairTuple (k * upper u 0 * k⁻¹) (k * upper v 0 * k⁻¹)) = 0 := by
  let c := Matrix.SpecialLinearGroup.map (n := Fin 2) (C : ℂ →+* LaurentPolynomial ℂ)
  let Cu := Units.map ((C : ℂ →+* LaurentPolynomial ℂ) : ℂ →* LaurentPolynomial ℂ) u
  let X : (LaurentPolynomial ℂ)ˣ := (LaurentPolynomial.isUnit_T (1 : ℤ)).unit * Cu
  let P := pairTuple (c k * upper X 0 * (c k)⁻¹) (c (k * upper v 0 * k⁻¹))
  have hP : ∀ w, P.map (atUnit w) =
      pairTuple (k * upper (w * u) 0 * k⁻¹) (k * upper v 0 * k⁻¹) := fun w => by
    have hc : ∀ A, atUnit w (c A) = A := fun A => by
      ext i j; exact laurentEval_C w _
    have hX : atUnit w (upper X 0) = upper (w * u) 0 := by
      rw [atUnit, map_upper, map_zero]
      congr 1
      ext
      show laurentEval w ((T 1 : LaurentPolynomial ℂ) * C (u : ℂ)) = _
      rw [map_mul, laurentEval_T, laurentEval_C, Units.val_mul]
    simp only [P, Tuple.map, pairTuple, Function.comp_def, map_mul, map_inv, hc, hX]
  have h := value_eq_zero_of_laurent (p := p) P
    ((infinite_one_lt_norm_mul u).mono fun w hw => ?_) 1
  · rwa [hP, one_mul] at h
  · show value p (P.map (atUnit w)) = 0
    have hw' : 1 < ‖((w * u : ℂˣ) : ℂ)‖ := hw
    rw [hP]
    refine value_eq_zero_of_torsionFree base ?_ ?_
    · refine Commute.conj (h := k) ?_
      show _ = _
      rw [upper_mul, upper_mul, mul_comm v]; simp
    · rw [sTr_conj, sTr_upper, Units.val_inv_eq_inv_val]
      exact torsionFree_of_one_lt_norm hw'

/-- Pairs in one parabolic group, the first one not central. -/
private lemma value_eq_zero_parabolic (k : SL(2, ℂ)) {e d : ℂˣ} (he : e * e = 1)
    (hd : d * d = 1) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    value p (pairTuple (k * upper e a * k⁻¹) (k * upper d b * k⁻¹)) = 0 := by
  have hinv : ((e⁻¹ : ℂˣ) : ℂ) = e := by rw [inv_eq_of_mul_eq_one_right he]
  have he' : (e : ℂ) * e = 1 := by rw [← Units.val_mul, he, Units.val_one]
  have step : ∀ n : ℕ, value p (pairTuple (k * upper e a * k⁻¹)
      (k * upper d ((d : ℂ) * n * e * a) * k⁻¹)) = 0 := by
    intro n
    have hs : (d * e ^ n) * (d * e ^ n) = 1 := by
      rw [mul_mul_mul_comm, hd, ← mul_pow, he, one_pow, mul_one]
    let c := Matrix.SpecialLinearGroup.map (n := Fin 2) (C : ℂ →+* LaurentPolynomial ℂ)
    let Ce := Units.map ((C : ℂ →+* LaurentPolynomial ℂ) : ℂ →* LaurentPolynomial ℂ) e
    let X := upper ((LaurentPolynomial.isUnit_T (1 : ℤ)).unit * Ce) (C a)
    let P := pairTuple (c k * X * (c k)⁻¹) (c k * (c (upper (d * e ^ n) 0) * X ^ n) * (c k)⁻¹)
    have hP : ∀ w, P.map (atUnit w) = pairTuple (k * upper (w * e) a * k⁻¹)
          (k * (upper (d * e ^ n) 0 * upper (w * e) a ^ n) * k⁻¹) := fun w => by
      have hc : ∀ A, atUnit w (c A) = A := fun A => by
        ext i j; exact laurentEval_C w _
      have hX : atUnit w X = upper (w * e) a := by
        rw [atUnit, map_upper]
        congr 1
        · ext
          show laurentEval w ((T 1 : LaurentPolynomial ℂ) * C (e : ℂ)) = _
          rw [map_mul, laurentEval_T, laurentEval_C, Units.val_mul]
        · exact laurentEval_C w a
      simp only [P, Tuple.map, pairTuple, Function.comp_def, map_mul, map_inv, map_pow, hc, hX]
    have h := value_eq_zero_of_laurent (p := p) P
      ((infinite_one_lt_norm_mul e).mono fun w hw => ?_) 1
    · rw [hP, one_mul] at h
      have hpow : ∀ j : ℕ, upper e a ^ j = upper (e ^ j) ((j : ℂ) * (e : ℂ) ^ (j + 1) * a) := by
        intro j
        induction j with
        | zero => ext i l; fin_cases i <;> fin_cases l <;> simp [coe_upper]
        | succ j ih =>
          rw [pow_succ, ih, upper_mul, ← pow_succ]
          congr 1
          push_cast
          rw [← Units.val_inv_eq_inv_val, hinv]
          linear_combination (-(e : ℂ) ^ j * a) * he'
      rw [hpow, upper_mul, zero_mul, add_zero] at h
      have e1 : (d * e ^ n) * e ^ n = d := by rw [mul_assoc, ← mul_pow, he, one_pow, mul_one]
      have e2 : ((d * e ^ n : ℂˣ) : ℂ) * ((n : ℂ) * (e : ℂ) ^ (n + 1) * a) = d * n * e * a := by
        push_cast
        calc _ = ((e : ℂ) * e) ^ n * ((d : ℂ) * n * e * a) := by rw [mul_pow]; ring
          _ = _ := by rw [he', one_pow, one_mul]
      rwa [e1, e2] at h
    · show value p (P.map (atUnit w)) = 0
      have hw' : 1 < ‖((w * e : ℂˣ) : ℂ)‖ := hw
      rw [hP]
      refine value_eq_zero_of_torsionFree base ?_ ?_
      · exact (((commute_upper_scalar hs _ a).mul_left (Commute.pow_self _ n)).conj (h := k))
      · rw [sTr_conj, sTr_upper, Units.val_inv_eq_inv_val]
        exact torsionFree_of_one_lt_norm hw'
  let c := Matrix.SpecialLinearGroup.map (n := Fin 2) (Polynomial.C : ℂ →+* Polynomial ℂ)
  let P := pairTuple (c (k * upper e a * k⁻¹)) (c k *
    upper (Units.map ((Polynomial.C : ℂ →+* Polynomial ℂ) : ℂ →* Polynomial ℂ) d)
      Polynomial.X * (c k)⁻¹)
  have hP : ∀ s : ℂ, P.map (atPoint s) =
      pairTuple (k * upper e a * k⁻¹) (k * upper d s * k⁻¹) := fun s => by
    have hc : ∀ A, atPoint s (c A) = A := fun A => by
      ext i j; exact Polynomial.aeval_C _ _
    have hX : atPoint s (upper (Units.map ((Polynomial.C : ℂ →+* Polynomial ℂ) :
        ℂ →* Polynomial ℂ) d) Polynomial.X) = upper d s := by
      rw [atPoint, map_upper]
      congr 1
      · ext; simp
      · simp
    simp only [P, Tuple.map, pairTuple, Function.comp_def, map_mul, map_inv, hc, hX]
  have h := value_eq_zero_of_polynomial (p := p) P (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (d : ℂ) * n * e * a) ?_ fun n => ?_) b
  · rwa [hP] at h
  · intro i j hij
    simpa [ha] using hij
  · show value p (P.map (atPoint _)) = 0
    rw [hP]
    exact step n

omit base in
/-- An element of trace `±2` is conjugate to an upper triangular one. -/
private lemma exists_conj_upper {x : SL(2, ℂ)} (hx : sTr x ^ 2 = 4) :
    ∃ (k : SL(2, ℂ)) (e : ℂˣ) (a : ℂ), e * e = 1 ∧ x = k * upper e a * k⁻¹ := by
  have ht := sTr_eq x
  have hd := det_eq x
  have hsq : (sTr x / 2) * (sTr x / 2) = 1 := by linear_combination (1 / 4 : ℂ) * hx
  set z := sTr x / 2 with hz
  let e : ℂˣ := Units.mkOfMulEqOne z z hsq
  have he : e * e = 1 := Units.ext hsq
  have hinv : ((e⁻¹ : ℂˣ) : ℂ) = z := by rw [inv_eq_of_mul_eq_one_right he]; rfl
  have hdd : x.1 1 1 = 2 * z - x.1 0 0 := by rw [hz]; linear_combination -ht
  by_cases hb : x.1 0 1 = 0
  · let k : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    have h0 : x.1 0 0 = z := by
      have : (x.1 0 0 - z) ^ 2 = 0 := by
        linear_combination -hd + x.1 0 0 * hdd - x.1 1 0 * hb + hsq
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    refine ⟨k, e, -x.1 1 0, he, eq_mul_inv_of_mul_eq ?_⟩
    ext i j
    have hk : k.1 = !![0, 1; -1, 0] := rfl
    rw [mul_entry, mul_entry, coe_upper, hk, hinv]
    fin_cases i <;> fin_cases j <;> simp [hb, hdd, h0, e]
    ring
  · let k : SL(2, ℂ) := ⟨!![x.1 0 1, 0; z - x.1 0 0, (x.1 0 1)⁻¹], by
      rw [Matrix.det_fin_two_of, zero_mul, sub_zero, mul_inv_cancel₀ hb]⟩
    refine ⟨k, e, (x.1 0 1)⁻¹, he, eq_mul_inv_of_mul_eq ?_⟩
    ext i j
    have hk : k.1 = !![x.1 0 1, 0; z - x.1 0 0, (x.1 0 1)⁻¹] := rfl
    rw [mul_entry, mul_entry, coe_upper, hk, hinv]
    fin_cases i <;> fin_cases j <;> simp [hb, e] <;> field_simp <;>
      first
        | ring1
        | linear_combination hdd
        | linear_combination -hdd
        | linear_combination -hd + z * hdd + hsq

omit base in
/-- The torus consists of the diagonal upper triangular elements. -/
lemma diag_eq_upper (u : Aˣ) : diag u = upper u 0 := by
  ext i j; rw [coe_diag, coe_upper]

omit base in
/-- A scalar `±1` is conjugate only to itself. -/
lemma conj_upper_scalar (k : SL(2, ℂ)) {e : ℂˣ} (he : e * e = 1) :
    k * upper e 0 * k⁻¹ = upper e 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [mul_entry, mul_entry, coe_upper, inv_eq_of_mul_eq_one_right he]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Every commuting pair. -/
lemma value_pairTuple_eq_zero (x m : SL(2, ℂ)) (hm : Commute m x) :
    value p (pairTuple x m) = 0 := by
  by_cases hx : sTr x ^ 2 = 4
  · obtain ⟨k, e, a, he, rfl⟩ := exists_conj_upper hx
    by_cases ha : a = 0
    · subst ha
      rw [conj_upper_scalar k he]
      by_cases hm2 : sTr m ^ 2 = 4
      · obtain ⟨h, d, b, hd, rfl⟩ := exists_conj_upper hm2
        let c := Matrix.SpecialLinearGroup.map (n := Fin 2) (Polynomial.C : ℂ →+* Polynomial ℂ)
        let P := pairTuple
          (c h * upper (Units.map ((Polynomial.C : ℂ →+* Polynomial ℂ) : ℂ →* Polynomial ℂ) e)
            Polynomial.X * (c h)⁻¹) (c (h * upper d b * h⁻¹))
        have hP : ∀ s : ℂ, P.map (atPoint s) =
            pairTuple (h * upper e s * h⁻¹) (h * upper d b * h⁻¹) := fun s => by
          have hc : ∀ A, atPoint s (c A) = A := fun A => by
            ext i j; exact Polynomial.aeval_C _ _
          have hX : atPoint s (upper (Units.map ((Polynomial.C : ℂ →+* Polynomial ℂ) :
              ℂ →* Polynomial ℂ) e) Polynomial.X) = upper e s := by
            rw [atPoint, map_upper]
            congr 1
            · ext; simp
            · simp
          simp only [P, Tuple.map, pairTuple, Function.comp_def, map_mul, map_inv, hc, hX]
        have h0 := value_eq_zero_of_polynomial (p := p) P (Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ => (n : ℂ) + 1) (fun i j hij => by simpa using hij) fun n => ?_) 0
        · rwa [hP, conj_upper_scalar h he] at h0
        · show value p (P.map (atPoint _)) = 0
          rw [hP]
          exact value_eq_zero_parabolic base h he hd (Nat.cast_add_one_ne_zero n) b
      · obtain ⟨h, v, rfl⟩ := exists_eq_conj_diag hm2
        rw [← conj_upper_scalar h he, diag_eq_upper]
        exact value_eq_zero_torus base h e v
    · have hc : Commute (k⁻¹ * m * k) (upper e a) := by
        have h := hm.conj (h := k⁻¹)
        rwa [inv_inv, show k⁻¹ * (k * upper e a * k⁻¹) * k = upper e a by group] at h
      generalize hM : k⁻¹ * m * k = M at hc
      have hent : ∀ i j, (M * upper e a).1 i j = (upper e a * M).1 i j := fun i j => by
        rw [hc.eq]
      have h00 := hent 0 0
      have h01 := hent 0 1
      rw [mul_entry, mul_entry, coe_upper, inv_eq_of_mul_eq_one_right he] at h00
      rw [mul_entry, mul_entry, coe_upper, inv_eq_of_mul_eq_one_right he] at h01
      simp [mul_comm] at h00 h01
      have z10 : M.1 1 0 = 0 := h00.resolve_left ha
      have z11 : M.1 1 1 = M.1 0 0 := mul_left_cancel₀ ha (by linear_combination -h01)
      have hd : M.1 0 0 * M.1 0 0 = 1 := by
        have := det_eq M
        rw [z10, z11] at this
        linear_combination this
      have hMu : M = upper (Units.mkOfMulEqOne _ _ hd) (M.1 0 1) := by
        ext i j
        rw [coe_upper]
        fin_cases i <;> fin_cases j <;> simp [z10, z11, inv_eq_of_mul_eq_one_right hd]
      rw [show m = k * M * k⁻¹ by rw [← hM]; group, hMu]
      exact value_eq_zero_parabolic base k he (Units.ext hd) ha _
  · obtain ⟨k, u, rfl⟩ := exists_eq_conj_diag hx
    have hne : (u : ℂ) ≠ (u⁻¹ : ℂˣ) := unit_ne_inv_of_sTr_sq_ne_four (by rwa [sTr_conj] at hx)
    obtain ⟨v, hv⟩ := exists_diag_of_commute hne (M := k⁻¹ * m * k) (by
      have h := hm.conj (h := k⁻¹)
      rwa [inv_inv, show k⁻¹ * (k * diag u * k⁻¹) * k = diag u by group] at h)
    rw [show m = k * diag v * k⁻¹ by rw [← hv]; group, diag_eq_upper, diag_eq_upper]
    exact value_eq_zero_torus base k u v

omit base

/-- In every genus, a function vanishing at the twisted handlebody representations of the surface
group vanishes at every representation. -/
theorem eval_eq_zero_of_forall_twisted_handlebody {g : ℕ} (f : SurfaceRing g)
    (h : ∀ (X : ℕ → SL(2, ℂ)) (L : List Twist), (∀ τ ∈ L, τ.Valid g) →
      ∀ ρ : PresentedGroup {orientableWord g} →* SL(2, ℂ),
      (∀ x, ρ (PresentedGroup.of x) = (Twist.seq g L (Tuple.handlebody X)).standard g x) →
        evalRepresentation ρ f = 0)
    (ρ : PresentedGroup {orientableWord g} →* SL(2, ℂ)) : evalRepresentation ρ f = 0 := by
  match g, f, h, ρ with
  | 0, f, h, ρ =>
    obtain ⟨p, base, comp⟩ := exists_value_eq_evalRepresentation f h
    rw [comp, value, Tuple.standard_congr (P' := Tuple.handlebody fun _ => 1)
      (fun i hi => absurd hi i.not_lt_zero) fun i hi => absurd hi i.not_lt_zero]
    exact base (fun _ => 1) [] (by simp)
  | 1, f, h, ρ =>
    obtain ⟨p, base, comp⟩ := exists_value_eq_evalRepresentation f h
    set P := ofStandard 1 fun x => ρ (PresentedGroup.of x) with hP
    have hrel : P.Relation 1 := by
      refine relation_ofStandard ?_
      rw [show FreeGroup.lift (fun x => ρ (PresentedGroup.of x)) =
        ρ.comp (PresentedGroup.mk {orientableWord 1}) from FreeGroup.ext_hom _ _ fun x => by
          rw [FreeGroup.lift_apply_of]; rfl, MonoidHom.comp_apply,
        PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
    have hm : Commute (P.s 0) (P.x 0) := by
      simp only [Tuple.Relation, prefixProd_succ, prefixProd_zero, one_mul, Tuple.y] at hrel
      exact mul_inv_eq_iff_eq_mul.1 hrel
    rw [comp, ← hP, value, Tuple.standard_congr (P' := pairTuple (P.x 0) (P.s 0))
      (fun i hi => by rw [Nat.lt_one_iff.1 hi]; rfl) fun i hi => by rw [Nat.lt_one_iff.1 hi]; rfl]
    exact value_pairTuple_eq_zero base _ _ hm
  | g + 2, f, h, ρ =>
    rw [eq_zero_of_forall_twisted_handlebody (by omega) f h, map_zero]

end Canon.CharacterVariety.HandlebodyDensity
