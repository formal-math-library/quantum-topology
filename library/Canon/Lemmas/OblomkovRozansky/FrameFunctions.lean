/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CasimirContraction
import Canon.Lemmas.OblomkovRozansky.FrameTowers
import Canon.Lemmas.OblomkovRozansky.MatrixSubstitution
import Canon.Lemmas.OblomkovRozansky.RingDerivations

/-!
# The matrix units on the functions on `GL n`

With one copy of the Borel subgroup on the left of `GL n` and another on the right, the roots of
the right copy act on the regular functions by the matrix units of the right translation, which
commute with the left translations.  For functions of a fixed total degree and a nonzero
polynomial `P`, a polynomial congruent to `1` modulo `P` in the Casimir operator maps into one
finite-dimensional space stable under both copies.

## Main definitions

* `OblomkovRozansky.flagUnit`: the matrix units of the right translation.
* `OblomkovRozansky.levelPart`: the functions of a degree and a level.

## Main results

* `OblomkovRozansky.isMatrixUnitAction_flagUnit`.
* `OblomkovRozansky.exists_flag_representatives`.
-/

noncomputable section

open MvPolynomial MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-! ### Levels -/

/-- A multiple of a power of the determinant is a function of the level below. -/
theorem levelFunction_det_pow_mul (k i : ℕ) (p : EntryPoly n n) :
    levelFunction (k + i) ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ i * p) =
      levelFunction k p := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, ← add_assoc, levelFunction_det_mul, ih]

/-- Powers of the determinant raise the twist. -/
theorem levelUnit_det_pow_mul (k i : ℕ) (a b : Fin n) (p : EntryPoly n n) :
    levelUnit (k + i) a b ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ i * p) =
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ i * levelUnit k a b p := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, ← add_assoc, levelUnit_det_mul, ih, ← mul_assoc]

/-- The matrix units do not depend on the level. -/
theorem levelFunction_levelUnit_congr (a b : Fin n) {k k' : ℕ} {p p' : EntryPoly n n}
    (h : levelFunction k p = levelFunction k' p') :
    levelFunction k (levelUnit k a b p) = levelFunction k' (levelUnit k' a b p') := by
  have hp : (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ k' * p =
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ k * p' := levelFunction_injective (k + k') <| by
    rw [levelFunction_det_pow_mul, h, add_comm k k', levelFunction_det_pow_mul]
  rw [← levelFunction_det_pow_mul k k' (levelUnit k a b p), ← levelUnit_det_pow_mul, hp,
    add_comm k k', levelUnit_det_pow_mul, levelFunction_det_pow_mul]

/-- Two functions have a common level. -/
theorem exists_levelFunction_eq₂ (f g : regularFunctions (Fin n) ℂ) :
    ∃ k p q, levelFunction k p = f ∧ levelFunction k q = g := by
  obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
  obtain ⟨l, q, rfl⟩ := exists_levelFunction_eq g
  exact ⟨k + l, (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ l * p,
    (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ k * q, levelFunction_det_pow_mul k l p,
    by rw [add_comm k l, levelFunction_det_pow_mul]⟩

/-- A matrix unit of the right translation of a function, through a level of it. -/
def flagUnitFun (a b : Fin n) (f : regularFunctions (Fin n) ℂ) : regularFunctions (Fin n) ℂ :=
  levelFunction (exists_levelFunction_eq f).choose
    (levelUnit (exists_levelFunction_eq f).choose a b
      (exists_levelFunction_eq f).choose_spec.choose)

theorem flagUnitFun_levelFunction (a b : Fin n) (k : ℕ) (p : EntryPoly n n) :
    flagUnitFun a b (levelFunction k p) = levelFunction k (levelUnit k a b p) :=
  levelFunction_levelUnit_congr a b (exists_levelFunction_eq _).choose_spec.choose_spec

/-- The matrix units of the right translation of the regular functions on `GL n`. -/
def flagUnit (a b : Fin n) : Module.End ℂ (regularFunctions (Fin n) ℂ) where
  toFun := flagUnitFun a b
  map_add' f g := by
    obtain ⟨k, p, q, rfl, rfl⟩ := exists_levelFunction_eq₂ f g
    simp only [← map_add, flagUnitFun_levelFunction]
  map_smul' c f := by
    obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
    simp only [← map_smul, flagUnitFun_levelFunction, RingHom.id_apply]

@[simp] theorem flagUnit_levelFunction (a b : Fin n) (k : ℕ) (p : EntryPoly n n) :
    flagUnit a b (levelFunction k p) = levelFunction k (levelUnit k a b p) :=
  flagUnitFun_levelFunction a b k p

theorem flagUnit_commutator (a b c d : Fin n) :
    flagUnit a b * flagUnit c d - flagUnit c d * flagUnit a b =
      (if b = c then flagUnit a d else 0) - if d = a then flagUnit c b else 0 :=
  LinearMap.ext fun f => by
    obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
    have h := congrArg (levelFunction k) (LinearMap.congr_fun (levelUnit_commutator k a b c d) p)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, flagUnit_levelFunction, map_sub] at h ⊢
    rw [h]
    congr 1 <;> split_ifs <;> simp

/-- The Casimir operator at a level. -/
theorem aeval_casimir_levelFunction (k : ℕ) (Q : Polynomial ℂ) (p : EntryPoly n n) :
    Polynomial.aeval (casimirOperator flagUnit) Q (levelFunction k p) =
      levelFunction k (Polynomial.aeval (casimirOperator (levelUnit k)) Q p) := by
  induction Q using Polynomial.induction_on generalizing p with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | monomial j c ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [map_mul _ _ Polynomial.X, Polynomial.aeval_X, Module.End.mul_apply]
    rw [← ih]
    congr 1
    simp [casimirOperator, map_sum]

/-! ### Translations -/

/-- Evaluation after a substitution of rows. -/
theorem eval_rowSubst (A N : Matrix (Fin n) (Fin n) ℂ) (p : EntryPoly n n) :
    eval (fun v => N v.1 v.2) (rowSubst A p) = eval (fun v => (A * N) v.1 v.2) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [rowSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X]
    simp [rowSubst, Matrix.mul_apply]

/-- Nothing is substituted by the identity. -/
theorem rowSubst_one (p : EntryPoly n n) : rowSubst (1 : Matrix (Fin n) (Fin n) ℂ) p = p := by
  suffices rowSubst (n := n) (1 : Matrix (Fin n) (Fin n) ℂ) = AlgHom.id ℂ _ from
    AlgHom.congr_fun this p
  exact algHom_ext fun v => by simp [rowSubst, Matrix.one_apply]

/-- Translations from both sides at a level. -/
def levelTranslate (k : ℕ) (x y : GL (Fin n) ℂ) : Module.End ℂ (EntryPoly n n) :=
  ((x.val.det * y.val.det)⁻¹) ^ k • ((colSubst y.val).comp (rowSubst x.val)).toLinearMap

theorem levelTranslate_apply (k : ℕ) (x y : GL (Fin n) ℂ) (p : EntryPoly n n) :
    levelTranslate k x y p =
      ((x.val.det * y.val.det)⁻¹) ^ k • colSubst y.val (rowSubst x.val p) :=
  rfl

theorem levelFunction_levelTranslate (k : ℕ) (x y g : GL (Fin n) ℂ) (p : EntryPoly n n) :
    (levelFunction k (levelTranslate k x y p)).1 g = (levelFunction k p).1 (x * g * y) := by
  rw [coe_levelFunction, coe_levelFunction, levelTranslate_apply, MvPolynomial.smul_eq_C_mul,
    map_mul, eval_C, eval_colSubst, eval_rowSubst, Units.val_mul, Units.val_mul, Matrix.det_mul,
    Matrix.det_mul, ← Matrix.mul_assoc, ← mul_assoc, ← mul_pow]
  congr 2
  simp only [mul_inv]
  ring

theorem isHomogeneous_levelTranslate (k : ℕ) (x y : GL (Fin n) ℂ) {d : ℕ} {p : EntryPoly n n}
    (hp : p.IsHomogeneous d) : (levelTranslate k x y p).IsHomogeneous d := by
  rw [levelTranslate_apply, MvPolynomial.smul_eq_C_mul, colSubst]
  refine IsHomogeneous.C_mul ?_ _
  rw [← one_mul d]
  exact (isHomogeneous_rowSubst x.val hp).aeval _ fun v => IsHomogeneous.sum _ _ _ fun j _ =>
    (isHomogeneous_X ℂ (v.1, j)).C_mul (y.val j v.2)

/-- A diagonal matrix rescales the matrix units. -/
theorem colDerivation_colSubst_diagonal (c : Fin n → ℂ) (a b : Fin n) (p : EntryPoly n n) :
    c a • colDerivation a b (colSubst (Matrix.diagonal c) p) =
      c b • colSubst (Matrix.diagonal c) (colDerivation a b p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [colSubst]
  | add p q hp hq => simp [map_add, smul_add, hp, hq]
  | mul_X p v hp =>
    have hX : ∀ w : Fin n × Fin n,
        colSubst (Matrix.diagonal c) (X w : EntryPoly n n) = c w.2 • X w := fun w => by
      rw [colSubst_X, Finset.sum_eq_single w.2 (fun j _ hj => by simp [hj]) (by simp)]
      simp [MvPolynomial.smul_eq_C_mul]
    have hXv : c a • colDerivation a b (colSubst (Matrix.diagonal c) (X v : EntryPoly n n)) =
        c b • colSubst (Matrix.diagonal c) (colDerivation a b (X v)) := by
      rw [hX, Derivation.map_smul, colDerivation_X]
      split_ifs with h
      · rw [hX, smul_smul, smul_smul, h, mul_comm]
      · simp
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, smul_add, ← mul_smul_comm,
      hp, hXv]

/-- The translate of a function by two copies. -/
theorem ringRep_levelFunction (a b : Fin ℓ) (h : EquivGroup Unit n ℓ) (k : ℕ) (p : EntryPoly n n) :
    (translationSpace n a b).ringRep h (levelFunction k p) =
      levelFunction k (levelTranslate k (h.2.1 a : GL (Fin n) ℂ)⁻¹ (h.2.1 b) p) :=
  Subtype.ext <| funext fun g => by
    rw [levelFunction_levelTranslate, coe_ringRep]
    exact congrArg (levelFunction k p).1 (by
      show ((h⁻¹).2.1 a : GL (Fin n) ℂ) * g * ((h⁻¹).2.1 b : GL (Fin n) ℂ)⁻¹ = _
      simp)

/-- The matrix units commute with the left translations. -/
theorem flagUnit_ringRep_left (a b : Fin ℓ) (i j : Fin n) {h : EquivGroup Unit n ℓ}
    (hb : h.2.1 b = 1) (f : regularFunctions (Fin n) ℂ) :
    flagUnit i j ((translationSpace n a b).ringRep h f) =
      (translationSpace n a b).ringRep h (flagUnit i j f) := by
  obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
  rw [ringRep_levelFunction, flagUnit_levelFunction, flagUnit_levelFunction, ringRep_levelFunction]
  simp only [hb, levelTranslate_apply]
  congr 1
  simp [levelUnit_apply, map_sub, rowSubst_colDerivation, smul_sub]
  split_ifs <;> simp

/-- The torus rescales the matrix units. -/
theorem flagUnit_ringRep_torus (a b : Fin ℓ) (i j : Fin n) (x : ScaledTorus n ℓ)
    (f : regularFunctions (Fin n) ℂ) :
    flagUnit i j ((translationSpace n a b).ringRep (torusIncl Unit n ℓ x) f) =
      ((x.1 b j * (x.1 b i)⁻¹ : ℂˣ) : ℂ) •
        (translationSpace n a b).ringRep (torusIncl Unit n ℓ x) (flagUnit i j f) := by
  obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
  rw [ringRep_levelFunction, flagUnit_levelFunction, flagUnit_levelFunction, ringRep_levelFunction]
  rw [← map_smul (levelFunction (n := n) k)]
  congr 1
  set X := ((torusIncl Unit n ℓ x).2.1 a : GL (Fin n) ℂ)⁻¹
  have hY : ((torusIncl Unit n ℓ x).2.1 b : GL (Fin n) ℂ).val =
      Matrix.diagonal fun e => (x.1 b e : ℂ) := rfl
  simp only [levelTranslate_apply, hY, levelUnit_apply, map_sub, map_smul,
    rowSubst_colDerivation, smul_sub, Units.val_mul, Units.val_inv_eq_inv_val, smul_smul]
  congr 1
  · have h := colDerivation_colSubst_diagonal (fun e => (x.1 b e : ℂ)) i j (rowSubst X.val p)
    rw [← eq_inv_smul_iff₀ (x.1 b i).ne_zero, smul_smul] at h
    rw [h, smul_smul]
    congr 1
    ring
  · congr 1
    split_ifs with h
    · subst h
      rw [mul_inv_cancel₀ (x.1 b i).ne_zero]
      ring
    · ring

theorem rootDerivation_eq_curveDeriv (S : BorelSpace Unit unitFunctions n ℓ) (r : Root n ℓ)
    (f : S.ring) : S.rootDerivation r f = curveDeriv fun t => S.ringRep (rootSubgroup r t) f :=
  rfl

/-- The matrix units are those of the roots of the right copy. -/
theorem isMatrixUnitAction_flagUnit {a b : Fin ℓ} (hab : a ≠ b) :
    IsMatrixUnitAction (translationSpace n a b).rootDerivation b (flagUnit (n := n)) where
  operator_eq r hr := LinearMap.ext fun f => by
    obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
    have h : ∀ t, (translationSpace n a b).ringRep (rootSubgroup r t) (levelFunction k p) =
        levelFunction k (colSubst (Matrix.transvection r.row r.col t) p) := fun t => by
      have ha' : ((rootSubgroup (G := Unit) r t).2.1 a : GL (Fin n) ℂ) = 1 := by
        simp [rootSubgroup, Function.update_of_ne (show a ≠ r.copy from hr ▸ hab)]
      have hb' : ((rootSubgroup (G := Unit) r t).2.1 b : GL (Fin n) ℂ).val =
          Matrix.transvection r.row r.col t := by
        simp [rootSubgroup, hr]
      rw [ringRep_levelFunction, levelTranslate_apply, ha', inv_one, hb',
        Matrix.det_transvection_of_ne _ _ r.row_lt_col.ne]
      simp [rowSubst_one]
    rw [rootDerivation_eq_curveDeriv, funext h,
      curveDeriv_linearMap (levelFunction k) (curveDeriv_colSubst r.row_lt_col.ne p).1,
      (curveDeriv_colSubst r.row_lt_col.ne p).2, flagUnit_levelFunction, levelUnit_apply,
      if_neg r.row_lt_col.ne, zero_smul, sub_zero]
  commute r hr i j := LinearMap.ext fun f => by
    rw [Module.End.mul_apply, Module.End.mul_apply, rootDerivation_eq_curveDeriv,
      rootDerivation_eq_curveDeriv]
    rw [← curveDeriv_linearMap (flagUnit i j)
      (rootCurve_mem (translationSpace n a b).isRationalRep_ringRep r f)]
    exact congrArg curveDeriv (funext fun t => (flagUnit_ringRep_left a b i j
      (Function.update_of_ne (Ne.symm hr) _ _) f).symm)
  commutator := flagUnit_commutator

/-! ### Degrees -/

/-- The generic determinant is homogeneous. -/
theorem isHomogeneous_det :
    (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det.IsHomogeneous n := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  simpa using (IsHomogeneous.prod Finset.univ
    (fun i => (X (σ i, i) : EntryPoly n n)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _).C_mul
      ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- A polynomial whose multiple by the determinant is homogeneous is homogeneous. -/
theorem isHomogeneous_of_det_mul {q : EntryPoly n n} {e : ℕ}
    (h : ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * q).IsHomogeneous (n + e)) :
    q.IsHomogeneous e := by
  classical
  have key : ∀ i, i ≠ e → homogeneousComponent i q = 0 := fun i hi => by
    refine (mul_eq_zero.1 ?_).resolve_left (Matrix.det_mvPolynomialX_ne_zero (Fin n) ℂ)
    have h1 := homogeneousComponent_of_mem (m := n + i) ((mem_homogeneousSubmodule _ _).2 h)
    rw [if_neg (by omega), ← sum_homogeneousComponent q, Finset.mul_sum, map_sum] at h1
    have h2 : ∀ r, homogeneousComponent (n + i)
        ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * homogeneousComponent r q) =
          if r = i then (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * homogeneousComponent r q
          else 0 := fun r => by
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
        (isHomogeneous_det.mul (homogeneousComponent_isHomogeneous r q)))]
      simp [eq_comm]
    simp only [h2, Finset.sum_ite_eq', Finset.mem_range] at h1
    split_ifs at h1 with hr
    · exact h1
    · rw [homogeneousComponent_eq_zero i q (by omega), mul_zero]
  intro s hs
  by_contra hne
  refine hs ?_
  have := congrArg (coeff s) (key (Finsupp.weight (1 : Fin n × Fin n → ℕ) s) hne)
  rwa [coeff_homogeneousComponent, if_pos (by rw [Finsupp.degree_eq_weight_one]; rfl),
    coeff_zero] at this

/-- The functions of degree `N` at level `k`: the homogeneous polynomials of degree `N + n k` over
`det ^ k`, which is the zero submodule if `N + n k` is negative. -/
def levelPart (N : ℤ) (k : ℕ) : Submodule ℂ (regularFunctions (Fin n) ℂ) :=
  if 0 ≤ N + n * k then
    (homogeneousSubmodule (Fin n × Fin n) ℂ (N + n * k).toNat).map (levelFunction k)
  else ⊥

theorem levelPart_of_nonneg {N : ℤ} {k : ℕ} (h : 0 ≤ N + n * k) : levelPart (n := n) N k =
    (homogeneousSubmodule (Fin n × Fin n) ℂ (N + n * k).toNat).map (levelFunction k) :=
  if_pos h

/-- No function but zero has a degree below the degrees at the level. -/
theorem levelPart_of_neg {N : ℤ} {k : ℕ} (h : N + n * k < 0) : levelPart (n := n) N k = ⊥ :=
  if_neg h.not_ge

instance finiteDimensional_levelPart (N : ℤ) (k : ℕ) :
    FiniteDimensional ℂ (levelPart (n := n) N k) := by
  rcases le_or_gt 0 (N + n * k) with h | h
  · rw [levelPart_of_nonneg h]
    exact Module.Finite.iff_fg.2
      ((homogeneousSubmodule_fg (Fin n × Fin n) ℂ _).map (levelFunction k))
  · rw [levelPart_of_neg h]
    infer_instance

theorem ringRep_mem_levelPart (a b : Fin ℓ) (h : EquivGroup Unit n ℓ) {N : ℤ} {k : ℕ}
    {f : regularFunctions (Fin n) ℂ} (hf : f ∈ levelPart N k) :
    (translationSpace n a b).ringRep h f ∈ levelPart N k := by
  rcases le_or_gt 0 (N + n * k) with hN | hN
  · rw [levelPart_of_nonneg hN] at hf ⊢
    obtain ⟨p, hp, rfl⟩ := hf
    exact ⟨_, isHomogeneous_levelTranslate k _ _ hp, (ringRep_levelFunction a b h k p).symm⟩
  · rw [levelPart_of_neg hN, Submodule.mem_bot] at hf ⊢
    rw [hf, map_zero]

theorem levelPart_mono {N : ℤ} {k k' : ℕ} (hk : k ≤ k') :
    levelPart (n := n) N k ≤ levelPart N k' := by
  rcases lt_or_ge (N + n * k) 0 with hN | hN
  · exact levelPart_of_neg hN ▸ bot_le
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [levelPart_of_nonneg hN, levelPart_of_nonneg (hN.trans (by gcongr))]
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ i * p, ?_, levelFunction_det_pow_mul k i p⟩
  have hd := isHomogeneous_det (n := n)
  have e : (N + n * ((k + i : ℕ) : ℤ)).toNat = n * i + (N + n * k).toNat := by
    push_cast
    rw [show N + (n : ℤ) * (k + i) = ((n * i : ℕ) : ℤ) + (N + n * k) by push_cast; ring]
    omega
  rw [SetLike.mem_coe, mem_homogeneousSubmodule, e]
  exact (hd.pow i).mul hp

/-- Eigenvectors of the right torus lie in high levels of their degree and are eigenvectors of
the diagonal units. -/
theorem eventually_mem_levelPart {ν : Fin n → ℤ} {f : regularFunctions (Fin n) ℂ}
    (hf : ∀ (c : Fin n → ℂˣ) g, f.1 (g * (borelDiag c : GL (Fin n) ℂ)) =
      (∏ i, (c i : ℂ) ^ ν i) * f.1 g) :
    (∃ K, ∀ k, K ≤ k → f ∈ levelPart (∑ i, ν i) k) ∧ ∀ i, flagUnit i i f = (ν i : ℂ) • f := by
  obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
  have hp : ∀ i, levelUnit k i i p = (ν i : ℂ) • p := by
    refine (levelUnit_eq_smul_iff k ν p).2 fun c => levelFunction_injective k (Subtype.ext ?_)
    funext g
    have h := hf c g
    rw [show g * (borelDiag c : GL (Fin n) ℂ) = 1 * g * (borelDiag c : GL (Fin n) ℂ) by
      rw [one_mul], ← levelFunction_levelTranslate] at h
    rw [map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ← h, levelTranslate_apply, Units.val_one,
      rowSubst_one, map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    simp
  refine ⟨?_, fun i => by rw [flagUnit_levelFunction, hp, map_smul]⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨0, fun _ _ => by simp⟩
  obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.2 hp0
  have hdeg : ∀ {s}, s ∈ p.support → ((∑ v, s v : ℕ) : ℤ) = ∑ i, ν i + n * k := fun {s} hs => by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Nat.cast_sum,
      Finset.sum_congr rfl fun a _ => colDegree_eq_of_levelUnit_eq_smul (hp a) hs,
      Finset.sum_add_distrib]
    simp
  have hnn : 0 ≤ ∑ i, ν i + n * k := hdeg hs₀ ▸ Int.natCast_nonneg _
  refine ⟨k, fun k' hk' => levelPart_mono hk' ?_⟩
  rw [levelPart_of_nonneg hnn]
  refine ⟨p, fun {s} hs => ?_, rfl⟩
  rw [← hdeg (mem_support_iff.2 hs), Int.toNat_natCast, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

/-- The character of the right torus on an eigenfunction is algebraic. -/
theorem exists_weight_of_eigenfunction {θ : (Fin n → ℂˣ) → ℂ} {f : regularFunctions (Fin n) ℂ}
    (hf₀ : f ≠ 0) (hf : ∀ c g, f.1 (g * (borelDiag c : GL (Fin n) ℂ)) = θ c * f.1 g) :
    ∃ ν : Fin n → ℤ, ∀ c, θ c = ∏ i, (c i : ℂ) ^ ν i := by
  obtain ⟨k, p, rfl⟩ := exists_levelFunction_eq f
  have hp0 : p ≠ 0 := fun e => hf₀ (by rw [e, map_zero])
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.2 hp0
  refine ⟨fun i => ((∑ t, s (t, i) : ℕ) : ℤ) - k, fun c => ?_⟩
  have h : levelTranslate k 1 (borelDiag c : GL (Fin n) ℂ) p = θ c • p :=
    levelFunction_injective k <| Subtype.ext <| funext fun g => by
      rw [levelFunction_levelTranslate, one_mul, hf, map_smul]
      rfl
  have h2 := congrArg (coeff s) h
  rw [levelTranslate_apply, Units.val_one, rowSubst_one, coeff_smul, coeff_smul, coe_borelDiag,
    coeff_colSubst_diagonal, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h2
  rw [← mul_right_cancel₀ (mem_support_iff.1 hs) h2, Matrix.det_one, one_mul, Matrix.det_diagonal,
    ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_sub₀ (c i).ne_zero, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv, mul_comm]

/-- A power of `P` splits off every polynomial. -/
theorem exists_coprime_split {P M : Polynomial ℂ} (hM : M ≠ 0) :
    ∃ (Q : Polynomial ℂ) (j : ℕ), P ∣ 1 - Q ∧ M ∣ P ^ j * Q := by
  have key : ∀ s : Multiset ℂ, ∃ (Q : Polynomial ℂ) (j : ℕ), P ∣ 1 - Q ∧
      (s.map fun c => Polynomial.X - Polynomial.C c).prod ∣ P ^ j * Q := by
    intro s
    induction s using Multiset.induction with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | cons c s ih =>
      obtain ⟨Q, j, hQ, hdvd⟩ := ih
      rw [Multiset.map_cons, Multiset.prod_cons]
      by_cases hc : P.eval c = 0
      · exact ⟨Q, j + 1, hQ, by
          rw [pow_succ', mul_assoc]
          exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.2 hc) hdvd⟩
      · obtain ⟨T, hT⟩ : Polynomial.X - Polynomial.C c ∣ P - Polynomial.C (P.eval c) :=
          Polynomial.X_sub_C_dvd_sub_C_eval
        refine ⟨Polynomial.C (-(P.eval c)⁻¹) * ((Polynomial.X - Polynomial.C c) * T) * Q, j,
          ?_, ?_⟩
        · have : (1 : Polynomial ℂ) - Polynomial.C (-(P.eval c)⁻¹) *
              ((Polynomial.X - Polynomial.C c) * T) = Polynomial.C (P.eval c)⁻¹ * P := by
            rw [← hT, Polynomial.C_neg]
            have h1 : Polynomial.C (P.eval c)⁻¹ * Polynomial.C (P.eval c) = 1 := by
              rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
            linear_combination -h1
          rw [show (1 : Polynomial ℂ) - Polynomial.C (-(P.eval c)⁻¹) *
              ((Polynomial.X - Polynomial.C c) * T) * Q = (1 - Q) +
              (1 - Polynomial.C (-(P.eval c)⁻¹) * ((Polynomial.X - Polynomial.C c) * T)) * Q by
                ring, this]
          exact dvd_add hQ ((dvd_mul_left P _).mul_right Q)
        · exact (mul_dvd_mul_left (Polynomial.X - Polynomial.C c) hdvd).trans
            ⟨Polynomial.C (-(P.eval c)⁻¹) * T, by ring⟩
  obtain ⟨Q, j, hQ, hdvd⟩ := key M.roots
  refine ⟨Q, j, hQ, ?_⟩
  rw [(IsAlgClosed.splits M).eq_prod_roots,
    (Polynomial.isUnit_C.2 (Polynomial.leadingCoeff_ne_zero.2 hM).isUnit).mul_left_dvd]
  exact hdvd

/-- **Representatives.** A polynomial in the Casimir operator congruent to `1` modulo `P` maps a
level into a fixed one. -/
theorem exists_flag_representatives (N : ℤ) {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ k₀ : ℕ, ∀ K, k₀ ≤ K → ∃ Q : Polynomial ℂ, P ∣ 1 - Q ∧ ∀ f ∈ levelPart (n := n) N K,
      Polynomial.aeval (casimirOperator flagUnit) Q f ∈ levelPart (n := n) N k₀ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, fun K _ => ⟨1, by simp, fun f hf => ?_⟩⟩
    rw [map_one, Module.End.one_apply]
    rcases lt_or_ge N 0 with hN | hN
    · rw [levelPart_of_neg (by simpa using hN)] at hf
      exact (Submodule.mem_bot ℂ).1 hf ▸ zero_mem _
    rw [levelPart_of_nonneg (by simpa using hN)] at hf ⊢
    obtain ⟨p, hp, rfl⟩ := hf
    refine ⟨p, ?_, Subtype.ext (funext fun g => by simp [coe_levelFunction, Matrix.det_fin_zero])⟩
    simpa using hp
  obtain ⟨k₁, hk₁⟩ := exists_forall_det_dvd hn N hP
  set k₀ := max k₁ N.natAbs
  have hnn : ∀ k, k₀ ≤ k → 0 ≤ N + n * k := fun k hk => by
    have h1 : (k : ℤ) ≤ n * k := le_mul_of_one_le_left (by omega) (by omega)
    have h2 := (le_max_right _ _).trans hk
    omega
  refine ⟨k₀, fun K hK => ?_⟩
  set d := (N + n * K).toNat
  have : Module.Finite ℂ (homogeneousSubmodule (Fin n × Fin n) ℂ d) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Fin n × Fin n) ℂ d)
  let C : Module.End ℂ (homogeneousSubmodule (Fin n × Fin n) ℂ d) :=
    (casimirOperator (levelUnit K)).restrict fun p hp => isHomogeneous_casimir_levelUnit K hp
  obtain ⟨Q, j, hQ, hdvd⟩ := exists_coprime_split (P := P)
    (minpoly.ne_zero (IsIntegral.of_finite ℂ C))
  refine ⟨Q, hQ, ?_⟩
  have hC : ∀ (R : Polynomial ℂ) (p : homogeneousSubmodule (Fin n × Fin n) ℂ d),
      (Polynomial.aeval C R p).1 = Polynomial.aeval (casimirOperator (levelUnit K)) R p.1 := by
    intro R
    induction R using Polynomial.induction_on with
    | C c => intro p; simp
    | add P Q hP hQ => intro p; simp [map_add, hP, hQ]
    | monomial i c ih =>
      intro p
      rw [pow_succ, ← mul_assoc]
      simp only [map_mul _ _ Polynomial.X, Polynomial.aeval_X, Module.End.mul_apply, ih]
      rfl
  have hkill : ∀ p : EntryPoly n n, p.IsHomogeneous d →
      Polynomial.aeval (casimirOperator (levelUnit K)) (P ^ j)
        (Polynomial.aeval (casimirOperator (levelUnit K)) Q p) = 0 := fun p hp => by
    obtain ⟨R, hR⟩ := hdvd
    rw [← Module.End.mul_apply, ← map_mul, ← hC _ ⟨p, (mem_homogeneousSubmodule _ _).2 hp⟩]
    have h0 : Polynomial.aeval C (P ^ j * Q) = 0 := by
      rw [hR, map_mul,
        show Polynomial.aeval C (minpoly ℂ C) = 0 from minpoly.aeval ℂ C, zero_mul]
    rw [h0]
    rfl
  have hhom : ∀ p : EntryPoly n n, p.IsHomogeneous d →
      (Polynomial.aeval (casimirOperator (levelUnit K)) Q p).IsHomogeneous d := fun p hp =>
    hC Q ⟨p, hp⟩ ▸ (Polynomial.aeval C Q ⟨p, hp⟩).2
  have descend : ∀ k, k₀ ≤ k → ∀ p : EntryPoly n n, p.IsHomogeneous (N + n * k).toNat →
      Polynomial.aeval (casimirOperator (levelUnit k)) (P ^ j) p = 0 →
        levelFunction k p ∈ levelPart (n := n) N k₀ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun p hp _ => levelPart_of_nonneg (hnn k₀ le_rfl) ▸ ⟨p, hp, rfl⟩
    | succ k hk ih =>
      intro p hp hp0
      obtain ⟨q, hq⟩ := hk₁ (k + 1) (N + n * (k + 1 : ℕ)).toNat
        (((le_max_left _ _).trans hk).trans k.le_succ)
        (Int.toNat_of_nonneg (hnn _ (hk.trans k.le_succ))) p hp ⟨j, hp0⟩
      have hdet₀ : (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ≠ 0 :=
        Matrix.det_mvPolynomialX_ne_zero _ _
      rw [hq, levelFunction_det_mul]
      refine ih q ?_ (mul_left_cancel₀ hdet₀ ?_)
      · refine isHomogeneous_of_det_mul (hq ▸ ?_)
        convert hp using 1
        push_cast
        rw [show N + (n : ℤ) * (k + 1) = (n : ℤ) + (N + n * k) by ring]
        have := hnn k hk
        omega
      · rw [mul_zero, ← hp0, hq]
        have h : levelFunction k (Polynomial.aeval (casimirOperator (levelUnit k)) (P ^ j) q) =
            levelFunction (k + 1) (Polynomial.aeval (casimirOperator (levelUnit (k + 1))) (P ^ j)
              ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * q)) := by
          rw [← aeval_casimir_levelFunction, ← aeval_casimir_levelFunction, levelFunction_det_mul]
        rw [← levelFunction_det_mul] at h
        exact levelFunction_injective (k + 1) h
  rw [levelPart_of_nonneg (hnn K hK)]
  rintro _ ⟨p, hp, rfl⟩
  rw [aeval_casimir_levelFunction]
  exact descend K hK _ (hhom p hp) (hkill p hp)

end OblomkovRozansky
