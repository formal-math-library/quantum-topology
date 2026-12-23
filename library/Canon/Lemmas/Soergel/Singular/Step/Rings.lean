import Canon.Lemmas.Soergel.Singular.Step.Hom

/-!
# The rings of two crossings in a row

A strand of colour `a` crosses strands of colours `c` and `1`.  For the terms `M_i` and `M_j` of
the two crossings, `j = 0, 1`, the tensor product over the ring in between is `M_i` of the first
crossing with two further variables `β` and `γ`, the single left and right roots, subject to
`(γ - β) E γ = 0` (`Soergel.Singular.StepZero`) or to `E γ = 0` (`Soergel.Singular.StepOne`),
`E` being the right polynomial of size `a` of the first crossing.  They are compared with `M_i` of
the crossing of colours `a` and `c + 1` with a root `γ` of its right polynomial of size `c + 1`
(`Soergel.Singular.StepTarget`).  All three receive the variables of `R^{a, c+1}` and of
`R^{c, 1, a}` (`Soergel.Singular.StepVar`).

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.adjoin_stepScalar_sup_stepFree`,
  `Soergel.Singular.adjoin_targetScalar_sup_targetFree`: the scalars and the coefficients of the
  common alphabet, with `β`, generate.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

/-- The variables of `R^{a, c+1}` and of `R^{c, 1, a}`. -/
abbrev StepVar (a c : ℕ) : Type := (Fin a ⊕ Fin (c + 1)) ⊕ (Fin c ⊕ Fin a ⊕ Unit)

variable {k : Type} [CommRing k] {a c i : ℕ} {U : Type*} [CommRing U]

/-- The values of the variables: the coefficients of the two left and the two right polynomials
and the single right root. -/
def stepImage (A B C' D : U[X]) (γ : U) : StepVar a c → U :=
  Sum.elim (Sum.elim (fun r => A.coeff r) fun r => B.coeff r)
    (Sum.elim (fun r => C'.coeff r) (Sum.elim (fun r => D.coeff r) fun _ => γ))

theorem map_stepImage {V : Type*} [CommRing V] (φ : U →+* V) (A B C' D : U[X]) (γ : U)
    (x : StepVar a c) :
    φ (stepImage A B C' D γ x) =
      stepImage (A.map φ) (B.map φ) (C'.map φ) (D.map φ) (φ γ) x := by
  rcases x with (r | r) | r | r | r <;> simp [stepImage]

theorem stepImage_congr {A B C' D A' B' C'' D' : U[X]} {γ γ' : U} (hA : A = A') (hB : B = B')
    (hC : C' = C'') (hD : D = D') (hγ : γ = γ') (x : StepVar a c) :
    stepImage A B C' D γ x = stepImage A' B' C'' D' γ' x := by
  rw [hA, hB, hC, hD, hγ]

variable [Algebra k U]

/-- A monic polynomial whose lower coefficients lie in a subalgebra. -/
theorem mem_coeffsIn_of_hasTop {V : Subalgebra k U} {n : ℕ} {F : U[X]} (hF : HasTop n F)
    (h : ∀ r : Fin n, F.coeff r ∈ V) : F ∈ coeffsIn k V :=
  monicOf_coeff hF ▸ monicOf_mem_coeffsIn k h

/-- The quotient of a product by a monic factor. -/
theorem mul_divByMonic_left {F G : U[X]} (hF : F.Monic) : (F * G) /ₘ F = G := by
  nontriviality U
  exact (div_modByMonic_unique G 0 hF
    ⟨zero_add _, by rw [degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hF.ne_zero)⟩).1

/-- A subalgebra with the coefficients of the scalars and of the free polynomial contains those
of the three factors. -/
theorem factors_mem_coeffsIn {V : Subalgebra k U} {Y A C' D : U[X]} {n m : ℕ} (hY : HasTop i Y)
    (hA : HasTop n A) (hC : HasTop m C') (hD : HasTop a D)
    (hYV : ∀ r : Fin i, Y.coeff r ∈ V) (hAV : ∀ r : Fin (i + n), (Y * A).coeff r ∈ V)
    (hCV : ∀ r : Fin (i + m), (Y * C').coeff r ∈ V) (hDV : ∀ r : Fin a, D.coeff r ∈ V) :
    Y ∈ coeffsIn k V ∧ A ∈ coeffsIn k V ∧ C' ∈ coeffsIn k V ∧ D ∈ coeffsIn k V := by
  have h1 := mem_coeffsIn_of_hasTop hY hYV
  refine ⟨h1, ?_, ?_, mem_coeffsIn_of_hasTop hD hDV⟩
  · exact mul_divByMonic_left hY.monic (G := A) ▸
      divByMonic_mem_coeffsIn k (mem_coeffsIn_of_hasTop (hY.mul hA) hAV) h1 hY.monic
  · exact mul_divByMonic_left hY.monic (G := C') ▸
      divByMonic_mem_coeffsIn k (mem_coeffsIn_of_hasTop (hY.mul hC) hCV) h1 hY.monic


/-! ### The rings of the terms `j = 0` and `j = 1` -/

/-- The generators: those of `M_i` of the first crossing, and the roots `β` and `γ`. -/
abbrev StepGen (a c i : ℕ) : Type := SquareGen a c i ⊕ Bool

/-- The degrees of the generators. -/
def stepWeight (a c i : ℕ) : StepGen a c i → ℤ :=
  Sum.elim (squareWeight a c i) fun _ => 2

variable (k a c i)

/-- The value `E γ`, before dividing by the relations. -/
def oneRel : MvPolynomial (StepGen a c i) k :=
  ((freePoly k a c i .rightSecond).map (MvPolynomial.rename Sum.inl).toRingHom).eval
    (MvPolynomial.X (.inr true))

/-- The value `(γ - β) E γ`, before dividing by the relations. -/
def zeroRel : MvPolynomial (StepGen a c i) k :=
  (MvPolynomial.X (.inr true) - MvPolynomial.X (.inr false)) * oneRel k a c i

/-- The relations of `M_i` and one further relation. -/
def stepIdeal (r : MvPolynomial (StepGen a c i) k) : Ideal (MvPolynomial (StepGen a c i) k) :=
  (squareIdeal k a c i).map
      (MvPolynomial.rename Sum.inl : MvPolynomial (SquareGen a c i) k →ₐ[k] _) ⊔
    Ideal.span {r}

/-- `M_i` with the roots `β` and `γ` subject to the relation `r`. -/
abbrev StepRing (r : MvPolynomial (StepGen a c i) k) : Type :=
  MvPolynomial (StepGen a c i) k ⧸ stepIdeal k a c i r

/-- The ring of the two crossings at `j = 0`. -/
abbrev StepZero : Type := StepRing k a c i (zeroRel k a c i)

/-- The ring of the two crossings at `j = 1`. -/
abbrev StepOne : Type := StepRing k a c i (oneRel k a c i)

variable {k a c i} (r : MvPolynomial (StepGen a c i) k)

/-- The ring of the first crossing maps to the ring of two crossings. -/
def stepIncl : SquareRing k a c i →ₐ[k] StepRing k a c i r :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ k (stepIdeal k a c i r)).comp (MvPolynomial.rename Sum.inl))
    fun _ hf => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

theorem stepIncl_mk (f : MvPolynomial (SquareGen a c i) k) :
    stepIncl r (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl f) := rfl

/-- The single left root. -/
def stepBeta : StepRing k a c i r := Ideal.Quotient.mk _ (MvPolynomial.X (.inr false))

/-- The single right root. -/
def stepGamma : StepRing k a c i r := Ideal.Quotient.mk _ (MvPolynomial.X (.inr true))

/-- A polynomial of the first crossing over the ring of two crossings. -/
def stepPoly {n : ℕ} (g : Fin n → SquareGen a c i) : (StepRing k a c i r)[X] :=
  (squarePoly k a c i g).map (stepIncl r).toRingHom

theorem hasTop_stepPoly {n : ℕ} (g : Fin n → SquareGen a c i) : HasTop n (stepPoly r g) :=
  (hasTop_squarePoly k g).map _

theorem stepPoly_relation :
    stepPoly r (SquareGen.leftFirst : Fin (a - i) → SquareGen a c i) * stepPoly r .leftSecond =
      stepPoly r .rightFirst * stepPoly r .rightSecond := by
  simp only [stepPoly, ← Polynomial.map_mul, squarePoly_relation]

theorem eval_stepPoly_gamma :
    (stepPoly r (SquareGen.rightSecond : Fin a → SquareGen a c i)).eval (stepGamma r) =
      Ideal.Quotient.mk _ (oneRel k a c i) := by
  rw [oneRel, stepGamma, ← eval_map_apply, Polynomial.map_map, stepPoly, ← map_mk_freePoly,
    Polynomial.map_map]
  rfl

theorem eval_stepPoly_gamma_one :
    (stepPoly (oneRel k a c i) (SquareGen.rightSecond : Fin a → SquareGen a c i)).eval
      (stepGamma (oneRel k a c i)) = 0 := by
  rw [eval_stepPoly_gamma, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem eval_stepPoly_gamma_zero :
    ((Polynomial.X - Polynomial.C (stepBeta (zeroRel k a c i))) *
      stepPoly (zeroRel k a c i) (SquareGen.rightSecond : Fin a → SquareGen a c i)).eval
        (stepGamma (zeroRel k a c i)) = 0 := by
  rw [eval_mul, eval_sub, eval_X, eval_C, eval_stepPoly_gamma, stepGamma, stepBeta, ← map_sub,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

variable (k a c i)

/-- The right polynomial of size `a` at `j = 0`. -/
def zeroD : (StepZero k a c i)[X] :=
  (Polynomial.X - Polynomial.C (stepBeta _)) * stepPoly _ SquareGen.rightSecond /ₘ
    (Polynomial.X - Polynomial.C (stepGamma _))

theorem X_sub_C_mul_zeroD :
    (Polynomial.X - Polynomial.C (stepGamma _)) * zeroD k a c i =
      (Polynomial.X - Polynomial.C (stepBeta _)) * stepPoly _ SquareGen.rightSecond :=
  mul_divByMonic_eq_iff_isRoot.mpr eval_stepPoly_gamma_zero

theorem hasTop_zeroD : HasTop a (zeroD k a c i) :=
  HasTop.divByMonic_X_sub_C (add_comm 1 a ▸ (hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)) _

/-- The quotient `E / (T - γ)` at `j = 1`. -/
def oneE : (StepOne k a c i)[X] :=
  stepPoly _ SquareGen.rightSecond /ₘ (Polynomial.X - Polynomial.C (stepGamma _))

theorem X_sub_C_mul_oneE :
    (Polynomial.X - Polynomial.C (stepGamma _)) * oneE k a c i =
      stepPoly _ SquareGen.rightSecond :=
  mul_divByMonic_eq_iff_isRoot.mpr eval_stepPoly_gamma_one

theorem hasTop_oneE (ha : 0 < a) : HasTop (a - 1) (oneE k a c i) := by
  refine HasTop.divByMonic_X_sub_C ?_ _
  rw [Nat.sub_add_cancel ha]
  exact hasTop_stepPoly _ _

/-- The right polynomial of size `a` at `j = 1`. -/
def oneD : (StepOne k a c i)[X] :=
  oneE k a c i * (Polynomial.X - Polynomial.C (stepBeta _))

theorem hasTop_oneD (ha : 0 < a) : HasTop a (oneD k a c i) := by
  have h := (hasTop_oneE k a c i ha).mul (hasTop_X_sub_C (stepBeta (oneRel k a c i)))
  rwa [Nat.sub_add_cancel ha] at h

variable {k a c i}

/-- The values of the variables, given the right polynomial of size `a`. -/
def stepScalar (D : (StepRing k a c i r)[X]) : StepVar a c → StepRing k a c i r :=
  stepImage (stepPoly r .common * stepPoly r .leftFirst)
    (stepPoly r .leftSecond * (Polynomial.X - Polynomial.C (stepBeta r)))
    (stepPoly r .common * stepPoly r .rightFirst) D (stepGamma r)

/-- The values of the variables at `j = 0`. -/
abbrev zeroScalar : StepVar a c → StepZero k a c i := stepScalar _ (zeroD k a c i)

/-- The values of the variables at `j = 1`. -/
abbrev oneScalar : StepVar a c → StepOne k a c i := stepScalar _ (oneD k a c i)

/-- The subalgebra of the coefficients of the common alphabet and `β`. -/
def stepFree : Subalgebra k (StepRing k a c i r) :=
  Algebra.adjoin k (Set.range (fun t : Fin i => (stepPoly r .common).coeff t) ∪ {stepBeta r})

/-- A subalgebra is everything when it has the coefficients of the five polynomials and the two
roots. -/
theorem stepRing_subalgebra_eq_top {V : Subalgebra k (StepRing k a c i r)}
    (hY : stepPoly r (SquareGen.common : Fin i → SquareGen a c i) ∈ coeffsIn k V)
    (hA : stepPoly r (SquareGen.leftFirst : Fin (a - i) → SquareGen a c i) ∈ coeffsIn k V)
    (hB : stepPoly r (SquareGen.leftSecond : Fin c → SquareGen a c i) ∈ coeffsIn k V)
    (hC : stepPoly r (SquareGen.rightFirst : Fin (c - i) → SquareGen a c i) ∈ coeffsIn k V)
    (hD : stepPoly r (SquareGen.rightSecond : Fin a → SquareGen a c i) ∈ coeffsIn k V)
    (hβ : stepBeta r ∈ V) (hγ : stepGamma r ∈ V) : V = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C t => exact V.algebraMap_mem t
  | add f g hf hg => rw [map_add]; exact add_mem (hf trivial) (hg trivial)
  | mul_X f g hf =>
    rw [map_mul]
    refine mul_mem (hf trivial) ?_
    rcases g with g | b
    · have h := squareRing_map_mem k hY hA hB hC hD (Ideal.Quotient.mk _ (MvPolynomial.X g))
      rw [stepIncl_mk, MvPolynomial.rename_X] at h
      exact h
    · cases b
      exacts [hβ, hγ]

/-- **The scalars, the common alphabet and `β` generate the ring of two crossings**, when the
right polynomial of the first crossing can be recovered from that of the two. -/
theorem adjoin_stepScalar_sup_stepFree (ha : i ≤ a) (hc : i ≤ c) {D : (StepRing k a c i r)[X]}
    (hD : HasTop a D)
    (hE : ∀ V : Subalgebra k (StepRing k a c i r), D ∈ coeffsIn k V → stepBeta r ∈ V →
      stepGamma r ∈ V → stepPoly r SquareGen.rightSecond ∈ coeffsIn k V) :
    Algebra.adjoin k (Set.range (stepScalar r D)) ⊔ stepFree r = ⊤ := by
  set V := Algebra.adjoin k (Set.range (stepScalar r D)) ⊔ stepFree r
  have hs : ∀ x, stepScalar r D x ∈ V := fun x =>
    Algebra.mem_sup_left (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hf : ∀ x ∈ Set.range (fun t : Fin i => (stepPoly r .common).coeff t) ∪ {stepBeta r},
      x ∈ V := fun x hx => Algebra.mem_sup_right (Algebra.subset_adjoin hx)
  have hβ : stepBeta r ∈ V := hf _ (Or.inr rfl)
  have hγ : stepGamma r ∈ V := hs (.inr (.inr (.inr ())))
  obtain ⟨hY, hA, hC, hD'⟩ := factors_mem_coeffsIn (hasTop_stepPoly r .common)
    (hasTop_stepPoly r .leftFirst) (hasTop_stepPoly r .rightFirst) hD
    (fun t => hf _ (Or.inl ⟨t, rfl⟩))
    (fun t => hs (.inl (.inl (Fin.cast (by omega) t))))
    (fun t => hs (.inr (.inl (Fin.cast (by omega) t))))
    (fun t => hs (.inr (.inr (.inl t))))
  have hB' := mem_coeffsIn_of_hasTop ((hasTop_stepPoly r SquareGen.leftSecond).mul
    (hasTop_X_sub_C (stepBeta r))) fun t => hs (.inl (.inr t))
  refine stepRing_subalgebra_eq_top r hY hA ?_ hC (hE V hD' hβ hγ) hβ hγ
  have := divByMonic_mem_coeffsIn k hB' (X_sub_C_mem_coeffsIn k hβ) (monic_X_sub_C _)
  rwa [mul_comm, mul_divByMonic_left (monic_X_sub_C _)] at this

variable (k) in
/-- **The scalars, the common alphabet and `β` generate the ring at `j = 0`.** -/
theorem adjoin_zeroScalar_sup_stepFree (ha : i ≤ a) (hc : i ≤ c) :
    Algebra.adjoin k (Set.range (zeroScalar (k := k) (a := a) (c := c) (i := i))) ⊔ stepFree _ =
      ⊤ := by
  refine adjoin_stepScalar_sup_stepFree _ ha hc (hasTop_zeroD k a c i) fun V hD hβ hγ => ?_
  have := divByMonic_mem_coeffsIn k (mul_mem (X_sub_C_mem_coeffsIn k hγ) hD)
    (X_sub_C_mem_coeffsIn k hβ) (monic_X_sub_C _)
  rwa [X_sub_C_mul_zeroD, mul_divByMonic_left (monic_X_sub_C _)] at this

variable (k) in
/-- **The scalars, the common alphabet and `β` generate the ring at `j = 1`.** -/
theorem adjoin_oneScalar_sup_stepFree (ha₀ : 0 < a) (ha : i ≤ a) (hc : i ≤ c) :
    Algebra.adjoin k (Set.range (oneScalar (k := k) (a := a) (c := c) (i := i))) ⊔ stepFree _ =
      ⊤ := by
  refine adjoin_stepScalar_sup_stepFree _ ha hc (hasTop_oneD k a c i ha₀)
    fun V hD hβ hγ => ?_
  rw [← X_sub_C_mul_oneE]
  refine mul_mem (X_sub_C_mem_coeffsIn k hγ) ?_
  have := divByMonic_mem_coeffsIn k hD (X_sub_C_mem_coeffsIn k hβ) (monic_X_sub_C _)
  rwa [oneD, mul_comm (oneE k a c i), mul_divByMonic_left (monic_X_sub_C _)] at this

/-! ### The ring of the crossing of colours `a` and `c + 1` -/

variable (k a c i)

/-- The right polynomial of size `c + 1` of `M_i`. -/
abbrev targetRel : (SquareRing k a (c + 1) i)[X] :=
  squarePoly k a (c + 1) i .common * squarePoly k a (c + 1) i .rightFirst

/-- `M_i` of colours `a` and `c + 1` with a root of the right polynomial of size `c + 1`. -/
abbrev StepTarget : Type := AdjoinRoot (targetRel k a c i)

/-- The root. -/
def targetGamma : StepTarget k a c i := AdjoinRoot.root _

variable {a c i}

/-- A polynomial of `M_i` over the ring with the root. -/
def targetPoly {n : ℕ} (g : Fin n → SquareGen a (c + 1) i) : (StepTarget k a c i)[X] :=
  (squarePoly k a (c + 1) i g).map (algebraMap _ _)

theorem hasTop_targetPoly {n : ℕ} (g : Fin n → SquareGen a (c + 1) i) :
    HasTop n (targetPoly k g) :=
  (hasTop_squarePoly k g).map _

theorem targetPoly_relation :
    targetPoly k (SquareGen.leftFirst : Fin (a - i) → SquareGen a (c + 1) i) *
        targetPoly k .leftSecond =
      targetPoly k .rightFirst * targetPoly k .rightSecond := by
  simp only [targetPoly, ← Polynomial.map_mul, squarePoly_relation]

variable (a c i)

/-- The right polynomial of size `c`. -/
def targetC : (StepTarget k a c i)[X] :=
  targetPoly k .common * targetPoly k .rightFirst /ₘ
    (Polynomial.X - Polynomial.C (targetGamma k a c i))

theorem eval_targetGamma :
    (targetPoly k .common * targetPoly k .rightFirst).eval (targetGamma k a c i) = 0 := by
  simp only [targetPoly, ← Polynomial.map_mul, eval_map, AdjoinRoot.algebraMap_eq, targetGamma,
    AdjoinRoot.eval₂_root]

theorem X_sub_C_mul_targetC :
    (Polynomial.X - Polynomial.C (targetGamma k a c i)) * targetC k a c i =
      targetPoly k .common * targetPoly k .rightFirst :=
  mul_divByMonic_eq_iff_isRoot.mpr (eval_targetGamma k a c i)

theorem hasTop_targetC (hc : i ≤ c + 1) : HasTop c (targetC k a c i) := by
  refine HasTop.divByMonic_X_sub_C ?_ _
  have h := (hasTop_targetPoly k (a := a) (c := c) (i := i) .common).mul
    (hasTop_targetPoly k SquareGen.rightFirst)
  rwa [Nat.add_sub_cancel' hc] at h

/-- The values of the variables on `M_i` with the root. -/
def targetScalar : StepVar a c → StepTarget k a c i :=
  stepImage (targetPoly k .common * targetPoly k .leftFirst) (targetPoly k .leftSecond)
    (targetC k a c i) (targetPoly k .rightSecond) (targetGamma k a c i)

/-- The subalgebra of the coefficients of the common alphabet. -/
def targetFree : Subalgebra k (StepTarget k a c i) :=
  Algebra.adjoin k (Set.range fun r : Fin i => (targetPoly k .common).coeff r)

variable {a c i}

/-- **The scalars and the common alphabet generate `M_i` with the root.** -/
theorem adjoin_targetScalar_sup_targetFree (ha : i ≤ a) (hc : i ≤ c + 1) :
    Algebra.adjoin k (Set.range (targetScalar k a c i)) ⊔ targetFree k a c i = ⊤ := by
  set V := Algebra.adjoin k (Set.range (targetScalar k a c i)) ⊔ targetFree k a c i
  have hs : ∀ x, targetScalar k a c i x ∈ V := fun x =>
    Algebra.mem_sup_left (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hγ : targetGamma k a c i ∈ V := hs (.inr (.inr (.inr ())))
  have hY := mem_coeffsIn_of_hasTop (hasTop_targetPoly k (a := a) (c := c) (i := i) .common)
    fun r => (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨r, rfl⟩) : _ ∈ V)
  have hA' := mem_coeffsIn_of_hasTop ((hasTop_targetPoly k (a := a) (c := c) (i := i) .common).mul
    (hasTop_targetPoly k SquareGen.leftFirst))
    fun r => hs (.inl (.inl (Fin.cast (by omega) r)))
  have hC' : targetPoly k .common * targetPoly k .rightFirst ∈ coeffsIn k V := by
    rw [← X_sub_C_mul_targetC]
    exact mul_mem (X_sub_C_mem_coeffsIn k hγ)
      (mem_coeffsIn_of_hasTop (hasTop_targetC k a c i hc) fun r => hs (.inr (.inl r)))
  refine top_unique fun x hx => ?_
  clear hx
  induction x using AdjoinRoot.induction_on with
  | ih F =>
    induction F using Polynomial.induction_on' with
    | add F G hF hG => rw [map_add]; exact add_mem hF hG
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine mul_mem ?_ (pow_mem hγ n)
      refine squareRing_map_mem k (φ := IsScalarTower.toAlgHom k (SquareRing k a (c + 1) i)
        (StepTarget k a c i)) hY ?_
        (mem_coeffsIn_of_hasTop (hasTop_targetPoly k SquareGen.leftSecond)
          fun r => hs (.inl (.inr r))) ?_
        (mem_coeffsIn_of_hasTop (hasTop_targetPoly k SquareGen.rightSecond)
          fun r => hs (.inr (.inr (.inl r)))) r
      · have := divByMonic_mem_coeffsIn k hA' hY (hasTop_targetPoly k _).monic
        rwa [mul_divByMonic_left (hasTop_targetPoly k _).monic] at this
      · have := divByMonic_mem_coeffsIn k hC' hY (hasTop_targetPoly k _).monic
        rwa [mul_divByMonic_left (hasTop_targetPoly k _).monic] at this

/-! ### Homomorphisms -/

variable {k}

/-- A homomorphism out of the ring of two crossings. -/
def stepHom (H : SquareRing k a c i →ₐ[k] U) (β γ : U)
    (h : MvPolynomial.aeval (Sum.elim (fun g => H (Ideal.Quotient.mk _ (MvPolynomial.X g)))
      fun b => bif b then γ else β) r = 0) : StepRing k a c i r →ₐ[k] U :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval (Sum.elim (fun g => H (Ideal.Quotient.mk _ (MvPolynomial.X g)))
      fun b => bif b then γ else β)) (by
    intro f hf
    refine (show stepIdeal k a c i r ≤ RingHom.ker _ from sup_le ?_ ?_) hf
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_rename, Sum.elim_comp_inl]
      have e : MvPolynomial.aeval (fun g => H (Ideal.Quotient.mk _ (MvPolynomial.X g))) =
          H.comp (Ideal.Quotient.mkₐ k (squareIdeal k a c i)) :=
        MvPolynomial.algHom_ext fun g => by simp
      rw [e, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hg,
        map_zero]
    · rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker])

theorem stepHom_mk (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h)
    (f : MvPolynomial (StepGen a c i) k) :
    stepHom r H β γ h (Ideal.Quotient.mk _ f) =
      MvPolynomial.aeval (Sum.elim (fun g => H (Ideal.Quotient.mk _ (MvPolynomial.X g)))
        fun b => bif b then γ else β) f := rfl

theorem stepHom_beta (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) :
    stepHom r H β γ h (stepBeta r) = β := by
  simp [stepHom_mk, stepBeta]

theorem stepHom_gamma (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) :
    stepHom r H β γ h (stepGamma r) = γ := by
  simp [stepHom_mk, stepGamma]

theorem stepHom_comp_stepIncl (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) :
    (stepHom r H β γ h).comp (stepIncl r) = H :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun g => by
    simp [stepHom_mk, stepIncl_mk])

theorem map_stepHom (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) {n : ℕ}
    (g : Fin n → SquareGen a c i) :
    (stepPoly r g).map (stepHom r H β γ h).toRingHom = (squarePoly k a c i g).map H.toRingHom := by
  rw [stepPoly, Polynomial.map_map]
  conv_rhs => rw [← stepHom_comp_stepIncl r H β γ h]
  rfl

theorem aeval_oneRel (H : SquareRing k a c i →ₐ[k] U) (β γ : U) :
    MvPolynomial.aeval (Sum.elim (fun g => H (Ideal.Quotient.mk _ (MvPolynomial.X g)))
      fun b => bif b then γ else β) (oneRel k a c i) =
      ((squarePoly k a c i .rightSecond).map H.toRingHom).eval γ := by
  rw [oneRel, ← AlgHom.coe_toRingHom, ← eval_map_apply, Polynomial.map_map,
    ← map_mk_freePoly, Polynomial.map_map]
  congr 2
  · simp
  · refine MvPolynomial.ringHom_ext (fun t => ?_) fun g => ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, MvPolynomial.aeval_C]
      exact (H.commutes t).symm
    · simp

/-- A homomorphism out of the ring at `j = 0`. -/
def zeroHom (H : SquareRing k a c i →ₐ[k] U) (β γ : U)
    (h : ((Polynomial.X - Polynomial.C β) *
      (squarePoly k a c i .rightSecond).map H.toRingHom).eval γ = 0) :
    StepZero k a c i →ₐ[k] U :=
  stepHom _ H β γ (by
    rw [eval_mul, eval_sub, eval_X, eval_C] at h
    rw [zeroRel, map_mul, map_sub, aeval_oneRel]
    simpa using h)

/-- A homomorphism out of the ring at `j = 1`. -/
def oneHom (H : SquareRing k a c i →ₐ[k] U) (β γ : U)
    (h : ((squarePoly k a c i .rightSecond).map H.toRingHom).eval γ = 0) :
    StepOne k a c i →ₐ[k] U :=
  stepHom _ H β γ ((aeval_oneRel H β γ).trans h)

/-- A homomorphism out of `M_i` with the root. -/
def targetHom (H : SquareRing k a (c + 1) i →ₐ[k] U) (γ : U)
    (h : ((squarePoly k a (c + 1) i .common * squarePoly k a (c + 1) i .rightFirst).map
      H.toRingHom).eval γ = 0) : StepTarget k a c i →ₐ[k] U :=
  AdjoinRoot.liftAlgHom _ H γ (by rw [eval₂_eq_eval_map]; exact h)

theorem targetHom_gamma (H : SquareRing k a (c + 1) i →ₐ[k] U) (γ : U) (h) :
    targetHom H γ h (targetGamma k a c i) = γ := by
  simp [targetHom, targetGamma]

theorem map_targetHom (H : SquareRing k a (c + 1) i →ₐ[k] U) (γ : U) (h) {n : ℕ}
    (g : Fin n → SquareGen a (c + 1) i) :
    (targetPoly k g).map (targetHom H γ h).toRingHom =
      (squarePoly k a (c + 1) i g).map H.toRingHom := by
  rw [targetPoly, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq]
  simp [targetHom]

end Soergel.Singular
