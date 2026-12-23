import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RepresentationTheory.CellAction.Weights
import Canon.Lemmas.Soergel.Cartan.Reflection
import Canon.RingTheory.NilHecke.Polynomial

/-!
# Demazure operators of simple reflections

The official divided difference `MvPolynomial.demazure` exchanges two neighbouring variables. Two
proofs use the operator `f ↦ (f - s f) / α` of a simple reflection `s` with root `α` on other
polynomial rings: `Soergel.oddPart`, half of it, on the polynomials in the simple roots of a Cartan
datum, and `CellAction.Weights.demazure` on the polynomials in fundamental weights.

For every root both are the official divided difference of two variables, with coefficients in the
polynomials fixed by `s`. In type `A` they are the official operators of all pairs of neighbouring
variables at once.

## Main results

* `oddPart_aeval` and `surjective_aeval_root`, `aeval_oddPart_typeA` and
  `injective_aeval_X_succ_sub`: these statements for `Soergel.oddPart`.
* `weights_demazure_aeval` and `surjective_aeval_weight`, `weights_demazure_typeA` and
  `surjective_aeval_weightDiff`: these statements for `CellAction.Weights.demazure`.
-/

noncomputable section

open Equiv MvPolynomial QuantumGroup

namespace Published3.Links.Demazure

section General

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {n : ℕ}

/-- Let a homomorphism `θ` on polynomials carry the exchange of two neighbouring variables to the
endomorphism `s`, and their difference to `α ≠ 0`. Then it carries the official divided difference
to each operator `D` with `α D(b) = b - s(b)`. -/
theorem map_demazure (i : Fin n) (θ : MvPolynomial (Fin (n + 1)) A →+* B) (s : B →+* B)
    (hC : ∀ a, s (θ (C a)) = θ (C a)) (hX : ∀ j, s (θ (X j)) = θ (X (Perm.coxeterGen n i j)))
    (hne : θ (X i.succ) - θ (X i.castSucc) ≠ 0) {D : B → B}
    (hD : ∀ b, (θ (X i.succ) - θ (X i.castSucc)) * D b = b - s b)
    (P : MvPolynomial (Fin (n + 1)) A) : D (θ P) = θ (demazure A i P) := by
  have hs : s.comp θ = θ.comp (rename (Perm.coxeterGen n i)).toRingHom :=
    ringHom_ext (by simpa using hC) (by simpa using hX)
  refine mul_left_cancel₀ hne ?_
  rw [hD, ← map_sub, ← map_mul, mul_demazure_eq_sub_rename, map_sub]
  exact congrArg (θ P - ·) (RingHom.congr_fun hs P)

end General

/-! ### The polynomials in the simple roots of a Cartan datum -/

section Roots

variable (k : Type) [Field k] [CharZero k] {n : ℕ}

/-- The operator `oddPart` is `f ↦ (f - s_i f) / 2 α_i`. -/
theorem two_mul_X_mul_oddPart (C : CartanDatum (Fin n)) (i : Fin n) (f : MvPolynomial (Fin n) k) :
    2 * X i * Soergel.oddPart k C i f =
      f - Soergel.rootReflection k (C.rootRealization k) i f := by
  have h : (2 : k) • Soergel.evenPart k C i f =
      f + Soergel.rootReflection k (C.rootRealization k) i f := smul_inv_smul₀ two_ne_zero _
  rw [two_smul] at h
  linear_combination 2 * Soergel.evenPart_add_X_mul_oddPart k C i f - h

/-- **Every simple root.** For `X₀ = -α_i` and `X₁ = α_i`, with coefficients in the polynomials
fixed by the simple reflection `s_i`, the operator `oddPart` is the official divided difference of
the two variables. -/
theorem oddPart_aeval (C : CartanDatum (Fin n)) (i : Fin n)
    (P : MvPolynomial (Fin 2)
      (Soergel.fixedPoly (Soergel.rootReflection k (C.rootRealization k) i))) :
    Soergel.oddPart k C i (aeval ![-X i, X i] P) = aeval ![-X i, X i] (demazure _ 0 P) := by
  refine map_demazure 0 (aeval ![-X i, X i]).toRingHom
    (Soergel.rootReflection k (C.rootRealization k) i).toRingHom ?_ ?_ ?_ ?_ P
  · intro a
    have h : Soergel.rootReflection k (C.rootRealization k) i a = a := a.2
    simpa using h
  · intro j
    rw [Perm.coxeterGen_eq_swap]
    fin_cases j <;> simp [Soergel.rootReflection_X_self]
  · simp [← two_mul]
  · intro f
    simpa [← two_mul] using two_mul_X_mul_oddPart k C i f

/-- Every polynomial in the simple roots is one in `-α_i` and `α_i` with fixed coefficients. -/
theorem surjective_aeval_root (C : CartanDatum (Fin n)) (i : Fin n) : Function.Surjective
    (aeval ![-X i, X i] : MvPolynomial (Fin 2)
      (Soergel.fixedPoly (Soergel.rootReflection k (C.rootRealization k) i)) →ₐ[_]
        MvPolynomial (Fin n) k) := by
  intro f
  refine ⟨MvPolynomial.C ⟨_, Soergel.evenPart_mem k C i f⟩ +
    MvPolynomial.C ⟨_, Soergel.oddPart_mem k C i f⟩ * X 1, ?_⟩
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, mul_comm]
  exact Soergel.evenPart_add_X_mul_oddPart k C i f

omit [CharZero k] in
/-- The homomorphism `α_j ↦ X_{j+1} - X_j` embeds the polynomials in the simple roots of type `A_n`
into those in `X₀, …, X_n`. -/
theorem injective_aeval_X_succ_sub : Function.Injective
    (aeval (R := k) fun j : Fin n => (X j.succ - X j.castSucc : MvPolynomial (Fin (n + 1)) k)) := by
  let ψ : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
    aeval fun j => ∑ i : Fin n with i.castSucc < j, X i
  have hψ : ψ.comp (aeval fun j : Fin n => X j.succ - X j.castSucc) = AlgHom.id k _ := by
    refine algHom_ext fun j => ?_
    have h : ({i : Fin n | i.castSucc < j.succ} : Finset (Fin n)) =
        insert j ({i : Fin n | i.castSucc < j.castSucc} : Finset (Fin n)) := by
      ext i
      simp [le_iff_eq_or_lt]
    simp only [ψ, AlgHom.comp_apply, aeval_X, map_sub, h, AlgHom.id_apply]
    rw [Finset.sum_insert (by simp), add_sub_cancel_right]
  exact Function.LeftInverse.injective (g := ψ) (AlgHom.congr_fun hψ)

/-- **Type `A`.** For the Cartan datum of type `A_n`, with `α_j = X_{j+1} - X_j`, the operator
`oddPart` is half of the official divided difference, for each `i`. -/
theorem aeval_oddPart_typeA (i : Fin n) (f : MvPolynomial (Fin n) k) :
    aeval (fun j : Fin n => (X j.succ - X j.castSucc : MvPolynomial (Fin (n + 1)) k))
        (Soergel.oddPart k (.typeA n) i f) =
      (2⁻¹ : k) • demazure k i (aeval (fun j : Fin n => X j.succ - X j.castSucc) f) := by
  set φ := aeval (R := k) fun j : Fin n => (X j.succ - X j.castSucc : MvPolynomial (Fin (n + 1)) k)
  have hs : φ.comp (Soergel.rootReflection k (CartanDatum.rootRealization k (.typeA n)) i) =
      (rename (Perm.coxeterGen n i)).comp φ := by
    refine algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, Soergel.rootReflection_X, AlgHom.comp_apply, map_sub, map_smul]
    have ha : (CartanDatum.typeA n).cartan i j = CartanMatrix.A n i j := rfl
    simp only [φ, aeval_X, map_sub, rename_X, Perm.coxeterGen_eq_swap, swap_apply_def, ha,
      CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    by_cases h0 : (i : ℕ) = j
    · obtain rfl := Fin.ext h0
      simp [two_smul]
    by_cases h1 : (i : ℕ) + 1 = j
    · have e : j.castSucc = i.succ := Fin.ext h1.symm
      rw [if_neg h0, if_pos (.inl h1), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos h1.symm, e]
      simp
    by_cases h2 : (j : ℕ) + 1 = i
    · have e : j.succ = i.castSucc := Fin.ext h2
      rw [if_neg h0, if_pos (.inr h2), if_pos h2, if_neg (by omega), if_neg (by omega), e]
      simp
    rw [if_neg h0, if_neg (by omega), if_neg h2, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), Int.cast_zero, zero_smul, sub_zero]
  rw [eq_inv_smul_iff₀ two_ne_zero]
  refine mul_left_cancel₀ (sub_ne_zero.2 fun e => (Fin.castSucc_lt_succ (i := i)).ne'
    (X_injective e)) ?_
  rw [mul_demazure_eq_sub_rename, ← AlgHom.comp_apply, ← hs, AlgHom.comp_apply, ← map_sub,
    ← two_mul_X_mul_oddPart, two_smul, map_mul, map_mul, map_ofNat, aeval_X]
  ring

end Roots

/-! ### The polynomials in fundamental weights -/

section Weights

open CellAction

variable {k : Type*} [Field k] [NeZero (2 : k)]

section Arbitrary

variable {S : Type*} [Fintype S] [DecidableEq S] (Ω : Weights k S) (t : S)

/-- **Every matrix.** For `X₀ = s_t ω_t` and `X₁ = ω_t`, with coefficients in the polynomials fixed
by the simple reflection `s_t`, the operator of `Ω` at `t` is the official divided difference of the
two variables. -/
theorem weights_demazure_aeval
    (P : MvPolynomial (Fin 2) (AlgHom.equalizer (Ω.refl t) (AlgHom.id k _))) :
    Ω.demazure t (aeval ![Ω.refl t (X t), X t] P) =
      aeval ![Ω.refl t (X t), X t] (MvPolynomial.demazure _ 0 P) := by
  have hroot : X t - Ω.refl t (X t) = Ω.root t := by rw [Ω.refl_X_self, sub_sub_cancel]
  refine map_demazure 0 (aeval ![Ω.refl t (X t), X t]).toRingHom (Ω.refl t).toRingHom ?_ ?_ ?_ ?_ P
  · intro a
    have h : Ω.refl t a = a := a.2
    simpa using h
  · intro j
    rw [Perm.coxeterGen_eq_swap]
    fin_cases j <;> simp [Ω.refl_refl]
  · simpa [hroot] using Ω.root_ne_zero t
  · intro f
    simpa [hroot] using Ω.root_mul_demazure t f

/-- Every polynomial in the fundamental weights is one in `s_t ω_t` and `ω_t` with fixed
coefficients. -/
theorem surjective_aeval_weight : Function.Surjective
    (aeval ![Ω.refl t (X t), X t] : MvPolynomial (Fin 2)
      (AlgHom.equalizer (Ω.refl t) (AlgHom.id k _)) →ₐ[_] MvPolynomial S k) := by
  intro f
  refine ⟨MvPolynomial.C ⟨_, Ω.evenPart_invariant t f⟩ +
    (X 1 - X 0) * MvPolynomial.C ⟨_, Ω.oddPart_invariant t f⟩, ?_⟩
  have hroot : X t - Ω.refl t (X t) = Ω.root t := by rw [Ω.refl_X_self, sub_sub_cancel]
  rw [map_add, map_mul, map_sub, aeval_C, aeval_C, aeval_X, aeval_X]
  exact (congrArg (fun r => Ω.evenPart t f + r * Ω.oddPart t f) hroot).trans
    (Ω.evenPart_add_root_mul_oddPart t f)

end Arbitrary

/-- The linear forms `ω_{j-1} - ω_j` in the fundamental weights of type `A_n`, for `j = 0, …, n`,
with `ω_{-1} = ω_n = 0`. -/
def weightDiff (k : Type*) [Field k] (n : ℕ) : Fin (n + 1) → MvPolynomial (Fin n) k :=
  Fin.cons 0 X - Fin.snoc X 0

variable {n : ℕ} (Ω : Weights k (Fin n)) (t : Fin n)

omit [NeZero (2 : k)] in
/-- In type `A` the simple root `α_t` is `(ω_t - ω_{t+1}) - (ω_{t-1} - ω_t)`. -/
theorem weightDiff_succ_sub (hΩ : ∀ i j, Ω.entry i j = CartanMatrix.A n i j) :
    weightDiff k n t.succ - weightDiff k n t.castSucc = Ω.root t := by
  have hcons (j : Fin (n + 1)) : (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) k) j =
      ∑ a, if a.succ = j then X a else 0 := by
    refine Fin.cases ?_ (fun b => ?_) j <;> simp
  have hsnoc (j : Fin (n + 1)) : (Fin.snoc X 0 : Fin (n + 1) → MvPolynomial (Fin n) k) j =
      ∑ a, if a.castSucc = j then X a else 0 := by
    refine Fin.lastCases ?_ (fun b => ?_) j <;> simp
  simp only [weightDiff, Pi.sub_apply, hcons, hsnoc, ← Finset.sum_sub_distrib, Weights.root, hΩ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | simp [← two_mul, map_ofNat]

omit [NeZero (2 : k)] in
/-- A simple reflection moves two of the differences, by its root. -/
theorem refl_weightDiff (j : Fin (n + 1)) : Ω.refl t (weightDiff k n j) =
    weightDiff k n j - (if j = t.succ then Ω.root t else 0) +
      if j = t.castSucc then Ω.root t else 0 := by
  have hcons : Ω.refl t ((Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) k) j) =
      (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) k) j -
        if j = t.succ then Ω.root t else 0 := by
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [(Fin.succ_ne_zero t).symm]
    · simp [Weights.refl]
  have hsnoc : Ω.refl t ((Fin.snoc X 0 : Fin (n + 1) → MvPolynomial (Fin n) k) j) =
      (Fin.snoc X 0 : Fin (n + 1) → MvPolynomial (Fin n) k) j -
        if j = t.castSucc then Ω.root t else 0 := by
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simp [(Fin.castSucc_ne_last t).symm]
    · simp [Weights.refl]
  rw [weightDiff, Pi.sub_apply, map_sub, hcons, hsnoc]
  ring

/-- **Type `A`.** For the Cartan matrix of type `A_n` and `X_j = ω_{j-1} - ω_j`, the operators are
the official divided differences of neighbouring variables. -/
theorem weights_demazure_typeA (hΩ : ∀ i j, Ω.entry i j = CartanMatrix.A n i j)
    (P : MvPolynomial (Fin (n + 1)) k) :
    Ω.demazure t (aeval (weightDiff k n) P) =
      aeval (weightDiff k n) (MvPolynomial.demazure k t P) := by
  have hroot := weightDiff_succ_sub Ω t hΩ
  refine map_demazure t (aeval (weightDiff k n)).toRingHom (Ω.refl t).toRingHom ?_ ?_ ?_ ?_ P
  · simp
  · intro j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, refl_weightDiff, ← hroot,
      Perm.coxeterGen_eq_swap, swap_apply_def]
    by_cases h1 : j = t.castSucc
    · simp [h1, (Fin.castSucc_lt_succ (i := t)).ne]
    by_cases h2 : j = t.succ
    · simp [h2, (Fin.castSucc_lt_succ (i := t)).ne']
    simp [h1, h2]
  · simpa [hroot] using Ω.root_ne_zero t
  · intro f
    simpa [hroot] using Ω.root_mul_demazure t f

/-- Every polynomial in the fundamental weights is one in these differences. -/
theorem surjective_aeval_weightDiff (k : Type*) [Field k] (n : ℕ) :
    Function.Surjective (aeval (R := k) (weightDiff k n)) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨m, hm⟩, rfl⟩
  have key (a : Fin n) (h : (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) k) a.castSucc ∈
      (aeval (R := k) (weightDiff k n)).range) : X a ∈ (aeval (R := k) (weightDiff k n)).range := by
    have hw : weightDiff k n a.castSucc ∈ (aeval (R := k) (weightDiff k n)).range :=
      ⟨X a.castSucc, aeval_X _ _⟩
    have hX : X a = (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) k) a.castSucc -
        weightDiff k n a.castSucc := by
      simp [weightDiff]
    exact hX ▸ sub_mem h hw
  induction m with
  | zero => exact key _ (zero_mem _)
  | succ m ih => exact key _ (ih (by omega))

end Weights

end Published3.Links.Demazure
