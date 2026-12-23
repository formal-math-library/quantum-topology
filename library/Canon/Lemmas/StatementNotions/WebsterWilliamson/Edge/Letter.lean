import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Regular
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Ideal

/-!
# The relations of a letter

The relations of a crossing between the polynomials in the variables of two neighbouring levels are
a regular sequence modulo every ideal that the coefficients generate.

## Main definitions

* `StatementNotions.WebsterWilliamson.letterRelation`: the relations.

## Main results

* `StatementNotions.WebsterWilliamson.IsRegularFamily.union_letter`: they form a regular sequence.
-/

open MvPolynomial

namespace StatementNotions.WebsterWilliamson

/-- An element that becomes regular modulo a smaller ideal under an endomorphism that is the
identity modulo an ideal is regular modulo this ideal. -/
theorem mem_of_mul_mem {P : Type*} [CommRing P] {J₀ J : Ideal P} (hJ : J₀ ≤ J) (σ : P →+* P)
    (h : ∀ a, a - σ a ∈ J) (hσ : J ≤ J₀.comap σ) {r : P} (hr : ∀ a, σ r * a ∈ J₀ → a ∈ J₀) {a : P}
    (ha : r * a ∈ J) : a ∈ J := by
  have h1 : σ a ∈ J₀ := hr _ (by simpa using hσ ha)
  simpa using J.add_mem (h a) (hJ h1)

section

variable {σ B : Type*} [CommRing B] [DecidableEq σ]

/-- A variable minus a polynomial without it is not a zero divisor. -/
theorem eq_zero_of_X_sub_mul (p : σ) {l : MvPolynomial σ B}
    (hl : ∀ g, aeval (Function.update X p g) l = l) {a : MvPolynomial σ B}
    (ha : (X p - l) * a = 0) : a = 0 := by
  let τ : MvPolynomial σ B →ₐ[B] MvPolynomial σ B := aeval (Function.update X p (X p + l))
  let τ' : MvPolynomial σ B →ₐ[B] MvPolynomial σ B := aeval (Function.update X p (X p - l))
  have h1 : τ'.comp τ = AlgHom.id B _ := by
    refine MvPolynomial.algHom_ext fun q => ?_
    by_cases hq : q = p
    · subst hq
      simp [τ, τ', hl]
    · simp [τ, τ', hq]
  have h2 : X p * τ a = 0 := by
    have := congrArg τ ha
    simpa [τ, hl] using this
  have h3 : τ a = 0 := (isRegular_X (n := p)).left (h2.trans (mul_zero _).symm)
  simpa [h3] using (DFunLike.congr_fun h1 a).symm

end

section

variable {A : Type*} [CommRing A] {n : ℕ} {I : Ideal A} (p : Fin n) (a : MvPolynomial (Fin n) A)

theorem mem_map_C_iff_map_eq_zero :
    a ∈ I.map C ↔ MvPolynomial.map (Ideal.Quotient.mk I) a = 0 := by
  rw [← RingHom.mem_ker, MvPolynomial.ker_map, Ideal.mk_ker]

variable {p a}

theorem mem_of_X_sub_C_mul_mem (c : A) (h : (X p - C c) * a ∈ I.map C) : a ∈ I.map C := by
  rw [mem_map_C_iff_map_eq_zero] at h ⊢
  exact eq_zero_of_X_sub_mul p (l := C (Ideal.Quotient.mk I c)) (fun g => by simp)
    (by simpa using h)

theorem mem_of_X_add_X_sub_C_mul_mem {i : Fin n} (hi : i ≠ p) (c : A)
    (h : (X i + X p - C c) * a ∈ I.map C) : a ∈ I.map C := by
  rw [mem_map_C_iff_map_eq_zero] at h ⊢
  refine eq_zero_of_X_sub_mul p (l := C (Ideal.Quotient.mk I c) - X i) (fun g => by simp [hi]) ?_
  rw [← h, map_mul]
  congr 1
  simp
  ring

section Letter

variable (y : Fin n → A) (i j : Fin n) (u : MvPolynomial (Fin n) A)

/-- The relations of a letter. -/
noncomputable def letterRelation (q : Fin n) : MvPolynomial (Fin n) A :=
  if q = i then (X i - C (y i)) * u
  else if q = j then X i + X j - C (y i) - C (y j) else X q - C (y q)

/-- The substitution that the relations with numbers in `D` define. -/
noncomputable def substitution (D : Finset (Fin n)) :
    MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin n) A :=
  aeval fun q => if q ∈ D then if q = j then C (y i) + C (y j) - X i else C (y q) else X q

variable {y i j u} {ι : Type*} {f : ι → MvPolynomial (Fin n) A} {E : Finset ι} {b : Fin n ↪ ι}
  [DecidableEq ι]

theorem isRegularFamily_insert {A ι : Type*} [CommRing A] [DecidableEq ι] {f : ι → A} {E : Finset ι}
    (h : IsRegularFamily f E) {i : ι} (hi : i ∉ E)
    (hf : ∀ a, f i * a ∈ Ideal.span (f '' E) → a ∈ Ideal.span (f '' E)) :
    IsRegularFamily f (insert i E) :=
  Finset.cons_eq_insert i E hi ▸ h.cons hi hf

/-- The relations of a letter form a regular sequence modulo an ideal of the coefficients. -/
theorem IsRegularFamily.union_letter (hE : IsRegularFamily f E) (hI : Ideal.span (f '' E) = I.map C)
    (hb : ∀ q, b q ∉ E) (hf : ∀ q, f (b q) = letterRelation y i j u q) (hij : i ≠ j)
    (hu : u = 1 ∨ u = X j - C (y i)) : IsRegularFamily f (E ∪ Finset.univ.map b) := by
  -- one more relation
  have key (D : Finset (Fin n)) (hi : i ∉ D) (h : IsRegularFamily f (E ∪ D.map b)) (p : Fin n)
      (hp : p ∉ D) (hreg : ∀ a, substitution y i j D (letterRelation y i j u p) * a ∈ I.map C →
        a ∈ I.map C) : IsRegularFamily f (E ∪ (insert p D).map b) := by
    have hpE : b p ∉ E ∪ D.map b := by simp [hb, hp]
    rw [Finset.map_insert, Finset.union_insert]
    refine isRegularFamily_insert h hpE fun a ha => ?_
    have hmem {q : Fin n} (hq : q ∈ D) :
        letterRelation y i j u q ∈ Ideal.span (f '' (E ∪ D.map b : Finset ι)) := by
      rw [← hf]
      exact Ideal.subset_span ⟨_, by simp [hq], rfl⟩
    refine mem_of_mul_mem (J₀ := I.map C) (hI ▸ Ideal.span_mono (Set.image_mono (by simp)))
      (substitution y i j D).toRingHom (fun a => ?_) (Ideal.span_le.2 ?_) (r := f (b p)) ?_ ha
    · have h1 : (Ideal.Quotient.mkₐ A (Ideal.span (f '' (E ∪ D.map b : Finset ι)))).comp
          (substitution y i j D) = Ideal.Quotient.mkₐ A _ := by
        refine MvPolynomial.algHom_ext fun q => ?_
        by_cases hq : q ∈ D
        · have h2 : X q - substitution y i j D (X q) = letterRelation y i j u q := by
            have hqi : q ≠ i := fun h => hi (h ▸ hq)
            by_cases hqj : q = j
            · subst hqj
              simp only [substitution, aeval_X, hq, if_true, letterRelation, hqi, if_false]
              ring
            · simp [substitution, hq, hqi, hqj, letterRelation]
          exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (h2 ▸ hmem hq)).symm
        · simp [substitution, hq]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 (DFunLike.congr_fun h1 a).symm
    · rintro _ ⟨e, he, rfl⟩
      rcases Finset.mem_union.1 he with he | he
      · have h1 : I.map C ≤ (I.map C).comap (substitution y i j D).toRingHom := by
          refine Ideal.map_le_iff_le_comap.2 fun c hc => ?_
          simpa [Ideal.mem_comap] using Ideal.mem_map_of_mem C hc
        exact h1 (hI ▸ Ideal.subset_span ⟨e, he, rfl⟩)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 he
        have hqi : q ≠ i := fun h => hi (h ▸ hq)
        have h1 : substitution y i j D (letterRelation y i j u q) = 0 := by
          by_cases hqj : q = j
          · subst hqj
            simp only [letterRelation, hqi, if_false, if_true, map_sub, map_add]
            simp [substitution, hq, hi]
          · simp [substitution, hq, hqi, hqj, letterRelation]
        rw [hf]
        change substitution y i j D (letterRelation y i j u q) ∈ I.map C
        rw [h1]
        exact zero_mem _
    · rw [hf]
      exact hreg
  -- the relations of the other strands
  have h1 (D : Finset (Fin n)) (hi : i ∉ D) (hj : j ∉ D) :
      IsRegularFamily f (E ∪ D.map b) := by
    induction D using Finset.induction_on with
    | empty => simpa using hE
    | insert p D hp ih =>
      simp only [Finset.mem_insert, not_or] at hi hj
      refine key D hi.2 (ih hi.2 hj.2) p hp fun a ha => ?_
      refine mem_of_X_sub_C_mul_mem (p := p) (y p) ?_
      simpa [letterRelation, Ne.symm hi.1, Ne.symm hj.1, substitution, hp] using ha
  have h2 := key (Finset.univ \ {i, j}) (by simp) (h1 _ (by simp) (by simp)) j (by simp)
    fun a ha => by
      refine mem_of_X_add_X_sub_C_mul_mem (p := j) hij (y i + y j) ?_
      simpa [letterRelation, hij.symm, substitution, sub_sub] using ha
  have h3 := key (insert j (Finset.univ \ {i, j})) (by simp [hij]) h2 i (by simp [hij])
    fun a ha => by
      rcases hu with rfl | rfl
      · refine mem_of_X_sub_C_mul_mem (p := i) (y i) ?_
        simpa [letterRelation, substitution, hij] using ha
      · refine mem_of_X_sub_C_mul_mem (p := i) (y j) (mem_of_X_sub_C_mul_mem (p := i) (y i) ?_)
        convert neg_mem ha using 1
        simp [letterRelation, substitution, hij]
        ring
  convert h3 using 3
  ext q
  simp
  tauto

end Letter

end

end StatementNotions.WebsterWilliamson
