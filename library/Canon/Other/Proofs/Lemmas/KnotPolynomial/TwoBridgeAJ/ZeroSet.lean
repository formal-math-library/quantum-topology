import Canon.Other.Proofs.CharacterVariety.MEssentialSets
import Canon.Other.Proofs.Lemmas.CharacterVariety.Eigenvalue.Closure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.ClassicalLimit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Reduction

/-!
# The zeros of the recurrence polynomial at `t = -1`

Where the module of a knot exterior is finite over the polynomials in the meridian and every
combination of threaded curves whose classical value vanishes on the eigenvalue pairs has a power
mapping the module into `t + 1` times it, the zeros of the recurrence polynomial at `t = -1` are,
up to lines of constant `m`, an algebraic subset of those of the A-polynomial.

## Main results

* `Canon.KnotPolynomial.exists_classicalValue_eq`
* `Canon.KnotPolynomial.exists_mEssentiallyEqualSets`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.CharacterVariety Canon.Skein Canon.Skein.Torus
  Canon.QuantumTorus

namespace Canon.KnotPolynomial

/-- The symmetrised product of a polynomial and a polynomial in the inverse coordinates is the
classical value of a combination of threaded curves. -/
theorem exists_classicalValue_eq (p q : ℂ[X][X]) : ∃ c : ℤ × ℤ →₀ ℂ[T;T⁻¹], ∀ l m : ℂˣ,
    classicalValue c l m = p.evalEval (m : ℂ) (l : ℂ) * q.evalEval ((m⁻¹ : ℂˣ) : ℂ) ((l⁻¹ : ℂˣ) : ℂ)
      + p.evalEval ((m⁻¹ : ℂˣ) : ℂ) ((l⁻¹ : ℂˣ) : ℂ) * q.evalEval (m : ℂ) (l : ℂ) := by
  have hadd : ∀ (c c' : ℤ × ℤ →₀ ℂ[T;T⁻¹]) (l m : ℂˣ),
      classicalValue (c + c') l m = classicalValue c l m + classicalValue c' l m := fun c c' l m =>
          by
    rw [classicalValue, Finsupp.sum_add_index' (by simp) (by intros; simp; ring)]
    rfl
  induction p using Polynomial.induction_on' with
  | add p p' h h' =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := h'
    exact ⟨c + c', fun l m => by rw [hadd, hc, hc', evalEval_add, evalEval_add]; ring⟩
  | monomial i r =>
    induction r using Polynomial.induction_on' with
    | add r r' h h' =>
      obtain ⟨c, hc⟩ := h
      obtain ⟨c', hc'⟩ := h'
      exact ⟨c + c', fun l m => by rw [hadd, hc, hc', map_add, evalEval_add, evalEval_add]; ring⟩
    | monomial j a =>
      induction q using Polynomial.induction_on' with
      | add q q' h h' =>
        obtain ⟨c, hc⟩ := h
        obtain ⟨c', hc'⟩ := h'
        exact ⟨c + c', fun l m => by rw [hadd, hc, hc', evalEval_add, evalEval_add]; ring⟩
      | monomial i' r' =>
        induction r' using Polynomial.induction_on' with
        | add s s' h h' =>
          obtain ⟨c, hc⟩ := h
          obtain ⟨c', hc'⟩ := h'
          exact ⟨c + c', fun l m => by
            rw [hadd, hc, hc', map_add, evalEval_add, evalEval_add]; ring⟩
        | monomial j' b =>
          refine ⟨Finsupp.single ((i : ℤ) - i', (j : ℤ) - j') (LaurentPolynomial.C (a * b *
            (-1) ^ ((i : ℤ) - i' + ((j : ℤ) - j') + ((i : ℤ) - i') * ((j : ℤ) - j')))),
            fun l m => ?_⟩
          rw [classicalValue, Finsupp.sum_single_index (by simp), evalNegOne,
            LaurentPolynomial.eval₂_C, RingHom.id_apply]
          simp only [evalEval, Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C]
          set e := (i : ℤ) - i' + ((j : ℤ) - j') + ((i : ℤ) - i') * ((j : ℤ) - j')
          have he : ((-1 : ℂ) ^ e) * (-1) ^ e = 1 := by rw [← mul_zpow]; norm_num
          simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, inv_pow, neg_sub,
            zpow_sub₀ l.ne_zero, zpow_sub₀ m.ne_zero, zpow_natCast]
          field_simp
          linear_combination (a * b * ((l : ℂ) ^ (i : ℕ)) ^ 2 * ((m : ℂ) ^ (j : ℕ)) ^ 2 +
            a * b * ((l : ℂ) ^ (i' : ℕ)) ^ 2 * ((m : ℂ) ^ (j' : ℕ)) ^ 2) * he

variable {G : Type*} [Group G] {μ lam : G} {A : ℂ[X][X]}
  {S : Type*} [AddCommGroup S] [Module ℂ[T;T⁻¹] S] [Module ℂ[T;T⁻¹][X] S]
  [IsScalarTower ℂ[T;T⁻¹] ℂ[T;T⁻¹][X] S] [Module.Finite ℂ[T;T⁻¹][X] S]
  {Φ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}
  {θ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] S}
  {Ψ : S →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}
  {η : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] S →ₗ[ℂ[T;T⁻¹]] S}

/-- Up to lines of constant `m` the zeros of the recurrence polynomial at `t = -1` are an algebraic
subset of those of the A-polynomial, if the module of the exterior is finite over the polynomials
in the meridian and combinations of curves vanishing on the eigenvalue pairs act nilpotently on it
at `t = -1`. -/
theorem exists_mEssentiallyEqualSets (hA : IsAPolynomialOf μ lam A) (hcomm : Commute μ lam)
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hθX : ∀ y, θ (threaded tUnit 0 1 * y) = (Polynomial.X : ℂ[T;T⁻¹][X]) • θ y)
    (hΨX : ∀ s n, Ψ ((Polynomial.X : ℂ[T;T⁻¹][X]) • s) n =
      -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
        ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ s n)
    (hη : ∀ y y', θ (y * y') = η y (θ y'))
    (hlimit : ∀ c : ℤ × ℤ →₀ ℂ[T;T⁻¹],
      (∀ l m : ℂˣ, ((l : ℂ), (m : ℂ)) ∈ eigenvalueSet μ lam → classicalValue c l m = 0) →
        ∃ e : ℕ, ∀ s, ∃ s', η (curveCombination c ^ e) s = (T 1 + 1 : ℂ[T;T⁻¹]) • s')
    {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare (Φ 1) α) :
    ∃ Z : Set (ℂ × ℂ), planeZariskiClosure Z = Z ∧ Z ⊆ {x | A.evalEval x.2 x.1 = 0} ∧
      MEssentiallyEqualSets {x | (reduceAtNegOne α).evalEval x.2 x.1 = 0} Z := by
  classical
  obtain ⟨h, h0, hh⟩ := hA.exists_eval_eq_zero_or
  obtain ⟨k, k0, hk⟩ := hA.exists_evalEval_eq_zero_of_inv hcomm
  obtain ⟨c, hc⟩ := exists_classicalValue_eq (Polynomial.C h * A) (Polynomial.C h * A)
  obtain ⟨e, he⟩ := hlimit c fun l m hlm => by
    have h1 : (Polynomial.C h * A).evalEval (m : ℂ) (l : ℂ) = 0 := by
      simpa [evalEval_C] using hh _ fun p hp => hp _ hlm
    rw [hc, h1, zero_mul, mul_zero, add_zero]
  obtain ⟨N, P, hP, hPv⟩ := exists_annihilator_negOneValue_pow hΦ hθΨ hθX η hη he
  obtain ⟨g, g0, hg⟩ := exists_forall_negOneValue_eq_zero hα hP
  obtain ⟨n, Q, hQ, hQwin, hQ0⟩ := exists_annihilator_coeff_zero hΦ hθΨ hΨX
  have hα0 := reduceAtNegOne_coeff_zero_ne_zero hα hQ hQwin hQ0
  let F := (Polynomial.X * h * k * g * (reduceAtNegOne α).coeff 0).roots.toFinset ∪
    h.roots.toFinset.image fun r => r⁻¹
  refine ⟨{x | (reduceAtNegOne α).evalEval x.2 x.1 = 0} ∩ {x | A.evalEval x.2 x.1 = 0},
    Set.Subset.antisymm (fun x hx => ⟨hx _ fun y hy => hy.1, hx _ fun y hy => hy.2⟩)
      fun x hx p hp => hp x hx, Set.inter_subset_right, F, ?_⟩
  refine Set.ext fun x => ⟨?_, Or.imp_left And.left⟩
  rintro (hx | hx)
  swap
  · exact .inr hx
  rcases em (x.2 ∈ F) with hF | hF
  · exact .inr hF
  refine .inl ⟨hx, ?_⟩
  have hne : Polynomial.X * h * k * g * (reduceAtNegOne α).coeff 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h0) k0) g0) hα0
  simp only [F, Finset.mem_union, Multiset.mem_toFinset, mem_roots hne, Finset.mem_image,
    Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X, mul_eq_zero, not_or, mem_roots h0,
    not_exists, not_and] at hF
  obtain ⟨⟨⟨⟨⟨hm, hhm⟩, hkm⟩, hgm⟩, hαm⟩, hinv⟩ := hF
  have hl : x.1 ≠ 0 := fun hl => hαm (by
    simpa [evalEval, hl, Polynomial.coeff_zero_eq_eval_zero] using hx)
  lift x.1 to ℂˣ using Ne.isUnit hl with l hl'
  lift x.2 to ℂˣ using Ne.isUnit hm with m hm'
  have hval := (hg l m (by simpa [← hl', ← hm'] using hx)).resolve_left hgm
  rw [hPv] at hval
  have hv := (pow_eq_zero_iff'.1 hval).1
  rw [hc] at hv
  have hv' : (Polynomial.C h * A).evalEval (m : ℂ) (l : ℂ) = 0 ∨
      (Polynomial.C h * A).evalEval ((m⁻¹ : ℂˣ) : ℂ) ((l⁻¹ : ℂˣ) : ℂ) = 0 := by
    rw [← mul_eq_zero]
    linear_combination hv / 2
  simp only [evalEval_mul, evalEval_C, mul_eq_zero, Units.val_inv_eq_inv_val] at hv'
  show A.evalEval x.2 x.1 = 0
  rw [← hl', ← hm']
  rcases hv' with (h1 | h1) | h1 | h1
  · exact absurd h1 hhm
  · exact h1
  · exact absurd (inv_inv (m : ℂ)) (hinv _ h1)
  · exact (hk _ _ l.ne_zero m.ne_zero h1).resolve_left hkm

end Canon.KnotPolynomial

end
