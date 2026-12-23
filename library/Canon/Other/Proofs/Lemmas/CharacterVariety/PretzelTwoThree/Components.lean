import Canon.Other.Proofs.Lemmas.Algebra.MonicPairSaturation
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The two components of the characters of the `(-2, 3, 2n + 1)` pretzel knots

For `2 ≤ |n - 1|` and `3 ∤ 2 n + 1` the ideal of the two trace equations is the intersection of
two primes, none inside the other: the ideal of the abelian curve `y = x ^ 2 - 2`,
`z = x ^ 3 - 3 x` and the ideal of the curve over the plane model, on which `z` is a rational
function of `x` and `y`.

## Main results

* `Canon.PretzelTwoThree.exists_relationIdeal_eq_inf`
* `Canon.PretzelTwoThree.isRadical_relationIdeal`
* `Canon.PretzelTwoThree.exists_minimalPrimes_relationIdeal`
-/

noncomputable section

namespace Canon.PretzelTwoThree

/-- The ideal of the curve of abelian characters. -/
def abelianIdeal : Ideal (MvPolynomial (Fin 3) ℂ) :=
  RingHom.ker (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℂ), Polynomial.X ^ 2 - 2,
    Polynomial.X ^ 3 - 3 * Polynomial.X])

instance : abelianIdeal.IsPrime := RingHom.ker_isPrime _

open Polynomial

/-- The polynomials in `x, y, z` as polynomials in `z` over `ℂ[y][x]`. -/
private def nested : MvPolynomial (Fin 3) ℂ ≃+* ℂ[X][X][X] :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom (C.comp (C.comp C)) ![C X, C (C X), (X : ℂ[X][X][X])])
    (eval₂RingHom (eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
      (MvPolynomial.X 0)) (MvPolynomial.X 2))
    (ringHom_ext' (ringHom_ext' (ringHom_ext' (RingHom.ext fun r => by simp) (by simp)) (by simp))
      (by simp))
    (MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp)

/-- The ideal of the two equations among the polynomials in `z` over `ℂ[y][x]`. -/
private def nestedIdeal (n : ℤ) : Ideal ℂ[X][X][X] :=
  Ideal.span {surfacePoly (C X : ℂ[X][X][X]) (C (C X)) X,
    relationPoly n (C X : ℂ[X][X][X]) (C (C X)) X}

/-- The equation of the abelian characters in `ℂ[y][x]`. -/
private def line : ℂ[X][X] := C X + 2 - X ^ 2

private theorem monic_neg_line : (-line).Monic := by
  rw [show -line = X ^ 2 - C (X + 2 : ℂ[X]) by simp [line, map_ofNat]]
  exact monic_X_pow_sub_C _ two_ne_zero

private theorem natDegree_neg_line : (-line).natDegree = 2 := by
  rw [show -line = X ^ 2 - C (X + 2 : ℂ[X]) by simp [line, map_ofNat]]
  exact natDegree_X_pow_sub_C

private theorem irreducible_line : Irreducible line := by
  refine (Associated.irreducible_iff ⟨-1, by simp⟩).2
    ((monic_neg_line.irreducible_iff_roots_eq_zero_of_degree_le_three
      natDegree_neg_line.ge (by rw [natDegree_neg_line]; norm_num)).2 ?_)
  refine Multiset.eq_zero_of_forall_notMem fun t ht => ?_
  have h := (mem_roots'.1 ht).2
  simp [line, sub_eq_zero] at h
  have := congrArg natDegree h
  rw [natDegree_pow, show (X : ℂ[X]) + 2 = X + C 2 by rw [map_ofNat], natDegree_X_add_C] at this
  omega

/-- The restriction to the abelian curve. -/
private def onLine : ℂ[X][X] →+* ℂ[X] :=
  eval₂RingHom (compRingHom (X ^ 2 - 2)) X

private theorem line_dvd_of_onLine {h : ℂ[X][X]} (hh : onLine h = 0) : line ∣ h := by
  have h0 : onLine line = 0 := by simp [onLine, line]
  rw [← neg_dvd, ← modByMonic_eq_zero_iff_dvd monic_neg_line]
  set r := h %ₘ -line
  have hr : onLine r = 0 := by
    rw [show r = h - -line * (h /ₘ -line) by linear_combination modByMonic_add_div h (-line)]
    simp [hh, h0]
  have hd : r.natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt h monic_neg_line fun e => by
      have := congrArg natDegree e
      rw [natDegree_neg_line, natDegree_one] at this
      omega
    rw [natDegree_neg_line] at this
    show (h %ₘ -line).natDegree ≤ 1
    omega
  rw [eq_X_add_C_of_natDegree_le_one hd] at hr ⊢
  simp [onLine] at hr
  have hq : (X ^ 2 - 2 : ℂ[X]).natDegree ≠ 0 := by
    rw [show (2 : ℂ[X]) = C 2 by rw [map_ofNat], natDegree_X_pow_sub_C]; norm_num
  have he := congrArg (fun p : ℂ[X] => p.comp (-X)) hr
  simp [comp_assoc] at he
  have key : ∀ a : ℂ[X], a.comp (X ^ 2 - 2) = 0 → a = 0 := fun a ha => by
    rcases comp_eq_zero_iff.1 ha with h' | ⟨-, h'⟩
    · exact h'
    · exact absurd (by rw [h', natDegree_C]) hq
  have e₀ : r.coeff 0 = 0 := key _ (mul_left_cancel₀ two_ne_zero
    (by linear_combination hr + he))
  have e₁ : r.coeff 1 = 0 := key _ (mul_right_cancel₀ X_ne_zero
    (mul_left_cancel₀ two_ne_zero (by linear_combination hr - he)))
  rw [e₀, e₁]
  simp

private theorem linearElement {n : ℤ} :
    ∃ m₁ m₀ : ℂ[X][X],
      C m₁ * X + C m₀ ∈ nestedIdeal n ∧
      (∀ {L : Type} [Field L] (ι : ℂ[X][X] →+* L), ι (curve n) = 0 →
        (∀ b : ℂ[X], b ≠ 0 → ι (C b) ≠ 0) → ι m₁ ≠ 0 →
        surfacePoly (ι X) (ι (C X)) (-ι m₀ / ι m₁) = 0 ∧
          relationPoly n (ι X) (ι (C X)) (-ι m₀ / ι m₁) = 0) ∧
      (m₁.eval 0).eval (-2) = 1 ∧ m₁.natDegree ≤ 2 := by
  set p : ℂ[X] := Chebyshev.S ℂ (n - 1)
  set q : ℂ[X] := Chebyshev.S ℂ (n - 2)
  set y : ℂ[X][X] := C X
  have hpq : C p ^ 2 - y * C p * C q + C q ^ 2 = (1 : ℂ[X][X]) := by
    rw [← map_one (C : ℂ[X] →+* ℂ[X][X]), ← sq_sub_mul_add_sq n]
    simp [p, q, y]
  have hS : ∀ k, (Chebyshev.S ℂ[X][X] k).eval y = C (Chebyshev.S ℂ k) := fun k => by
    rw [← map_eval_S, eval_X_S]
  have hT : ∀ k, (Chebyshev.S ℂ[X][X][X] k).eval (C y) = C (C (Chebyshev.S ℂ k)) := fun k => by
    rw [← hS k]
    exact (map_eval_S (R := ℂ[X][X]) (R' := ℂ[X][X][X]) C k y).symm
  have h2 : p.eval (-2) ^ 2 + 2 * p.eval (-2) * q.eval (-2) + q.eval (-2) ^ 2 = 1 := by
    have h := congrArg (eval (-2)) (sq_sub_mul_add_sq n)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one] at h
    linear_combination h
  refine ⟨linear₁ (C p) (C q) X y, linear₀ (C p) (C q) X y, ?_, ?_, ?_, ?_⟩
  · refine Ideal.mem_span_pair.2
      ⟨quadraticCoeff (C (C p)) (C (C q)) (C y) ^ 2,
        -(quadraticCoeff (C (C p)) (C (C q)) (C y) * X -
          C X * C y * quadraticCoeff (C (C p)) (C (C q)) (C y) -
          linearCoeff (C (C p)) (C (C q)) (C X) (C y)), ?_⟩
    have h := linear_eq (C (C p)) (C (C q)) (C X) (C y) (X : ℂ[X][X][X])
    rw [show relationPoly n (C X) (C y) (X : ℂ[X][X][X]) =
      relationForm (C (C p)) (C (C q)) (C X) (C y) X by
        rw [relationPoly, hT, hT]]
    rw [show C (linear₁ (C p) (C q) X y) = linear₁ (C (C p)) (C (C q)) (C X) (C y) by
        simp [linear₁, quadraticCoeff, linearCoeff, constantCoeff, map_ofNat],
      show C (linear₀ (C p) (C q) X y) = linear₀ (C (C p)) (C (C q)) (C X) (C y) by
        simp [linear₀, quadraticCoeff, linearCoeff, constantCoeff, map_ofNat], h]
    ring
  · intro L _ ι hc hne hm
    have e : ∀ k, (Chebyshev.S L k).eval (ι y) = ι (C (Chebyshev.S ℂ k)) := fun k => by
      rw [← map_eval_S, hS]
    set p' := ι (C p)
    set q' := ι (C q)
    have hl₁ : ι (linear₁ (C p) (C q) X y) = linear₁ p' q' (ι X) (ι y) := by
      simp [linear₁, quadraticCoeff, linearCoeff, constantCoeff, map_ofNat, p', q']
    have hl₀ : ι (linear₀ (C p) (C q) X y) = linear₀ p' q' (ι X) (ι y) := by
      simp [linear₀, quadraticCoeff, linearCoeff, constantCoeff, map_ofNat, p', q']
    have hd : quadraticCoeff p' q' (ι y) ≠ 0 := by
      have h := hne (quadraticCoeff p q X) fun h => ?_
      · simpa [quadraticCoeff, p', q', y] using h
      have h1 := congrArg (eval (-2)) h
      simp only [quadraticCoeff, eval_sub, eval_add, eval_mul, eval_X, eval_one, eval_zero] at h1
      exact one_ne_zero (α := ℂ)
        (by linear_combination -h2 + (p.eval (-2) + q.eval (-2)) * h1)
    have hrel : p' ^ 2 - ι y * p' * q' + q' ^ 2 = 1 := by
      rw [← map_one ι, ← hpq]; simp [p', q']
    have helim := quadraticCoeff_sq_mul_eliminant p' q' (ι X) (ι y) hrel
    have hcurve : constantForm p' q' (ι y) + squareForm p' q' (ι y) * ι X ^ 2 +
        q' * ι X ^ 4 = 0 := by
      rw [← hc, curve_eq]
      simp [constantForm, squareForm, map_ofNat, p', q', p, q, y]
    rw [hcurve, mul_zero, mul_zero] at helim
    rw [hl₁] at hm ⊢
    rw [hl₀]
    set a := linear₁ p' q' (ι X) (ι y)
    set b := linear₀ p' q' (ι X) (ι y)
    have hz : a * (-b / a) + b = 0 := by rw [mul_div_cancel₀ _ hm]; ring
    have hQ : relationForm p' q' (ι X) (ι y) (-b / a) = 0 := by
      refine (mul_eq_zero.1 (show a ^ 2 * _ = (0 : L) from ?_)).resolve_left (pow_ne_zero 2 hm)
      rw [relationForm_eq, ← helim]
      field_simp
      ring
    refine ⟨?_, by rw [relationPoly, e, e]; exact hQ⟩
    have h := linear_eq p' q' (ι X) (ι y) (-b / a)
    rw [hz, hQ, mul_zero, sub_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 2 hd)
  · simp only [linear₁, quadraticCoeff, linearCoeff, constantCoeff, y, eval_sub, eval_add,
      eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, eval_one, eval_zero]
    linear_combination h2
  · simp only [linear₁, quadraticCoeff, linearCoeff, constantCoeff, y]
    compute_degree

private theorem isRelPrime_line_curve {n : ℤ} (hn : 2 ≤ |n - 1|) (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    IsRelPrime line (curve n) := by
  refine irreducible_line.isRelPrime_iff_not_dvd.2 fun h => ?_
  have hd := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (irreducible_line.associated_of_dvd (irreducible_curve hn h3) h))
  rw [← natDegree_neg, natDegree_neg_line, curve_eq] at hd
  have h4 : (C (constantForm (Chebyshev.S ℂ (n - 1)) (Chebyshev.S ℂ (n - 2)) X) +
      C (squareForm (Chebyshev.S ℂ (n - 1)) (Chebyshev.S ℂ (n - 2)) X) * X ^ 2 +
      C (Chebyshev.S ℂ (n - 2)) * X ^ 4).natDegree = 4 := by
    have : Chebyshev.S ℂ (n - 2) ≠ 0 := fun e =>
      natDegree_S_sub_two_ne_zero hn (by rw [e, natDegree_zero])
    compute_degree!
  omega

/-- The ideal of the two equations is the intersection of the abelian ideal and one further
prime, neither of the two inside the other. -/
theorem exists_relationIdeal_eq_inf {n : ℤ} (hn : 2 ≤ |n - 1|) (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    ∃ N : Ideal (MvPolynomial (Fin 3) ℂ), N.IsPrime ∧ ¬abelianIdeal ≤ N ∧ ¬N ≤ abelianIdeal ∧
      relationIdeal n = abelianIdeal ⊓ N := by
  set c := curve n
  have hc : Irreducible c := irreducible_curve hn h3
  have : IsDomain (AdjoinRoot c) := AdjoinRoot.isDomain_of_prime hc.prime
  let L := FractionRing (AdjoinRoot c)
  let ι : ℂ[X][X] →+* L := (algebraMap (AdjoinRoot c) L).comp (AdjoinRoot.mk c)
  have hι : ∀ b, ι b = 0 ↔ c ∣ b := fun b => by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ L),
      AdjoinRoot.mk_eq_zero]
  have hdeg : c.natDegree = 4 := by
    rw [show c = _ from curve_eq n]
    have : Chebyshev.S ℂ (n - 2) ≠ 0 := fun e =>
      natDegree_S_sub_two_ne_zero hn (by rw [e, natDegree_zero])
    compute_degree!
  have hsmall : ∀ b : ℂ[X][X], b ≠ 0 → b.natDegree < 4 → ι b ≠ 0 := fun b hb hlt h => by
    have := natDegree_le_of_dvd ((hι b).1 h) hb
    omega
  obtain ⟨m₁, m₀, hline, hroot, hm2, hmdeg⟩ := linearElement (n := n)
  have hm0 : m₁ ≠ 0 := fun h => by simp [h] at hm2
  have hm₁ : ι m₁ ≠ 0 := hsmall _ hm0 (by omega)
  set z₀ : L := -ι m₀ / ι m₁
  let φ : ℂ[X][X][X] →+* L := eval₂RingHom ι z₀
  obtain ⟨hP, hQ⟩ := hroot ι ((hι c).2 dvd_rfl)
    (fun b hb => hsmall _ (C_ne_zero.2 hb) (by rw [natDegree_C]; norm_num)) hm₁
  let N : Ideal (MvPolynomial (Fin 3) ℂ) := (RingHom.ker φ).comap nested
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  have hgen : (relationIdeal n).map nested = nestedIdeal n := by
    rw [relationIdeal, nestedIdeal, Ideal.map_span, Set.image_pair]
    have h₀ : nested (MvPolynomial.X 0) = C X := by simp [nested]
    have h₁ : nested (MvPolynomial.X 1) = C (C X) := by simp [nested]
    have h₂ : nested (MvPolynomial.X 2) = X := by simp [nested]
    have hS : ∀ k, nested ((Chebyshev.S (MvPolynomial (Fin 3) ℂ) k).eval (MvPolynomial.X 1)) =
        (Chebyshev.S ℂ[X][X][X] k).eval (C (C X)) := fun k => by
      rw [← h₁]
      exact map_eval_S (R := MvPolynomial (Fin 3) ℂ) (R' := ℂ[X][X][X]) nested.toRingHom k _
    simp [surfacePoly, relationPoly, relationForm, hS, h₀, h₁, h₂, map_ofNat]
  have hmemJ : ∀ g, g ∈ relationIdeal n ↔ nested g ∈ nestedIdeal n := fun g => by
    rw [← hgen]
    exact (Ideal.apply_mem_of_equiv_iff (f := nested)).symm
  let φ₀ : ℂ[X][X][X] →+* ℂ[X] := eval₂RingHom onLine (X ^ 3 - 3 * X)
  have hab : ∀ g, g ∈ abelianIdeal ↔ φ₀ (nested g) = 0 := fun g => by
    rw [abelianIdeal, RingHom.mem_ker]
    refine Eq.congr_left ?_
    refine RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom)
      (g := φ₀.comp nested.toRingHom) ?_ g
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [φ₀, onLine, nested]
    · fin_cases i <;> simp [φ₀, onLine, nested]
  have hN : ∀ g, g ∈ N ↔ φ (nested g) = 0 := fun g => Iff.rfl
  have hker₀ : nestedIdeal n ≤ RingHom.ker φ₀ := by
    have e₀ : φ₀ (C X) = X := by simp [φ₀, onLine]
    have e₁ : φ₀ (C (C X)) = X ^ 2 - 2 := by simp [φ₀, onLine]
    have e₂ : φ₀ X = X ^ 3 - 3 * X := by simp [φ₀]
    rw [nestedIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · show φ₀ _ = 0
      rw [map_surfacePoly (R := ℂ[X][X][X]) (R' := ℂ[X]) φ₀, e₀, e₁, e₂, surfacePoly]
      ring
    · show φ₀ _ = 0
      rw [map_relationPoly (R := ℂ[X][X][X]) (R' := ℂ[X]) φ₀, e₀, e₁, e₂, relationPoly,
        relationForm]
      ring
  have hkerN : nestedIdeal n ≤ RingHom.ker φ := by
    have e₀ : φ (C X) = ι X := eval₂_C ..
    have e₁ : φ (C (C X)) = ι (C X) := eval₂_C ..
    have e₂ : φ X = z₀ := eval₂_X ..
    rw [nestedIdeal, Ideal.span_le]
    rintro _ (rfl | rfl) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_surfacePoly (R := ℂ[X][X][X]) (R' := L) φ,
        map_relationPoly (R := ℂ[X][X][X]) (R' := L) φ,
        e₀, e₁, e₂]
    exacts [hP, hQ]
  have hle₀ : relationIdeal n ≤ abelianIdeal := fun g hg => (hab g).2 (hker₀ ((hmemJ g).1 hg))
  have hleN : relationIdeal n ≤ N := fun g hg => hkerN ((hmemJ g).1 hg)
  refine ⟨N, Ideal.IsPrime.comap _, fun h => ?_, fun h => ?_, le_antisymm (le_inf hle₀ hleN) ?_⟩
  · have hl : nested.symm (C line) ∈ abelianIdeal := by
      rw [hab, RingEquiv.apply_symm_apply]
      simp [φ₀, onLine, line, eval₂_pow]
    have := (hN _).1 (h hl)
    rw [RingEquiv.apply_symm_apply] at this
    refine hsmall line irreducible_line.ne_zero ?_ (by simpa [φ] using this)
    rw [← natDegree_neg, natDegree_neg_line]
    norm_num
  · have hcN : nested.symm (C c) ∈ N := by
      rw [hN, RingEquiv.apply_symm_apply]
      simpa [φ] using (hι c).2 dvd_rfl
    have := (hab _).1 (h hcN)
    rw [RingEquiv.apply_symm_apply] at this
    exact (irreducible_line.isRelPrime_iff_not_dvd.1 (isRelPrime_line_curve hn h3))
      (line_dvd_of_onLine (by simpa [φ₀] using this))
  rintro g ⟨hg₀, hgN⟩
  rw [SetLike.mem_coe, hab] at hg₀
  rw [SetLike.mem_coe, hN] at hgN
  rw [hmemJ]
  set G := nested g
  rw [nestedIdeal] at hline ⊢
  set P : ℂ[X][X][X] := surfacePoly (C X) (C (C X)) X
  set Q : ℂ[X][X][X] := relationPoly n (C X) (C (C X)) X
  have hP3 : P.Monic := by
    simp only [P, surfacePoly]
    monicity!
  obtain ⟨k, h, w, hw⟩ := exists_dvd_C_pow_mul_sub_C m₁ m₀ G
  have hlin : φ (C m₁ * X + C m₀) = 0 := by
    rw [map_add φ, map_mul φ]
    simp [φ, z₀, mul_div_cancel₀ _ hm₁]
    ring
  have hch : c ∣ h := by
    rw [← hι]
    have := congrArg φ hw
    rw [map_sub φ, map_mul φ, map_mul φ, hlin, hgN] at this
    simpa [φ] using this
  have hlh : line ∣ h := by
    refine line_dvd_of_onLine ?_
    have h0 : φ₀ (C m₁ * X + C m₀) = 0 := by
      exact hker₀ hline
    have := congrArg φ₀ hw
    rw [map_sub φ₀, map_mul φ₀, map_mul φ₀, h0, hg₀] at this
    simpa [φ₀] using this
  have hrJ : C (line * c) ∈ Ideal.span {P, Q} := by
    obtain ⟨u, v, huv⟩ := eliminant_eq n (C X) (C (C X)) (X : ℂ[X][X][X])
    refine Ideal.mem_span_pair.2 ⟨u, v, ?_⟩
    rw [← huv, ← map_eliminant]
    rfl
  have hrel := (isRelPrime_line_curve hn h3)
  have hh : C h ∈ Ideal.span {P, Q} := by
    obtain ⟨e, he⟩ := hrel.mul_dvd hlh hch
    rw [he, map_mul]
    rw [show C (line * c) * C e = C e * C (line * c) by ring]
    exact Ideal.mul_mem_left _ _ hrJ
  refine mem_span_pair_of_C_mul_mem hP3 hrJ (pow_ne_zero k hm0) ?_ ?_
  · refine (IsRelPrime.mul_right ?_ ?_).pow_left
    · refine (irreducible_line.isRelPrime_iff_not_dvd.2 fun hd => ?_).symm
      obtain ⟨e, he⟩ := hd
      simp [he, line] at hm2
    · exact (hc.isRelPrime_iff_not_dvd.2 fun hd => hm₁ ((hι _).2 hd)).symm
  · rw [show C (m₁ ^ k) * G = C h + (C m₁ * X + C m₀) * w by rw [← hw]; ring]
    refine Ideal.add_mem _ hh ?_
    rw [show (C m₁ * X + C m₀) * w = w * (C m₁ * X + C m₀) by ring]
    exact Ideal.mul_mem_left _ w hline

/-- The ideal of the two equations is radical. -/
theorem isRadical_relationIdeal {n : ℤ} (hn : 2 ≤ |n - 1|) (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    (relationIdeal n).IsRadical := by
  obtain ⟨N, hN, -, -, h⟩ := exists_relationIdeal_eq_inf hn h3
  rw [h]
  exact (Ideal.IsPrime.isRadical inferInstance).inf hN.isRadical

/-- There are exactly two minimal primes over the ideal of the two equations, and the one that
is not abelian vanishes at some point at which the abelian one does not. -/
theorem exists_minimalPrimes_relationIdeal {n : ℤ} (hn : 2 ≤ |n - 1|)
    (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    ∃ N : Ideal (MvPolynomial (Fin 3) ℂ), N ≠ abelianIdeal ∧
      (relationIdeal n).minimalPrimes = {abelianIdeal, N} ∧
      ∃ x ∈ MvPolynomial.zeroLocus ℂ N, x ∉ MvPolynomial.zeroLocus ℂ abelianIdeal := by
  obtain ⟨N, hN, h₁, h₂, h⟩ := exists_relationIdeal_eq_inf hn h3
  refine ⟨N, fun e => h₁ e.ge, Set.ext fun P => ⟨fun hP => ?_, ?_⟩, ?_⟩
  · rcases (Ideal.IsPrime.inf_le hP.1.1).1 (h ▸ hP.1.2) with h' | h'
    · exact Or.inl ((hP.2 ⟨inferInstance, h ▸ inf_le_left⟩ h').antisymm h')
    · exact Or.inr ((hP.2 ⟨hN, h ▸ inf_le_right⟩ h').antisymm h')
  · rintro (rfl | rfl)
    · refine ⟨⟨inferInstance, h ▸ inf_le_left⟩, fun Q hQ hle => ?_⟩
      exact ((Ideal.IsPrime.inf_le hQ.1).1 (h ▸ hQ.2)).elim id fun hNQ => absurd (hNQ.trans hle) h₂
    · refine ⟨⟨hN, h ▸ inf_le_right⟩, fun Q hQ hle => ?_⟩
      exact ((Ideal.IsPrime.inf_le hQ.1).1 (h ▸ hQ.2)).elim
        (fun hAQ => absurd (hAQ.trans hle) h₁) id
  · refine Set.not_subset.1 fun hsub => h₁ ?_
    have := MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hsub
    rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at this

end Canon.PretzelTwoThree

end
