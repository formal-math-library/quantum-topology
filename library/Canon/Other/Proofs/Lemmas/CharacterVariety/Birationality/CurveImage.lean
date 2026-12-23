import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.PlaneModel
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Images of plane curves under rational maps

Two rational functions on an irreducible plane curve satisfy one irreducible equation, which
divides every equation between them, even one that is only known off finitely many lines.

## Main results

* `Canon.PlaneCurve.dvd_of_evalEval_eq_zero_of_notMem`
* `Canon.PlaneCurve.exists_curveImage`
-/

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace Canon.PlaneCurve

variable {P : ℂ[X][X]}

/-- An irreducible polynomial of positive degree divides a polynomial that vanishes on its zeros
off finitely many lines of constant inner variable. -/
theorem dvd_of_evalEval_eq_zero_of_notMem (hP : Irreducible P) (hd : 0 < P.natDegree)
    {c : ℂ[X][X]} (S : Finset ℂ)
    (h : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → c.evalEval x.2 x.1 = 0) : P ∣ c := by
  have hdvd : P ∣ c * C (∏ s ∈ S, (X - C s)) := dvd_of_zeros_subset hP fun m l h0 => by
    by_cases hm : m ∈ S
    · rw [evalEval_mul, evalEval_C, eval_prod, Finset.prod_eq_zero hm (by simp), mul_zero]
    · simp [h (l, m) h0 hm]
  refine (hP.prime.dvd_or_dvd hdvd).resolve_right fun hd' => hd.ne' (Nat.le_zero.1 ?_)
  exact (natDegree_le_of_dvd hd' (C_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ =>
    X_sub_C_ne_zero s))).trans_eq (natDegree_C _)

/-- An irreducible polynomial of positive degree has a zero off each finite set of lines of
constant inner variable. -/
theorem exists_evalEval_eq_zero_notMem (hP : Irreducible P) (hd : 0 < P.natDegree)
    (T : Finset ℂ) : ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ T := by
  by_contra h
  push Not at h
  exact hP.not_isUnit (isUnit_of_dvd_one
    (dvd_of_evalEval_eq_zero_of_notMem hP hd T fun x hx hT => absurd (h x hx) hT))

/-- A polynomial in two quotients, cleared of their denominators. -/
theorem exists_aevalAeval_div_eq (q₁ q₂ : ℂ[X][X]) (r₁ r₂ : ℂ[X]) (h : ℂ[X][X]) :
    ∃ (n : ℕ) (c : ℂ[X][X]), ∀ {A : Type} [Field A] [Algebra ℂ A] (M θ : A),
      aeval M r₁ ≠ 0 → aeval M r₂ ≠ 0 →
        aevalAeval (aevalAeval M θ q₂ / aeval M r₂) (aevalAeval M θ q₁ / aeval M r₁) h *
          aeval M (r₁ * r₂) ^ n = aevalAeval M θ c := by
  induction h using Polynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨n, c, hc⟩ := hp
    obtain ⟨n', c', hc'⟩ := hp'
    refine ⟨n + n', c * C ((r₁ * r₂) ^ n') + c' * C ((r₁ * r₂) ^ n), fun M θ h1 h2 => ?_⟩
    rw [map_add, map_add, map_mul (aevalAeval M θ), map_mul (aevalAeval M θ), aevalAeval_C,
      aevalAeval_C, ← hc M θ h1 h2, ← hc' M θ h1 h2, map_pow, map_pow, pow_add]
    ring
  | monomial i a =>
    induction a using Polynomial.induction_on' with
    | add a a' ha ha' =>
      obtain ⟨n, c, hc⟩ := ha
      obtain ⟨n', c', hc'⟩ := ha'
      refine ⟨n + n', c * C ((r₁ * r₂) ^ n') + c' * C ((r₁ * r₂) ^ n), fun M θ h1 h2 => ?_⟩
      rw [map_add, map_add, map_add, map_mul (aevalAeval M θ), map_mul (aevalAeval M θ),
        aevalAeval_C, aevalAeval_C, ← hc M θ h1 h2, ← hc' M θ h1 h2, map_pow, map_pow, pow_add]
      ring
    | monomial j b =>
      refine ⟨i + j, C (C b) * (q₁ ^ i * q₂ ^ j * C (r₁ ^ j * r₂ ^ i)), fun M θ h1 h2 => ?_⟩
      simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_C,
        aeval_X, mul_pow, div_pow]
      field_simp
      ring

/-- The value of a polynomial in two variables at a pair, through polynomials in two variables. -/
theorem aeval_equivMvPolynomial_eq_aevalAeval {A : Type*} [CommRing A] [Algebra ℂ A]
    (v : Fin 2 → A) (p : ℂ[X][X]) :
    MvPolynomial.aeval v (Bivariate.equivMvPolynomial ℂ p) = aevalAeval (v 0) (v 1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial i a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial j b =>
      simp [← C_mul_X_pow_eq_monomial, map_mul, map_pow]

/-- Two rational functions `f` and `g` on an irreducible plane curve, `g` not constant, satisfy an
irreducible equation of positive degree in the value of `f`, and it divides every equation that
they satisfy off finitely many lines. -/
theorem exists_curveImage (hP : Irreducible P) (hd : 0 < P.natDegree) {S : Finset ℂ}
    {f g : ℂ × ℂ → ℂ}
    (hf : ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ f x = q.evalEval x.2 x.1 / r.eval x.2)
    (hg : ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ g x = q.evalEval x.2 x.1 / r.eval x.2)
    (hinf : ∀ T : Finset ℂ, ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S ∧ g x ∉ T) :
    ∃ Q : ℂ[X][X], Irreducible Q ∧ 0 < Q.natDegree ∧ ∀ h : ℂ[X][X],
      (∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → h.evalEval (g x) (f x) = 0) ↔ Q ∣ h := by
  classical
  obtain ⟨q₁, r₁, hf⟩ := hf
  obtain ⟨q₂, r₂, hg⟩ := hg
  have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime hP.prime
  let K := FractionRing (AdjoinRoot P)
  let M : K := algebraMap ℂ[X] K X
  let θ : K := algebraMap (AdjoinRoot P) K (AdjoinRoot.root P)
  have hmk : ∀ c : ℂ[X][X],
      aevalAeval M θ c = algebraMap (AdjoinRoot P) K (AdjoinRoot.mk P c) := fun c => by
    induction c using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, map_mul,
        map_pow, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]
      congr 1
      rw [aeval_algebraMap_apply, aeval_X_left_apply]
  have hker : ∀ c : ℂ[X][X], aevalAeval M θ c = 0 ↔ P ∣ c := fun c => by
    rw [hmk, map_eq_zero_iff _ (IsFractionRing.injective (AdjoinRoot P) K),
      AdjoinRoot.mk_eq_zero]
  have hne : ∀ r : ℂ[X], r ≠ 0 → aeval M r ≠ 0 := fun r hr e => by
    rw [← aevalAeval_C M θ, hker] at e
    have := natDegree_le_of_dvd e (C_ne_zero.2 hr)
    rw [natDegree_C] at this
    omega
  obtain ⟨x₀, hx₀, hx₀S⟩ := exists_evalEval_eq_zero_notMem hP hd S
  have hr₁ : aeval M r₁ ≠ 0 := hne r₁ fun e => (hf x₀ hx₀ hx₀S).1 (by simp [e])
  have hr₂ : aeval M r₂ ≠ 0 := hne r₂ fun e => (hg x₀ hx₀ hx₀S).1 (by simp [e])
  let F : K := aevalAeval M θ q₁ / aeval M r₁
  let Γ : K := aevalAeval M θ q₂ / aeval M r₂
  have hvanish : ∀ h : ℂ[X][X],
      (∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → h.evalEval (g x) (f x) = 0) ↔
        aevalAeval Γ F h = 0 := fun h => by
    obtain ⟨n, c, hc⟩ := exists_aevalAeval_div_eq q₁ q₂ r₁ r₂ h
    have hw : aeval M (r₁ * r₂) ^ n ≠ 0 := pow_ne_zero n (by rw [map_mul]; positivity)
    have hpt : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
        (h.evalEval (g x) (f x) = 0 ↔ c.evalEval x.2 x.1 = 0) := fun x hx hxS => by
      obtain ⟨h1, e1⟩ := hf x hx hxS
      obtain ⟨h2, e2⟩ := hg x hx hxS
      have e := hc x.2 x.1 (by simpa using h1) (by simpa using h2)
      simp only [coe_aevalAeval_eq_evalEval, coe_aeval_eq_eval] at e
      rw [← e1, ← e2] at e
      rw [← e, mul_eq_zero, or_iff_left (pow_ne_zero n (by simp [h1, h2]))]
    have e := hc M θ hr₁ hr₂
    refine ⟨fun hh => ?_, fun hh x hx hxS => ?_⟩
    · rw [(hker c).2 (dvd_of_evalEval_eq_zero_of_notMem hP hd S fun x hx hxS =>
        (hpt x hx hxS).1 (hh x hx hxS))] at e
      exact (mul_eq_zero.1 e).resolve_right hw
    · rw [show aevalAeval (aevalAeval M θ q₂ / aeval M r₂) (aevalAeval M θ q₁ / aeval M r₁) h = 0
        from hh, zero_mul, eq_comm, hker] at e
      obtain ⟨u, rfl⟩ := e
      exact (hpt x hx hxS).2 (by rw [evalEval_mul, hx, zero_mul])
  have : FaithfulSMul ℂ[X] K := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((injective_iff_map_eq_zero _).2 fun r hr => by_contra fun h0 => hne r h0 (by
      rwa [show aeval M r = algebraMap ℂ[X] K r by
        rw [aeval_algebraMap_apply, aeval_X_left_apply]]))
  have halg : Algebra.IsAlgebraic ℂ[X] K := ⟨fun z => by
    have hB : ∀ b : AdjoinRoot P, IsAlgebraic ℂ[X] (algebraMap (AdjoinRoot P) K b) := fun b => by
      have := Algebra.isAlgebraic_adjoin_singleton_iff.2 (AdjoinRoot.isAlgebraic_root hP.ne_zero)
      exact (this b (AdjoinRoot.adjoinRoot_eq_top (f := P) ▸ Algebra.mem_top)).algebraMap
    obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (AdjoinRoot P)⁰ z
    refine IsAlgebraic.of_mul (y := algebraMap (AdjoinRoot P) K b) (mem_nonZeroDivisors_of_ne_zero
      fun e => nonZeroDivisors.ne_zero hb
        (IsFractionRing.injective (AdjoinRoot P) K (by simpa using e)))
      (hB b) ?_
    rw [mul_comm, hab]
    exact hB a⟩
  have hdep : ∃ h : ℂ[X][X], h ≠ 0 ∧ aevalAeval Γ F h = 0 := by
    have hdeg : Algebra.trdeg ℂ K = 1 := by
      rw [← trdeg_add_eq ℂ (S := ℂ[X]) (A := K), Polynomial.trdeg_of_isDomain,
        trdeg_eq_zero, add_zero]
    have : ¬ AlgebraicIndependent ℂ ![Γ, F] := fun hi => by
      have := hi.cardinalMk_le_trdeg
      simp [hdeg] at this
    obtain ⟨p, hp, hp0⟩ : ∃ p, MvPolynomial.aeval ![Γ, F] p = 0 ∧ p ≠ 0 := by
      simpa [algebraicIndependent_iff] using this
    obtain ⟨h, rfl⟩ := (Bivariate.equivMvPolynomial ℂ).surjective p
    exact ⟨h, fun e => hp0 (by simp [e]),
      (aeval_equivMvPolynomial_eq_aevalAeval ![Γ, F] h).symm.trans hp⟩
  let I := RingHom.ker (aevalAeval Γ F : ℂ[X][X] →ₐ[ℂ] K)
  have : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨h₀, hh₀, hh₀I⟩ := hdep
  obtain ⟨Q, hQI, hQ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹_› fun e => hh₀ <| by
    simpa [e] using (show h₀ ∈ I from hh₀I)
  have hconst : ∀ p : ℂ[X], p ≠ 0 → C p ∉ I := fun p hp hpI => by
    obtain ⟨x, hx, hxS, hxT⟩ := hinf p.roots.toFinset
    have := (hvanish (C p)).2 hpI x hx hxS
    rw [evalEval_C] at this
    exact hxT (Multiset.mem_toFinset.2 ((mem_roots hp).2 this))
  have hQd : 0 < Q.natDegree := Nat.pos_of_ne_zero fun h => by
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h
    exact hconst p (fun hp => hQ.ne_zero (by simp [hp])) hQI
  refine ⟨Q, hQ.irreducible, hQd, fun h => (hvanish h).trans
    ⟨fun hh => by_contra fun hnd => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
  · obtain ⟨u, v, r, hr, huv⟩ := exists_mul_add_mul_eq_C hQ.irreducible hQd hnd
    exact hconst r hr (huv ▸ I.add_mem (I.mul_mem_left u hQI)
      (I.mul_mem_left v (RingHom.mem_ker.2 hh)))
  · rw [hu, map_mul, RingHom.mem_ker.1 hQI, zero_mul]

end Canon.PlaneCurve

end
