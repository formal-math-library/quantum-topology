import Canon.AlgebraicSet.PurePart
import Canon.Lemmas.AlgebraicSet.PurePart
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The curve part of a plane set between a curve and a curve with lines

A subset of the complex plane that contains the points with nonzero coordinates of a curve
`B(L, M) = 0` and lies in the union of the curve with finitely many lines `M = c` has the curve,
together with some of these lines, as its part of pure dimension one.

## Main results

* `QHolonomic.exists_aeval_eq_evalEval`: a polynomial in `L` with coefficients polynomial in `M`
  as a polynomial in the two coordinates of the plane.
* `QHolonomic.aeval_eq_zero_of_infinite_of_apply_one_eq`: a polynomial that vanishes at infinitely
  many points of a line `M = c` vanishes on the line.
* `QHolonomic.finite_setOf_evalEval_eq_zero_and_not`: the curve meets the coordinate axes in
  finitely many points.
* `QHolonomic.exists_purePart_one_eq_curve_union_lines`: the part of pure dimension one.
-/

namespace QHolonomic

/-- A polynomial in `L` with coefficients polynomial in `M` is a polynomial in the two
coordinates `L = p 0` and `M = p 1` of the plane, with the same values. -/
theorem exists_aeval_eq_evalEval {K : Type*} [Field K] (B : Polynomial (Polynomial K)) :
    ∃ f : MvPolynomial (Fin 2) K, ∀ p : Fin 2 → K,
      MvPolynomial.aeval p f = Polynomial.evalEval (p 1) (p 0) B := by
  refine ⟨Polynomial.aevalAeval (R := K) (MvPolynomial.X 1) (MvPolynomial.X 0) B, fun p => ?_⟩
  have h : (MvPolynomial.aeval p).comp
      (Polynomial.aevalAeval (R := K) (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.X 0)) =
      Polynomial.aevalAeval (p 1) (p 0) := by
    apply (Polynomial.aevalAevalEquiv K K).symm.injective
    simp
  rw [← Polynomial.coe_aevalAeval_eq_evalEval, ← h]
  rfl

/-- A polynomial in two variables that vanishes at infinitely many points of the line `M = c`
vanishes at every point of that line. -/
theorem aeval_eq_zero_of_infinite_of_apply_one_eq {K : Type*} [Field K]
    {g : MvPolynomial (Fin 2) K} {c : K} {A : Set (Fin 2 → K)} (hA : A.Infinite)
    (hAc : ∀ p ∈ A, p 1 = c) (hg : ∀ p ∈ A, MvPolynomial.aeval p g = 0) {p : Fin 2 → K}
    (hp : p 1 = c) : MvPolynomial.aeval p g = 0 := by
  set v : Fin 2 → Polynomial K := fun i => if i = 0 then Polynomial.X else Polynomial.C c with hv
  set q : Polynomial K := MvPolynomial.aeval v g with hq
  have hval : ∀ x : Fin 2 → K, x 1 = c → MvPolynomial.aeval x g = q.eval (x 0) := by
    intro x hx
    have hx' : (fun i => Polynomial.aeval (x 0) (v i)) = x := by
      funext i
      fin_cases i
      · simp [hv]
      · simp [hv, hx]
    rw [← Polynomial.coe_aeval_eq_eval, hq, MvPolynomial.comp_aeval_apply, hx']
  have hinj : Set.InjOn (fun x : Fin 2 → K => x 0) A := by
    intro x hx y hy hxy
    funext i
    fin_cases i
    · exact hxy
    · exact (hAc x hx).trans (hAc y hy).symm
  have hroots : {t | q.IsRoot t}.Infinite := by
    refine (hA.image hinj).mono ?_
    rintro t ⟨x, hx, rfl⟩
    show q.eval (x 0) = 0
    rw [← hval x (hAc x hx)]
    exact hg x hx
  rw [hval p hp, Polynomial.eq_zero_of_infinite_isRoot q hroots, Polynomial.eval_zero]

/-- The curve `B(L, M) = 0` has finitely many points on the two coordinate axes, when `B` has no
factor in `M` alone and is not divisible by `L`. -/
theorem finite_setOf_evalEval_eq_zero_and_not {K : Type*} [Field K]
    {B : Polynomial (Polynomial K)} (hB : B.IsPrimitive) (hB0 : B.coeff 0 ≠ 0) :
    {p : Fin 2 → K | Polynomial.evalEval (p 1) (p 0) B = 0 ∧ ¬ (p 0 ≠ 0 ∧ p 1 ≠ 0)}.Finite := by
  have hmap : B.map (Polynomial.evalRingHom 0) ≠ 0 := by
    intro h
    have hdvd : Polynomial.C (Polynomial.X : Polynomial K) ∣ B := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro n
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      have hn := congrArg (fun P : Polynomial K => P.coeff n) h
      simpa using hn
    exact Polynomial.not_isUnit_X (hB _ hdvd)
  have hfin : ((({0} : Set K) ×ˢ {m | (B.coeff 0).IsRoot m}) ∪
      ({l | (B.map (Polynomial.evalRingHom 0)).IsRoot l} ×ˢ ({0} : Set K))).Finite :=
    ((Set.finite_singleton 0).prod (Polynomial.finite_setOfPred_isRoot hB0)).union
      ((Polynomial.finite_setOfPred_isRoot hmap).prod (Set.finite_singleton 0))
  have hinj : Function.Injective (fun p : Fin 2 → K => (p 0, p 1)) := by
    intro x y hxy
    funext i
    fin_cases i
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro p ⟨hp, hT⟩
  by_cases h0 : p 0 = 0
  · left
    refine ⟨h0, ?_⟩
    show (B.coeff 0).eval (p 1) = 0
    rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [h0] at hp
    simpa [Polynomial.evalEval] using hp
  · right
    have h1 : p 1 = 0 := by
      by_contra h
      exact hT ⟨h0, h⟩
    refine ⟨?_, h1⟩
    show (B.map (Polynomial.evalRingHom 0)).eval (p 0) = 0
    rw [Polynomial.map_evalRingHom_eval]
    rw [h1] at hp
    exact hp

/-- A subset `W` of the plane that contains every point with nonzero coordinates of the curve
`B(L, M) = 0` and lies in the union of that curve with finitely many lines `M = c` has, as its
part of pure dimension one, the curve together with some of these lines.  Here `B` is a
polynomial in `L` with coefficients polynomial in `M`, without a factor in `M` alone and not
divisible by `L`; a point `p` has the coordinates `L = p 0` and `M = p 1`. -/
theorem exists_purePart_one_eq_curve_union_lines {B : Polynomial (Polynomial ℂ)}
    (hB : B.IsPrimitive) (hB0 : B.coeff 0 ≠ 0) {W : Set (Fin 2 → ℂ)} {S₀ : Finset ℂ}
    (h1 : ∀ p : Fin 2 → ℂ, p 0 ≠ 0 → p 1 ≠ 0 → Polynomial.evalEval (p 1) (p 0) B = 0 → p ∈ W)
    (h2 : ∀ p ∈ W, Polynomial.evalEval (p 1) (p 0) B = 0 ∨ p 1 ∈ S₀) :
    ∃ S : Finset ℂ, MvPolynomial.purePart ℂ 1 W =
      {p : Fin 2 → ℂ | Polynomial.evalEval (p 1) (p 0) B = 0} ∪ {p | p 1 ∈ S} := by
  classical
  set Z : Set (Fin 2 → ℂ) := {p | Polynomial.evalEval (p 1) (p 0) B = 0} with hZ
  set F0 : Set (Fin 2 → ℂ) :=
    {p | Polynomial.evalEval (p 1) (p 0) B = 0 ∧ ¬ (p 0 ≠ 0 ∧ p 1 ≠ 0)} with hF0
  have hF0fin : F0.Finite := finite_setOf_evalEval_eq_zero_and_not hB hB0
  set Wc : ℂ → Set (Fin 2 → ℂ) := fun c => W ∩ {p | p 1 = c} with hWc
  set S : Finset ℂ := S₀.filter fun c => (Wc c).Infinite with hS
  set F1 : Set (Fin 2 → ℂ) := ⋃ c ∈ S₀.filter fun c => ¬ (Wc c).Infinite, Wc c with hF1
  have hF1fin : F1.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _)
      fun c hc => Set.not_infinite.1 (Finset.mem_filter.1 hc).2
  set V : Set (Fin 2 → ℂ) := Z ∪ ⋃ c ∈ S, Wc c with hV
  have hunion : W ∪ F0 = V ∪ F1 := by
    ext p
    constructor
    · rintro (hp | hp)
      · rcases h2 p hp with h | h
        · exact Or.inl (Or.inl h)
        · by_cases hinf : (Wc (p 1)).Infinite
          · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨h, hinf⟩) ⟨hp, rfl⟩))
          · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨h, hinf⟩) ⟨hp, rfl⟩)
      · exact Or.inl (Or.inl hp.1)
    · rintro ((hp | hp) | hp)
      · by_cases hT : p 0 ≠ 0 ∧ p 1 ≠ 0
        · exact Or.inl (h1 p hT.1 hT.2 hp)
        · exact Or.inr ⟨hp, hT⟩
      · obtain ⟨c, -, hpc⟩ := Set.mem_iUnion₂.1 hp
        exact Or.inl hpc.1
      · obtain ⟨c, -, hpc⟩ := Set.mem_iUnion₂.1 hp
        exact Or.inl hpc.1
  have hpure : MvPolynomial.purePart ℂ 1 W = MvPolynomial.purePart ℂ 1 V := by
    rw [← MvPolynomial.purePart_union_finite one_ne_zero W hF0fin, hunion,
      MvPolynomial.purePart_union_finite one_ne_zero V hF1fin]
  obtain ⟨fB, hfB⟩ := exists_aeval_eq_evalEval B
  set f : MvPolynomial (Fin 2) ℂ :=
    fB * ∏ c ∈ S, (MvPolynomial.X 1 - MvPolynomial.C c) with hf
  have hfB0 : fB ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ : ∃ m : ℂ, (B.coeff 0).eval m ≠ 0 := by
      by_contra hall
      exact hB0 (Polynomial.funext fun m => by
        rw [Polynomial.eval_zero]
        exact not_not.1 fun hm => hall ⟨m, hm⟩)
    have h0 := hfB (fun i : Fin 2 => if i = 0 then 0 else m)
    rw [h, map_zero] at h0
    apply hm
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.evalEval] using h0.symm
  have hf0 : f ≠ 0 := by
    refine mul_ne_zero hfB0 (Finset.prod_ne_zero_iff.2 fun c _ h => ?_)
    have h0 := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => c + 1)) h
    simp at h0
  have hzero : MvPolynomial.zeroLocus ℂ (Ideal.span {f}) = Z ∪ {p | p 1 ∈ S} := by
    rw [hf, MvPolynomial.zeroLocus_span_mul, MvPolynomial.zeroLocus_span_prod]
    ext p
    simp only [MvPolynomial.zeroLocus_span, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, forall_eq, Set.mem_iUnion, exists_prop, hfB, map_sub,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero, hZ]
    simp
  have hVsub : V ⊆ MvPolynomial.zeroLocus ℂ (Ideal.span {f}) := by
    rw [hzero]
    rintro p (hp | hp)
    · exact Or.inl hp
    · obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 hp
      refine Or.inr ?_
      show p 1 ∈ S
      rw [hpc.2]
      exact hc
  have hclosure : MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) =
      MvPolynomial.zeroLocus ℂ (Ideal.span {f}) := by
    apply Set.Subset.antisymm
    · exact MvPolynomial.zeroLocus_anti_mono
        (MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.1 hVsub)
    · intro p hp g hg
      rw [hzero] at hp
      rcases hp with hp | hp
      · exact hg p (Or.inl hp)
      · have hinf : (Wc (p 1)).Infinite := (Finset.mem_filter.1 hp).2
        exact aeval_eq_zero_of_infinite_of_apply_one_eq hinf (fun x hx => hx.2)
          (fun x hx => hg x (Or.inr (Set.mem_biUnion hp hx))) rfl
  refine ⟨S, ?_⟩
  rw [hpure, ← MvPolynomial.purePart_zeroLocus_vanishingIdeal, hclosure,
    MvPolynomial.purePart_one_zeroLocus_span_singleton hf0, hzero]

end QHolonomic
