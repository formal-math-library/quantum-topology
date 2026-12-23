import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.RelationSquare
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SideChange
import Mathlib.Algebra.DualNumber

/-!
# The two relations of a two-bridge knot group generate the reduced one

With `c = x ^ 2` write `(s, t, r)` for the traces at the ends of a rational tangle. In a
representation over any commutative ring the relation of the two-bridge knot gives `s = 2` and
`t + r = c`. Now `s - 2` is the abelian form times the square of `Φ` and, by the equation of the
quadric, `c - t - r` is the abelian form times `Φ` times a polynomial without a common zero with
`Φ`: at a common zero the moves, which are invertible over the dual numbers, would have a constant
arc, or `Φ` would vanish at `(4, 2)`, where it is odd. So the abelian form times `Φ` lies in the
ideal of the two.

## Main results

* `Canon.CharacterVariety.squareExpand_mem_span`
* `Canon.CharacterVariety.eval₂_squareExpand_eq_zero`
-/

noncomputable section

open Polynomial DualNumber TrivSqZeroExt
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- The substitution of `x ^ 2` for `c`, with complex coefficients. -/
def squareExpand : ℤ[X][X] →+* ℂ[X][X] :=
  mapRingHom ((expand ℂ 2).toRingHom.comp (mapRingHom (Int.castRingHom ℂ)))

theorem eval₂_squareExpand {R : Type*} [CommRing R] [Algebra ℂ R] (x y : R) (p : ℤ[X][X]) :
    eval₂ (aeval x).toRingHom y (squareExpand p) =
      eval₂RingHom (eval₂RingHom (Int.castRingHom R) (x * x)) y p := by
  rw [squareExpand, coe_mapRingHom, eval₂_map, coe_eval₂RingHom]
  congr 1
  exact ringHom_ext (fun n => by simp) (by simp [pow_two])

theorem evalEval_squareExpand (x y : ℂ) (p : ℤ[X][X]) :
    (squareExpand p).evalEval x y =
      eval₂RingHom (eval₂RingHom (Int.castRingHom ℂ) (x * x)) y p := by
  rw [← eval₂_squareExpand, ← coe_evalEvalRingHom, evalEvalRingHom_eq, coe_eval₂RingHom]
  congr 1

theorem map_endTraces_eval₂ {R : Type*} [CommRing R] (c y : R) (l : List ℤ) :
    endTraces c y true l =
      Prod.map (eval₂RingHom (eval₂RingHom (Int.castRingHom R) c) y)
        (Prod.map (eval₂RingHom (eval₂RingHom (Int.castRingHom R) c) y)
          (eval₂RingHom (eval₂RingHom (Int.castRingHom R) c) y))
        (endTraces (C X : ℤ[X][X]) X true l) := by
  have h := map_endTraces (eval₂RingHom (eval₂RingHom (Int.castRingHom R) c) y)
    (C X : ℤ[X][X]) X true l
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X] at h
  exact h.symm

theorem prime_squareExpand_abelianForm (b : ℤ) : Prime (squareExpand (abelianForm b)) := by
  rw [abelianForm]
  split_ifs
  · rw [show squareExpand (X - C 2) = X - C 2 by simp [squareExpand, map_ofNat]]
    exact prime_X_sub_C _
  · rw [show squareExpand (C (X - 2) - X) = -(X - C (X ^ 2 - 2)) by
      simp [squareExpand, map_ofNat]]
    exact (Associated.refl _).neg_right.prime (prime_X_sub_C _)

theorem isTwistStable_eq_two : IsTwistStable (4 : ℂ) fun _ f => f = 2 :=
  ⟨fun _ _ h => h, fun v w x h => by rw [h.fst, h.snd, h.thd]; norm_num⟩

theorem two_dualNumber_eq_zero : (2 : (ZMod 2)[ε]) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) (ZMod 2)[ε]) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- The value at `ε` over the field with two elements of a Chebyshev polynomial. -/
theorem eval_chebyshevC_eps (k : ℤ) :
    (Chebyshev.C (ZMod 2)[ε] k).eval ε = if Even k then 0 else ε := by
  have htwo := two_dualNumber_eq_zero
  induction k using Chebyshev.induct with
  | zero => simp [htwo]
  | one => simp
  | add_two n h1 h0 =>
    rw [Chebyshev.C_add_two, eval_sub, eval_mul, eval_X, h1, h0]
    rcases Int.even_or_odd (n : ℤ) with h | h
    · have h' : ¬Even ((n : ℤ) + 1) := Int.not_even_iff_odd.2 h.add_one
      have h'' : Even ((n : ℤ) + 2) := h.add even_two
      simp [h, h', h'', eps_mul_eps]
    · have hn : ¬Even (n : ℤ) := Int.not_even_iff_odd.2 h
      have h' : Even ((n : ℤ) + 1) := h.add_one
      have h'' : ¬Even ((n : ℤ) + 2) := Int.not_even_iff_odd.2 (h.add_even even_two)
      simp only [hn, h', h'', if_true, if_false, mul_zero, zero_sub]
      exact neg_eq_of_add_eq_zero_left (by rw [← two_mul, htwo, zero_mul])
  | neg_add_one n h0 h1 =>
    rw [Chebyshev.C_sub_one, eval_sub, eval_mul, eval_X, h0, h1]
    rcases Int.even_or_odd (n : ℤ) with h | h
    · have h' : ¬Even (-(n : ℤ) + 1) := Int.not_even_iff_odd.2 h.neg.add_one
      have h'' : ¬Even (-(n : ℤ) - 1) := Int.not_even_iff_odd.2 (h.neg.sub_odd odd_one)
      simp only [even_neg, h, h', h'', if_true, if_false, mul_zero, zero_sub]
      exact neg_eq_of_add_eq_zero_left (by rw [← two_mul, htwo, zero_mul])
    · have hn : ¬Even (n : ℤ) := Int.not_even_iff_odd.2 h
      have h' : Even (-(n : ℤ) + 1) := h.neg.add_one
      have h'' : Even (-(n : ℤ) - 1) := h.neg.sub_odd odd_one
      simp [hn, h', h'', eps_mul_eps]

variable {l : List ℤ} {m : ℤ} {Φ : ℤ[X][X]}
  (h : IsSlopeTrace ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1)
  (hΦ : IsSquareRoot ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1 Φ)

include h hΦ

/-- The square root is odd at `(4, 2)`. -/
theorem evalEval_four_two_ne_zero (hodd : Odd (continuedFractionPair l).2) :
    Φ.evalEval 4 2 ≠ 0 := by
  intro h0
  obtain ⟨ε', hε⟩ := hΦ.sub_two
  set χ : ℤ[X][X] →+* (ZMod 2)[ε] :=
    eval₂RingHom (eval₂RingHom (Int.castRingHom _) 0) ε
  have hfst : (fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom.comp χ =
      (Int.castRingHom (ZMod 2)).comp (evalEvalRingHom 4 2) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun n => ?_) ?_) ?_
    · simp [χ]
    · simp [χ, show (4 : ZMod 2) = 0 from rfl]
    · simp [χ, show (2 : ZMod 2) = 0 from rfl]
  have hΦ0 : (χ Φ).fst = 0 := by
    have h2 := RingHom.congr_fun hfst Φ
    rw [RingHom.comp_apply, RingHom.comp_apply, coe_evalEvalRingHom, h0, map_zero] at h2
    exact h2
  have hsq : χ Φ ^ 2 = 0 := by
    rw [sq]
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hΦ0]
  have hf : χ ((endTraces (C X : ℤ[X][X]) X true l).1) = 0 := by
    have h2 := congrArg χ hε
    rw [map_mul, map_pow, hsq, mul_zero, map_sub, sub_eq_zero] at h2
    rw [h2, map_ofNat, two_dualNumber_eq_zero]
  have hχ : χ = (eval₂RingHom (Int.castRingHom _) ε).comp (mapRingHom (evalRingHom (0 : ℤ))) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun n => ?_) ?_) ?_ <;> simp [χ]
  rw [hχ, RingHom.comp_apply, coe_mapRingHom, h.map_eval_zero, map_mul, coe_eval₂RingHom,
    eval₂_C, ← eval_map, Chebyshev.map_C, eval_chebyshevC_eps,
    if_neg (Int.not_even_iff_odd.2 hodd)] at hf
  have h1 := congrArg TrivSqZeroExt.snd hf
  rcases Int.units_eq_one_or ((continuedFractionPair l).2 + m + 1).negOnePow with hu | hu <;>
    simp [hu] at h1

/-- The abelian form times the square root lies in the ideal of the two relations. -/
theorem squareExpand_mem_span (hodd : Odd (continuedFractionPair l).2) :
    squareExpand (abelianForm m * Φ) ∈ Ideal.span
      {squareExpand ((endTraces (C X : ℤ[X][X]) X true l).1 - 2),
        squareExpand (C X - (endTraces (C X : ℤ[X][X]) X true l).2.1 -
          (endTraces (C X : ℤ[X][X]) X true l).2.2)} := by
  set E := endTraces (C X : ℤ[X][X]) X true l with hE
  obtain ⟨ε', hε⟩ := hΦ.sub_two
  set u : ℤ[X][X] := C (C (ε' : ℤ))
  have hu : u * u = 1 := by
    rw [← C_mul, ← C_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, C_1, C_1]
  set K := squareExpand (abelianForm m) with hKdef
  set P := squareExpand Φ with hPdef
  set M : ℤ[X][X] := E.1 + 2 + E.2.1 * E.2.2 - 2 * C X
  set H := squareExpand (C X - E.2.1 - E.2.2)
  set U := squareExpand u
  have hU : U * U = 1 := by rw [← map_mul, hu, map_one]
  have hquad : (C X - E.2.1 - E.2.2) ^ 2 = -(E.1 - 2) * M := by
    have hq := (isTraceTriple_moveTraces (C X : ℤ[X][X]) true l
      (isTraceTriple_base (C X : ℤ[X][X]) X)).1
    rw [← endTraces_eq_moveTraces, ← hE] at hq
    unfold IsTraceTriple at hq
    linear_combination hq
  have hH : H ^ 2 = P ^ 2 * (K * (-U * squareExpand M)) := by
    rw [← map_pow, hquad, hε, map_mul, map_neg, map_mul, map_mul, map_pow]
    ring
  have hKp : Prime K := prime_squareExpand_abelianForm m
  have hP0 : P ≠ 0 := ((hΦ.monic.map _).ne_zero)
  obtain ⟨H₁, hH₁⟩ : P ∣ H := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hH⟩
  rw [hH₁, mul_pow] at hH
  have hH₁' := mul_left_cancel₀ (pow_ne_zero 2 hP0) hH
  obtain ⟨H₂, rfl⟩ : K ∣ H₁ := hKp.dvd_of_dvd_pow ⟨_, hH₁'⟩
  have hM : squareExpand M = -U * K * H₂ ^ 2 := by
    rw [mul_pow, sq K, mul_assoc] at hH₁'
    linear_combination U * mul_left_cancel₀ hKp.ne_zero hH₁' - squareExpand M * hU
  -- `Φ` and the cofactor have no common zero
  have htop : Ideal.span {P, H₂} = ⊤ := by
    refine PlaneCurve.span_pair_eq_top fun x y hP hH₂ => ?_
    set δ : ℂ[X][X] →+* ℂ[ε] :=
      eval₂RingHom (aeval (inl x : ℂ[ε])).toRingHom (inl y + ε) with hδdef
    set θ : ℤ[X][X] →+* ℂ[ε] :=
      eval₂RingHom (eval₂RingHom (Int.castRingHom _) (inl x * inl x)) (inl y + ε)
    have hδ : ∀ p, δ (squareExpand p) = θ p := fun p => eval₂_squareExpand _ _ p
    have hfst : (fstHom ℂ ℂ ℂ).toRingHom.comp δ = evalEvalRingHom x y := by
      refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_ <;>
        simp [δ, TrivSqZeroExt.algebraMap_eq_inl]
    have hmul : ∀ p q : ℂ[X][X], p.evalEval x y = 0 → q.evalEval x y = 0 → δ (p * q) = 0 := by
      intro p q hp hq
      have hp' : (δ p).fst = 0 := by simpa [hp] using RingHom.congr_fun hfst p
      have hq' : (δ q).fst = 0 := by simpa [hq] using RingHom.congr_fun hfst q
      rw [map_mul]
      ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hp', hq']
    have hs : θ E.1 = 2 := by
      rw [← sub_eq_zero, ← map_ofNat θ 2, ← map_sub, ← hδ, hε, map_mul, map_mul, map_pow, sq,
        map_mul, hmul P P hP hP, mul_zero]
    have htr : θ E.2.2 = inl (x * x) - θ E.2.1 := by
      have hz : θ (C X - E.2.1 - E.2.2) = 0 := by
        rw [← hδ]
        show δ H = 0
        rw [hH₁, mul_left_comm, map_mul, hmul P H₂ hP hH₂, mul_zero]
      have hc : θ (C X) = inl (x * x) := by simp [θ, inl_mul]
      rw [map_sub, map_sub, hc, sub_eq_zero] at hz
      exact hz.symm
    have hM0 : θ M = 0 := by
      rw [← hδ, hM, map_mul, sq, hmul _ _ hH₂ hH₂, mul_zero]
    set T := θ E.2.1
    have heq : (4 : ℂ[ε]) + T * (inl (x * x) - T) - 2 * inl (x * x) = 0 := by
      simp only [M, map_sub, map_add, map_mul, map_ofNat, hs, htr] at hM0
      rw [show θ (C X) = inl (x * x) by simp [θ, inl_mul]] at hM0
      linear_combination hM0
    have hend : endTraces (inl (x * x) : ℂ[ε]) (inl y + ε) true l =
        (2, T, inl (x * x) - T) := by
      rw [map_endTraces_eval₂]
      have hθ : eval₂RingHom (eval₂RingHom (Int.castRingHom ℂ[ε]) (inl (x * x))) (inl y + ε) = θ :=
        by rw [inl_mul]
      rw [hθ]
      exact Prod.ext hs (Prod.ext rfl htr)
    have hundo : undoTraces (inl (x * x) : ℂ[ε]) true l (2, T, inl (x * x) - T) =
        (2, inl y + ε, inl (x * x) - (inl y + ε)) := by
      rw [← hend, endTraces_eq_moveTraces, undoTraces_moveTraces]
    have h4 : (T.fst - 2) * (T.fst - (x * x - 2)) = 0 := by
      have h0 := congrArg TrivSqZeroExt.fst heq
      simp [show (4 : ℂ[ε]).fst = 4 from rfl, show (2 : ℂ[ε]).fst = 2 from rfl] at h0
      linear_combination -h0
    by_cases hc : x * x = 4
    · -- the node at which the three coincide
      have ha : T.fst = 2 := by
        rw [hc] at h4
        rcases mul_eq_zero.1 h4 with h | h <;> linear_combination h
      have h' := congrArg (fun z => (z.2.1).fst) hundo
      simp only [fst_add, fst_inl, fst_eps, add_zero] at h'
      have hmap := map_undoTraces (fstHom ℂ ℂ ℂ).toRingHom (inl (x * x) : ℂ[ε]) true l
        (2, T, inl (x * x) - T)
      have hy : (undoTraces (4 : ℂ) true l (2, 2, 2)).2.1 = y := by
        rw [← h', hc]
        have := congrArg (·.2.1) hmap
        simp [map_ofNat, ha, hc] at this
        norm_num at this
        exact this.symm
      obtain ⟨A, B, C', D, -, -, hG⟩ := exists_slopes_moveTraces (c := (4 : ℂ)) true l
      have hfix := (hG _ isTwistStable_eq_two (2, 2, 2) (0, 1) (1, 0)
        ⟨by simp [slopeDet], by unfold IsTraceTriple; norm_num, rfl, rfl, rfl⟩).2.snd
      rw [hy] at hfix
      refine evalEval_four_two_ne_zero h hΦ hodd ?_
      have hval : ((Φ.evalEval 4 2 : ℤ) : ℂ) = P.evalEval x y := by
        rw [evalEval_squareExpand, hc, hfix]
        refine RingHom.congr_fun (f := (Int.castRingHom ℂ).comp (evalEvalRingHom 4 2)) ?_ Φ
        refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun n => ?_) ?_) ?_ <;> simp
      exact_mod_cast hval.trans hP
    · -- elsewhere the other trace is constant
      have hb : T.snd = 0 := by
        have h0 := congrArg TrivSqZeroExt.snd heq
        simp [show (4 : ℂ[ε]).snd = 0 from rfl, show (2 : ℂ[ε]).snd = 0 from rfl] at h0
        have h0' : T.snd * (x * x - 2 * T.fst) = 0 := by linear_combination h0
        refine (mul_eq_zero.1 h0').resolve_right fun h1 => hc ?_
        rcases mul_eq_zero.1 h4 with h | h
        · linear_combination h1 + 2 * h
        · linear_combination -h1 - 2 * h
      have hT : T = inl T.fst := TrivSqZeroExt.ext rfl hb
      have hmap := map_undoTraces (inlHom ℂ ℂ) (x * x) true l (2, T.fst, x * x - T.fst)
      simp only [Prod.map_apply', map_sub, map_ofNat, inlHom_apply, ← hT] at hmap
      have h1 := congrArg (·.2.1) (hmap.trans hundo)
      simpa using congrArg TrivSqZeroExt.snd h1
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 htop)
  refine Ideal.mem_span_pair.2 ⟨a * U, b, ?_⟩
  rw [hH₁, hε, map_mul, map_mul, map_pow, map_mul, ← hKdef, ← hPdef]
  linear_combination K * P * hab + a * K * P ^ 2 * hU

/-- In every representation over a `ℂ`-algebra the relation of a two-bridge knot makes the
abelian form times the square root vanish. -/
theorem eval₂_squareExpand_eq_zero (hodd : Odd (continuedFractionPair l).2) {R : Type*}
    [CommRing R] [Algebra ℂ R] {u v : SL(2, R)} (huv : u.1.trace = v.1.trace)
    (hrel : TwoBridgeRelation l (u, v)) :
    eval₂ (aeval u.1.trace).toRingHom ((u * v).1.trace) (squareExpand (abelianForm m * Φ)) =
      0 := by
  obtain ⟨he, ht⟩ := traces_pairEnds rfl huv.symm true l
  rw [map_endTraces_eval₂] at ht
  set e := pairEnds true l (u, v)
  set x := u.1.trace
  set E := endTraces (C X : ℤ[X][X]) X true l
  set θ : ℤ[X][X] →+* R :=
    eval₂RingHom (eval₂RingHom (Int.castRingHom R) (x * x)) ((u * v).1.trace)
  have h3 : e 3 = (e 0)⁻¹ := hrel
  have hs : (e 0 * e 3).1.trace = 2 := by
    rw [h3, mul_inv_cancel]; simp [Matrix.trace_one]
  have hsum : x * x = (e 0 * e 1).1.trace + (e 0 * e 2).1.trace := by
    have h13 := he.trace_one_three
    rw [hs, h3, trace_mul_inv_sl, he.trace_eq, he.trace_eq, trace_mul_comm_sl (e 1) (e 0)] at h13
    linear_combination -h13
  have h1 : θ E.1 = 2 := (congrArg Prod.fst ht).symm.trans hs
  have h2 : θ E.2.1 + θ E.2.2 = x * x := by
    rw [hsum]
    exact congrArg₂ (· + ·) (congrArg (·.2.1) ht).symm (congrArg (·.2.2) ht).symm
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (squareExpand_mem_span h hΦ hodd)
  rw [← hab, eval₂_add, eval₂_mul, eval₂_mul, eval₂_squareExpand, eval₂_squareExpand, map_sub,
    map_sub, map_sub, map_ofNat, show θ (C X) = x * x by simp [θ]]
  show _ * (θ E.1 - 2) + _ * (x * x - θ E.2.1 - θ E.2.2) = 0
  rw [h1, sub_sub, h2, sub_self, sub_self, mul_zero, mul_zero, add_zero]

end Canon.CharacterVariety

end
