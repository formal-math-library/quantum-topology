import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.Pullback
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# No finite double edge at depth two

Let a standard λ-lattice have a single vertex `P` of depth `2`, of weight `2`, and no
vertex above. Every minimal projection of `A 0 4` then has trace `d⁻⁴` or `2 d⁻⁴`. The product of
the projection `p` of `P` with its conjugate has trace `4 d⁻⁴`; taking away the part
`(tr p)⁻¹ • p * f 2 * p` of trace `d⁻⁴`, what is left has no part equivalent to `e 1 * e 3`,
while its trace `3 d⁻⁴` is no multiple of `2 d⁻⁴`.

## Main results

* `SmallIndexSubfactors.false_of_double_edge`: the obstruction.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- `e 1 * e 3 = d² • (e 1 * e 3) * f 2 * (e 1 * e 3)`. -/
theorem e_one_mul_e_three_eq :
    L.e 1 * L.e 3 =
      ((L.modulus : ℂ) ^ 2) • (L.e 1 * L.e 3 * L.multiJones 2 * (L.e 1 * L.e 3)) := by
  have he := fun j (hj : 1 ≤ j) => (L.e_isStarProjection j hj).isIdempotentElem.eq
  have h13 : L.e 1 * L.e 3 = L.e 3 * L.e 1 := L.e_mul_comm 1 3 le_rfl le_rfl
  have h1 : L.e 1 * L.e 3 * (L.e 2 * L.e 1 * L.e 3 * L.e 2) * (L.e 1 * L.e 3) =
      ((L.modulus : ℂ)⁻¹ ^ 2) • ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 1 * L.e 3) := by
    calc L.e 1 * L.e 3 * (L.e 2 * L.e 1 * L.e 3 * L.e 2) * (L.e 1 * L.e 3)
        = L.e 1 * L.e 3 * L.e 2 * (L.e 1 * L.e 3) * L.e 2 * L.e 1 * L.e 3 := by
          simp only [mul_assoc]
      _ = L.e 1 * (L.e 3 * L.e 2 * L.e 3) * (L.e 1 * L.e 2 * L.e 1) * L.e 3 := by
          rw [h13]; simp only [mul_assoc]
          rw [← mul_assoc (L.e 3) (L.e 1), ← h13, mul_assoc (L.e 1) (L.e 3)]
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) • ((L.modulus : ℂ)⁻¹ ^ 2) •
            (L.e 1 * (L.e 3 * L.e 1) * L.e 3) := by
          rw [L.e_succ_mul_e_mul_e_succ 2 (by omega), L.e_mul_e_succ_mul_e 1 le_rfl]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by
          rw [← h13, ← mul_assoc, he 1 le_rfl, mul_assoc, he 3 (by omega)]
  have hd : (L.modulus : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')
  rw [multiJones_two, mul_smul_comm, smul_mul_assoc, h1, smul_smul, smul_smul, smul_smul,
    inv_pow, mul_inv_cancel_right₀ hd, mul_inv_cancel₀ hd, one_smul]

/-- No standard λ-lattice has a single vertex of depth `2`, of weight `2`, and none
above it. -/
theorem false_of_double_edge (hst : L.IsStandard)
    {P : L.PrincipalVertex} (hP : P.1 = 2) (honly : ∀ Q : L.PrincipalVertex, Q.1 = 2 → Q = P)
    (hwP : L.wgraph.wt P = 2) (h3 : ∀ Q : L.PrincipalVertex, Q.1 ≠ 3) : False := by
  have hG := L.isGraded_wgraph hst
  have h4 : ∀ Q : L.PrincipalVertex, Q.1 ≠ 4 := fun Q hQ => by
    obtain ⟨R, hR, -⟩ := hG.exists_parent Q (show Q.1 ≠ 0 by omega)
    exact h3 R (by have : R.1 + 1 = Q.1 := hR; omega)
  have := L.alg_finite 0 4
  have := L.alg_finite 0 2
  obtain ⟨hpm, hpI⟩ := L.isMinimalProjection_out P hP
  obtain ⟨hp, hpp, -, hpmin⟩ := id hpm
  set p := P.2.out.1 with hpdef
  set l : ℝ := L.modulus⁻¹ ^ 2 with hl
  have hl0 : 0 < l := pow_pos (inv_pos.2 L.modulus_pos) 2
  have hlc : (L.modulus : ℂ)⁻¹ ^ 2 = (l : ℂ) := L.inv_modulus_sq_eq_ofReal
  set t : ℂ := ((2 * l : ℝ) : ℂ) with ht
  have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have htp : L.tr p = t := by
    rw [hpdef, tr_out_depth_two hP, hwP, ht, hl, mul_comm]
  obtain ⟨y, hy, hyy, hyp, hytr⟩ := exists_conj_multiJones hst hp hpp
  have hcom : ∀ a ∈ L.alg 0 2, a * y = y * a := fun a ha =>
    hst 0 2 2 4 le_rfl (by omega) (by omega) a ha y hy
  have hp4 : p ∈ L.alg 0 4 := L.mem_alg_zero_of_le (by omega) hp
  have hy4 : y ∈ L.alg 0 4 := L.alg_mono 2 4 0 4 (by omega) le_rfl hy
  have hf := L.multiJones_isStarProjection 2
  have hf4 : L.multiJones 2 ∈ L.alg 0 4 := L.multiJones_mem 2
  have hfp := L.multiJones_mul_mul_multiJones hp
  rw [htp] at hfp
  set s₀ := t⁻¹ • (p * L.multiJones 2 * p) with hs₀
  have hs₀p : IsStarProjection s₀ := by
    rw [hs₀, ht]
    refine isStarProjection_inv_smul (by positivity) ?_ ?_
    · rw [star_mul, star_mul, hpp.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq, mul_assoc]
    · rw [show p * L.multiJones 2 * p * (p * L.multiJones 2 * p) =
        p * (L.multiJones 2 * (p * p) * L.multiJones 2) * p by simp only [mul_assoc],
        hpp.isIdempotentElem.eq, hfp, mul_smul_comm, smul_mul_assoc]
  have hsy : IsStarProjection (p * y) := hpp.mul hyy (hcom p hp)
  have hsle : p * y * s₀ = s₀ := by
    rw [hs₀, mul_smul_comm]
    congr 1
    rw [show p * y * (p * L.multiJones 2 * p) = p * (y * p) * L.multiJones 2 * p by
      simp only [mul_assoc], ← hcom p hp, ← mul_assoc, hpp.isIdempotentElem.eq,
      mul_assoc p y, hyp, ← mul_assoc, hpp.isIdempotentElem.eq]
  set g := p * y - s₀ with hg
  have hgp : IsStarProjection g := hs₀p.sub_of_mul_eq_right hsy hsle
  have hgm : g ∈ L.alg 0 4 :=
    sub_mem (mul_mem hp4 hy4) ((L.alg 0 4).smul_mem (mul_mem (mul_mem hp4 hf4) hp4) _)
  have htg : L.tr g = ((3 * l ^ 2 : ℝ) : ℂ) := by
    rw [hg, map_sub, L.tr_mul_of_mem_of_mem (Nat.zero_le 2) (by omega) hp hy, hytr, htp, hs₀,
      map_smul, smul_eq_mul, L.tr_mul_comm, ← mul_assoc, hpp.isIdempotentElem.eq, L.tr_mul_comm,
      L.tr_multiJones_mul_of_mem hp, htp, ← mul_assoc t⁻¹, mul_right_comm t⁻¹, inv_mul_cancel₀ ht0,
      one_mul, hlc, ht]
    push_cast
    ring
  have hs₀' : s₀ * (p * y) = s₀ := by
    have := congrArg star hsle
    rwa [star_mul, hs₀p.isSelfAdjoint.star_eq, hsy.isSelfAdjoint.star_eq] at this
  have hgpy : g * (p * y) = g := by
    rw [hg, sub_mul, hsy.isIdempotentElem.eq, hs₀']
  -- `g` annihilates the image of the two-step Jones projection
  have hgf : ∀ x ∈ L.alg 0 4, g * (x * L.multiJones 2) = 0 := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_multiJones_eq (k := 2) hx
    obtain ⟨b, hb⟩ := hpmin a ha
    have hgpf : g * (p * L.multiJones 2) = 0 := by
      have h1 : p * y * (p * L.multiJones 2) = p * L.multiJones 2 := by
        rw [show p * y * (p * L.multiJones 2) = p * (y * p) * L.multiJones 2 by
          simp only [mul_assoc], ← hcom p hp, ← mul_assoc, hpp.isIdempotentElem.eq,
          mul_assoc p y, hyp, ← mul_assoc, hpp.isIdempotentElem.eq]
      rw [hg, sub_mul, h1, hs₀, smul_mul_assoc,
        show p * L.multiJones 2 * p * (p * L.multiJones 2) =
          p * (L.multiJones 2 * (p * p) * L.multiJones 2) by simp only [mul_assoc],
        hpp.isIdempotentElem.eq, hfp, mul_smul_comm, smul_smul, inv_mul_cancel₀ ht0, one_smul,
        sub_self]
    calc g * (x * L.multiJones 2) = g * (p * (y * a)) * L.multiJones 2 := by
          rw [← hax]
          conv_lhs => rw [← hgpy]
          simp only [mul_assoc]
      _ = g * (p * a * (y * L.multiJones 2)) := by
          rw [← hcom a ha]; simp only [mul_assoc]
      _ = g * (p * a * p * L.multiJones 2) := by rw [hyp]; simp only [mul_assoc]
      _ = 0 := by rw [hb, smul_mul_assoc, mul_smul_comm, hgpf, smul_zero]
  -- every minimal projection below `g` has trace `2 d⁻⁴`
  have hmin : ∀ q, IsMinimalProjection (L.alg 0 4) q → g * q = q →
      L.tr q = ((2 * l ^ 2 : ℝ) : ℂ) := by
    intro q hq hgq
    have hqI : q ∈ L.basicIdeal 4 := by
      by_contra h
      obtain ⟨w, hw, -⟩ := L.exists_vertex_projectionEquiv hq h
      exact h4 w hw
    obtain ⟨r, hr, hqr⟩ := L.exists_projectionEquiv_mul_e 2 hq hqI
    by_cases hrI : r ∈ L.basicIdeal 2
    · exfalso
      obtain ⟨r₀, hr₀, hrr⟩ := L.exists_projectionEquiv_mul_e 0 hr hrI
      rw [L.eq_one_of_isMinimalProjection_alg_zero_zero hr₀, one_mul] at hrr
      obtain ⟨v, hv, hvq, hve⟩ :=
        ProjectionEquiv.trans hq.2.1.isIdempotentElem ((L.e_isStarProjection 1 le_rfl).mul
          (L.e_isStarProjection 3 (by omega)) (L.e_mul_comm 1 3 le_rfl le_rfl)).isIdempotentElem
          hqr (ProjectionEquiv.mul_e L 2 hrr)
      have hve' : IsStarProjection (L.e 1 * L.e 3) := (L.e_isStarProjection 1 le_rfl).mul
        (L.e_isStarProjection 3 (by omega)) (L.e_mul_comm 1 3 le_rfl le_rfl)
      have hev : L.e 1 * L.e 3 * v = v := L.mul_eq_self_of_mul_star_self hve' hve
      have hvq' : v * q = v := L.mul_eq_self_of_star_mul_self hq.2.1 hvq
      have hgv : g * star v = star v := by
        have h := congrArg star hvq'
        rw [star_mul, hq.2.1.isSelfAdjoint.star_eq] at h
        rw [← h, ← mul_assoc, hgq]
      have hsv : star v * (L.e 1 * L.e 3) = star v := by
        have h := congrArg star hev
        rwa [star_mul, hve'.isSelfAdjoint.star_eq] at h
      have h13m : L.e 1 * L.e 3 ∈ L.alg 0 4 :=
        mul_mem (L.mem_alg_zero_of_le (by omega) (e_one_mem L)) (L.e_succ_mem_alg_zero 2)
      have h0 : star v = 0 := by
        rw [← hgv, ← hsv, e_one_mul_e_three_eq, mul_smul_comm, mul_smul_comm,
          ← mul_assoc (star v), ← mul_assoc g, ← mul_assoc (star v),
          hgf _ (mul_mem (star_mem hv) h13m), zero_mul, smul_zero]
      rw [star_eq_zero.1 h0, mul_zero] at hvq
      exact hq.2.2.1 hvq.symm
    · obtain ⟨R, hR, hrR⟩ := L.exists_vertex_projectionEquiv hr hrI
      rw [ProjectionEquiv.tr_eq L hqr, L.tr_mul_e (by omega) (L.mem_alg_zero_of_le (by omega) hr.1),
        ProjectionEquiv.tr_eq L hrR, honly R hR, ← hpdef, htp, hlc, ht]
      push_cast
      ring
  -- two steps down
  have hg0 : g ≠ 0 := fun h => by
    rw [h, map_zero] at htg
    have : (0 : ℝ) = 3 * l ^ 2 := by exact_mod_cast htg
    nlinarith
  obtain ⟨q, hq, hgq⟩ := L.exists_isMinimalProjection_mul_eq _ hgm hgp hg0
  have hg' := hq.2.1.sub_of_mul_eq_right hgp hgq
  have htg' : L.tr (g - q) = ((l ^ 2 : ℝ) : ℂ) := by
    rw [map_sub, htg, hmin q hq hgq]
    push_cast
    ring
  have hg'0 : g - q ≠ 0 := fun h => by
    rw [h, map_zero] at htg'
    have : (0 : ℝ) = l ^ 2 := by exact_mod_cast htg'
    nlinarith
  obtain ⟨q', hq', hgq'⟩ := L.exists_isMinimalProjection_mul_eq _ (sub_mem hgm hq.1) hg' hg'0
  have hgg' : g * q' = q' := by
    have hgqg : g * (g - q) = g - q := by rw [mul_sub, hgp.isIdempotentElem.eq, hgq]
    rw [← hgq', ← mul_assoc, hgqg]
  obtain ⟨r, hr, hr'⟩ :=
    L.exists_tr_eq_of_isStarProjection (hq'.2.1.sub_of_mul_eq_right hg' hgq')
  rw [map_sub, htg', hmin q' hq' hgg', ← Complex.ofReal_sub, Complex.ofReal_inj] at hr'
  nlinarith

end SmallIndexSubfactors
