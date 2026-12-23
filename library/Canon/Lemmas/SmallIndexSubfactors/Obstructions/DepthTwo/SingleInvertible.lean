import Canon.Lemmas.SmallIndexSubfactors.Obstructions.BranchInequality
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.Pullback
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.Restriction
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Windows

/-!
# No single invertible vertex at depth two at index five

Let a standard irreducible λ-lattice have exactly one vertex of depth `2` of weight `1`, joined
to the end of the chain by one edge, with projection `p`. The pull-down `u` of `p` in `A 1 3` is
then a symmetry fixing `e 2`, of trace `0`, so `(1 + u) / 2 - e 2` is a projection of `A 1 3` of
trace `1 / 2 - d⁻²`. At index five its weight in the dual lattice would be `3 / 2`, whose square
is no Jones value.

## Main results

* `SmallIndexSubfactors.exists_symmetry_of_weight_one`: the symmetry.
* `SmallIndexSubfactors.false_of_single_weight_one`: the obstruction.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- If a projection `q` is equivalent in `B` to a projection `p` that absorbs `B` up to scalars,
then `q = p`. -/
theorem eq_of_projectionEquiv_of_absorb {B : StarSubalgebra ℂ 𝔄} {p q : 𝔄}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hq0 : q ≠ 0)
    (habs : ∀ x ∈ B, ∃ c : ℂ, x * p = c • p) (L : LambdaLattice 𝔄)
    (h : ProjectionEquiv B q p) : q = p := by
  obtain ⟨v, hv, h1, h2⟩ := h
  have hpv : p * v = v := L.mul_eq_self_of_mul_star_self hp h2
  obtain ⟨c, hc⟩ := habs (star v) (star_mem hv)
  have hsv : star v = c • p := by
    rw [← hc]
    have := congrArg star hpv
    rwa [star_mul, hp.isSelfAdjoint.star_eq, eq_comm] at this
  have hq' : q = (c * star c) • p := by
    have hv' : v = star c • p := by
      rw [← star_star v, hsv, star_smul, hp.isSelfAdjoint.star_eq]
    rw [← h1, hsv, hv', smul_mul_smul_comm, hp.isIdempotentElem.eq]
  have hp0 : p ≠ 0 := fun h => hq0 (by rw [hq', h, smul_zero])
  have hcc := hq.isIdempotentElem.eq
  rw [hq', smul_mul_smul_comm, hp.isIdempotentElem.eq] at hcc
  have hidem : c * star c * (c * star c) = c * star c := sub_eq_zero.1
    ((smul_eq_zero.1 (by rw [sub_smul, hcc, sub_self] :
      (c * star c * (c * star c) - c * star c) • p = 0)).resolve_right hp0)
  have hne : c * star c ≠ 0 := fun h => hq0 (by rw [hq', h, zero_smul])
  rw [hq', (mul_right_eq_self₀.1 hidem).resolve_right hne, one_smul]

/-- With `A 0 1` the scalars and `P` the only vertex of depth `2` of weight `1`, joined to the
chain by one edge, a projection of `A 0 2` of trace `d⁻²` is `e 1` or the projection of `P`. -/
theorem eq_or_eq_of_tr_eq (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) {P : L.PrincipalVertex}
    (hP : P.1 = 2) (hadj : L.wgraph.adj (c 1) P = 1)
    (huniq : ∀ Q : L.PrincipalVertex, Q.1 = 2 → L.wgraph.wt Q = 1 → Q = P)
    {q : 𝔄} (hq : q ∈ L.alg 0 2) (hqq : IsStarProjection q)
    (htr : L.tr q = (L.modulus : ℂ)⁻¹ ^ 2) : q = L.e 1 ∨ q = P.2.out.1 := by
  by_cases hqe : q * L.e 1 = 0
  swap
  · exact Or.inl (eq_e_one_of_tr_eq h01 hq hqq hqe htr)
  right
  have := L.alg_finite 0 2
  have hq0 : q ≠ 0 := fun h => by
    rw [h, map_zero] at htr
    exact L.inv_modulus_sq_ne_zero htr.symm
  obtain ⟨r, hr, hqr⟩ := L.exists_isMinimalProjection_mul_eq _ hq hqq hq0
  have hrI : r ∉ L.basicIdeal 2 := fun hI => by
    obtain ⟨r₀, hr₀, hv⟩ := L.exists_projectionEquiv_mul_e 0 hr hI
    rw [L.eq_one_of_isMinimalProjection_alg_zero_zero hr₀, one_mul] at hv
    have hre : r = L.e 1 := eq_of_projectionEquiv_of_absorb (L.e_isStarProjection 1 le_rfl)
      hr.2.1 hr.2.2.1 (fun x hx => exists_mul_e_one_eq_smul h01 hx) L hv
    rw [hre] at hqr
    exact L.e_ne_zero le_rfl (hqr.symm.trans hqe)
  obtain ⟨R, hR, hrR⟩ := L.exists_vertex_projectionEquiv hr hrI
  have htrR : L.tr r = L.tr R.2.out.1 := ProjectionEquiv.tr_eq L hrR
  have hsub := hr.2.1.sub_of_mul_eq_right hqq hqr
  obtain ⟨s, hs, hs'⟩ := L.exists_tr_eq_of_isStarProjection hsub
  rw [map_sub, htr, htrR, tr_out_depth_two hR, L.inv_modulus_sq_eq_ofReal,
    ← Complex.ofReal_sub, Complex.ofReal_inj] at hs'
  have hpos : 0 < L.modulus⁻¹ ^ 2 := pow_pos (inv_pos.2 L.modulus_pos) 2
  have hwR : L.wgraph.wt R = 1 := le_antisymm (by nlinarith)
    ((L.isGraded_wgraph hst).one_le_wt R)
  obtain rfl : R = P := huniq R hR hwR
  obtain ⟨hRm, -⟩ := L.isMinimalProjection_out R hR
  have hdec : ∀ x ∈ L.alg 0 1, ∃ a : ℂ, x - a • 1 ∈ L.basicIdeal 1 := fun x hx => by
    rw [h01, StarSubalgebra.mem_bot] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one, sub_self]; exact zero_mem _⟩
  have hrp : r = R.2.out.1 := eq_of_projectionEquiv_of_absorb hRm.2.1 hr.2.1 hr.2.2.1
    (fun x hx => exists_mul_out_eq_smul_of_adj_eq_one L hdec (hc.1 1 (by omega)).1 hR hadj hx)
    L hrR
  by_contra hne
  rw [← hrp] at hne
  obtain ⟨t, ht, ht'⟩ := L.exists_tr_eq_pos hsub (sub_ne_zero.2 hne)
  rw [map_sub, htr, htrR, tr_out_depth_two hR, hwR, mul_one, ← L.inv_modulus_sq_eq_ofReal,
    sub_self] at ht'
  exact ht.ne (by exact_mod_cast ht')

/-- When the vertex `P` of weight `1` is the only one, the pull-down of its projection is a
symmetry `u` of `A 1 3` with `e 2 * u = e 2` and trace `0`. -/
theorem exists_symmetry_of_weight_one (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) {P : L.PrincipalVertex}
    (hP : P.1 = 2) (hwP : L.wgraph.wt P = 1) (hadj : L.wgraph.adj (c 1) P = 1)
    (huniq : ∀ Q : L.PrincipalVertex, Q.1 = 2 → L.wgraph.wt Q = 1 → Q = P) :
    ∃ u ∈ L.alg 1 3, star u = u ∧ u * u = 1 ∧ L.e 2 * u = L.e 2 ∧ L.tr u = 0 := by
  set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlam
  set D : ℂ := (L.modulus : ℂ) ^ 2 with hD
  have hDl : D * lam = 1 := by
    rw [hD, hlam, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
      L.modulus_pos.ne'))]
  obtain ⟨hpm, hpI⟩ := L.isMinimalProjection_out P hP
  obtain ⟨hp, hpp, hp0, -⟩ := id hpm
  set p := P.2.out.1 with hpdef
  have htp : L.tr p = lam := by
    rw [hpdef, tr_out_depth_two hP, hwP, mul_one, ← L.inv_modulus_sq_eq_ofReal]
  have he := fun j (hj : 1 ≤ j) => (L.e_isStarProjection j hj)
  have he1p : L.e 1 * p = 0 :=
    L.mul_eq_zero_of_mem_basicIdeal (e_one_mem_basicIdeal L) hpm hpI
  -- the conjugate of `p` and the projection it is the shift of
  obtain ⟨y, hy, hyy, hyp, hytr⟩ := exists_conj_multiJones hst hp hpp
  obtain ⟨q, hq, rfl⟩ := exists_shift_eq (L := L) (i := 0) (j := 2) hy
  have hqq : IsStarProjection q := ⟨shift_injective (L := L)
    (by rw [shift_mul]; exact hyy.isIdempotentElem.eq), shift_injective (L := L)
    (by rw [shift_star]; exact hyy.isSelfAdjoint.star_eq)⟩
  have hqtr : L.tr q = lam := by rw [← tr_shift (L := L) q, hytr, htp]
  -- the pull-down
  have hmem : D • (p * L.e 2) ∈ L.alg 0 3 := (L.alg 0 3).smul_mem
    (mul_mem (L.mem_alg_zero_of_le (by omega) hp)
      (L.alg_mono 1 3 0 3 (by omega) le_rfl (L.e_mem 2 (by omega)))) _
  obtain ⟨u, hu, hue⟩ := L.exists_mem_mul_e_eq' (i := 0) (m := 2) (by omega) hmem
  rw [smul_mul_assoc] at hue
  have he2pe2 : L.e 2 * p * L.e 2 = lam • L.e 2 := by
    rw [L.e_mul_mul_e 0 2 (by omega) p hp]
    have h := L.cond_mem 0 (2 - 1) p
    rw [show 2 - 1 = 1 from rfl] at h ⊢
    rw [h01, StarSubalgebra.mem_bot] at h
    obtain ⟨a, ha⟩ := h
    have h2 := L.tr_cond 0 1 p
    rw [← ha, L.tr_algebraMap, htp] at h2
    rw [← ha, h2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have h2u : L.e 2 * u = L.e 2 := by
    have h2m : L.e 2 ∈ L.alg 1 3 := L.e_mem 2 (by omega)
    refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := 3) le_rfl
      (sub_mem (mul_mem h2m hu) h2m) ?_)
    rw [sub_mul, mul_assoc, hue, mul_smul_comm, ← mul_assoc, ← mul_assoc, he2pe2,
      smul_mul_assoc, smul_smul, hDl, one_smul, sub_self]
  have hz := e_one_mul_pullback_eq hu hq hyp hue
  -- the projection shifted is `p` again
  have hqp : q = p := by
    refine (eq_or_eq_of_tr_eq hst h01 hc hP hadj huniq hq hqq hqtr).resolve_left fun hqe => ?_
    rw [hqe, L.e_mul_e_succ_mul_e 1 le_rfl] at hz
    have h1 : L.e 1 * u = L.e 1 := smul_right_injective 𝔄 L.inv_modulus_sq_ne_zero hz
    have h2 : star u * L.e 1 = L.e 1 := by
      have := congrArg star h1
      rwa [star_mul, (he 1 le_rfl).isSelfAdjoint.star_eq] at this
    have hu1 : u = 1 := by
      have h := L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := 3) le_rfl
        (sub_mem (star_mem hu) (one_mem _)) (by rw [sub_mul, one_mul, h2, sub_self])
      rw [← star_star u, sub_eq_zero.1 h, star_one]
    have h3 : L.e 1 * (u * L.e 1) = 0 := by
      rw [hue, mul_smul_comm, ← mul_assoc, ← mul_assoc, he1p, zero_mul, zero_mul, smul_zero]
    rw [hu1, one_mul, (he 1 le_rfl).isIdempotentElem.eq] at h3
    exact L.e_ne_zero le_rfl h3
  rw [hqp] at hz hy hyy hyp hytr
  have hsu : star u = u := by
    refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := 3) le_rfl
      (sub_mem (star_mem hu) hu) ?_)
    have h := congrArg star hz
    rw [star_smul, star_mul, star_mul, star_mul, hpp.isSelfAdjoint.star_eq,
      (he 1 le_rfl).isSelfAdjoint.star_eq, (he 2 (by omega)).isSelfAdjoint.star_eq,
      ← mul_assoc] at h
    have hls : star lam = lam := by
      rw [hlam, L.inv_modulus_sq_eq_ofReal, Complex.star_def, Complex.conj_ofReal]
    rw [hls] at h
    rw [sub_mul, sub_eq_zero, hue, ← h, smul_smul, hDl, one_smul]
  -- the product of `p` with its conjugate is `d² p f p`
  set y := L.shift p with hydef
  have hpy : p * y = y * p := hst 0 2 2 4 le_rfl (by omega) (by omega) p hp y hy
  have hf := L.multiJones_isStarProjection 2
  have hfp := L.multiJones_mul_mul_multiJones hp
  rw [htp] at hfp
  set s₀ := D • (p * L.multiJones 2 * p) with hs₀
  have hs₀p : IsStarProjection s₀ := by
    refine ⟨?_, ?_⟩
    · change s₀ * s₀ = s₀
      rw [hs₀, smul_mul_smul_comm, show p * L.multiJones 2 * p * (p * L.multiJones 2 * p) =
        p * (L.multiJones 2 * (p * p) * L.multiJones 2) * p by simp only [mul_assoc],
        hpp.isIdempotentElem.eq, hfp, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc D D,
        hDl, mul_one]
    · change star s₀ = s₀
      rw [hs₀, star_smul, star_mul, star_mul, hpp.isSelfAdjoint.star_eq,
        hf.isSelfAdjoint.star_eq, mul_assoc, hD, ← Complex.ofReal_pow, Complex.star_def,
        Complex.conj_ofReal]
  have hsle : p * y * s₀ = s₀ := by
    rw [hs₀, mul_smul_comm]
    congr 1
    rw [show p * y * (p * L.multiJones 2 * p) = p * (y * p) * L.multiJones 2 * p by
      simp only [mul_assoc], ← hpy, ← mul_assoc, hpp.isIdempotentElem.eq,
      mul_assoc p y, hyp, ← mul_assoc, hpp.isIdempotentElem.eq]
  have hs : s₀ = p * y := by
    have hpr := hpp.mul hyy hpy
    by_contra hne
    obtain ⟨t, ht, ht'⟩ := L.exists_tr_eq_pos (hs₀p.sub_of_mul_eq_right hpr hsle)
      (sub_ne_zero.2 (Ne.symm hne))
    rw [map_sub, L.tr_mul_of_mem_of_mem (Nat.zero_le 2) (by omega) hp hy, hytr, htp, hs₀,
      map_smul, smul_eq_mul, L.tr_mul_comm, ← mul_assoc, hpp.isIdempotentElem.eq, L.tr_mul_comm,
      L.tr_multiJones_mul_of_mem hp, htp, pow_two, ← mul_assoc, ← mul_assoc, hDl, one_mul,
      sub_self] at ht'
    exact ht.ne (by exact_mod_cast ht')
  have h13 : L.e 1 * L.e 3 = L.e 3 * L.e 1 := L.e_mul_comm 1 3 le_rfl le_rfl
  -- `y * u = u * e 3`
  have hu4 : u ∈ L.alg 1 4 := L.alg_mono 1 3 1 4 le_rfl (by omega) hu
  have he34 : L.e 3 ∈ L.alg 1 4 := L.alg_mono 2 4 1 4 (by omega) le_rfl (L.e_mem 3 (by omega))
  have hyu : y * u = u * L.e 3 := by
    refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := 4) le_rfl
      (sub_mem (mul_mem (L.alg_mono 2 4 1 4 (by omega) le_rfl hy) hu4) (mul_mem hu4 he34)) ?_)
    rw [sub_mul, sub_eq_zero, mul_assoc y, hue, mul_assoc u, ← h13, ← mul_assoc u, hue,
      mul_smul_comm, smul_mul_assoc]
    congr 1
    calc y * (p * L.e 2 * L.e 1) = p * y * L.e 2 * L.e 1 := by
          rw [hpy]; simp only [mul_assoc]
      _ = D • (p * L.multiJones 2 * p) * L.e 2 * L.e 1 := by rw [← hs]
      _ = D • (D • (p * (L.e 2 * L.e 1 * L.e 3) * (L.e 2 * p * L.e 2) * L.e 1)) := by
          rw [multiJones_two]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          rfl
      _ = D • (p * L.e 2 * (L.e 1 * L.e 3) * L.e 2 * L.e 1) := by
          rw [he2pe2]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul, hDl, mul_one]
      _ = D • (p * L.e 2 * L.e 3 * (L.e 1 * L.e 2 * L.e 1)) := by
          rw [h13]; simp only [mul_assoc]
      _ = p * L.e 2 * L.e 1 * L.e 3 := by
          rw [L.e_mul_e_succ_mul_e 1 le_rfl, mul_smul_comm, smul_smul, hDl, one_smul,
            mul_assoc _ (L.e 3), ← h13, ← mul_assoc]
  -- hence `u * u` commutes with `e 3`, so it is `1`
  have huy : u * y = L.e 3 * u := by
    have := congrArg star hyu
    rwa [star_mul, star_mul, hsu, hyy.isSelfAdjoint.star_eq,
      (he 3 (by omega)).isSelfAdjoint.star_eq] at this
  have h3uu : L.e 3 * (u * u) = u * u * L.e 3 := by
    rw [← mul_assoc, ← huy, mul_assoc u y u, hyu, ← mul_assoc]
  have hscal : ∃ a : ℂ, u * u = a • 1 := by
    obtain ⟨a, ha⟩ : ∃ a : ℂ, L.cond 1 (3 - 1) (u * u) = a • (1 : 𝔄) := by
      have h := L.cond_mem 1 (3 - 1) (u * u)
      rw [alg_succ_eq_bot_of_alg_one h01 1, StarSubalgebra.mem_bot] at h
      obtain ⟨a, ha⟩ := h
      exact ⟨a, by rw [← ha, Algebra.algebraMap_eq_smul_one]⟩
    refine ⟨a, sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero (i := 1) (j := 3) (by omega)
      (sub_mem (mul_mem hu hu) ((L.alg 1 3).smul_mem (one_mem _) _)) ?_)⟩
    have h := L.e_mul_mul_e 1 3 (by omega) (u * u) (mul_mem hu hu)
    rw [h3uu, mul_assoc, (he 3 (by omega)).isIdempotentElem.eq, ha] at h
    rw [sub_mul, h, sub_self]
  obtain ⟨a, hauu⟩ := hscal
  have huu : u * u = 1 := by
    have h1 : L.e 1 * u * (u * L.e 1) = L.e 1 := by
      have he1u : L.e 1 * u = D • (L.e 1 * L.e 2 * p) := by
        rw [← hz, smul_smul, hDl, one_smul]
      rw [he1u, hue, smul_mul_smul_comm, show L.e 1 * L.e 2 * p * (p * L.e 2 * L.e 1) =
        L.e 1 * (L.e 2 * (p * p) * L.e 2) * L.e 1 by simp only [mul_assoc],
        hpp.isIdempotentElem.eq, he2pe2, mul_smul_comm, smul_mul_assoc, smul_smul,
        L.e_mul_e_succ_mul_e 1 le_rfl, smul_smul, mul_assoc, mul_assoc D D,
        show D * (lam * lam) = lam by rw [← mul_assoc, hDl, one_mul], hDl, one_smul]
    rw [mul_assoc (L.e 1), ← mul_assoc u, hauu, smul_mul_assoc, one_mul, mul_smul_comm,
      (he 1 le_rfl).isIdempotentElem.eq] at h1
    have : a = 1 := by
      have h2 : (a - 1) • L.e 1 = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (L.e_ne_zero le_rfl))
    rw [hauu, this, one_smul]
  refine ⟨u, hu, hsu, huu, h2u, ?_⟩
  have h1 := L.tr_mul_e_of_mem' (j := 1) (k := 3) le_rfl (by omega) hu
  rw [hue, map_smul, L.tr_mul_comm, ← mul_assoc, he1p, zero_mul, map_zero, smul_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left L.inv_modulus_sq_ne_zero

/-- A single vertex of weight `1` at depth `2` gives a nonzero projection of the dual lattice,
under the symmetry, of trace `1 / 2` less the index to the power `-1`. -/
theorem exists_dual_projection_of_single_weight_one (hst : L.IsStandard)
    (hd : 2 < L.modulus ^ 2) (h01 : L.alg 0 1 = ⊥) {c : ℕ → L.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 2 c) {P : L.PrincipalVertex} (hP : P.1 = 2)
    (hwP : L.wgraph.wt P = 1) (hadj : L.wgraph.adj (c 1) P = 1)
    (huniq : ∀ Q : L.PrincipalVertex, Q.1 = 2 → L.wgraph.wt Q = 1 → Q = P) :
    ∃ g, g ∈ L.dual.alg 0 2 ∧ IsStarProjection g ∧ g ≠ 0 ∧
      L.dual.tr g = ((1 / 2 - L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨u, hu, hsu, huu, h2u, htru⟩ :=
    exists_symmetry_of_weight_one hst h01 hc hP hwP hadj huniq
  have he := L.e_isStarProjection 2 (by omega)
  set R := (2 : ℂ)⁻¹ • (1 + u) with hR
  have hRp : IsStarProjection R := by
    refine ⟨?_, ?_⟩
    · change R * R = R
      rw [hR, smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, huu,
        show 1 + u + (u + 1) = (2 : ℂ) • (1 + u) by rw [two_smul]; abel, smul_smul]
      norm_num
    · change star R = R
      rw [hR, star_smul, star_add, star_one, hsu]
      norm_num
  have hR2 : R * L.e 2 = L.e 2 := by
    have h : u * L.e 2 = L.e 2 := by
      have := congrArg star h2u
      rwa [star_mul, hsu, he.isSelfAdjoint.star_eq] at this
    rw [hR, smul_mul_assoc, add_mul, one_mul, h, ← two_smul ℂ (L.e 2), smul_smul]
    norm_num
  have hg := he.sub_of_mul_eq_right hRp hR2
  have hgm : R - L.e 2 ∈ L.alg 1 3 :=
    sub_mem ((L.alg 1 3).smul_mem (add_mem (one_mem _) hu) _) (L.e_mem 2 (by omega))
  obtain ⟨g, hgd, hge⟩ := L.exists_dualCarrier_eq (i := 0) (j := 2) hgm
  have hgp : IsStarProjection g := L.isStarProjection_coe_dualCarrier_iff.1 (hge ▸ hg)
  have htg : L.dual.tr g = ((1 / 2 - L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
    change L.tr (g : 𝔄) = _
    rw [hge, map_sub, hR, map_smul, map_add, L.tr_one, htru, L.tr_e (by omega),
      L.inv_modulus_sq_eq_ofReal]
    push_cast
    norm_num
  refine ⟨g, hgd, hgp, fun h => ?_, htg⟩
  have hinv : L.modulus⁻¹ ^ 2 < 1 / 2 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  rw [h, map_zero] at htg
  have h0 : (0 : ℝ) = 1 / 2 - L.modulus⁻¹ ^ 2 := by exact_mod_cast htg
  linarith

/-- At index five no standard irreducible λ-lattice has exactly one vertex of weight `1` at depth
`2`. -/
theorem false_of_single_weight_one (hst : L.IsStandard) (hd : L.modulus ^ 2 = 5)
    (h01 : L.alg 0 1 = ⊥) {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    {P : L.PrincipalVertex} (hP : P.1 = 2) (hwP : L.wgraph.wt P = 1)
    (hadj : L.wgraph.adj (c 1) P = 1)
    (huniq : ∀ Q : L.PrincipalVertex, Q.1 = 2 → L.wgraph.wt Q = 1 → Q = P) : False := by
  obtain ⟨g, hgd, hgp, hg0, htg⟩ :=
    exists_dual_projection_of_single_weight_one hst (by rw [hd]; norm_num) h01 hc hP hwP hadj huniq
  rw [inv_pow, hd, show (1 / 2 - (5 : ℝ)⁻¹) = 3 / 10 by norm_num] at htg
  have key := four_le_or_eq_cos_sq (L.dual_isStandard hst) hgd hgp hg0
  rw [htg, Complex.ofReal_re, L.dual_modulus, hd] at key
  rcases key with h | ⟨n, hn, h⟩
  · norm_num at h
  · have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h50 := Real.sqrt_nonneg (5 : ℝ)
    have hn5 : n < 5 := by
      by_contra hn5
      rw [not_lt] at hn5
      have hle : Real.pi / n ≤ Real.pi / 5 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn5)
      have hcos : Real.cos (Real.pi / 5) ≤ Real.cos (Real.pi / n) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hle
      rw [Real.cos_pi_div_five] at hcos
      have hsq := pow_le_pow_left₀ (by positivity) hcos 2
      nlinarith
    interval_cases n
    · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three] at h
      norm_num at h
    · rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
      norm_num at h

end SmallIndexSubfactors
