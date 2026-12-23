import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.BelowFiveLevel
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.CyclicAlgebra
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Overlaps
import Canon.Lemmas.Subfactor.Gap.TpoLink

/-!
# The pull-down of the lighter of two branches at depth two

Let depth `2` of the principal graph have two simple branches `P`, `Q` of weights `1 < a < b`. The
projection of `P` is its own conjugate, so its pull-down `u` is a self-adjoint element of `A 1 3`
with `e 2 * u = a • e 2`, trace `0` and squared norm `a`: in the three minimal projections of
`A 1 3` its coefficients are real. When `P` and a branch `S` of the dual have no common vertex at
depth `3`, Wenzl's corners fix the coefficient at `S` up to sign, so one equation relates `a`,
the weight `s` of `S` and the squared modulus.

## Main results

* `FarTopology.Subfactor.exists_pullback`: the element `u`.
* `FarTopology.Subfactor.weight_relation_of_no_common_vertex`: with `r` the weight of the other
  dual branch and `x = d ^ 2`, `x * r = a * r + a * r * s + a * (1 ± s) ^ 2`.
-/

open Module LambdaLattice SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {c : ℕ → L.PrincipalVertex}

/-- The minimal projections `e 1`, `p`, `q` of two branches span `A 0 2` and add up to `1`. -/
theorem expansion_level_two (h01 : L.alg 0 1 = ⊥) {ν p q : 𝔄} (h : L.IsForkData 2 ν p q) :
    1 = L.e 1 + p + q ∧
      ∀ z ∈ L.alg 0 2, ∃ α β γ : ℂ, z = α • L.e 1 + β • p + γ • q := by
  have hI : ∃ s : ℂ, 1 - (p + q) = s • L.e 1 := by
    have h2 := h.one_sub_mem
    rw [basicIdeal_two_eq_span h01, Submodule.mem_span_singleton] at h2
    obtain ⟨s, hs⟩ := h2
    exact ⟨s, hs.symm⟩
  obtain ⟨s, hs⟩ := hI
  have he := (L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq
  have hep : L.e 1 * p = 0 := h.mul_p' _ (e_one_mem_basicIdeal L)
  have heq : L.e 1 * q = 0 := h.mul_q' _ (e_one_mem_basicIdeal L)
  have h1 := congrArg (L.e 1 * ·) hs
  simp only [mul_sub, mul_one, mul_add, hep, heq, add_zero, sub_zero, mul_smul_comm, he] at h1
  have hs1 : s = 1 := by
    have h0 : (s - 1) • L.e 1 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right (L.e_ne_zero le_rfl))
  rw [hs1, one_smul, sub_eq_iff_eq_add] at hs
  have hone : 1 = L.e 1 + p + q := hs.trans (add_assoc _ _ _).symm
  refine ⟨hone, fun z hz => ?_⟩
  obtain ⟨α, hα⟩ := exists_mul_e_one_eq_smul h01 hz
  obtain ⟨β, hβ⟩ := h.mul_p z hz
  obtain ⟨γ, hγ⟩ := h.mul_q z hz
  refine ⟨α, β, γ, ?_⟩
  rw [← hα, ← hβ, ← hγ, ← mul_add, ← mul_add, ← hone, mul_one]

/-- A projection of `A 0 2` with the trace of the lighter branch is the projection of that
branch. -/
theorem eq_branch_of_tr_eq (h01 : L.alg 0 1 = ⊥) {ν p q : 𝔄} (h : L.IsForkData 2 ν p q)
    {a b : ℝ} (ha : 1 < a) (hab : a < b) (hp : L.tr p = ((a * L.modulus⁻¹ ^ 2 : ℝ) : ℂ))
    (hq : L.tr q = ((b * L.modulus⁻¹ ^ 2 : ℝ) : ℂ)) {r : 𝔄} (hr : r ∈ L.alg 0 2)
    (hrp : IsStarProjection r) (hrt : L.tr r = ((a * L.modulus⁻¹ ^ 2 : ℝ) : ℂ)) : r = p := by
  obtain ⟨-, hexp⟩ := expansion_level_two h01 h
  obtain ⟨α, β, γ, hz⟩ := hexp r hr
  have he := (L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq
  have hep : L.e 1 * p = 0 := h.mul_p' _ (e_one_mem_basicIdeal L)
  have heq : L.e 1 * q = 0 := h.mul_q' _ (e_one_mem_basicIdeal L)
  have hpe : p * L.e 1 = 0 := h.p_mul _ (e_one_mem_basicIdeal L)
  have hqe : q * L.e 1 = 0 := h.q_mul _ (e_one_mem_basicIdeal L)
  have hpp := h.p_proj.isIdempotentElem.eq
  have hqq := h.q_proj.isIdempotentElem.eq
  have hqp : q * p = 0 := by
    have := congrArg star h.p_mul_q
    rwa [star_mul, h.p_proj.isSelfAdjoint.star_eq, h.q_proj.isSelfAdjoint.star_eq,
      star_zero] at this
  have hrr := hrp.isIdempotentElem.eq
  have aux : ∀ {w : 𝔄} {κ : ℂ}, w ≠ 0 → r * w = κ • w → κ = 0 ∨ κ = 1 := by
    intro w κ hw hκ
    have h0 : (κ * κ - κ) • w = 0 := by
      rw [sub_smul, mul_smul, ← hκ, ← mul_smul_comm, ← hκ, ← mul_assoc, hrr, sub_self]
    have h1 := (smul_eq_zero.1 h0).resolve_right hw
    rcases mul_eq_zero.1 (show κ * (κ - 1) = 0 by linear_combination h1) with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (sub_eq_zero.1 h2)
  have hα := aux (L.e_ne_zero le_rfl) (κ := α) (by
    rw [hz, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, he, hpe, hqe,
      smul_zero, smul_zero, add_zero, add_zero])
  have hβ := aux h.p_ne (κ := β) (by
    rw [hz, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hep, hpp, hqp,
      smul_zero, smul_zero, zero_add, add_zero])
  have hγ := aux h.q_ne (κ := γ) (by
    rw [hz, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, heq, h.p_mul_q,
      hqq, smul_zero, smul_zero, zero_add, zero_add])
  have ht : 0 < L.modulus⁻¹ ^ 2 := pow_pos (inv_pos.2 L.modulus_pos) 2
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, L.tr_e le_rfl,
    L.inv_modulus_sq_eq_ofReal, hp, hq, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hrt
  have hre := congrArg Complex.re hrt
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> rcases hγ with rfl | rfl <;>
    simp only [zero_mul, one_mul, Complex.add_re, Complex.zero_re, Complex.ofReal_re,
      zero_add, add_zero] at hre <;>
    first
      | (simpa using hz)
      | nlinarith

/-- **The pull-down of the lighter branch.** -/
theorem exists_pullback (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥) {ν p q : 𝔄}
    (h : L.IsForkData 2 ν p q) {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (hp : L.tr p = ((a * L.modulus⁻¹ ^ 2 : ℝ) : ℂ))
    (hq : L.tr q = ((b * L.modulus⁻¹ ^ 2 : ℝ) : ℂ)) :
    ∃ u ∈ L.alg 1 3, star u = u ∧ L.e 2 * u = (a : ℂ) • L.e 2 ∧ L.tr u = 0 ∧
      L.tr (u * u) = (a : ℂ) ∧
      L.e 1 * u = ((L.modulus : ℂ) ^ 2) • (L.e 1 * L.e 2 * p) := by
  set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlam
  set D : ℂ := (L.modulus : ℂ) ^ 2 with hD
  have hDl : D * lam = 1 := by
    rw [hD, hlam, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
      L.modulus_pos.ne'))]
  have hls : star lam = lam := by
    rw [hlam, L.inv_modulus_sq_eq_ofReal, Complex.star_def, Complex.conj_ofReal]
  have hpA : p ∈ L.alg 0 2 := h.p_mem
  have hpp := h.p_proj
  have htp : L.tr p = (a : ℂ) * lam := by rw [hp, hlam, L.inv_modulus_sq_eq_ofReal]; push_cast; rfl
  have he := fun j (hj : 1 ≤ j) => L.e_isStarProjection j hj
  have he1p : L.e 1 * p = 0 := h.mul_p' _ (e_one_mem_basicIdeal L)
  -- the conjugate of `p` is `p`
  obtain ⟨y, hy, hyy, hyp, hytr⟩ := exists_conj_multiJones hst hpA hpp
  obtain ⟨r, hr, rfl⟩ := exists_shift_eq (L := L) (i := 0) (j := 2) hy
  have hrr : IsStarProjection r := ⟨shift_injective (L := L)
    (by rw [shift_mul]; exact hyy.isIdempotentElem.eq), shift_injective (L := L)
    (by rw [shift_star]; exact hyy.isSelfAdjoint.star_eq)⟩
  have hrp : r = p := eq_branch_of_tr_eq h01 h ha hab hp hq hr hrr
    (by rw [← tr_shift (L := L) r, hytr, hp])
  -- the pull-down
  have hmem : D • (p * L.e 2) ∈ L.alg 0 3 := (L.alg 0 3).smul_mem
    (mul_mem (L.mem_alg_zero_of_le (by omega) hpA)
      (L.alg_mono 1 3 0 3 (by omega) le_rfl (L.e_mem 2 (by omega)))) _
  obtain ⟨u, hu, hue⟩ := L.exists_mem_mul_e_eq' (i := 0) (m := 2) (by omega) hmem
  rw [smul_mul_assoc] at hue
  have he2pe2 : L.e 2 * p * L.e 2 = ((a : ℂ) * lam) • L.e 2 := by
    rw [L.e_mul_mul_e 0 2 (by omega) p hpA]
    have h1 := L.cond_mem 0 (2 - 1) p
    rw [show 2 - 1 = 1 from rfl] at h1 ⊢
    rw [h01, StarSubalgebra.mem_bot] at h1
    obtain ⟨s, hs⟩ := h1
    have h2 := L.tr_cond 0 1 p
    rw [← hs, L.tr_algebraMap, htp] at h2
    rw [← hs, h2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have h2u : L.e 2 * u = (a : ℂ) • L.e 2 := by
    have h2m : L.e 2 ∈ L.alg 1 3 := L.e_mem 2 (by omega)
    refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := 3) le_rfl
      (sub_mem (mul_mem h2m hu) ((L.alg 1 3).smul_mem h2m _)) ?_)
    rw [sub_mul, mul_assoc, hue, mul_smul_comm, ← mul_assoc, ← mul_assoc, he2pe2,
      smul_mul_assoc, smul_mul_assoc, smul_smul, mul_left_comm, hDl, mul_one, sub_self]
  have hz := e_one_mul_pullback_eq hu hr hyp hue
  rw [hrp] at hz
  have hsu : star u = u := by
    refine sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := 3) le_rfl
      (sub_mem (star_mem hu) hu) ?_)
    have h1 := congrArg star hz
    rw [star_smul, star_mul, star_mul, star_mul, hpp.isSelfAdjoint.star_eq,
      (he 1 le_rfl).isSelfAdjoint.star_eq, (he 2 (by omega)).isSelfAdjoint.star_eq,
      ← mul_assoc, hls] at h1
    rw [sub_mul, sub_eq_zero, hue, ← h1, smul_smul, hDl, one_smul]
  have he1u : L.e 1 * u = D • (L.e 1 * L.e 2 * p) := by rw [← hz, smul_smul, hDl, one_smul]
  refine ⟨u, hu, hsu, h2u, ?_, ?_, he1u⟩
  · have h1 := L.tr_mul_e_of_mem' (j := 1) (k := 3) le_rfl (by omega) hu
    rw [hue, map_smul, L.tr_mul_comm, ← mul_assoc, he1p, zero_mul, map_zero, smul_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left L.inv_modulus_sq_ne_zero
  · have h1 := L.tr_mul_e_of_mem' (j := 1) (k := 3) le_rfl (by omega) (mul_mem hu hu)
    have h2 : L.tr (u * u * L.e 1) = (a : ℂ) * lam := by
      have e1 : L.tr (u * u * L.e 1) = L.tr (L.e 1 * u * (u * L.e 1)) := by
        rw [L.tr_mul_comm (L.e 1 * u), show u * L.e 1 * (L.e 1 * u) =
          u * (L.e 1 * L.e 1) * u by simp only [mul_assoc], (he 1 le_rfl).isIdempotentElem.eq,
          L.tr_mul_comm (u * L.e 1), ← mul_assoc]
      rw [e1, he1u, hue, smul_mul_smul_comm, show L.e 1 * L.e 2 * p * (p * L.e 2 * L.e 1) =
        L.e 1 * (L.e 2 * (p * p) * L.e 2) * L.e 1 by simp only [mul_assoc],
        hpp.isIdempotentElem.eq, he2pe2, mul_smul_comm, smul_mul_assoc, smul_smul,
        L.e_mul_e_succ_mul_e 1 le_rfl, smul_smul, map_smul, L.tr_e le_rfl, smul_eq_mul, ← hlam]
      linear_combination ((a : ℂ) * lam * (D * lam + 1)) * hDl
    rw [h2, ← hlam, mul_comm lam] at h1
    exact (mul_right_cancel₀ L.inv_modulus_sq_ne_zero h1).symm

/-- The trace of the projection of a vertex of depth `2` of the dual, read in the lattice. -/
theorem tr_coe_out_depth_two {v : L.dual.PrincipalVertex} (hv : v.1 = 2) :
    L.tr (v.2.out.1 : 𝔄) = ((L.dual.wgraph.wt v * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [L.tr_coe_out_eq_traceWeight v, hv]
  congr 1
  change L.dual.wgraph.wt v / _ = _
  rw [inv_pow, div_eq_mul_inv]

/-- The trace of the projection of a vertex of depth `2`. -/
theorem tr_out_depth_two' {v : L.PrincipalVertex} (hv : v.1 = 2) :
    L.tr v.2.out.1 = ((L.wgraph.wt v * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [tr_out_depth_two hv]
  push_cast
  ring

/-- **The weight equation of a pair of branches without a common vertex.** -/
theorem weight_relation_of_no_common_vertex (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    (hc' : L.dual.wgraph.IsChainOf 2 c') {P Q : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q)
    (hP : L.wgraph.adj (c 1) P = 1) (hQ : L.wgraph.adj (c 1) Q = 1)
    (ha : 1 < L.wgraph.wt P) (hab : L.wgraph.wt P < L.wgraph.wt Q)
    {R S : L.dual.PrincipalVertex} (hRS : R ≠ S)
    (hlev' : ∀ w : L.dual.PrincipalVertex, w.1 = 2 ↔ w = R ∨ w = S)
    (hR : L.dual.wgraph.adj (c' 1) R = 1) (hS : L.dual.wgraph.adj (c' 1) S = 1)
    (hno : ∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 →
      finrank ℂ (L.corner 3 (S.2.out.1 : 𝔄) y.2.out.1) = 0) :
    L.modulus ^ 2 * L.dual.wgraph.wt R = L.wgraph.wt P * L.dual.wgraph.wt R +
        L.wgraph.wt P * L.dual.wgraph.wt R * L.dual.wgraph.wt S +
        L.wgraph.wt P * (1 + L.dual.wgraph.wt S) ^ 2 ∨
      L.modulus ^ 2 * L.dual.wgraph.wt R = L.wgraph.wt P * L.dual.wgraph.wt R +
        L.wgraph.wt P * L.dual.wgraph.wt R * L.dual.wgraph.wt S +
        L.wgraph.wt P * (1 - L.dual.wgraph.wt S) ^ 2 := by
  set a := L.wgraph.wt P with hadef
  set wr := L.dual.wgraph.wt R with hwr
  set ws := L.dual.wgraph.wt S with hws
  have hst' := L.dual_isStandard hst
  have h01' := alg_zero_one_dual_eq_bot h01
  have hP2 : P.1 = 2 := (hlev P).2 (Or.inl rfl)
  have hQ2 : Q.1 = 2 := (hlev Q).2 (Or.inr rfl)
  have hR2 : R.1 = 2 := (hlev' R).2 (Or.inl rfl)
  have hS2 : S.1 = 2 := (hlev' S).2 (Or.inr rfl)
  have h := L.isForkData_of_isChainOf le_rfl hc hPQ hlev hP hQ
  have hd' := L.dual.isForkData_of_isChainOf le_rfl hc' hRS hlev' hR hS
  have h' := IsForkData.isDualForkData L hd'
  obtain ⟨u, hu, hsu, h2u, htru, htruu, he1u⟩ := exists_pullback hst h01 h ha hab
    (tr_out_depth_two' hP2) (tr_out_depth_two' hQ2)
  set p := P.2.out.1 with hpdef
  set r : 𝔄 := (R.2.out.1 : 𝔄) with hrdef
  set s : 𝔄 := (S.2.out.1 : 𝔄) with hsdef
  have htr : L.tr r = ((wr * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := tr_coe_out_depth_two hR2
  have hts : L.tr s = ((ws * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := tr_coe_out_depth_two hS2
  have htp : L.tr p = ((a * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := tr_out_depth_two' hP2
  have hτ : 0 < L.modulus⁻¹ ^ 2 := pow_pos (inv_pos.2 L.modulus_pos) 2
  -- the coefficients of `u`
  obtain ⟨uD, huD, huu⟩ := L.exists_dualCarrier_eq (i := 0) (j := 2) hu
  obtain ⟨α, β, γ, hexp⟩ := (expansion_level_two h01' hd').2 uD huD
  have hue : u = α • L.e 2 + β • r + γ • s := by
    rw [← huu, hexp, hrdef, hsdef, ← L.dual_e le_rfl]
    rfl
  have he2 := L.e_isStarProjection 2 (by omega)
  have hI2 : L.e 2 ∈ L.dualIdeal 2 :=
    ⟨L.dual.e 1, e_one_mem_basicIdeal L.dual, L.dual_e le_rfl⟩
  have h2r : L.e 2 * r = 0 := by
    have := congrArg star (h'.p_mul _ hI2)
    rwa [star_mul, he2.isSelfAdjoint.star_eq, h'.p_proj.isSelfAdjoint.star_eq, star_zero] at this
  have h2s : L.e 2 * s = 0 := by
    have := congrArg star (h'.q_mul _ hI2)
    rwa [star_mul, he2.isSelfAdjoint.star_eq, h'.q_proj.isSelfAdjoint.star_eq, star_zero] at this
  have hr2 : r * L.e 2 = 0 := h'.p_mul _ hI2
  have hs2 : s * L.e 2 = 0 := h'.q_mul _ hI2
  have hsr : s * r = 0 := by
    have := congrArg star h'.p_mul_q
    rwa [star_mul, h'.p_proj.isSelfAdjoint.star_eq, h'.q_proj.isSelfAdjoint.star_eq,
      star_zero] at this
  have hrr := h'.p_proj.isIdempotentElem.eq
  have hss := h'.q_proj.isIdempotentElem.eq
  have hα : α = a := by
    rw [hue, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      he2.isIdempotentElem.eq, h2r, h2s, smul_zero, smul_zero, add_zero, add_zero] at h2u
    have h0 : (α - (a : ℂ)) • L.e 2 = 0 := by rw [sub_smul, h2u, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right (L.e_ne_zero (by omega)))
  subst hα
  have hus : u * s = γ • s := by
    rw [hue, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, h2s, hss,
      h'.p_mul_q, smul_zero, smul_zero, zero_add, zero_add]
  have hur : u * r = β • r := by
    rw [hue, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, h2r, hrr,
      hsr, smul_zero, smul_zero, zero_add, add_zero]
  -- the coefficients are real
  have hreal : ∀ {w : 𝔄} {κ : ℂ}, IsStarProjection w → w ≠ 0 → u * w = κ • w →
      w * u = κ • w → star κ = κ := by
    intro w κ hw hw0 hκ hκ'
    have h1 := congrArg star hκ
    rw [star_mul, star_smul, hw.isSelfAdjoint.star_eq, hsu, hκ'] at h1
    have h0 : (star κ - κ) • w = 0 := by rw [sub_smul, ← h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hw0)
  have hγ' : star γ = γ := hreal h'.q_proj h'.q_ne hus (by
    rw [hue, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hs2, hss, hsr,
      smul_zero, smul_zero, zero_add, zero_add])
  have hβ' : star β = β := hreal h'.p_proj h'.p_ne hur (by
    rw [hue, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hr2, hrr,
      h'.p_mul_q, smul_zero, smul_zero, zero_add, add_zero])
  obtain ⟨β, rfl⟩ : ∃ t : ℝ, β = (t : ℂ) := ⟨β.re, (Complex.conj_eq_iff_re.1 hβ').symm⟩
  obtain ⟨γ, rfl⟩ : ∃ t : ℝ, γ = (t : ℂ) := ⟨γ.re, (Complex.conj_eq_iff_re.1 hγ').symm⟩
  -- trace and norm
  have hlin : a + β * wr + γ * ws = 0 := by
    have h1 := htru
    rw [hue, map_add, map_add, map_smul, map_smul, map_smul, L.tr_e (by omega),
      L.inv_modulus_sq_eq_ofReal, htr, hts, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (a + β * wr + γ * ws) * L.modulus⁻¹ ^ 2 = 0 := by
      have h3 := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h3
      linarith
    exact (mul_eq_zero.1 h2).resolve_right hτ.ne'
  have hquad : a * a + β * β * wr + γ * γ * ws = L.modulus ^ 2 * a := by
    have huu2 : u * u = ((a : ℂ) * a) • L.e 2 + ((β : ℂ) * β) • r + ((γ : ℂ) * γ) • s := by
      nth_rewrite 2 [hue]
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hus, hur, smul_smul,
        smul_smul]
      congr 2
      rw [show u * L.e 2 = (a : ℂ) • L.e 2 by
        have := congrArg star h2u
        rwa [star_mul, star_smul, he2.isSelfAdjoint.star_eq, hsu, Complex.star_def,
          Complex.conj_ofReal] at this, smul_smul]
    have h1 := htruu
    rw [huu2, map_add, map_add, map_smul, map_smul, map_smul, L.tr_e (by omega),
      L.inv_modulus_sq_eq_ofReal, htr, hts, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      Complex.ofReal_inj] at h1
    have hone : L.modulus ^ 2 * L.modulus⁻¹ ^ 2 = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 L.modulus_pos.ne')]
    linear_combination L.modulus ^ 2 * h1 -
      (a * a + β * β * wr + γ * γ * ws) * hone
  -- the parts off the ideal are orthogonal
  have hν1 : (c (2 - 1)).2.out.1 = 1 := out_eq_one_of_depth_one h01 (hc.1 1 (by omega)).1
  have hF1 : ((c' (2 - 1)).2.out.1 : 𝔄) = 1 := by
    rw [out_eq_one_of_depth_one h01' (hc'.1 1 (by omega)).1]
    rfl
  have hpair : IsBranchPair L 2 (1 : 𝔄) (1 : 𝔄) p s := by
    refine ⟨?_, ?_, h.p_mem, h.p_proj, h.p_ne, h.p_mul, h.mul_p, h'.q_mem, h'.q_proj, h'.q_ne,
      h'.q_mul, h'.mul_q⟩
    · simpa only [hν1] using h.top
    · simpa only [hF1] using h'.top
  have horth : (p - L.wenzl 2 1 p) * (s - L.wenzl 1 1 s) = 0 := by
    by_contra hne
    have hW := hpair.wenzlCorner le_rfl
    have hW' := hpair.wenzlCorner_left le_rfl
    have hs3 : s ∈ L.alg 0 3 := L.alg_mono 1 3 0 3 (by omega) le_rfl hpair.s_mem
    have hp3 : p ∈ L.alg 0 3 := L.mem_alg_zero_of_le (by omega) hpair.r_mem
    obtain ⟨y, hy, hy1, hy2⟩ := L.exists_vertex_of_mul_ne_zero hp3 hs3
      (sub_mem hp3 hW.minimal.1) (sub_mem hs3 hW'.minimal.1)
      (hW'.minimal.2.1.sub_of_mul_eq_right hpair.s_proj hW'.mul_left)
      (by rw [mul_sub, hpair.r_proj.isIdempotentElem.eq, hW.mul_left])
      (by rw [mul_sub, hpair.s_proj.isIdempotentElem.eq, hW'.mul_left])
      (hpair.s_sub_mul le_rfl) hne
    exact hy2 (hno y hy (by
      rw [show L.wgraph.adj P y = finrank ℂ (L.corner 3 p y.2.out.1) from
        L.adj_eq_finrank_corner hP2 hy]
      exact hy1))
  -- hence the coefficient at `S`
  have hsq : γ * γ = a * a := by
    have hcell := tr_cell_mul_conj le_rfl hpair
    have hcross := tr_wenzl_mul_wenzl le_rfl hpair
    rw [horth, map_zero, sub_zero, L.tr_one, div_one] at hcross
    have hasc2 : L.asc 0 2 = L.e 1 * L.e 2 := by simp [asc_succ]
    have hasc1 : L.asc 0 1 = L.e 1 := by simp [asc_succ]
    set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlam
    have hDl : (L.modulus : ℂ) ^ 2 * lam = 1 := by
      rw [hlam, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
        L.modulus_pos.ne'))]
    have hl : L.tr (s * (L.asc 0 2) * p) = lam * (lam * ((γ : ℂ) * L.tr s)) := by
      have e1 : L.e 1 * L.e 2 * p = lam • (L.e 1 * u) := by
        rw [he1u, smul_smul, mul_comm lam, hDl, one_smul]
      rw [hasc2, mul_assoc, e1, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc,
        L.tr_mul_comm, ← mul_assoc,
        L.tr_mul_e_of_mem' (j := 1) (k := 3) le_rfl (by omega) (mul_mem hu hpair.s_mem), hus,
        map_smul, smul_eq_mul]
    have hY : L.tr (s * (L.asc 0 (2 - 1) * (1 * L.e 2) * star (L.asc 0 (2 - 1)))) =
        lam * (lam * L.tr s) := by
      rw [show 2 - 1 = 1 from rfl, hasc1, one_mul,
        (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq, L.e_mul_e_succ_mul_e 1 le_rfl,
        mul_smul_comm, map_smul, smul_eq_mul,
        L.tr_mul_e_of_mem' (j := 1) (k := 3) le_rfl (by omega) hpair.s_mem]
    rw [hl, hcross, hY, L.tr_one, div_one, htp, hts, hlam, L.inv_modulus_sq_eq_ofReal,
      map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal] at hcell
    simp only [← Complex.ofReal_mul] at hcell
    rw [Complex.ofReal_inj] at hcell
    have hws0 : 0 < ws := (L.dual.isGraded_wgraph hst').wt_pos S
    have hne : (L.modulus⁻¹ ^ 2) ^ 6 * ws ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ hne ?_
    linear_combination hcell
  have hγa : γ = a ∨ γ = -a := mul_self_eq_mul_self_iff.1 hsq
  have ha0 : a ≠ 0 := by linarith
  rcases hγa with rfl | rfl
  · left
    refine mul_left_cancel₀ ha0 ?_
    linear_combination -wr * hquad + (β * wr - a - a * ws) * hlin
  · right
    refine mul_left_cancel₀ ha0 ?_
    linear_combination -wr * hquad + (β * wr - a + a * ws) * hlin

end FarTopology.Subfactor
