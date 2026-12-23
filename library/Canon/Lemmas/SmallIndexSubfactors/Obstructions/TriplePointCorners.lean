import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointOverlaps
import Canon.Lemmas.Subfactor.Gap.TpoAlgebra

/-!
# A branch of the dual fork with no new part

At a fork of a λ-lattice and of its dual, let the branch `p'` of the dual fork have trace
`d⁻² tr ν`, so that it is its own Wenzl corner in `A 0 (n + 1)`. Then the overlaps of the four
Wenzl corners are determined by the traces, and the triangle of
`SmallIndexSubfactors.sq_sub_le_of_overlaps` bounds `tr p * tr q` from below
(`SmallIndexSubfactors.le_four_mul_tr_of_tr_eq`).
-/

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

omit [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] in
/-- A projection that kills the complement of a projection lies below it. -/
private theorem below_of_mul_one_sub {r F : 𝔄} (hr : IsStarProjection r)
    (hF : IsStarProjection F) (h : r * (1 - F) = 0) : r * F = r ∧ F * r = r := by
  rw [mul_sub, mul_one, sub_eq_zero] at h
  refine ⟨h.symm, ?_⟩
  have := congrArg star h.symm
  rwa [star_mul, hr.isSelfAdjoint.star_eq, hF.isSelfAdjoint.star_eq] at this

/-- **The triple point inequality on traces.** Let `p`, `q` be the branches of a fork of level `n`
of a λ-lattice of modulus `d` above the chain ending with `ν₀`, `ν`, and `p'`, `q'` those of a
fork of the dual above a chain of the same traces. If `tr p' = d⁻² tr ν`, then
`tr ν ((1 - d⁻²) tr ν - d⁻² tr ν₀) ≤ 4 tr p tr q`. -/
theorem le_four_mul_tr_of_tr_eq (L : LambdaLattice 𝔄) {n : ℕ} (hn : 2 ≤ n)
    {ν₀ ν p q F₀ F p' q' : 𝔄} (h₀ : L.IsChainTop (n - 2) ν₀) (h : L.IsForkData n ν p q)
    (h' : L.IsDualForkData n F p' q') (hdw : p' + q' = F - L.wenzl n F₀ F)
    (hF : L.tr F = L.tr ν) (hF₀ : L.tr F₀ = L.tr ν₀)
    (htr' : L.tr p' = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν) :
    (L.tr ν).re * ((1 - L.modulus⁻¹ ^ 2) * (L.tr ν).re - L.modulus⁻¹ ^ 2 * (L.tr ν₀).re) ≤
      4 * (L.tr p).re * (L.tr q).re := by
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  -- inclusions of the ideals
  have hJ : L.basicIdeal (n - 1) ≤ L.basicIdeal n := hn1 ▸ L.basicIdeal_le_succ (n - 1)
  have hD : L.dualIdeal (n - 1) ≤ L.basicIdeal n :=
    hn1 ▸ L.dualIdeal_le_basicIdeal_succ (n - 1)
  have hDD : L.dualIdeal (n - 1) ≤ L.dualIdeal n := by
    have := Submodule.map_mono (f := L.dualCarrier.subtype.toAlgHom.toLinearMap)
      (L.dual.basicIdeal_le_succ (n - 1))
    rwa [hn1] at this
  -- the branches lie below the ends of the chains
  have hpJ : ∀ j ∈ L.basicIdeal (n - 1), p * j = 0 := fun j hj => h.p_mul j (hJ hj)
  have hqJ : ∀ j ∈ L.basicIdeal (n - 1), q * j = 0 := fun j hj => h.q_mul j (hJ hj)
  have hFp := h'.top.proj
  have bp := below_of_mul_one_sub h.p_proj hFp (h.p_mul _ (hD h'.top.one_sub_mem))
  have bq := below_of_mul_one_sub h.q_proj hFp (h.q_mul _ (hD h'.top.one_sub_mem))
  have bp' := below_of_mul_one_sub h'.p_proj hFp (h'.p_mul _ (hDD h'.top.one_sub_mem))
  have bq' := below_of_mul_one_sub h'.q_proj hFp (h'.q_mul _ (hDD h'.top.one_sub_mem))
  have bν := below_of_mul_one_sub h.p_proj h.top.proj (hpJ _ h.top.one_sub_mem)
  have hν0 : ν ≠ 0 := fun h0 => h.p_ne (by rw [← bν.1, h0, mul_zero])
  have hνν₀ : ν * ν₀ = ν :=
    (below_of_mul_one_sub h.top.proj h₀.proj
      (h.top.mul_eq_zero _ (hn2 ▸ L.basicIdeal_le_succ (n - 2) <| h₀.one_sub_mem))).1
  have hν₀0 : ν₀ ≠ 0 := fun h0 => hν0 (by rw [← hνν₀, h0, mul_zero])
  have hF0 : F ≠ 0 := fun h0 => h'.p_ne (by rw [← bp'.2, h0, zero_mul])
  have hFmem : F ∈ L.alg 0 n := by
    have := h'.top.mem
    rw [hn1] at this
    exact L.alg_mono 1 n 0 n (Nat.zero_le 1) le_rfl this
  -- the four corners
  have WP := h.top.isWenzlCorner (by omega) h.p_mem h.p_proj h.p_ne hpJ
  have WQ := h.top.isWenzlCorner (by omega) h.q_mem h.q_proj h.q_ne hqJ
  have WP' := h.top.isWenzlCorner_left hn h'.p_mem h'.p_proj h'.p_ne h'.p_mul
  have WQ' := h.top.isWenzlCorner_left hn h'.q_mem h'.q_proj h'.q_ne h'.q_mul
  have KP := h.top.sub_wenzl_mul (by omega) h.p_mem h.p_proj h.p_ne hpJ h.mul_p
  have KQ := h.top.sub_wenzl_mul (by omega) h.q_mem h.q_proj h.q_ne hqJ h.mul_q
  have KQ' := h.top.sub_wenzl_left_mul hn h'.q_mem h'.q_proj h'.q_ne h'.q_mul h'.mul_q
  have hε := h.top.tr_wenzl_mul_e_mul_wenzl_mul_e (by omega) h.p_mem h.p_proj h.p_ne hpJ h.q_mem
    h.q_proj h.q_ne hqJ
  -- the first dual branch is its own corner
  have hp'eq : L.wenzl 1 ν p' = p' := by
    have hd := WP'.minimal.2.1.sub_of_mul_eq_right h'.p_proj WP'.mul_left
    refine (sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)).symm
    rw [hd.isSelfAdjoint.star_eq, hd.isIdempotentElem.eq, map_sub, WP'.tr_eq, htr', sub_self]
  rw [hp'eq] at WP'
  set πP := L.wenzl n ν p
  set πQ := L.wenzl n ν q
  set πQ' := L.wenzl 1 ν q'
  -- what the corners of the first fork see of the second fork
  have hcross : ∀ π : 𝔄, IsStarProjection π → π ∈ L.basicIdeal (n + 1) →
      π * πQ' = π * q' := by
    intro π hπ hπJ
    have := congrArg star (KQ' π hπJ)
    rw [star_mul, hπ.isSelfAdjoint.star_eq, star_sub, WQ'.minimal.2.1.isSelfAdjoint.star_eq,
      h'.q_proj.isSelfAdjoint.star_eq, star_zero, mul_sub, sub_eq_zero] at this
    exact this.symm
  have eP := hcross πP WP.minimal.2.1 WP.mem_ideal
  have eQ := hcross πQ WQ.minimal.2.1 WQ.mem_ideal
  have hD' := L.dualIdeal_le_basicIdeal_succ n h'.one_sub_mem
  have eP' : πP * p' = p * p' := by
    have := KP _ WP'.mem_ideal
    rw [sub_mul, sub_eq_zero] at this
    exact this.symm
  have eQ' : πQ * p' = q * p' := by
    have := KQ _ WP'.mem_ideal
    rw [sub_mul, sub_eq_zero] at this
    exact this.symm
  have rP : πP * q' = p * q' - p + πP := by
    have : πP * q' = p * q' - p + πP + (p * p' - πP * p') +
        (p - πP) * (1 - (p' + q')) := by noncomm_ring
    rw [this, KP _ hD', eP', sub_self, add_zero, add_zero]
  have rQ : πQ * q' = q * q' - q + πQ := by
    have : πQ * q' = q * q' - q + πQ + (q * p' - πQ * p') +
        (q - πQ) * (1 - (p' + q')) := by noncomm_ring
    rw [this, KQ _ hD', eQ', sub_self, add_zero, add_zero]
  -- the traces
  obtain ⟨φ, hφ, hφν⟩ := L.exists_tr_eq_pos h.top.proj hν0
  obtain ⟨φ₀, hφ₀, hφν₀⟩ := L.exists_tr_eq_pos h₀.proj hν₀0
  obtain ⟨tP, htP, htrp⟩ := L.exists_tr_eq_pos h.p_proj h.p_ne
  obtain ⟨tQ, htQ, htrq⟩ := L.exists_tr_eq_pos h.q_proj h.q_ne
  obtain ⟨sQ, -, htrq'⟩ := L.exists_tr_eq_pos h'.q_proj h'.q_ne
  set τ : ℝ := L.modulus⁻¹ ^ 2 with hτ
  have hτc : (L.modulus : ℂ)⁻¹ ^ 2 = (τ : ℂ) := by
    rw [hτ]
    push_cast
    rfl
  have hτ0 : 0 < τ := pow_pos (inv_pos.2 L.modulus_pos) 2
  have hφc : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφ.ne'
  rw [hτc, hφν, ← Complex.ofReal_mul] at htr'
  have ht : tP + tQ = φ - τ * φ₀ := by
    have := congrArg L.tr (LambdaLattice.IsForkData.add_eq L hn h₀ h)
    rw [map_add, map_sub, L.tr_wenzl (k := n - 1) (by omega) ν₀ h.top.mem h.top.proj hν0, htrp,
      htrq, hφν, hφν₀, hτc] at this
    exact_mod_cast this
  have hs : τ * φ + sQ = φ - τ * φ₀ := by
    have := congrArg L.tr hdw
    rw [map_add, map_sub, L.tr_wenzl (by omega) F₀ hFmem hFp hF0, htr', htrq', hF, hF₀,
      hφν, hφν₀, hτc] at this
    exact_mod_cast this
  have hS : πP * (p' + πQ') * πQ = ((-(φ₀ / φ) : ℝ) : ℂ) • (πP * L.e n * πQ) := by
    have hπPF : πP * F = πP := by rw [← WP.mul_right, mul_assoc, bp.1]
    have hFπQ : F * πQ = πQ := by rw [← WQ.mul_left, ← mul_assoc, bq.2]
    have hπPQ : πP * πQ = 0 := by
      rw [← WP.mul_right, ← WQ.mul_left, mul_assoc, ← mul_assoc p, h.p_mul_q, zero_mul,
        mul_zero]
    have e2 : πP * (F * L.e n * F) * πQ = πP * L.e n * πQ := by
      calc πP * (F * L.e n * F) * πQ = πP * F * L.e n * (F * πQ) := by simp only [mul_assoc]
        _ = πP * L.e n * πQ := by rw [hπPF, hFπQ]
    rw [mul_add, eP, ← mul_add, hdw, mul_sub, sub_mul, hπPF, hπPQ, zero_sub, LambdaLattice.wenzl,
      mul_smul_comm, smul_mul_assoc, e2, hF₀, hF, hφν, hφν₀, ← neg_smul]
    congr 1
    push_cast
    ring
  have trF := fun {a s : 𝔄} (ha : a ∈ L.alg 0 n) (hs : s ∈ L.alg 1 (n + 1)) (haF : a * F = a)
      (hFs : F * s = s) (hsF : s * F = s) =>
    (LambdaLattice.IsDualChainTop.tr_mul L (by omega : 1 ≤ n) h'.top ha hs haF hFs hsF).trans
      (by rw [hF, hφν] : L.tr a * L.tr s / L.tr F = L.tr a * L.tr s / (φ : ℂ))
  have hpos : ∀ x : 𝔄, ∃ r : ℝ, 0 ≤ r ∧ L.tr (star x * x) = r := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, le_rfl, by rw [hx, mul_zero, map_zero, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, hr'⟩ := L.tr_star_mul_self_pos x hx
      exact ⟨r, hr.le, hr'⟩
  have key := sq_sub_le_of_overlaps L.tr L.tr_mul_comm hpos L.tr_star WP.minimal.2.1
    WQ.minimal.2.1 WP'.minimal.2.1 WQ'.minimal.2.1
    (L.e_isStarProjection n (by omega)).isSelfAdjoint.star_eq (m := τ * φ) (aP := τ * tP)
    (aQ := τ * tQ) (bP := τ * φ - τ * φ₀ * tP / φ - τ * tP)
    (bQ := τ * φ - τ * φ₀ * tQ / φ - τ * tQ) (E := τ * tP * tQ / φ) (mul_pos hτ0 hφ)
    htr' (by rw [WQ'.tr_eq, hτc, hφν, Complex.ofReal_mul])
    (WP'.minimal.2.2.2 πQ WQ.minimal.1) (WQ'.minimal.2.2.2 πQ WQ.minimal.1)
    ?_ ?_ ?_ ?_ hS ?_
  · rw [hφν, hφν₀, htrp, htrq]
    simp only [Complex.ofReal_re]
    set X := tP * tQ
    set B := φ₀ * ((1 - τ) * φ - τ * φ₀)
    have hid : ((τ * φ) * (-(φ₀ / φ)) ^ 2 * (τ * tP * tQ / φ) - τ * tP * (τ * tQ) -
          (τ * φ - τ * φ₀ * tP / φ - τ * tP) * (τ * φ - τ * φ₀ * tQ / φ - τ * tQ)) ^ 2 -
        4 * (τ * tP * (τ * tQ)) *
          ((τ * φ - τ * φ₀ * tP / φ - τ * tP) * (τ * φ - τ * φ₀ * tQ / φ - τ * tQ)) =
        τ ^ 4 * ((4 * φ₀ * X / φ - B) * (-B)) := by
      obtain rfl : tQ = φ - τ * φ₀ - tP := by linarith
      simp only [X, B]
      field_simp
      ring
    rcases le_or_gt ((1 - τ) * φ - τ * φ₀) 0 with hneg | hgt
    · nlinarith [mul_pos htP htQ, mul_nonpos_of_nonneg_of_nonpos hφ.le hneg]
    · have hB : 0 < B := mul_pos hφ₀ hgt
      have h1 : 0 ≤ 4 * φ₀ * X / φ - B := by
        by_contra hc
        have := mul_pos (pow_pos hτ0 4) (mul_pos_of_neg_of_neg (not_le.1 hc) (neg_lt_zero.2 hB))
        linarith
      have h2 := mul_nonneg h1 hφ.le
      have h3 : (4 * φ₀ * X / φ - B) * φ =
          φ₀ * (4 * tP * tQ - φ * ((1 - τ) * φ - τ * φ₀)) := by
        simp only [X, B]
        field_simp
      rw [h3] at h2
      have := (mul_nonneg_iff_of_pos_left hφ₀).1 h2
      linarith
  · rw [eP', trF h.p_mem h'.p_mem bp.1 bp'.2 bp'.1, htrp, htr']
    push_cast
    field_simp
  · rw [eQ', trF h.q_mem h'.p_mem bq.1 bp'.2 bp'.1, htrq, htr']
    push_cast
    field_simp
  · rw [eP, rP, map_add, map_sub, trF h.p_mem h'.q_mem bp.1 bq'.2 bq'.1, htrp, htrq',
      WP.tr_eq, hτc, hφν, show sQ = φ - τ * φ₀ - τ * φ by linarith]
    push_cast
    field_simp
    ring
  · rw [eQ, rQ, map_add, map_sub, trF h.q_mem h'.q_mem bq.1 bq'.2 bq'.1, htrq, htrq',
      WQ.tr_eq, hτc, hφν, show sQ = φ - τ * φ₀ - τ * φ by linarith]
    push_cast
    field_simp
    ring
  · rw [hε, hτc, htrp, htrq, hφν]
    push_cast
    rfl

end SmallIndexSubfactors
