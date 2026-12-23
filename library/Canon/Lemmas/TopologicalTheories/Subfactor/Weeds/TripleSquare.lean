import Canon.Lemmas.SmallIndexSubfactors.Obstructions.CrossedNeighbours
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Mathlib.Tactic.LinearCombination

/-!
# The square at a triple point with a pair of branches without common neighbour

Let the principal graphs of a standard λ-lattice and of its dual branch at a common first branch
point of depth `n - 1`, and let the branches `Q`, `Q'` of weights `b`, `b'` have no common
neighbour one depth up, through a twisted edge on the side of `Q'`. Then all nine moduli in the
matrix of the square at the branch point are given by the weights, and the orthogonality of two
of its rows is the condition `|v² (s - b - b') - b b' (s - u)| ≤ 2 b b'`, with `u`, `v` the
weights of the last two depths of the chain and `s` the sum of the two branches. It takes the
part of Penneys's triple point obstruction in the weeds of annular multiplicities `*11`, without
rotational eigenvalues.

## Main results

* `FarTopology.Subf.sq_le_of_corners_mul_eq_zero`: the inequality between traces.
* `FarTopology.Subf.sq_le_of_no_common`: the inequality between weights.
-/

namespace FarTopology.Subf

open GapArithmetic Subfactor.Gap SmallIndexSubfactors Module

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The square on traces.** At a fork `p`, `q` of a λ-lattice and one `p'`, `q'` of its dual let
the parts of `q`, `q'` off their Wenzl corners be orthogonal. In the unit `d⁻² tr ν` the overlaps
of the corners of `p` and `q` with those of `p'` and `q'` are then given by the traces `tP`, `tQ`,
`sQ` of `p`, `q`, `q'`, and the two rows of `p` and `q` satisfy the triangle inequality. -/
theorem sq_le_of_corners_mul_eq_zero (L : LambdaLattice 𝔄) {n : ℕ} (hn : 2 ≤ n)
    {ν₀ ν p q F₀ F p' q' : 𝔄} (h₀ : L.IsChainTop (n - 2) ν₀) (h : L.IsForkData n ν p q)
    (h' : L.IsDualForkData n F p' q') (hdw : p' + q' = F - L.wenzl n F₀ F)
    (hF : L.tr F = L.tr ν) (hF₀ : L.tr F₀ = L.tr ν₀)
    (hQ : (q - L.wenzl n ν q) * (q' - L.wenzl 1 ν q') = 0)
    {τ φ φ₀ tP tQ sQ : ℝ} (hτ : τ = L.modulus⁻¹ ^ 2) (hφ : L.tr ν = φ) (hφ₀ : L.tr ν₀ = φ₀)
    (htP : L.tr p = tP) (htQ : L.tr q = tQ) (hsQ : L.tr q' = sQ) :
    (φ₀ ^ 2 * (τ * tP) * (τ * tQ) / φ ^ 2 -
        (τ * φ₀ * (sQ - tP) / φ + tQ * sQ / φ) * (τ * φ - τ * φ₀ * tQ / φ - tQ * sQ / φ) -
        (τ * φ - τ * φ₀ * sQ / φ - tQ * sQ / φ) * (tQ * sQ / φ)) ^ 2 ≤
      4 * ((τ * φ₀ * (sQ - tP) / φ + tQ * sQ / φ) *
          (τ * φ - τ * φ₀ * tQ / φ - tQ * sQ / φ)) *
        ((τ * φ - τ * φ₀ * sQ / φ - tQ * sQ / φ) * (tQ * sQ / φ)) := by
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  have hJ : L.basicIdeal (n - 1) ≤ L.basicIdeal n := hn1 ▸ L.basicIdeal_le_succ (n - 1)
  have hD : L.dualIdeal (n - 1) ≤ L.basicIdeal n :=
    hn1 ▸ L.dualIdeal_le_basicIdeal_succ (n - 1)
  have hDD : L.dualIdeal (n - 1) ≤ L.dualIdeal n := by
    have := Submodule.map_mono (f := L.dualCarrier.subtype.toAlgHom.toLinearMap)
      (L.dual.basicIdeal_le_succ (n - 1))
    rwa [hn1] at this
  -- everything lies below the ends of the chains
  have hpJ : ∀ j ∈ L.basicIdeal (n - 1), p * j = 0 := fun j hj => h.p_mul j (hJ hj)
  have hqJ : ∀ j ∈ L.basicIdeal (n - 1), q * j = 0 := fun j hj => h.q_mul j (hJ hj)
  have hFp := h'.top.proj
  have below : ∀ {r : 𝔄}, IsStarProjection r → r * (1 - F) = 0 → r * F = r ∧ F * r = r := by
    intro r hr h0
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    refine ⟨h0.symm, ?_⟩
    have := congrArg star h0.symm
    rwa [star_mul, hr.isSelfAdjoint.star_eq, hFp.isSelfAdjoint.star_eq] at this
  have bp := below h.p_proj (h.p_mul _ (hD h'.top.one_sub_mem))
  have bq := below h.q_proj (h.q_mul _ (hD h'.top.one_sub_mem))
  have bp' := below h'.p_proj (h'.p_mul _ (hDD h'.top.one_sub_mem))
  have bq' := below h'.q_proj (h'.q_mul _ (hDD h'.top.one_sub_mem))
  have hpν := h.top.mul_eq_of_forall hpJ
  have hν0 : ν ≠ 0 := fun h0 => h.p_ne (by rw [← hpν, h0, mul_zero])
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
  have KP' := h.top.sub_wenzl_left_mul hn h'.p_mem h'.p_proj h'.p_ne h'.p_mul h'.mul_p
  have KQ' := h.top.sub_wenzl_left_mul hn h'.q_mem h'.q_proj h'.q_ne h'.q_mul h'.mul_q
  have hε := h.top.tr_wenzl_mul_e_mul_wenzl_mul_e (by omega) h.p_mem h.p_proj h.p_ne hpJ h.q_mem
    h.q_proj h.q_ne hqJ
  set πP := L.wenzl n ν p
  set πQ := L.wenzl n ν q
  set πP' := L.wenzl 1 ν p'
  set πQ' := L.wenzl 1 ν q'
  have flip : ∀ {x j : 𝔄}, IsStarProjection j → star x = x → x * j = 0 → j * x = 0 := by
    intro x j hj hx h0
    have := congrArg star h0
    rwa [star_mul, hj.isSelfAdjoint.star_eq, hx, star_zero] at this
  have sP' : star (p' - πP') = p' - πP' := by
    rw [star_sub, h'.p_proj.isSelfAdjoint.star_eq, WP'.minimal.2.1.isSelfAdjoint.star_eq]
  have sQ' : star (q' - πQ') = q' - πQ' := by
    rw [star_sub, h'.q_proj.isSelfAdjoint.star_eq, WQ'.minimal.2.1.isSelfAdjoint.star_eq]
  -- a corner of the first fork sees a dual branch as its corner
  have eP : ∀ π : 𝔄, IsStarProjection π → π ∈ L.basicIdeal (n + 1) →
      π * πP' = π * p' ∧ π * πQ' = π * q' := fun π hπ hπJ => by
    have h1 := flip hπ sP' (KP' _ hπJ)
    have h2 := flip hπ sQ' (KQ' _ hπJ)
    rw [mul_sub, sub_eq_zero] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hD' := L.dualIdeal_le_basicIdeal_succ n h'.one_sub_mem
  have eQQ : πQ * πQ' = q * q' := by
    have h1 := (eP πQ WQ.minimal.2.1 WQ.mem_ideal).2
    have h2 := KQ _ WQ'.mem_ideal
    rw [sub_mul, sub_eq_zero] at h2
    have : q * q' = πQ * q' + (q - πQ) * (q' - πQ') + (q * πQ' - πQ * πQ') := by noncomm_ring
    rw [this, hQ, h2, sub_self, add_zero, add_zero, h1]
  have rP : πP * (πP' + πQ') = p * (p' + q') - p + πP := by
    rw [mul_add, (eP πP WP.minimal.2.1 WP.mem_ideal).1, (eP πP WP.minimal.2.1 WP.mem_ideal).2,
      ← mul_add]
    have : πP * (p' + q') = p * (p' + q') - p + πP + (p - πP) * (1 - (p' + q')) := by
      noncomm_ring
    rw [this, KP _ hD', add_zero]
  have rQ : πQ * (πP' + πQ') = q * (p' + q') - q + πQ := by
    rw [mul_add, (eP πQ WQ.minimal.2.1 WQ.mem_ideal).1, (eP πQ WQ.minimal.2.1 WQ.mem_ideal).2,
      ← mul_add]
    have : πQ * (p' + q') = q * (p' + q') - q + πQ + (q - πQ) * (1 - (p' + q')) := by
      noncomm_ring
    rw [this, KQ _ hD', add_zero]
  have cQ : (πP + πQ) * πQ' = πQ' - q' + (p + q) * q' := by
    have h1 := KP _ WQ'.mem_ideal
    have h2 := KQ _ WQ'.mem_ideal
    have hsj : IsStarProjection (1 - (p + q)) :=
      (h.p_proj.add h.q_proj h.p_mul_q).one_sub
    have h3 := flip hsj sQ' (KQ' _ (L.basicIdeal_le_succ n h.one_sub_mem))
    have : (πP + πQ) * πQ' = πQ' - q' + (p + q) * q' + (1 - (p + q)) * (q' - πQ') -
        (p - πP) * πQ' - (q - πQ) * πQ' := by noncomm_ring
    rw [this, h1, h2, h3, add_zero, sub_zero, sub_zero]
  -- the traces
  obtain ⟨φ', hφ', hφν⟩ := L.exists_tr_eq_pos h.top.proj hν0
  obtain rfl : φ' = φ := Complex.ofReal_inj.1 (hφν.symm.trans hφ)
  have hτc : (L.modulus : ℂ)⁻¹ ^ 2 = (τ : ℂ) := by
    rw [hτ]
    push_cast
    rfl
  have hτ0 : 0 < τ := hτ ▸ pow_pos (inv_pos.2 L.modulus_pos) 2
  have hφc : (φ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφ'.ne'
  have ht : L.tr p + L.tr q = L.tr ν - (τ : ℂ) * L.tr ν₀ := by
    have := congrArg L.tr (LambdaLattice.IsForkData.add_eq L hn h₀ h)
    rwa [map_add, map_sub, L.tr_wenzl (k := n - 1) (by omega) ν₀ h.top.mem h.top.proj hν0,
      hτc] at this
  have hs : L.tr p' + L.tr q' = L.tr ν - (τ : ℂ) * L.tr ν₀ := by
    have := congrArg L.tr hdw
    rwa [map_add, map_sub, L.tr_wenzl (by omega) F₀ hFmem hFp hF0, hF, hF₀, hτc] at this
  have trF := fun {a s : 𝔄} (ha : a ∈ L.alg 0 n) (hs : s ∈ L.alg 1 (n + 1)) (haF : a * F = a)
      (hFs : F * s = s) (hsF : s * F = s) =>
    (LambdaLattice.IsDualChainTop.tr_mul L (by omega : 1 ≤ n) h'.top ha hs haF hFs hsF).trans
      (by rw [hF, hφ] : L.tr a * L.tr s / L.tr F = L.tr a * L.tr s / (φ' : ℂ))
  have tQQ : L.tr (πQ * πQ') = ((tQ * sQ / φ' : ℝ) : ℂ) := by
    rw [eQQ, trF h.q_mem h'.q_mem bq.1 bq'.2 bq'.1, htQ, hsQ]
    push_cast
    rfl
  have tQP : L.tr (πQ * πP') = ((τ * φ' - τ * φ₀ * tQ / φ' - tQ * sQ / φ' : ℝ) : ℂ) := by
    have e := congrArg L.tr rQ
    rw [mul_add, map_add, map_add, map_sub, mul_add, map_add,
      trF h.q_mem h'.p_mem bq.1 bp'.2 bp'.1, trF h.q_mem h'.q_mem bq.1 bq'.2 bq'.1, tQQ,
      WQ.tr_eq, hτc, ← add_div, ← mul_add, hs, hφ, hφ₀, htQ] at e
    rw [eq_sub_of_add_eq e]
    push_cast
    field_simp
    ring
  have tPQ : L.tr (πP * πQ') = ((τ * φ' - τ * φ₀ * sQ / φ' - tQ * sQ / φ' : ℝ) : ℂ) := by
    have e := congrArg L.tr cQ
    rw [add_mul, map_add, map_add, map_sub, add_mul, map_add,
      trF h.p_mem h'.q_mem bp.1 bq'.2 bq'.1, trF h.q_mem h'.q_mem bq.1 bq'.2 bq'.1, tQQ,
      WQ'.tr_eq, hτc, ← add_div, ← add_mul, ht, hφ, hφ₀, hsQ] at e
    rw [eq_sub_of_add_eq e]
    push_cast
    field_simp
    ring
  have tPP : L.tr (πP * πP') = ((τ * φ₀ * (sQ - tP) / φ' + tQ * sQ / φ' : ℝ) : ℂ) := by
    have e := congrArg L.tr rP
    rw [mul_add, map_add, map_add, map_sub, mul_add, map_add,
      trF h.p_mem h'.p_mem bp.1 bp'.2 bp'.1, trF h.p_mem h'.q_mem bp.1 bq'.2 bq'.1, tPQ,
      WP.tr_eq, hτc, ← add_div, ← mul_add, hs, hφ, hφ₀, htP] at e
    rw [eq_sub_of_add_eq e]
    push_cast
    field_simp
    ring
  have hS : πP * (πP' + πQ') * πQ = ((-(φ₀ / φ') : ℝ) : ℂ) • (πP * L.e n * πQ) := by
    have hπPF : πP * F = πP := by rw [← WP.mul_right, mul_assoc, bp.1]
    have hFπQ : F * πQ = πQ := by rw [← WQ.mul_left, ← mul_assoc, bq.2]
    have hπPQ : πP * πQ = 0 := by
      rw [← WP.mul_right, ← WQ.mul_left, mul_assoc, ← mul_assoc p, h.p_mul_q, zero_mul,
        mul_zero]
    have e2 : πP * (F * L.e n * F) * πQ = πP * L.e n * πQ := by
      calc πP * (F * L.e n * F) * πQ = πP * F * L.e n * (F * πQ) := by simp only [mul_assoc]
        _ = πP * L.e n * πQ := by rw [hπPF, hFπQ]
    rw [mul_add, (eP πP WP.minimal.2.1 WP.mem_ideal).1, (eP πP WP.minimal.2.1 WP.mem_ideal).2,
      ← mul_add, hdw, mul_sub, sub_mul, hπPF, hπPQ, zero_sub, LambdaLattice.wenzl,
      mul_smul_comm, smul_mul_assoc, e2, hF₀, hF, hφ, hφ₀, ← neg_smul]
    congr 1
    push_cast
    ring
  have hpos : ∀ x : 𝔄, ∃ r : ℝ, 0 ≤ r ∧ L.tr (star x * x) = r := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, le_rfl, by rw [hx, mul_zero, map_zero, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, hr'⟩ := L.tr_star_mul_self_pos x hx
      exact ⟨r, hr.le, hr'⟩
  have key := sq_sub_le_of_overlaps L.tr L.tr_mul_comm hpos L.tr_star WP.minimal.2.1
    WQ.minimal.2.1 WP'.minimal.2.1 WQ'.minimal.2.1
    (L.e_isStarProjection n (by omega)).isSelfAdjoint.star_eq (mul_pos hτ0 hφ')
    (by rw [WP'.tr_eq, hτc, hφ, Complex.ofReal_mul])
    (by rw [WQ'.tr_eq, hτc, hφ, Complex.ofReal_mul])
    (WP'.minimal.2.2.2 πQ WQ.minimal.1) (WQ'.minimal.2.2.2 πQ WQ.minimal.1) tPP tQP tPQ tQQ hS
    (E := τ * tP * tQ / φ')
    (by rw [hε, hτc, htP, htQ, hφ]; push_cast; rfl)
  refine le_trans (le_of_eq ?_) key
  congr 1
  field_simp

/-- **The square at a triple point.** At a common first branch point of depth `n - 1` of the
principal graphs of a standard λ-lattice and of its dual let the branches `Q`, `Q'` have no
common neighbour one depth up. With `u`, `v` the weights of the last two depths of the chain,
`s` that of the next one and `b`, `b'` those of `Q`, `Q'`, the number
`v² (s - b - b') - b b' (s - u)` is at most `2 b b'` in absolute value. -/
theorem sq_le_of_no_common (L : LambdaLattice 𝔄) (hst : L.IsStandard) {n : ℕ} (hn : 2 ≤ n)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf n c₁) (hc₂ : L.dual.wgraph.IsChainOf n c₂)
    {P Q : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = P ∨ w = Q)
    (hP : L.wgraph.adj (c₁ (n - 1)) P = 1) (hQ : L.wgraph.adj (c₁ (n - 1)) Q = 1)
    {P' Q' : L.dual.PrincipalVertex} (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = P' ∨ w = Q')
    (hP' : L.dual.wgraph.adj (c₂ (n - 1)) P' = 1)
    (hQ' : L.dual.wgraph.adj (c₂ (n - 1)) Q' = 1)
    (hno : ∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj Q y * twistedAdj L Q' y = 0) :
    (cheb L.modulus (n - 1) ^ 2 * (cheb L.modulus n - L.wgraph.wt Q - L.dual.wgraph.wt Q') -
        L.wgraph.wt Q * L.dual.wgraph.wt Q' * (cheb L.modulus n - cheb L.modulus (n - 2))) ^ 2 ≤
      (2 * (L.wgraph.wt Q * L.dual.wgraph.wt Q')) ^ 2 := by
  have h₁ := L.isGraded_wgraph hst
  have h₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have h₀ : L.IsChainTop (n - 2) (c₁ (n - 2)).2.out.1 :=
    L.isChainTop_of_isChainOf hc₁ (by omega)
  have h := L.isForkData_of_isChainOf hn hc₁ hPQ hlev hP hQ
  have hd' := L.dual.isForkData_of_isChainOf hn hc₂ hPQ' hlev' hP' hQ'
  have h₀' : L.dual.IsChainTop (n - 2) (c₂ (n - 2)).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by omega)
  have h' := LambdaLattice.IsForkData.isDualForkData L hd'
  have hdw := LambdaLattice.IsForkData.coe_add_eq L hn h₀' hd'
  have hν := L.tr_out_of_isChainOf h₁ hc₁ (by omega : n - 1 < n)
  have hν₀ := L.tr_out_of_isChainOf h₁ hc₁ (by omega : n - 2 < n)
  have hPn : P.1 = n := (hlev P).2 (Or.inl rfl)
  have hQn : Q.1 = n := (hlev Q).2 (Or.inr rfl)
  have hQ'n : Q'.1 = n := (hlev' Q').2 (Or.inr rfl)
  have hd := L.modulus_pos
  have horth : (Q.2.out.1 - L.wenzl n (c₁ (n - 1)).2.out.1 Q.2.out.1) *
      (((Q'.2.out.1 : L.dualCarrier) : 𝔄) -
        L.wenzl 1 (c₁ (n - 1)).2.out.1 ((Q'.2.out.1 : L.dualCarrier) : 𝔄)) = 0 := by
    by_contra hne
    have hJ : L.basicIdeal (n - 1) ≤ L.basicIdeal n := by
      have := L.basicIdeal_le_succ (n - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
    have W := h.top.isWenzlCorner (by omega) h.q_mem h.q_proj h.q_ne fun j hj =>
      h.q_mul j (hJ hj)
    have W' := h.top.isWenzlCorner_left hn h'.q_mem h'.q_proj h'.q_ne h'.q_mul
    have hq1 := L.alg_mono 0 n 0 (n + 1) le_rfl (Nat.le_succ n) h.q_mem
    have hs1 := L.alg_mono 1 (n + 1) 0 (n + 1) (Nat.zero_le 1) le_rfl h'.q_mem
    obtain ⟨y, hy, e1, e2⟩ := L.exists_vertex_of_mul_ne_zero hq1 hs1
      (sub_mem hq1 W.minimal.1) (sub_mem hs1 W'.minimal.1)
      (W'.minimal.2.1.sub_of_mul_eq_right h'.q_proj W'.mul_left)
      (by rw [mul_sub, h.q_proj.isIdempotentElem.eq, W.mul_left])
      (by rw [mul_sub, h'.q_proj.isIdempotentElem.eq, W'.mul_left])
      (h.top.sub_wenzl_left_mul hn h'.q_mem h'.q_proj h'.q_ne h'.q_mul h'.mul_q) hne
    refine Nat.mul_ne_zero e1 e2 ?_
    rw [← twistedAdj_eq_of_succ L hQ'n hy, ← L.adj_eq_finrank_corner hQn hy]
    exact hno y hy
  have key := sq_le_of_corners_mul_eq_zero L hn h₀ h h' hdw
    ((L.tr_coe_out_of_isChainOf h₂ hc₂ (by omega)).trans hν.symm)
    ((L.tr_coe_out_of_isChainOf h₂ hc₂ (by omega)).trans hν₀.symm) horth rfl hν hν₀
    (L.tr_out_eq_traceWeight P) (L.tr_out_eq_traceWeight Q) (L.tr_coe_out_eq_traceWeight Q')
  rw [hPn, hQn, hQ'n] at key
  have hsum := wt_add_wt_eq_cheb h₁ hn hc₁ hPQ hlev hP hQ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel] at key ⊢
  have hC := cheb_cassini L.modulus m
  change L.traceWeight P + L.traceWeight Q = _ at hsum
  change (_ * (_ - L.traceWeight Q - L.dual.traceWeight Q') -
    L.traceWeight Q * L.dual.traceWeight Q' * _) ^ 2 ≤
      (2 * (L.traceWeight Q * L.dual.traceWeight Q')) ^ 2
  have hu := (h₁.wt_chain_eq_cheb hc₁ m (by omega) ▸ h₁.wt_pos (c₁ m) : 0 < cheb L.modulus m)
  have hv : 0 < cheb L.modulus (m + 1) :=
    h₁.wt_chain_eq_cheb hc₁ (m + 1) (by omega) ▸ h₁.wt_pos (c₁ (m + 1))
  have hs2 : cheb L.modulus (m + 2) = L.modulus * cheb L.modulus (m + 1) - cheb L.modulus m :=
    cheb_add_two _ _
  set a := L.traceWeight P
  set b := L.traceWeight Q
  set b' := L.dual.traceWeight Q'
  set u := cheb L.modulus m
  set v := cheb L.modulus (m + 1)
  rw [hs2] at hsum ⊢
  set d := L.modulus
  have ha : a = d * v - u - b := by linarith
  rw [ha] at key
  set c : ℝ := v * d ^ (m + 3) with hc
  have hc0 : 0 < c := by positivity
  set A := u * (b' - (d * v - u - b)) + b * b'
  set B := v ^ 2 - u * b - b * b'
  set B' := v ^ 2 - u * b' - b * b'
  set F := u ^ 2 * (d * v - u - b) * b
  have key' : (F - A * B - B' * (b * b')) ^ 2 / c ^ 4 ≤
      4 * (A * B) * (B' * (b * b')) / c ^ 4 := by
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)) <;>
    · simp only [A, B, B', F, hc]
      field_simp
      ring
  rw [div_le_div_iff_of_pos_right (pow_pos hc0 4)] at key'
  refine le_of_mul_le_mul_left ?_ (pow_pos hu 2)
  simp only [A, B, B', F] at key'
  have hv2 : v ^ 2 = 1 + u * (d * v - u) := by linear_combination hC
  rw [hv2] at key' ⊢
  linear_combination key'

end FarTopology.Subf
