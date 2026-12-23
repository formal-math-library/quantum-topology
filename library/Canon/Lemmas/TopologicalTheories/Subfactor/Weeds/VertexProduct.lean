import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.LeftProduct
import Canon.Lemmas.SmallIndexSubfactors.Duality.Vertices
import Canon.Lemmas.Subfactor.Gap.Lattice

/-!
# The product of two vertices of the principal graph

For vertices `v`, `x` of the principal graph of a standard λ-lattice, `v` of even depth `2 a`,
the projection `v * shift^a x` of `A 0 (2 a + depth x)` contains each vertex `w` with a
multiplicity: that of the bimodule of `w` in the product of those of `v` and `x`. Its three
properties proved here are that it commutes with the adjacency of the graph, that the weights
multiply, and that, for `x` no deeper than `v`, it contains the base vertex once when `x` is the
dual of `v` and otherwise not.

## Main definitions

* `FarTopology.Subf.productCount`: the multiplicity.

## Main results

* `FarTopology.Subf.sum_adj_mul_productCount`: the product commutes with the adjacency.
* `FarTopology.Subf.sum_productCount_mul_wt`: the weights multiply.
* `FarTopology.Subf.productCount_base_right`: the base vertex in a product.
-/

open Module LambdaLattice SmallIndexSubfactors

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

open Classical in
/-- The multiplicity of `w` in the product of the vertex `v`, of even depth, and the vertex
`x`; zero off the level of the product. -/
noncomputable def productCount (v x w : L.PrincipalVertex) : ℕ :=
  if w ∈ L.levelVertices (v.1 + x.1) then
    finrank ℂ (L.corner (v.1 + x.1) (v.2.out.1 * L.shiftPow (v.1 / 2) x.2.out.1)
      (L.repAt (v.1 + x.1) w))
  else 0

variable {L}

/-- The multiplicity, with the depth of the left factor named. -/
theorem productCount_eq {a : ℕ} {v : L.PrincipalVertex} (hv : v.1 = 2 * a)
    (x w : L.PrincipalVertex) [Decidable (w ∈ L.levelVertices (2 * a + x.1))] :
    productCount L v x w = if w ∈ L.levelVertices (2 * a + x.1) then
      finrank ℂ (L.corner (2 * a + x.1) (v.2.out.1 * L.shiftPow a x.2.out.1)
        (L.repAt (2 * a + x.1) w)) else 0 := by
  unfold productCount
  generalize v.2.out.1 = y
  rw [hv, Nat.mul_div_cancel_left a two_pos]
  congr

/-- A product has no vertices off its level. -/
theorem productCount_eq_zero {v x w : L.PrincipalVertex}
    (hw : w ∉ L.levelVertices (v.1 + x.1)) : productCount L v x w = 0 :=
  if_neg hw

/-- The representative of a vertex two levels up. -/
theorem repAt_add_two {k : ℕ} {w : L.PrincipalVertex} (hw : w ∈ L.levelVertices k) :
    L.repAt (k + 2) w = L.repAt k w * L.e (k + 1) := by
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
  rw [L.repAt_eq (t := t + 1) (by omega), L.repAt_eq ht, L.levelRep_succ w ht]

/-- The representatives on higher levels give the same multiplicities. -/
theorem finrank_corner_mul_shiftPow_levelRep {a : ℕ} {v x : L.PrincipalVertex}
    (hv : v.1 = 2 * a) (t : ℕ) :
    ∀ {k : ℕ}, x.1 + 2 * t = k → ∀ {w : L.PrincipalVertex}, w ∈ L.levelVertices (2 * a + k) →
      finrank ℂ (L.corner (2 * a + k) (v.2.out.1 * L.shiftPow a (L.levelRep x t))
        (L.repAt (2 * a + k) w)) = productCount L v x w := by
  induction t with
  | zero =>
    intro k hk w hw
    obtain rfl : x.1 = k := by omega
    classical
    rw [productCount_eq hv, if_pos hw]
    rfl
  | succ t ih =>
    intro k hk w hw
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hxj : x.1 + 2 * t = j := by omega
    have hy : v.2.out.1 ∈ L.alg 0 (2 * a) := (L.isMinimalProjection_out v hv).1.1
    have hp : v.2.out.1 * L.shiftPow a (L.levelRep x t) ∈ L.alg 0 (2 * a + j) :=
      mul_shiftPow_mem hy (L.isMinimalProjection_levelRep' x hxj).1
    rw [L.levelRep_succ x hxj, map_mul, shiftPow_apply a (L.e _), iterate_shift_e a (by omega),
      ← mul_assoc, show j + 1 + 2 * a = 2 * a + j + 1 by omega,
      show 2 * a + (j + 2) = 2 * a + j + 2 by omega]
    rw [show 2 * a + (j + 2) = 2 * a + j + 2 by omega] at hw
    by_cases hwj : w ∈ L.levelVertices (2 * a + j)
    · rw [repAt_add_two hwj, finrank_corner_mul_e_mul_e L (2 * a + j) hp
        (isMinimalProjection_repAt L hwj).1, ih hxj hwj]
    · obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hw
      obtain rfl : s = 0 := by
        by_contra hs0
        exact hwj (L.mem_levelVertices.2 ⟨s - 1, by omega⟩)
      obtain ⟨hg, hgI⟩ := L.isMinimalProjection_out w (k := 2 * a + j + 2) (by omega)
      have hJ : v.2.out.1 * L.shiftPow a (L.levelRep x t) * L.e (2 * a + j + 1) ∈
          L.basicIdeal (2 * a + j + 2) :=
        Submodule.subset_span ⟨_, L.mem_alg_zero_of_le (by omega) hp, 1, one_mem _,
          by rw [mul_one]; rfl⟩
      rw [L.repAt_eq hs, productCount_eq_zero fun h => by
        obtain ⟨r, hr⟩ := L.mem_levelVertices.1 h
        omega]
      have := L.finiteDimensional_corner (2 * a + j + 2)
        (v.2.out.1 * L.shiftPow a (L.levelRep x t) * L.e (2 * a + j + 1)) (L.levelRep w 0)
      refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun u hu => ?_)
      obtain ⟨z, hz, rfl⟩ := (L.mem_corner _).1 hu
      exact (Submodule.mem_bot ℂ).1 (by
        change _ * z * w.2.out.1 ∈ _
        rw [L.mul_eq_zero_of_mem_basicIdeal (L.mul_mem_basicIdeal' hz hJ) hg hgI]
        exact zero_mem _)

/-- The representative of a vertex on a level gives the same multiplicities. -/
theorem finrank_corner_mul_shiftPow_repAt {a k : ℕ} {v x w : L.PrincipalVertex}
    (hv : v.1 = 2 * a) (hx : x ∈ L.levelVertices k) (hw : w ∈ L.levelVertices (2 * a + k)) :
    finrank ℂ (L.corner (2 * a + k) (v.2.out.1 * L.shiftPow a (L.repAt k x))
      (L.repAt (2 * a + k) w)) = productCount L v x w := by
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hx
  rw [L.repAt_eq ht, finrank_corner_mul_shiftPow_levelRep hv t ht hw]

/-- **The product commutes with the adjacency.** -/
theorem sum_adj_mul_productCount (hst : L.IsStandard) {v x w : L.PrincipalVertex}
    (hv : Even v.1) (hw : w ∈ L.levelVertices (v.1 + x.1 + 1)) :
    ∑ x' ∈ L.levelVertices (x.1 + 1), L.wgraph.adj x x' * productCount L v x' w =
      ∑ z ∈ L.levelVertices (v.1 + x.1), productCount L v x z * L.wgraph.adj z w := by
  obtain ⟨a, ha⟩ := hv
  have hv2 : v.1 = 2 * a := by omega
  rw [hv2] at hw ⊢
  obtain ⟨hy, hyp, -, -⟩ := (L.isMinimalProjection_out v hv2).1
  obtain ⟨hxA, hxp, -, -⟩ := (L.isMinimalProjection_out x rfl).1
  obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hw
  have ht := (isMinimalProjection_repAt L hw).2.1.isSelfAdjoint.star_eq
  have left := finrank_corner_mul_shiftPow_eq_sum hst hy hyp
    (L.mem_alg_zero_of_le (Nat.le_succ x.1) hxA) hxp ht
  have right : finrank ℂ (L.corner (2 * a + x.1 + 1) (v.2.out.1 * L.shiftPow a x.2.out.1)
      (L.repAt (2 * a + x.1 + 1) w)) = _ :=
    finrank_corner_map_eq_sum L L (StarAlgHom.id ℂ 𝔄)
      (fun _ hz => L.mem_alg_zero_of_le (Nat.le_succ _) hz) (L.levelVertices (2 * a + x.1))
      (L.repAt (2 * a + x.1)) (fun _ hu => isMinimalProjection_repAt L hu)
      (fun _ hu _ hu' => eq_of_repAt_projectionEquiv L hu hu') (mul_shiftPow_mem hy hxA)
      (isStarProjection_mul_shiftPow hst hy hyp hxA hxp)
      (t := L.repAt (2 * a + x.1 + 1) w) ht
      (fun r hr _ => exists_repAt_projectionEquiv L hr)
  rw [show 2 * a + (x.1 + 1) = 2 * a + x.1 + 1 by omega] at left
  calc _ = finrank ℂ (L.corner (2 * a + x.1 + 1) (v.2.out.1 * L.shiftPow a x.2.out.1)
        (L.repAt (2 * a + x.1 + 1) w)) := by
        rw [left]
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨t, ht'⟩ := L.mem_levelVertices.1 hu
        have h := L.finrank_corner_levelRep (v := x) (t := 0) (k := x.1) (by omega) ht'
        rw [show L.levelRep x 0 = x.2.out.1 from rfl, ← L.repAt_eq ht'] at h
        rw [h, show L.wgraph.adj x u = L.principalGraph.adj x u from rfl]
        congr 1
        have h' := finrank_corner_mul_shiftPow_repAt hv2 hu
          (w := w) (show w ∈ L.levelVertices (2 * a + (x.1 + 1)) from hw)
        exact h'.symm
    _ = _ := by
        rw [right]
        refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨t, ht'⟩ := L.mem_levelVertices.1 hz
        classical
        rw [productCount_eq hv2, if_pos hz]
        congr 1
        rw [L.repAt_eq ht', L.repAt_eq hs]
        exact L.finrank_corner_levelRep ht' hs

/-- The weight of a vertex, read off its representative on a level. -/
theorem modulus_pow_mul_tr_repAt {k : ℕ} {w : L.PrincipalVertex} (hw : w ∈ L.levelVertices k) :
    L.modulus ^ k * (L.tr (L.repAt k w)).re = L.wgraph.wt w := by
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
  rw [L.repAt_eq ht]
  clear hw
  induction t generalizing k with
  | zero =>
    obtain rfl : w.1 = k := by omega
    rfl
  | succ t ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hj : w.1 + 2 * t = j := by omega
    rw [L.levelRep_succ w hj, L.tr_mul_e (Nat.succ_pos j)
      (L.mem_alg_zero_of_le j.le_succ (L.isMinimalProjection_levelRep' w hj).1), ← ih hj,
      show (L.modulus : ℂ)⁻¹ ^ 2 = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    field_simp [L.modulus_pos.ne']
    ring

/-- **The weights multiply.** -/
theorem sum_productCount_mul_wt (hst : L.IsStandard) {v x : L.PrincipalVertex}
    (hv : Even v.1) :
    ∑ w ∈ L.levelVertices (v.1 + x.1), (productCount L v x w : ℝ) * L.wgraph.wt w =
      L.wgraph.wt v * L.wgraph.wt x := by
  obtain ⟨a, ha⟩ := hv
  have hv2 : v.1 = 2 * a := by omega
  obtain ⟨hy, hyp, -, -⟩ := (L.isMinimalProjection_out v hv2).1
  obtain ⟨hxA, hxp, -, -⟩ := (L.isMinimalProjection_out x rfl).1
  have hsum := (L.sum_finrank_corner_mul_tr (2 * a + x.1) (L.levelVertices (2 * a + x.1))
    (L.repAt (2 * a + x.1)) (fun _ hu => isMinimalProjection_repAt L hu)
    (fun _ hu _ hu' => eq_of_repAt_projectionEquiv L hu hu') (mul_shiftPow_mem hy hxA)
    (isStarProjection_mul_shiftPow hst hy hyp hxA hxp)).2
    fun r hr _ => exists_repAt_projectionEquiv L hr
  have hq : L.shiftPow a x.2.out.1 ∈ L.alg (2 * a) (2 * a + x.1) := by
    rw [shiftPow_apply]
    have := (iterate_shift_mem_iff (L := L) a).2 hxA
    rwa [Nat.zero_add, add_comm x.1] at this
  have htr : L.tr (v.2.out.1 * L.shiftPow a x.2.out.1) =
      L.tr v.2.out.1 * L.tr x.2.out.1 := by
    have hcond : L.cond 0 (2 * a) (L.shiftPow a x.2.out.1) =
        algebraMap ℂ 𝔄 (L.tr x.2.out.1) := by
      rw [← L.tr_iterate_shift a x.2.out.1, ← shiftPow_apply,
        ← L.cond_eq_algebraMap_tr (le_refl (2 * a)) (L.shiftPow a x.2.out.1),
        ← L.cond_cond 0 (2 * a) (2 * a) (2 * a + x.1) (Nat.zero_le _) le_rfl (by omega),
        L.cond_of_mem hq]
    rw [← L.tr_cond 0 (2 * a), L.cond_mul_of_mem_left hy, hcond, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨p, -, hp⟩ := L.exists_tr_eq_of_isStarProjection hyp
  obtain ⟨q, -, hq'⟩ := L.exists_tr_eq_of_isStarProjection hxp
  rw [htr, hp, hq', ← Complex.ofReal_mul, Complex.ofReal_re] at hsum
  have h1 : L.wgraph.wt v = L.modulus ^ (2 * a) * p := by
    change L.modulus ^ v.1 * (L.tr v.2.out.1).re = _
    rw [hp, Complex.ofReal_re, hv2]
  have h2 : L.wgraph.wt x = L.modulus ^ x.1 * q := by
    change L.modulus ^ x.1 * (L.tr x.2.out.1).re = _
    rw [hq', Complex.ofReal_re]
  classical
  rw [h1, h2, mul_mul_mul_comm, ← pow_add, ← hsum, Finset.mul_sum]
  refine Finset.sum_congr (by rw [hv2]) fun w hw => ?_
  rw [productCount_eq hv2, if_pos hw,
    ← modulus_pow_mul_tr_repAt hw]
  ring

/-- The unit is the representative of the base vertex. -/
theorem out_base : L.wgraph.base.2.out.1 = 1 :=
  eq_one_of_isMinimalProjection L L.wgraph.base.2.out.2.1

/-- A product with the base vertex is the other factor. -/
theorem productCount_base {v : L.PrincipalVertex} (hv : Even v.1) (w : L.PrincipalVertex)
    [Decidable (w = v)] :
    productCount L v L.wgraph.base w = if w = v then 1 else 0 := by
  obtain ⟨a, ha⟩ := hv
  by_cases hw : w ∈ L.levelVertices v.1
  · obtain ⟨hvm, -⟩ := L.isMinimalProjection_out v rfl
    have hv' : v ∈ L.levelVertices v.1 := L.mem_levelVertices.2 ⟨0, by omega⟩
    have hrep : L.repAt v.1 v = v.2.out.1 := L.repAt_eq (t := 0) (by omega)
    rw [productCount, show v.1 + L.wgraph.base.1 = v.1 from rfl, if_pos hw, out_base, map_one,
      mul_one]
    split_ifs with h
    · rw [h, hrep, L.finrank_corner_of_projectionEquiv v.1 hvm hvm.2.1
        (ProjectionEquiv.refl _ hvm.1 hvm.2.1)]
    · rw [L.corner_eq_bot_of_not_projectionEquiv v.1 hvm (isMinimalProjection_repAt L hw)
        fun h' => h (eq_of_repAt_projectionEquiv L hv' hw (hrep.symm ▸ h')).symm, finrank_bot]
  · rw [productCount_eq_zero hw, if_neg]
    rintro rfl
    exact hw (L.mem_levelVertices.2 ⟨0, by omega⟩)

/-- The representatives of the base vertex split along the shifts. -/
theorem levelRep_base_add (b m : ℕ) :
    L.levelRep L.wgraph.base (b + m) =
      L.levelRep L.wgraph.base b * L.shiftPow b (L.levelRep L.wgraph.base m) := by
  induction m with
  | zero =>
    rw [Nat.add_zero, show L.levelRep L.wgraph.base 0 = L.wgraph.base.2.out.1 from rfl, out_base,
      map_one, mul_one]
  | succ m ih =>
    rw [← Nat.add_assoc, L.levelRep_succ _ (k := 2 * (b + m)) (Nat.zero_add _),
      L.levelRep_succ _ (k := 2 * m) (Nat.zero_add _), map_mul, shiftPow_apply b (L.e _),
      iterate_shift_e b (by omega), ih, mul_assoc]
    congr 3
    omega

/-- The rotation fixes the representatives of the base vertex. -/
theorem rotation_levelRep_base (hst : L.IsStandard) (a : ℕ) :
    rotation L (2 * a) (L.levelRep L.wgraph.base a) = L.levelRep L.wgraph.base a := by
  induction a with
  | zero =>
    rw [show L.levelRep L.wgraph.base 0 = L.wgraph.base.2.out.1 from rfl, out_base]
    refine rotation_eq (reflect_eq_of_mul_multiJones_eq (one_mem _) rfl).symm
  | succ a ih =>
    have hmem := (L.isMinimalProjection_levelRep' L.wgraph.base
      (show L.wgraph.base.1 + 2 * a = 2 * a from Nat.zero_add _)).1
    have h1 : L.levelRep L.wgraph.base 1 = L.e 1 := by
      rw [L.levelRep_succ L.wgraph.base (t := 0) (k := 0) rfl,
        show L.levelRep L.wgraph.base 0 = L.wgraph.base.2.out.1 from rfl, out_base, one_mul]
    calc rotation L (2 * (a + 1)) (L.levelRep L.wgraph.base (a + 1))
        = rotation L (2 * a + 2) (L.levelRep L.wgraph.base a * L.e (2 * a + 1)) := by
          rw [L.levelRep_succ _ (k := 2 * a) (Nat.zero_add _), Nat.mul_succ]
      _ = L.e 1 * L.shiftPow 1 (L.levelRep L.wgraph.base a) := by
          rw [rotation_mul hst (L.mem_alg_zero_of_le (by omega) hmem)
            (L.e_succ_mem_alg_zero (2 * a)), rotation_e_pred, rotation_add_two hmem, ih,
            show 2 * a % 2 + 1 = 1 by omega]
          rfl
      _ = L.levelRep L.wgraph.base (a + 1) := by
          rw [← h1, ← levelRep_base_add, Nat.add_comm]

/-- The Jones projection of `2 a` steps is in the class of the base vertex on the level `4 a`. -/
theorem projectionEquiv_multiJones_repAt (hst : L.IsStandard) (a : ℕ) :
    IsMinimalProjection (L.alg 0 (2 * (2 * a))) (L.multiJones (2 * a)) ∧
      ProjectionEquiv (L.alg 0 (2 * (2 * a))) (L.multiJones (2 * a))
        (L.repAt (2 * (2 * a)) L.wgraph.base) := by
  have hmin : IsMinimalProjection (L.alg 0 (2 * (2 * a))) (L.multiJones (2 * a)) := by
    refine ⟨L.multiJones_mem _, L.multiJones_isStarProjection _, L.multiJones_ne_zero _,
      fun z hz => ?_⟩
    obtain ⟨x, hx, hxz⟩ := L.exists_mem_mul_multiJones_eq hz
    exact ⟨L.tr x, by rw [mul_assoc, ← hxz, ← mul_assoc, L.multiJones_mul_mul_multiJones hx]⟩
  refine ⟨hmin, ?_⟩
  set b := L.wgraph.base
  have hrep : L.repAt (2 * (2 * a)) b = L.levelRep b (a + a) :=
    L.repAt_eq (show b.1 + 2 * (a + a) = _ by change 0 + _ = _; omega)
  have hr := L.isMinimalProjection_levelRep' b (t := a + a) (k := 2 * (2 * a))
    (show 0 + _ = _ by omega)
  rw [hrep]
  by_contra hne
  have hbot := L.corner_eq_bot_of_not_projectionEquiv _ hmin hr hne
  have hx0 := L.isMinimalProjection_levelRep' b (t := a) (k := 2 * a) (show 0 + _ = _ by omega)
  have hw : L.shiftPow a (L.levelRep b a) = reflect L (2 * a) (L.levelRep b a) := by
    rw [shiftPow_apply, ← iterate_shift_rotation, rotation_levelRep_base hst,
      Nat.mul_div_cancel_left a two_pos]
  have hf : L.levelRep b (a + a) * L.multiJones (2 * a) =
      L.levelRep b a * L.multiJones (2 * a) := by
    rw [levelRep_base_add, hw, mul_assoc, reflect_mul_multiJones (mem_alg_two_mul hx0.1),
      ← mul_assoc, hx0.2.1.isIdempotentElem.eq]
  have hzero : L.multiJones (2 * a) * L.levelRep b (a + a) = 0 := by
    rw [← Submodule.mem_bot ℂ, ← hbot]
    exact (L.mem_corner _).2 ⟨1, one_mem _, by rw [mul_one]⟩
  have hzero' := congrArg star hzero
  rw [star_mul, L.star_multiJones, hr.2.1.isSelfAdjoint.star_eq, star_zero, hf] at hzero'
  exact hx0.2.2.1 (L.eq_zero_of_mul_multiJones_eq_zero hx0.1 hzero')

/-- In `A 0 (4 a)` the multiplicity of the base vertex in `y * shift^a x` is the multiplicity of
the rotation of `x` in `y`. -/
theorem finrank_corner_mul_shiftPow_base (hst : L.IsStandard) {a : ℕ} {x y : 𝔄}
    (hy : y ∈ L.alg 0 (2 * a)) (hx : x ∈ L.alg 0 (2 * a)) :
    finrank ℂ (L.corner (2 * (2 * a)) (y * L.shiftPow a x) (L.repAt (2 * (2 * a)) L.wgraph.base)) =
      finrank ℂ (L.corner (2 * a) y (rotation L (2 * a) x)) := by
  obtain ⟨hfm, hfe⟩ := projectionEquiv_multiJones_repAt hst a
  have hb : L.wgraph.base ∈ L.levelVertices (2 * (2 * a)) :=
    L.mem_levelVertices.2 ⟨2 * a, show 0 + _ = _ by omega⟩
  rw [← L.finrank_corner_eq_of_projectionEquiv_right _ _ hfm.2.1
    (isMinimalProjection_repAt L hb).2.1 hfe]
  have hx' : rotation L (2 * a) x ∈ L.alg 0 (2 * a) := rotation_mem_of_even (even_two_mul a) x
  have hs : L.shiftPow a x = reflect L (2 * a) (rotation L (2 * a) x) := by
    rw [shiftPow_apply, ← iterate_shift_rotation, rotation_rotation hst (even_two_mul a) hx,
      Nat.mul_div_cancel_left a two_pos]
  have hmove : ∀ z ∈ L.alg 0 (2 * a), y * L.shiftPow a x * z * L.multiJones (2 * a) =
      y * z * rotation L (2 * a) x * L.multiJones (2 * a) := fun z hz => by
    rw [hs, mul_assoc y _ z, ← mul_comm_of_standard hst hz (reflect_mem _ _), mul_assoc y,
      mul_assoc z, reflect_mul_multiJones (mem_alg_two_mul hx')]
    simp only [mul_assoc]
  have hmap : L.corner (2 * (2 * a)) (y * L.shiftPow a x) (L.multiJones (2 * a)) =
      (L.corner (2 * a) y (rotation L (2 * a) x)).map
        (LinearMap.mulRight ℂ (L.multiJones (2 * a))) := by
    apply le_antisymm
    · intro u hu
      obtain ⟨z, hz, rfl⟩ := (L.mem_corner _).1 hu
      obtain ⟨z₀, hz₀, h⟩ := L.exists_mem_mul_multiJones_eq hz
      refine ⟨_, (L.mem_corner _).2 ⟨z₀, hz₀, rfl⟩, ?_⟩
      change y * z₀ * rotation L (2 * a) x * L.multiJones (2 * a) = _
      rw [← hmove z₀ hz₀, mul_assoc, h, ← mul_assoc]
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (L.mem_corner _).1 hu
      exact (L.mem_corner _).2 ⟨z, mem_alg_two_mul hz, (hmove z hz).symm⟩
  have hinj : Function.Injective ((LinearMap.mulRight ℂ (L.multiJones (2 * a))).comp
      (L.corner (2 * a) y (rotation L (2 * a) x)).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun u h => Subtype.ext ?_
    obtain ⟨z, hz, huz⟩ := (L.mem_corner _).1 u.2
    exact L.eq_zero_of_mul_multiJones_eq_zero (huz ▸ mul_mem (mul_mem hy hz) hx') h
  rw [hmap, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

/-- **The base vertex in a product.** For `x` on the level of `v`, the product of `v` and `x`
contains the base vertex once when `x` is the dual of `v`, and otherwise not. -/
theorem productCount_base_right (hst : L.IsStandard) {v x : L.PrincipalVertex} (hv : Even v.1)
    (hx : x ∈ L.levelVertices v.1) [Decidable (x = (evenDual L hst hv ⟨v, rfl⟩).1)] :
    productCount L v x L.wgraph.base = if x = (evenDual L hst hv ⟨v, rfl⟩).1 then 1 else 0 := by
  obtain ⟨a, ha⟩ := id hv
  have hv2 : v.1 = 2 * a := by omega
  set v' := evenDual L hst hv ⟨v, rfl⟩
  have hv'l : v'.1 ∈ L.levelVertices v.1 :=
    L.mem_levelVertices.2 ⟨0, by have h : v'.1.1 = v.1 := v'.2; omega⟩
  have hrep : L.repAt v.1 v'.1 = v'.1.2.out.1 :=
    L.repAt_eq (t := 0) (by have h : v'.1.1 = v.1 := v'.2; omega)
  have hdual : ProjectionEquiv (L.alg 0 v.1) (rotation L v.1 v.2.out.1) (L.repAt v.1 v'.1) :=
    hrep.symm ▸ projectionEquiv_evenDual hst hv ⟨v, rfl⟩
  obtain ⟨hvm, -⟩ := L.isMinimalProjection_out v rfl
  have hxm := isMinimalProjection_repAt L hx
  have hrm : IsMinimalProjection (L.alg 0 v.1) (rotation L v.1 (L.repAt v.1 x)) := by
    have := (isMinimalProjection_rotation_iff hst hxm.1).2 hxm
    rwa [Nat.even_iff.1 hv, Nat.zero_add] at this
  have h := finrank_corner_mul_shiftPow_base hst (a := a) (x := L.repAt v.1 x)
    (show v.2.out.1 ∈ L.alg 0 (2 * a) from hv2 ▸ hvm.1) (hv2 ▸ hxm.1)
  rw [show 2 * (2 * a) = 2 * a + v.1 by omega, finrank_corner_mul_shiftPow_repAt hv2 hx
    (L.mem_levelVertices.2 ⟨2 * a, show 0 + _ = _ by omega⟩), ← hv2] at h
  rw [h]
  split_ifs with he
  · refine L.finrank_corner_of_projectionEquiv v.1 hvm hrm.2.1 ?_
    have h' := (projectionEquiv_rotation_iff_of_even hst hv (rotation_mem_of_even hv _) hxm.1).2
      (he ▸ hdual : ProjectionEquiv (L.alg 0 v.1) (rotation L v.1 v.2.out.1) (L.repAt v.1 x))
    rwa [rotation_rotation hst hv hvm.1] at h'
  · rw [L.corner_eq_bot_of_not_projectionEquiv v.1 hvm hrm fun he' => he ?_, finrank_bot]
    have h' := (projectionEquiv_rotation_iff_of_even hst hv hvm.1
      (rotation_mem_of_even hv _)).2 he'
    rw [rotation_rotation hst hv hxm.1] at h'
    exact (eq_of_repAt_projectionEquiv L hv'l hx (hdual.symm.trans
      (isMinimalProjection_repAt L hv'l).2.1.isIdempotentElem hxm.2.1.isIdempotentElem h')).symm

end FarTopology.Subf
