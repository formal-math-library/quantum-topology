import Canon.Lemmas.SmallIndexSubfactors.Duality.Vertices
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.TwistedWeights

/-!
# The twisted graphs are the graphs up to duality

In a standard λ-lattice the twisted edges, which the inclusions `A 1 (k + 1) ≤ A 0 (k + 1)` give
between the vertices of the dual principal graph and of the principal graph, are the edges of the
principal graphs seen through duality: from an odd depth those of the principal graph, from an
even depth those of the dual principal graph. The rotation of level `k + 1` carries the corners
of one to the corners of the other.

## Main results

* `SmallIndexSubfactors.adj_eq_finrank_corner`: the edges as corners one level up.
* `SmallIndexSubfactors.twistedAdj_eq_adj`: the twisted edges from an odd depth.
* `SmallIndexSubfactors.twistedAdj_eq_dual_adj`: the twisted edges from an even depth.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- The corners of `A 0 n` lie in it. -/
theorem mem_alg_of_mem_corner {n : ℕ} {a b y : 𝔄} (ha : a ∈ L.alg 0 n) (hb : b ∈ L.alg 0 n)
    (hy : y ∈ L.corner n a b) : y ∈ L.alg 0 n := by
  obtain ⟨x, hx, rfl⟩ := (L.mem_corner n).1 hy
  exact mul_mem (mul_mem ha hx) hb

/-- The rotation preserves the dimension of a corner, as a space. -/
theorem finrank_map_rotation_corner {n : ℕ} {a b : 𝔄} (ha : a ∈ L.alg 0 n) (hb : b ∈ L.alg 0 n) :
    finrank ℂ ((L.corner n a b).map (rotationLinear L n)) = finrank ℂ (L.corner n a b) := by
  have hf : Function.Injective ((rotationLinear L n).comp (L.corner n a b).subtype) :=
    fun y z h => Subtype.ext (eq_of_rotation_eq (mem_alg_of_mem_corner ha hb y.2)
      (mem_alg_of_mem_corner ha hb z.2) h)
  have hr : LinearMap.range ((rotationLinear L n).comp (L.corner n a b).subtype) =
      (L.corner n a b).map (rotationLinear L n) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hr, LinearMap.finrank_range_of_inj hf]

/-- At an even level the rotation carries a corner to the corner of the rotated projections. -/
theorem finrank_corner_rotation_of_even (hst : L.IsStandard) {n : ℕ} (hn : Even n) {a b : 𝔄}
    (ha : a ∈ L.alg 0 n) (hb : b ∈ L.alg 0 n) (hsa : star a = a) (hsb : star b = b) :
    finrank ℂ (L.corner n (rotation L n a) (rotation L n b)) = finrank ℂ (L.corner n a b) := by
  have himg : (L.corner n a b).map (rotationLinear L n) =
      L.corner n (rotation L n b) (rotation L n a) := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (L.mem_corner n).1 hy
      exact (L.mem_corner n).2 ⟨rotation L n x, rotation_mem_of_even hn x,
        rotation_mul_mul hst ha hx hb⟩
    · obtain ⟨z, hz, rfl⟩ := (L.mem_corner n).1 hy
      obtain ⟨x, hx, rfl⟩ := exists_rotation_eq (L := L) (k := n) (w := z)
        (by rwa [Nat.even_iff.1 hn, Nat.zero_add])
      exact ⟨a * x * b, (L.mem_corner n).2 ⟨x, hx, rfl⟩, rotation_mul_mul hst ha hx hb⟩
  rw [L.finrank_corner_comm n (by rw [← rotation_star hst ha, hsa])
      (by rw [← rotation_star hst hb, hsb]), ← himg, finrank_map_rotation_corner ha hb]

/-- At an odd level the rotation carries a corner to the corner of the dual lattice at the
rotated projections. -/
theorem finrank_dual_corner_rotation_of_odd (hst : L.IsStandard) {n : ℕ} (hn : Odd n) {a b : 𝔄}
    (ha : a ∈ L.alg 0 n) (hb : b ∈ L.alg 0 n) (hsa : star a = a) (hsb : star b = b) :
    finrank ℂ (L.dual.corner n (oddRotation L hn a) (oddRotation L hn b)) =
      finrank ℂ (L.corner n a b) := by
  have himg : (L.corner n a b).map (rotationLinear L n) =
      (L.dual.corner n (oddRotation L hn b) (oddRotation L hn a)).map
        L.dualCarrier.subtype.toAlgHom.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (L.mem_corner n).1 hy
      refine ⟨oddRotation L hn b * oddRotation L hn x * oddRotation L hn a,
        (L.dual.mem_corner n).2 ⟨oddRotation L hn x, rotation_mem_of_odd hn x, rfl⟩, ?_⟩
      exact (rotation_mul_mul hst ha hx hb).symm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (L.dual.mem_corner n).1 hy
      obtain ⟨x, hx, hxz⟩ := exists_rotation_eq (L := L) (k := n) (w := (z : 𝔄))
        (by rw [Nat.odd_iff.1 hn, Nat.add_comm 1 n]; exact hz)
      refine ⟨a * x * b, (L.mem_corner n).2 ⟨x, hx, rfl⟩, ?_⟩
      change rotation L n (a * x * b) = rotation L n b * (z : 𝔄) * rotation L n a
      rw [rotation_mul_mul hst ha hx hb, hxz]
  have hS : ∀ x : 𝔄, star x = x → x ∈ L.alg 0 n →
      star (oddRotation L hn x) = oddRotation L hn x := fun x hsx hx => Subtype.ext (by
    change star (rotation L n x) = rotation L n x
    rw [← rotation_star hst hx, hsx])
  rw [L.dual.finrank_corner_comm n (hS a hsa ha) (hS b hsb hb),
    ← finrank_map_rotation_corner ha hb, himg]
  exact (Submodule.equivMapOfInjective L.dualCarrier.subtype.toAlgHom.toLinearMap
    Subtype.val_injective _).finrank_eq

/-- The edges at a vertex of depth `k` are corners of `A 0 (k + 1)`. -/
theorem adj_eq_finrank_corner {k : ℕ} {u w : L.PrincipalVertex} (hu : u.1 = k)
    (hw : w.1 = k + 1 ∨ k = w.1 + 1) :
    L.principalGraph.adj u w =
      finrank ℂ (L.corner (k + 1) u.2.out.1 (neighbourProjection L k w)) := by
  subst hu
  rcases hw with h | h
  · rw [neighbourProjection_of_succ L h]
    change (if w.1 = u.1 + 1 then finrank ℂ (L.corner w.1 u.2.out.1 w.2.out.1) else _) = _
    rw [if_pos h]
    exact congrArg (fun l => finrank ℂ (L.corner l u.2.out.1 w.2.out.1)) h
  · rw [neighbourProjection_of_pred L h]
    obtain ⟨j, c⟩ := w
    obtain ⟨i, cu⟩ := u
    have h' : i = j + 1 := h
    subst h'
    change (if j = j + 1 + 1 then _ else if j + 1 = j + 1 then finrank ℂ
      (L.corner (j + 1) c.out.1 cu.out.1) else 0) = _
    rw [if_neg (by omega), if_pos rfl]
    exact (L.finrank_corner_mul_e j cu.out.2.1.2.1.isSelfAdjoint.star_eq cu.out.2.1.1
      c.out.2.1.1 c.out.2.1.2.1.isSelfAdjoint.star_eq).symm

/-- The twisted edges are corners of `A 0 (k + 1)`. -/
theorem twistedAdj_eq_finrank_corner {k : ℕ} {v : L.dual.PrincipalVertex} {w : L.PrincipalVertex}
    (hv : v.1 = k) (hw : w.1 = k + 1 ∨ k = w.1 + 1) :
    twistedAdj L v w = finrank ℂ (L.corner (k + 1) ((v.2.out.1 : L.dualCarrier) : 𝔄)
      (neighbourProjection L k w)) := by
  rcases hw with h | h
  · rw [neighbourProjection_of_succ L h, twistedAdj_eq_of_succ L hv h]
  · subst h
    rw [neighbourProjection_of_pred L rfl, twistedAdj_eq_of_pred L hv rfl]

/-- Equivalence in an algebra is equivalence in a larger one. -/
theorem projectionEquiv_mono {B C : StarSubalgebra ℂ 𝔄} (h : B ≤ C) {p q : 𝔄}
    (hpq : ProjectionEquiv B p q) : ProjectionEquiv C p q :=
  let ⟨v, hv, h1, h2⟩ := hpq
  ⟨v, h hv, h1, h2⟩

/-- The corner at two projections depends only on their classes. -/
theorem finrank_corner_congr {n : ℕ} {a a' b b' : 𝔄} (ha : IsStarProjection a)
    (ha' : IsStarProjection a') (hb : IsStarProjection b) (hb' : IsStarProjection b')
    (h : ProjectionEquiv (L.alg 0 n) a a') (h' : ProjectionEquiv (L.alg 0 n) b b') :
    finrank ℂ (L.corner n a b) = finrank ℂ (L.corner n a' b') := by
  rw [finrank_corner_eq_of_projectionEquiv_left L n ha ha' hb.isSelfAdjoint.star_eq h,
    L.finrank_corner_eq_of_projectionEquiv_right n a' hb hb' h']

/-- An element of `A 1 (k + 1)` lies in `A 0 (k + 1)`. -/
theorem alg_one_le_alg_zero (k : ℕ) : L.alg 1 (k + 1) ≤ L.alg 0 (k + 1) :=
  L.alg_mono _ _ _ _ (Nat.zero_le 1) le_rfl

/-- From an odd depth the rotation of level `k + 1` carries the representative of a vertex of
the dual graph to the class of the matched vertex of the graph. -/
theorem projectionEquiv_rotation_coe_out (hst : L.IsStandard) {k : ℕ} (hk : Odd k)
    (v : {v : L.dual.PrincipalVertex // v.1 = k}) :
    ProjectionEquiv (L.alg 0 (k + 1))
      (rotation L (k + 1) ((v.1.2.out.1 : L.dualCarrier) : 𝔄))
      ((oddDual L hst hk).symm v).1.2.out.1 := by
  obtain ⟨u, rfl⟩ := (oddDual L hst hk).surjective v
  rw [Equiv.symm_apply_apply]
  have hu := (L.isMinimalProjection_out u.1 u.2).1.1
  have hu' : u.1.2.out.1 ∈ L.alg 0 (k + 1) := L.mem_alg_zero_of_le (by omega) hu
  have h : ProjectionEquiv (L.alg 0 (k + 1)) (rotation L k u.1.2.out.1)
      (((oddDual L hst hk u).1.2.out.1 : L.dualCarrier) : 𝔄) :=
    projectionEquiv_mono (alg_one_le_alg_zero k)
      (projectionEquiv_coe_iff.2 (projectionEquiv_oddDualMap hst hk u))
  rw [← rotation_succ_of_odd hk hu] at h
  have h2 := (projectionEquiv_rotation_iff_of_even hst hk.add_one
    (rotation_mem_of_even hk.add_one _)
    (alg_one_le_alg_zero k
      (coe_out_mem_and_isStarProjection L _ (oddDual L hst hk u).2).1)).2 h
  rw [rotation_rotation hst hk.add_one hu'] at h2
  exact h2.symm

/-- The rotation of level `l + 2` of `q * e (l + 1)` for `q` in `A 0 l`. -/
theorem rotation_mul_e_succ (hst : L.IsStandard) {l : ℕ} {q : 𝔄} (hq : q ∈ L.alg 0 l) :
    rotation L (l + 2) (q * L.e (l + 1)) = L.e (l % 2 + 1) * L.shift (rotation L l q) := by
  rw [rotation_mul hst (L.mem_alg_zero_of_le (by omega) hq) (L.e_succ_mem_alg_zero l),
    rotation_e_pred, rotation_add_two hq]

/-- From an odd depth, the rotation of the projection of a neighbour is that of the dual
neighbour, up to equivalence. -/
theorem projectionEquiv_rotation_neighbour (hst : L.IsStandard) {k l : ℕ} (hk : Odd k)
    (hl : Even l) (w : {w : L.PrincipalVertex // w.1 = l}) (h : l = k + 1 ∨ k = l + 1) :
    ProjectionEquiv (L.alg 0 (k + 1)) (rotation L (k + 1) (neighbourProjection L k w.1))
      (neighbourProjection L k (evenDual L hst hl w).1) := by
  rcases h with rfl | rfl
  · rw [neighbourProjection_of_succ L w.2, neighbourProjection_of_succ L (evenDual L hst hl w).2]
    exact projectionEquiv_evenDual hst hl w
  · have hw := (L.isMinimalProjection_out w.1 w.2).1
    have hs := (L.isMinimalProjection_out (evenDual L hst hl w).1 (evenDual L hst hl w).2).1
    have hr := rotation_mem_of_even (L := L) hl w.1.2.out.1
    have hrp : IsStarProjection (rotation L l w.1.2.out.1) :=
      (rotation_isMinimalProjection_of_even hst hl hw
        (L.isMinimalProjection_out w.1 w.2).2).1.2.1
    have he1 := L.e_isStarProjection 1 le_rfl
    have hc : Commute (L.e 1) (L.shift (rotation L l w.1.2.out.1)) :=
      L.e_mul_comm_of_mem' le_rfl le_rfl (shift_mem hr)
    rw [neighbourProjection_of_pred L (by rw [w.2]),
      neighbourProjection_of_pred L (by rw [(evenDual L hst hl w).2]),
      rotation_mul_e_succ hst hw.1, Nat.even_iff.1 hl, Nat.zero_add, hc.eq]
    exact (projectionEquiv_mul_e_shift L l hr hrp).symm.trans
      ((hrp.map (shiftHom (L := L))).isIdempotentElem.mul_of_commute hc.symm he1.isIdempotentElem)
      (L.isStarProjection_mul_e l hs.1 hs.2.1).isIdempotentElem
      ((projectionEquiv_evenDual hst hl w).mul_e L l)

/-- **The twisted edges from an odd depth** are the edges of the principal graph between the
matched vertices. -/
theorem twistedAdj_eq_adj (hst : L.IsStandard) {k l : ℕ} (hk : Odd k) (hl : Even l)
    (v : {v : L.dual.PrincipalVertex // v.1 = k}) (w : {w : L.PrincipalVertex // w.1 = l}) :
    twistedAdj L v.1 w.1 =
      L.principalGraph.adj ((oddDual L hst hk).symm v).1 (evenDual L hst hl w).1 := by
  set u := (oddDual L hst hk).symm v
  have hu := u.2
  by_cases hc : l = k + 1 ∨ k = l + 1
  swap
  · rw [twistedAdj_eq_zero L (by rw [v.2, w.2]; omega) (by rw [v.2, w.2]; omega)]
    symm
    change (if (evenDual L hst hl w).1.1 = u.1.1 + 1 then _
      else if u.1.1 = (evenDual L hst hl w).1.1 + 1 then _ else 0) = 0
    rw [if_neg (by rw [hu, (evenDual L hst hl w).2]; omega),
      if_neg (by rw [hu, (evenDual L hst hl w).2]; omega)]
  have hwk : w.1.1 = k + 1 ∨ k = w.1.1 + 1 := by rw [w.2]; exact hc
  have hwk' : (evenDual L hst hl w).1.1 = k + 1 ∨ k = (evenDual L hst hl w).1.1 + 1 := by
    rw [(evenDual L hst hl w).2]; exact hc
  obtain ⟨hP, hPp⟩ := coe_out_mem_and_isStarProjection L v.1 v.2
  have hQ := isMinimalProjection_neighbourProjection L hwk
  have hP0 := alg_one_le_alg_zero k hP
  rw [twistedAdj_eq_finrank_corner v.2 hwk, adj_eq_finrank_corner hu hwk',
    ← finrank_corner_rotation_of_even hst hk.add_one hP0 hQ.1 hPp.isSelfAdjoint.star_eq
      hQ.2.1.isSelfAdjoint.star_eq]
  exact finrank_corner_congr (isStarProjection_rotation hst hP0 hPp)
    (L.isMinimalProjection_out u.1 u.2).1.2.1
    (isStarProjection_rotation hst hQ.1 hQ.2.1)
    (isMinimalProjection_neighbourProjection L hwk').2.1
    (projectionEquiv_rotation_coe_out hst hk v)
    (projectionEquiv_rotation_neighbour hst hk hl w hc)

/-- From an even depth, the rotation of the projection of a neighbour is that of the dual
neighbour, up to equivalence in the dual lattice. -/
theorem projectionEquiv_oddRotation_neighbour (hst : L.IsStandard) {k l : ℕ} (hk : Even k)
    (hl : Odd l) (w : {w : L.PrincipalVertex // w.1 = l}) (h : l = k + 1 ∨ k = l + 1) :
    ProjectionEquiv (L.dual.alg 0 (k + 1))
      (oddRotation L hk.add_one (neighbourProjection L k w.1))
      (neighbourProjection L.dual k (oddDual L hst hl w).1) := by
  rcases h with rfl | rfl
  · rw [neighbourProjection_of_succ L w.2,
      neighbourProjection_of_succ L.dual (oddDual L hst hl w).2]
    exact projectionEquiv_oddDualMap hst hl w
  · have hw := L.isMinimalProjection_out w.1 w.2
    have hs := (L.dual.isMinimalProjection_out (oddDual L hst hl w).1 (oddDual L hst hl w).2).1
    have hr : oddRotation L hl w.1.2.out.1 ∈ L.dual.alg 0 l := rotation_mem_of_odd hl _
    have hrp : IsStarProjection (oddRotation L hl w.1.2.out.1) :=
      ((rotation_isMinimalProjection_iff_of_odd hst hl hw.1.1 rfl).2 hw).1.2.1
    have he1 := L.dual.e_isStarProjection 1 le_rfl
    have hc : Commute (L.dual.e 1) (L.dual.shift (oddRotation L hl w.1.2.out.1)) :=
      L.dual.e_mul_comm_of_mem' le_rfl le_rfl (shift_mem hr)
    have heq : oddRotation L hk.add_one (w.1.2.out.1 * L.e (l + 1)) =
        L.dual.shift (oddRotation L hl w.1.2.out.1) * L.dual.e 1 := by
      rw [← hc.eq]
      refine Subtype.ext ?_
      change rotation L (l + 2) (w.1.2.out.1 * L.e (l + 1)) = _
      rw [rotation_mul_e_succ hst hw.1.1, Nat.odd_iff.1 hl, MulMemClass.coe_mul,
        L.dual_e le_rfl, coe_dual_shift]
      rfl
    rw [neighbourProjection_of_pred L (by rw [w.2]),
      neighbourProjection_of_pred L.dual (by rw [(oddDual L hst hl w).2]), heq]
    exact (projectionEquiv_mul_e_shift L.dual l hr hrp).symm.trans
      ((hrp.map (shiftHom (L := L.dual))).isIdempotentElem.mul_of_commute hc.symm
        he1.isIdempotentElem)
      (L.dual.isStarProjection_mul_e l hs.1 hs.2.1).isIdempotentElem
      ((projectionEquiv_oddDualMap hst hl w).mul_e L.dual l)

/-- **The twisted edges from an even depth** are the edges of the dual principal graph between
the matched vertices. -/
theorem twistedAdj_eq_dual_adj (hst : L.IsStandard) {k l : ℕ} (hk : Even k) (hl : Odd l)
    (v : {v : L.dual.PrincipalVertex // v.1 = k}) (w : {w : L.PrincipalVertex // w.1 = l}) :
    twistedAdj L v.1 w.1 = L.dual.principalGraph.adj
      (evenDual L.dual (L.dual_isStandard hst) hk v).1 (oddDual L hst hl w).1 := by
  set hst' := L.dual_isStandard hst
  set u := evenDual L.dual hst' hk v
  have hu := u.2
  by_cases hc : l = k + 1 ∨ k = l + 1
  swap
  · rw [twistedAdj_eq_zero L (by rw [v.2, w.2]; omega) (by rw [v.2, w.2]; omega)]
    symm
    change (if (oddDual L hst hl w).1.1 = u.1.1 + 1 then _
      else if u.1.1 = (oddDual L hst hl w).1.1 + 1 then _ else 0) = 0
    rw [if_neg (by rw [hu, (oddDual L hst hl w).2]; omega),
      if_neg (by rw [hu, (oddDual L hst hl w).2]; omega)]
  have hwk : w.1.1 = k + 1 ∨ k = w.1.1 + 1 := by rw [w.2]; exact hc
  have hwk' : (oddDual L hst hl w).1.1 = k + 1 ∨ k = (oddDual L hst hl w).1.1 + 1 := by
    rw [(oddDual L hst hl w).2]; exact hc
  obtain ⟨hP, hPp⟩ := coe_out_mem_and_isStarProjection L v.1 v.2
  have hvm := (L.dual.isMinimalProjection_out v.1 v.2).1
  have hQ := isMinimalProjection_neighbourProjection L hwk
  have hP0 := alg_one_le_alg_zero k hP
  rw [twistedAdj_eq_finrank_corner v.2 hwk, adj_eq_finrank_corner (L := L.dual) hu hwk',
    ← finrank_dual_corner_rotation_of_odd hst hk.add_one hP0 hQ.1 hPp.isSelfAdjoint.star_eq
      hQ.2.1.isSelfAdjoint.star_eq]
  have hrot : oddRotation L hk.add_one ((v.1.2.out.1 : L.dualCarrier) : 𝔄) =
      rotation L.dual k v.1.2.out.1 := Subtype.ext (rotation_succ_of_mem_one hk hvm.1)
  have hproj : ∀ {x : 𝔄}, x ∈ L.alg 0 (k + 1) → IsStarProjection x →
      IsStarProjection (oddRotation L hk.add_one x) := fun {x} hx hxp =>
    L.isStarProjection_coe_dualCarrier_iff.1 (isStarProjection_rotation hst hx hxp)
  refine finrank_corner_congr (L := L.dual) (hproj hP0 hPp)
    (L.dual.isMinimalProjection_out u.1 u.2).1.2.1 (hproj hQ.1 hQ.2.1)
    (isMinimalProjection_neighbourProjection L.dual hwk').2.1 ?_
    (projectionEquiv_oddRotation_neighbour hst hk hl w hc)
  rw [hrot]
  exact projectionEquiv_mono (L.dual.alg_mono _ _ _ _ le_rfl (by omega))
    (projectionEquiv_evenDual hst' hk v)

end SmallIndexSubfactors
