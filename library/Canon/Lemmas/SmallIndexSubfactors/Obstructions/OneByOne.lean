import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Associativity
import Canon.Lemmas.Subfactor.Gap.ChainTrace

/-!
# A trace identity at a one-by-one block of the connection

In a square `A (i + 1) j ⊆ A i j, A (i + 1) (j + 1)` of a λ-lattice let `p` be a minimal
projection of the smallest algebra, and let `x` and `y` lie below it in the two middle ones. The
commuting square gives `tr (x * y) tr p = tr x tr y`. When `x` and `y` come from vertices `a` and
`c` between vertices `p` and `u` with a single path each way and no other common vertex above,
`x * y` is the minimal projection at `u`, and the weights satisfy `wt u wt p = wt a wt c`: the
single entry of a block of the connection has modulus one.

## Main results

* `SmallIndexSubfactors.tr_mul_mul_tr_eq`: the trace identity.
* `SmallIndexSubfactors.tr_mul_eq_of_unique_common`: the product of the two middle projections.
* `SmallIndexSubfactors.tr_mul_tr_eq_of_oneByOne`: the identity on minimal projections.
* `SmallIndexSubfactors.wt_mul_wt_eq_of_oneByOne`: the identity between weights of the two graphs,
  from adjacencies and twisted adjacencies.
-/

namespace SmallIndexSubfactors

open LambdaLattice (IsMinimalProjection ProjectionEquiv)
open Module

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- For a minimal projection `p` of `A (i + 1) j`, an element `x` of `A i j` below it on the left
and an element `y` of `A (i + 1) (j + 1)` below it on both sides, `tr (x * y) * tr p` is
`tr x * tr y`. -/
theorem tr_mul_mul_tr_eq {i j : ℕ} (hij : i + 1 ≤ j) {p x y : 𝔄}
    (hp : IsMinimalProjection (L.alg (i + 1) j) p) (hx : x ∈ L.alg i j)
    (hy : y ∈ L.alg (i + 1) (j + 1)) (hpx : p * x = x) (hpy : p * y = y) (hyp : y * p = y) :
    L.tr (x * y) * L.tr p = L.tr x * L.tr y := by
  obtain ⟨hmem, -, -, hmin⟩ := hp
  obtain ⟨c, hc⟩ := hmin _ (L.cond_mem (i + 1) j y)
  rw [← L.cond_mul_of_mem_left hmem, ← L.cond_mul_of_mem_right _ hmem, hpy, hyp] at hc
  have hcond : L.cond i j y = c • p := by
    conv_lhs => rw [← L.cond_of_mem hy]
    rw [L.cond_cond i j (i + 1) (j + 1) (Nat.le_succ i) hij (Nat.le_succ j), hc]
  have hxy : L.tr (x * y) = c * L.tr x := by
    rw [L.tr_mul_comm, ← L.tr_cond_mul i j y x hx, hcond, smul_mul_assoc, hpx, map_smul,
      smul_eq_mul]
  have hty : L.tr y = c * L.tr p := by
    rw [← L.tr_cond (i + 1) j y, hc, map_smul, smul_eq_mul]
  rw [hxy, hty]
  ring

include L in
/-- If `p * s * a ≠ 0` for a minimal projection `a`, some minimal projection below `p` is
equivalent to `a`. -/
theorem exists_equiv_below {B : StarSubalgebra ℂ 𝔄} {p a s : 𝔄} (hpB : p ∈ B)
    (hpp : IsStarProjection p) (ha : IsMinimalProjection B a) (hs : s ∈ B)
    (h : p * s * a ≠ 0) :
    ∃ r, IsMinimalProjection B r ∧ p * r = r ∧ r * p = r ∧ ProjectionEquiv B a r := by
  obtain ⟨haB, haa, ha0, hamin⟩ := id ha
  obtain ⟨c, hc⟩ := hamin (star s * p * s) (mul_mem (mul_mem (star_mem hs) hpB) hs)
  have h1 : star (p * s * a) * (p * s * a) = c • a := by
    rw [← hc, star_mul, star_mul, hpp.isSelfAdjoint.star_eq, haa.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc p p, hpp.isIdempotentElem.eq]
  obtain ⟨α, hα⟩ := L.exists_real_mul_self_mul_eq_one haa ha0 h h1
  set v := (α : ℂ) • (p * s * a) with hv
  have hvB : v ∈ B := B.smul_mem (mul_mem (mul_mem hpB hs) haB) _
  have hpv : p * v = v := by
    rw [hv, mul_smul_comm, ← mul_assoc, ← mul_assoc, hpp.isIdempotentElem.eq]
  have he : ProjectionEquiv B a (v * star v) := by
    refine ⟨v, hvB, ?_, rfl⟩
    rw [hv, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, h1, smul_smul,
      hα, one_smul]
  have hr := ha.of_projectionEquiv L he
  have hpr : p * (v * star v) = v * star v := by rw [← mul_assoc, hpv]
  refine ⟨_, hr, hpr, ?_, he⟩
  have := congrArg star hpr
  rwa [star_mul, hr.2.1.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] at this

include L in
/-- A nonzero product `a * s * q` moves along an equivalence of `a`. -/
theorem exists_mul_mul_ne_zero_of_equiv {B B' : StarSubalgebra ℂ 𝔄} (hB : B ≤ B') {a x q : 𝔄}
    (hx : IsStarProjection x) (he : ProjectionEquiv B a x)
    (h : ∃ s ∈ B', a * s * q ≠ 0) : ∃ s ∈ B', x * s * q ≠ 0 := by
  obtain ⟨s, hs, hne⟩ := h
  obtain ⟨v, hv, h1, h2⟩ := he
  refine ⟨v * s, mul_mem (hB hv) hs, fun h0 => hne ?_⟩
  have hxv : x * v = v := L.mul_eq_self_of_mul_star_self hx h2
  calc a * s * q = star v * (x * v) * s * q := by rw [hxv, h1]
    _ = star v * (x * (v * s) * q) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero]

/-- Let the projections `x`, `y` of `B` lie below `p`, let `u` be a minimal projection of `B` with
`p * B * u` at most one-dimensional, met by both `x` and `y`, and let every minimal projection
met by both be equivalent to `u`. Then `tr (x * y) = tr u`. -/
theorem tr_mul_eq_of_unique_common {B : StarSubalgebra ℂ 𝔄} [FiniteDimensional ℂ B]
    {p x y u : 𝔄} (hx : IsStarProjection x) (hxB : x ∈ B) (hy : IsStarProjection y) (hyB : y ∈ B)
    (hpx : p * x = x) (hpy : p * y = y) (hu : IsMinimalProjection B u)
    (hpu : ∀ s ∈ B, ∀ t ∈ B, p * t * u ≠ 0 → ∃ c : ℂ, p * s * u = c • (p * t * u))
    (hxu : ∃ s ∈ B, x * s * u ≠ 0) (hyu : ∃ s ∈ B, y * s * u ≠ 0)
    (honly : ∀ q, IsMinimalProjection B q → (∃ s ∈ B, x * s * q ≠ 0) →
      (∃ s ∈ B, y * s * q ≠ 0) → ProjectionEquiv B q u) :
    L.tr (x * y) = L.tr u := by
  obtain ⟨huB, huu, hu0, -⟩ := id hu
  obtain ⟨s, hs, hne⟩ := hxu
  obtain ⟨r, hr, hxr, hrx, he⟩ := exists_equiv_below L hxB hx hu hs hne
  obtain ⟨hrB, hrr, hr0, -⟩ := id hr
  obtain ⟨v, hv, hv1, hv2⟩ := id he
  have hrv : r * v = v := L.mul_eq_self_of_mul_star_self hrr hv2
  have hvu : v * u = v := L.mul_eq_self_of_star_mul_self huu hv1
  have hv0 : v ≠ 0 := fun h => hr0 (by rw [← hv2, h, zero_mul])
  have hpvu : p * v * u = v := by
    rw [mul_assoc, hvu, ← hrv, ← mul_assoc, ← hxr, ← mul_assoc, hpx]
  have hyv : y * v = v := by
    obtain ⟨t, ht, hne'⟩ := hyu
    obtain ⟨c, hc⟩ := hpu (y * t) (mul_mem hyB ht) v hv (by rwa [hpvu])
    rw [hpvu, ← mul_assoc, hpy] at hc
    have hc0 : c ≠ 0 := fun h => hne' (by rw [hc, h, zero_smul])
    have := congrArg (y * ·) hc
    simp only [← mul_assoc, hy.isIdempotentElem.eq, mul_smul_comm] at this
    rw [hc] at this
    exact smul_right_injective 𝔄 hc0 this.symm
  have hyr : y * r = r := by rw [← hv2, ← mul_assoc, hyv]
  have hry : r * y = r := by
    have := congrArg star hyr
    rwa [star_mul, hrr.isSelfAdjoint.star_eq, hy.isSelfAdjoint.star_eq] at this
  have hx' : IsStarProjection (x - r) := hrr.sub_of_mul_eq_left hx hrx
  have hy' : IsStarProjection (y - r) := hrr.sub_of_mul_eq_left hy hry
  have hsplit : (x - r) * (y - r) = x * y - r := by
    rw [sub_mul, mul_sub, mul_sub, hxr, hry, hrr.isIdempotentElem.eq]
    abel
  suffices hz : (x - r) * (y - r) = 0 by
    rw [hsplit, sub_eq_zero] at hz
    rw [hz, he.tr_eq L]
  by_contra hw
  set w := (x - r) * (y - r) with hwdef
  have hwB : w ∈ B := mul_mem (sub_mem hxB hrB) (sub_mem hyB hrB)
  have hcs : star (star w * w) = star w * w := by rw [star_mul, star_star]
  obtain ⟨b, hb, hsupp, hcbc⟩ :=
    L.exists_isStarProjection_mul B (mul_mem (star_mem hwB) hwB) hcs
  have hs0 : star w * w * b ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hcbc
    exact hw (L.star_mul_self_eq_zero_iff.1 hcbc.symm)
  obtain ⟨q, hq, hsq⟩ := L.exists_isMinimalProjection_mul_eq B
    (mul_mem (mul_mem (star_mem hwB) hwB) hb) hsupp hs0
  obtain ⟨hqB, hqq, hq0, -⟩ := id hq
  have hyq' : (y - r) * q = q := by
    have hyw : (y - r) * star w = star w := by
      rw [hwdef, star_mul, hy'.isSelfAdjoint.star_eq, ← mul_assoc, hy'.isIdempotentElem.eq]
    rw [← hsq]
    simp only [← mul_assoc, hyw]
  have hwq : w * q ≠ 0 := fun h0 => hq0 <| by
    rw [← hsq, ← hsupp.isSelfAdjoint.star_eq, star_mul, hcs]
    simp only [mul_assoc, h0, mul_zero]
  have hyq : y * q = q := by
    rw [← hyq', ← mul_assoc, mul_sub, hy.isIdempotentElem.eq, hyr]
  have hequ : ProjectionEquiv B q u := by
    refine honly q hq ⟨w, hwB, ?_⟩ ⟨1, one_mem _, ?_⟩
    · rwa [hwdef, ← mul_assoc x, mul_sub x, hx.isIdempotentElem.eq, hxr]
    · rwa [mul_one, hyq]
  obtain ⟨v', hv', h1, h2⟩ := hequ.symm
  have hqv' : q * v' = v' := L.mul_eq_self_of_mul_star_self hqq h2
  have hpv' : p * v' * u = v' := by
    rw [mul_assoc, L.mul_eq_self_of_star_mul_self huu h1, ← hqv', ← mul_assoc, ← hyq,
      ← mul_assoc, hpy]
  obtain ⟨c, hc⟩ := hpu v' hv' v hv (by rwa [hpvu])
  rw [hpvu, hpv'] at hc
  have hrq : r * q = q := by rw [← h2, ← mul_assoc, hc, mul_smul_comm, hrv]
  refine hq0 ?_
  rw [← hrq, ← hyq', ← mul_assoc, mul_sub, hry, hrr.isIdempotentElem.eq, sub_self, zero_mul]

/-- **The one-by-one block.** In the square at `A (i + 1) j` let minimal projections `p`, `a`,
`c`, `u` be joined with a one-dimensional `p * A i (j + 1) * u`, no other class of `A i (j + 1)`
being met by both `a` and `c`. Then `tr u * tr p = tr a * tr c`. -/
theorem tr_mul_tr_eq_of_oneByOne {i j : ℕ} (hij : i + 1 ≤ j) {p a c u : 𝔄}
    (hp : IsMinimalProjection (L.alg (i + 1) j) p) (ha : IsMinimalProjection (L.alg i j) a)
    (hc : IsMinimalProjection (L.alg (i + 1) (j + 1)) c)
    (hu : IsMinimalProjection (L.alg i (j + 1)) u)
    (hpa : ∃ s ∈ L.alg i j, p * s * a ≠ 0) (hpc : ∃ s ∈ L.alg (i + 1) (j + 1), p * s * c ≠ 0)
    (hau : ∃ s ∈ L.alg i (j + 1), a * s * u ≠ 0) (hcu : ∃ s ∈ L.alg i (j + 1), c * s * u ≠ 0)
    (hpu : ∀ s ∈ L.alg i (j + 1), ∀ t ∈ L.alg i (j + 1), p * t * u ≠ 0 →
      ∃ α : ℂ, p * s * u = α • (p * t * u))
    (honly : ∀ q, IsMinimalProjection (L.alg i (j + 1)) q →
      (∃ s ∈ L.alg i (j + 1), a * s * q ≠ 0) → (∃ s ∈ L.alg i (j + 1), c * s * q ≠ 0) →
      ProjectionEquiv (L.alg i (j + 1)) q u) :
    L.tr u * L.tr p = L.tr a * L.tr c := by
  obtain ⟨s, hs, hsa⟩ := hpa
  obtain ⟨t, ht, htc⟩ := hpc
  obtain ⟨x, hx, hpx, -, hax⟩ :=
    exists_equiv_below L (L.alg_mono (i + 1) j i j (Nat.le_succ i) le_rfl hp.1) hp.2.1 ha hs hsa
  obtain ⟨y, hy, hpy, hyp, hcy⟩ :=
    exists_equiv_below L (L.alg_mono (i + 1) j (i + 1) (j + 1) le_rfl (Nat.le_succ j) hp.1)
      hp.2.1 hc ht htc
  have hAx : L.alg i j ≤ L.alg i (j + 1) := L.alg_mono i j i (j + 1) le_rfl (Nat.le_succ j)
  have hAy : L.alg (i + 1) (j + 1) ≤ L.alg i (j + 1) :=
    L.alg_mono (i + 1) (j + 1) i (j + 1) (Nat.le_succ i) le_rfl
  have := L.alg_finite i (j + 1)
  rw [hax.tr_eq L, hcy.tr_eq L, ← tr_mul_mul_tr_eq L hij hp hx.1 hy.1 hpx hpy hyp]
  congr 1
  refine (tr_mul_eq_of_unique_common L hx.2.1 (hAx hx.1) hy.2.1 (hAy hy.1) hpx hpy hu hpu
    (exists_mul_mul_ne_zero_of_equiv L hAx hx.2.1 hax hau)
    (exists_mul_mul_ne_zero_of_equiv L hAy hy.2.1 hcy hcu) fun q hq h1 h2 => ?_).symm
  exact honly q hq (exists_mul_mul_ne_zero_of_equiv L hAx ha.2.1 hax.symm h1)
    (exists_mul_mul_ne_zero_of_equiv L hAy hc.2.1 hcy.symm h2)

/-- A corner has positive dimension exactly when it contains a nonzero product. -/
theorem finrank_corner_ne_zero_iff {m : ℕ} {p q : 𝔄} :
    finrank ℂ (L.corner m p q) ≠ 0 ↔ ∃ s ∈ L.alg 0 m, p * s * q ≠ 0 := by
  have := L.finiteDimensional_corner m p q
  constructor
  · intro h
    by_contra hall
    push Not at hall
    refine h ?_
    rw [(eq_bot_iff.2 ?_ : L.corner m p q = ⊥), finrank_bot]
    intro z hz
    obtain ⟨s, hs, rfl⟩ := (L.mem_corner m).1 hz
    simp [hall s hs]
  · rintro ⟨s, hs, hne⟩
    rw [Ne, Submodule.finrank_eq_zero]
    exact fun h => hne ((Submodule.mem_bot ℂ).1 (h ▸ (L.mem_corner m).2 ⟨s, hs, rfl⟩))

/-- A minimal projection of an algebra of the dual lattice, read in the ambient algebra. -/
theorem isMinimalProjection_coe_dual {l : ℕ} {y : L.dualCarrier}
    (h : IsMinimalProjection (L.dual.alg 0 l) y) :
    IsMinimalProjection (L.alg 1 (l + 1)) (y : 𝔄) := by
  obtain ⟨hyB, hyp, hy0, hymin⟩ := h
  refine ⟨hyB, L.isStarProjection_coe_dualCarrier_iff.2 hyp,
    fun h => hy0 (Subtype.ext h), fun z hz => ?_⟩
  obtain ⟨z', hz', rfl⟩ := L.exists_dualCarrier_eq (i := 0) hz
  obtain ⟨e, he⟩ := hymin z' hz'
  exact ⟨e, congrArg Subtype.val he⟩

/-- **The weights at a one-by-one block.** Let `v`, `c` be vertices of depths `k`, `k + 1` of the
dual graph and `a`, `u` vertices of depths `k + 1`, `k + 2` of the graph, joined around a square
of the four-partite graph, with a single path from `v` to `u` and no other vertex two levels up
or on the level of `v` joined to both `a` and `c`. Then `wt u * wt v = wt a * wt c`. -/
theorem wt_mul_wt_eq_of_oneByOne {k : ℕ} {v c : L.dual.PrincipalVertex}
    {a u : L.PrincipalVertex} (hv : v.1 = k) (ha : a.1 = k + 1) (hc : c.1 = k + 1)
    (hu : u.1 = k + 2) (hva : twistedAdj L v a ≠ 0) (hvc : L.dual.wgraph.adj v c ≠ 0)
    (hau : L.wgraph.adj a u ≠ 0) (hcu : twistedAdj L c u ≠ 0)
    (F : Finset L.PrincipalVertex) (hF : ∀ x, x.1 = k + 1 ∨ k = x.1 + 1 → x ∈ F)
    (hone : ∑ x ∈ F, twistedAdj L v x * L.wgraph.adj x u = 1)
    (hup : ∀ w : L.PrincipalVertex, w.1 = k + 2 → L.wgraph.adj a w ≠ 0 →
      twistedAdj L c w ≠ 0 → w = u)
    (hdown : ∀ w : L.PrincipalVertex, w.1 = k → L.wgraph.adj a w ≠ 0 → twistedAdj L c w = 0) :
    L.wgraph.wt u * L.dual.wgraph.wt v = L.wgraph.wt a * L.dual.wgraph.wt c := by
  obtain ⟨hamin, haI⟩ := L.isMinimalProjection_out a ha
  obtain ⟨humin, huI⟩ := L.isMinimalProjection_out u hu
  have hline : finrank ℂ (L.corner (k + 2) ((v.2.out.1 : L.dualCarrier) : 𝔄) u.2.out.1) = 1 := by
    rw [finrank_corner_eq_sum_twistedAdj L v hv humin.2.1.isSelfAdjoint.star_eq F hF
      (fun x => L.wgraph.adj x u) (fun x hx => (L.adj_eq_finrank_corner hx hu).symm)
      fun x hx => ?_]
    · exact hone
    · rw [show L.wgraph.adj x u = 0 from by
        change (if u.1 = x.1 + 1 then _ else if x.1 = u.1 + 1 then _ else 0) = 0
        rw [if_neg (by omega), if_neg (by omega)]]
      by_contra h
      obtain ⟨s, hs, hne⟩ := (finrank_corner_ne_zero_iff L).1 h
      refine hne (L.mul_mul_eq_zero_of_mem_basicIdeal (k + 1) ?_ ?_ humin huI hs)
      · refine Submodule.subset_span ⟨x.2.out.1,
          L.mem_alg_zero_of_le (by omega) (L.isMinimalProjection_out x rfl).1.1, 1, one_mem _, ?_⟩
        rw [mul_one, Nat.add_sub_cancel]
      · exact (L.isMinimalProjection_out_mul_e x hx).1
  change L.dual.principalGraph.adj v c ≠ 0 at hvc
  rw [L.dual.adj_eq_finrank_corner hv hc, finrank_corner_ne_zero_iff L.dual] at hvc
  have hadjc : ∃ s ∈ L.alg 1 (k + 1 + 1),
      ((v.2.out.1 : L.dualCarrier) : 𝔄) * s * ((c.2.out.1 : L.dualCarrier) : 𝔄) ≠ 0 := by
    obtain ⟨s, hs, hne⟩ := hvc
    exact ⟨(s : 𝔄), hs, fun h => hne (Subtype.ext h)⟩
  rw [twistedAdj_eq_of_succ L hc hu, finrank_corner_ne_zero_iff L] at hcu
  rw [twistedAdj_eq_of_succ L hv ha, finrank_corner_ne_zero_iff L] at hva
  change L.principalGraph.adj a u ≠ 0 at hau
  rw [L.adj_eq_finrank_corner ha hu, finrank_corner_ne_zero_iff L] at hau
  have key := tr_mul_tr_eq_of_oneByOne L (Nat.le_add_left 1 k)
    (isMinimalProjection_coe_dual L (L.dual.isMinimalProjection_out v hv).1) hamin
    (isMinimalProjection_coe_dual L (L.dual.isMinimalProjection_out c hc).1) humin hva hadjc hau
    hcu (fun s hs t ht hne => ?_) fun q hq hqa hqc => ?_
  · rw [L.tr_out_eq_traceWeight u, L.tr_out_eq_traceWeight a, L.tr_coe_out_eq_traceWeight v,
      L.tr_coe_out_eq_traceWeight c, hu, ha, hv, hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_inj] at key
    change L.traceWeight u * L.dual.traceWeight v = L.traceWeight a * L.dual.traceWeight c
    have := L.modulus_pos.ne'
    field_simp at key
    exact mul_right_cancel₀ (b := L.modulus ^ (2 * k + 2)) (pow_ne_zero _ this)
      (by linear_combination key)
  · obtain ⟨e, he⟩ := exists_smul_eq_of_finrank_eq_one hline
      (x := ⟨_, (L.mem_corner _).2 ⟨t, ht, rfl⟩⟩)
      (fun h => hne (congrArg Subtype.val h)) ⟨_, (L.mem_corner _).2 ⟨s, hs, rfl⟩⟩
    exact ⟨e, (congrArg Subtype.val he).symm⟩
  · have hqa' := (finrank_corner_ne_zero_iff L).2 hqa
    have hqc' := (finrank_corner_ne_zero_iff L).2 hqc
    by_cases hqI : q ∈ L.basicIdeal (k + 2)
    · exfalso
      obtain ⟨r₀, hr₀, he⟩ := L.exists_projectionEquiv_mul_e k hq hqI
      have hr₀e := L.isStarProjection_mul_e k hr₀.1 hr₀.2.1
      rw [L.finrank_corner_eq_of_projectionEquiv_right (k + 2) _ hq.2.1 hr₀e he] at hqa' hqc'
      rw [L.finrank_corner_mul_e k hamin.2.1.isSelfAdjoint.star_eq hamin.1 hr₀.1
        hr₀.2.1.isSelfAdjoint.star_eq] at hqa'
      have hr₀I : r₀ ∉ L.basicIdeal k := fun hI => by
        obtain ⟨s, hs, hne⟩ := (finrank_corner_ne_zero_iff L).1 hqa'
        exact hne (L.mul_mul_eq_zero_of_mem_basicIdeal k hI hr₀.1 hamin haI hs)
      obtain ⟨w, hw, hw'⟩ := L.exists_vertex_projectionEquiv hr₀ hr₀I
      have hwmin := (L.isMinimalProjection_out w hw).1
      rw [finrank_corner_eq_of_projectionEquiv_left L (k + 1) hr₀.2.1 hwmin.2.1
        hamin.2.1.isSelfAdjoint.star_eq
        (let ⟨z, hz, h1, h2⟩ := hw'; ⟨z, L.mem_alg_zero_of_le (by omega) hz, h1, h2⟩),
        ← L.adj_eq_finrank_corner hw ha, L.principalGraph.adj_comm] at hqa'
      rw [L.finrank_corner_eq_of_projectionEquiv_right (k + 2) _ hr₀e
        (L.isStarProjection_mul_e k hwmin.1 hwmin.2.1) (hw'.mul_e L k),
        ← twistedAdj_eq_of_pred L hc hw] at hqc'
      exact hqc' (hdown w hw hqa')
    · obtain ⟨w, hw, hw'⟩ := L.exists_vertex_projectionEquiv hq hqI
      have hwmin := (L.isMinimalProjection_out w hw).1
      rw [L.finrank_corner_eq_of_projectionEquiv_right (k + 2) _ hq.2.1 hwmin.2.1 hw',
        ← L.adj_eq_finrank_corner ha hw] at hqa'
      rw [L.finrank_corner_eq_of_projectionEquiv_right (k + 2) _ hq.2.1 hwmin.2.1 hw',
        ← twistedAdj_eq_of_succ L hc hw] at hqc'
      rwa [← hup w hw hqa' hqc']

end SmallIndexSubfactors
