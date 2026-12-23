import Canon.Lemmas.SmallIndexSubfactors.Obstructions.BranchInequality
import Canon.Lemmas.Subfactor.Gap.DualIdeal
import Canon.Lemmas.Subfactor.Gap.LevelCount
import Canon.Lemmas.SmallIndexSubfactors.Duality.Classes

/-!
# The simple branches of a level

Let the principal graph be a chain up to depth `n` and every vertex of depth `n` be joined to its
end by one edge. The representatives of these vertices are orthogonal minimal projections that
absorb `A 0 n` up to scalars and add up to `1` modulo the basic ideal.

## Main results

* `SmallIndexSubfactors.isBranchFamily_out`, `isBranchFamily_coe_out`: the branches of a level of
  the two principal graphs.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {ι : Type*} [Fintype ι]

/-- Orthogonal minimal projections of `B` outside the ideal `I` that absorb `B` up to scalars and
add up to `1` modulo `I`. -/
structure IsBranchFamily (B : StarSubalgebra ℂ 𝔄) (I : Submodule ℂ 𝔄) (p : ι → 𝔄) : Prop where
  /-- Each is a minimal projection. -/
  minimal : ∀ i, IsMinimalProjection B (p i)
  /-- Two of them are orthogonal. -/
  orth : ∀ i j, i ≠ j → p i * p j = 0
  /-- Each absorbs `B` up to scalars. -/
  absorb : ∀ i, ∀ x ∈ B, ∃ c : ℂ, x * p i = c • p i
  /-- The ideal kills each. -/
  ideal_mul : ∀ i, ∀ a ∈ I, a * p i = 0
  /-- Together they are `1` modulo the ideal. -/
  one_sub_sum_mem : 1 - ∑ i, p i ∈ I

namespace IsBranchFamily

variable {B : StarSubalgebra ℂ 𝔄} {I : Submodule ℂ 𝔄} {p : ι → 𝔄}

/-- The trace of a branch is not zero. -/
theorem tr_ne_zero (h : IsBranchFamily B I p) (i : ι) : L.tr (p i) ≠ 0 := by
  obtain ⟨r, hr, hr'⟩ := L.exists_tr_eq_pos (h.minimal i).2.1 (h.minimal i).2.2.1
  rw [hr']
  exact Complex.ofReal_ne_zero.2 hr.ne'

/-- The scalar with which a branch absorbs an element on the left. -/
theorem mul_eq_smul_left (h : IsBranchFamily B I p) (L : LambdaLattice 𝔄) {x : 𝔄} (hx : x ∈ B)
    (i : ι) : p i * x = (L.tr (x * p i) / L.tr (p i)) • p i := by
  obtain ⟨c, hc⟩ := h.absorb i (star x) (star_mem hx)
  have hc' : p i * x = star c • p i := by
    have := congrArg star hc
    rwa [star_mul, star_star, star_smul, (h.minimal i).2.1.isSelfAdjoint.star_eq] at this
  rw [L.tr_mul_comm x, hc', map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (h.tr_ne_zero i)]

end IsBranchFamily

/-- **The branches of a level.** -/
theorem isBranchFamily_out {k : ℕ} {c : ℕ → L.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (k + 1) c) {P : ι → L.PrincipalVertex} (hP : Function.Injective P)
    (hlev : ∀ w, L.wgraph.depth w = k + 1 ↔ ∃ i, P i = w)
    (hadj : ∀ i, L.wgraph.adj (c k) (P i) = 1) :
    IsBranchFamily (L.alg 0 (k + 1)) (L.basicIdeal (k + 1)) fun i => (P i).2.out.1 := by
  classical
  have hv : (c k).1 = k := (hc.1 k (by omega)).1
  have hk : ∀ i, (P i).1 = k + 1 := fun i => (hlev (P i)).2 ⟨i, rfl⟩
  have hdec : ∀ x ∈ L.alg 0 k, ∃ r : ℂ, x - r • 1 ∈ L.basicIdeal k := fun x hx =>
    L.exists_sub_smul_mem_basicIdeal_of_isChainOf hc (by omega) hx
  have hmin : ∀ i, IsMinimalProjection (L.alg 0 (k + 1)) (P i).2.out.1 := fun i =>
    (L.isMinimalProjection_out (P i) (hk i)).1
  have hIp : ∀ i, ∀ a ∈ L.basicIdeal (k + 1), a * (P i).2.out.1 = 0 := fun i a ha =>
    L.mul_eq_zero_of_mem_basicIdeal ha (hmin i) (L.isMinimalProjection_out (P i) (hk i)).2
  have habs : ∀ i, ∀ x ∈ L.alg 0 (k + 1), ∃ r : ℂ, x * (P i).2.out.1 = r • (P i).2.out.1 :=
    fun i x hx => exists_mul_out_eq_smul_of_adj_eq_one L hdec hv (hk i) (hadj i) hx
  have horth : ∀ i j, i ≠ j → (P i).2.out.1 * (P j).2.out.1 = 0 := fun i j hij =>
    L.out_mul_out_eq_zero (hk i) (hk j) fun h => hij (hP h)
  refine ⟨hmin, horth, habs, hIp, ?_⟩
  obtain ⟨z, hzB, hz, -, hIz, h1z⟩ := L.exists_isStarProjection_mul_basicIdeal_eq_zero (k + 1)
    (one_mem (L.alg 0 (k + 1))) ⟨IsIdempotentElem.one, star_one 𝔄⟩
  have hzp : ∀ i, z * (P i).2.out.1 = (P i).2.out.1 := fun i => by
    have := hIp i _ h1z
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at this
  set S := ∑ i, (P i).2.out.1 with hS
  have hSp : ∀ i, S * (P i).2.out.1 = (P i).2.out.1 := fun i => by
    rw [hS, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji => horth j i hji)
      (fun hi => absurd (Finset.mem_univ i) hi), (hmin i).2.1.isIdempotentElem.eq]
  have hSs : star S = S := by
    rw [hS, star_sum]
    exact Finset.sum_congr rfl fun i _ => (hmin i).2.1.isSelfAdjoint.star_eq
  have hS2 : S * S = S := by
    conv_lhs => rhs; rw [hS]
    rw [Finset.mul_sum, hS]
    exact Finset.sum_congr rfl fun i _ => hSp i
  have hzS : z * S = S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hzp i
  have hSz : S * z = S := by
    have := congrArg star hzS
    rwa [star_mul, hSs, hz.isSelfAdjoint.star_eq] at this
  have hrest : IsStarProjection (z - S) := IsStarProjection.sub_of_mul_eq_left ⟨hS2, hSs⟩ hz hSz
  by_contra hne
  have hzS0 : z - S ≠ 0 := fun h0 => hne (by rwa [← sub_eq_zero.1 h0])
  have := L.alg_finite 0 (k + 1)
  obtain ⟨q, hq, hzq⟩ := L.exists_isMinimalProjection_mul_eq _
    (sub_mem hzB (sum_mem fun i _ => (hmin i).1)) hrest hzS0
  have hqI : q ∉ L.basicIdeal (k + 1) := fun hqI => hq.2.2.1 <| by
    calc q = q * (z - S) * q := by rw [mul_assoc, hzq, hq.2.1.isIdempotentElem.eq]
      _ = 0 := by
        rw [mul_sub, hIz q hqI, hS, Finset.mul_sum,
          Finset.sum_eq_zero (fun i _ => hIp i q hqI), sub_zero, zero_mul]
  obtain ⟨w, hwk, u, hu, hu1, hu2⟩ := L.exists_vertex_projectionEquiv hq hqI
  obtain ⟨i, rfl⟩ := (hlev w).1 hwk
  have hur : u * q = u := L.mul_eq_self_of_star_mul_self hq.2.1 hu1
  have hpu : (P i).2.out.1 * u = u := L.mul_eq_self_of_mul_star_self (hmin i).2.1 hu2
  obtain ⟨r, hr⟩ := habs i (star u) (star_mem hu)
  have hqp : q * (P i).2.out.1 = 0 := by
    have h1 : q * (z - S) = q := by
      have := congrArg star hzq
      rwa [star_mul, hrest.isSelfAdjoint.star_eq, hq.2.1.isSelfAdjoint.star_eq] at this
    rw [← h1, mul_assoc, sub_mul, hzp, hSp, sub_self, mul_zero]
  have hu0 : star u = 0 := by
    calc star u = star (u * q) := by rw [hur]
      _ = q * (star u * (P i).2.out.1) := by
          rw [star_mul, hq.2.1.isSelfAdjoint.star_eq, ← (hmin i).2.1.isSelfAdjoint.star_eq,
            ← star_mul, hpu]
      _ = 0 := by rw [hr, mul_smul_comm, hqp, smul_zero]
  exact hq.2.2.1 (by rw [← hu1, hu0, zero_mul])

/-- **The branches of a level of the dual principal graph**, in the ambient algebra. -/
theorem isBranchFamily_coe_out {k : ℕ} {c : ℕ → L.dual.PrincipalVertex}
    (hc : L.dual.wgraph.IsChainOf (k + 1) c) {Q : ι → L.dual.PrincipalVertex}
    (hQ : Function.Injective Q) (hlev : ∀ w, L.dual.wgraph.depth w = k + 1 ↔ ∃ i, Q i = w)
    (hadj : ∀ i, L.dual.wgraph.adj (c k) (Q i) = 1) :
    IsBranchFamily (L.alg 1 (k + 1 + 1)) (L.dualIdeal (k + 1))
      fun i => ((Q i).2.out.1 : 𝔄) := by
  have h := isBranchFamily_out hc hQ hlev hadj
  refine ⟨fun i => isMinimalProjection_coe_iff.2 (h.minimal i),
    fun i j hij => congrArg Subtype.val (h.orth i j hij), fun i x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := L.exists_dualCarrier_eq hx
    obtain ⟨r, hr⟩ := h.absorb i y hy
    exact ⟨r, congrArg Subtype.val hr⟩
  · rintro i _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (h.ideal_mul i a ha)
  · have := L.coe_mem_dualIdeal_iff.2 h.one_sub_sum_mem
    simpa using this

end SmallIndexSubfactors
