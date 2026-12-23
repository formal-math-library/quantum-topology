import Canon.Lemmas.SmallIndexSubfactors.Enumeration.CornerComposition
import Canon.Lemmas.LambdaLattice.VertexLevels
import Canon.Lemmas.Subfactor.Gap.Branch
import Canon.Lemmas.LambdaLattice.JonesProjections
import Mathlib.Data.ZMod.Basic

/-!
# Left multiplication by an even vertex, modulo two

In a standard λ-lattice a projection `y` of `A 0 (2 a)` commutes with the shifted algebras
`A (2 a) (2 a + k)`, so `x ↦ y * shift^a x` carries classes of minimal projections of `A 0 k` to
integer combinations of classes of `A 0 (2 a + k)`, commutes with the Jones tower, and carries the
unit to `y`. Read on the principal graph: the walks of even length from an even vertex are the
image, under one integral matrix, of those from the base vertex. Hence an integer combination of
Chebyshev vectors of even index which is even at the base vertex is even at every even vertex.

## Main definitions

* `FarTopology.Subf.adjMod`: the adjacency operator modulo two.
* `FarTopology.Subf.chebMod`: the Chebyshev sequence of a vector modulo two.

## Main results

* `FarTopology.Subf.sum_chebMod_eq_zero`: vanishing at the base vertex gives vanishing at every
  even vertex.
-/

open Module LambdaLattice SmallIndexSubfactors

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- A function of the projections of a level that is additive on orthogonal projections and
invariant under equivalence is the sum of its values at the minimal projections `q j`, weighted
by multiplicities. -/
theorem eq_sum_finrank_corner_mul (k : ℕ) {ι : Type*} (s : Finset ι) (q : ι → 𝔄)
    (hq : ∀ j ∈ s, IsMinimalProjection (L.alg 0 k) (q j))
    (hne : ∀ i ∈ s, ∀ j ∈ s, ProjectionEquiv (L.alg 0 k) (q i) (q j) → i = j)
    (hall : ∀ r, IsMinimalProjection (L.alg 0 k) r →
      ∃ j ∈ s, ProjectionEquiv (L.alg 0 k) r (q j))
    (f : 𝔄 → ℕ) (hf0 : f 0 = 0)
    (hadd : ∀ p p', p ∈ L.alg 0 k → p' ∈ L.alg 0 k → IsStarProjection p → IsStarProjection p' →
      p * p' = 0 → p' * p = 0 → f (p + p') = f p + f p')
    (hequiv : ∀ p p', IsStarProjection p → IsStarProjection p' →
      ProjectionEquiv (L.alg 0 k) p p' → f p = f p')
    {p : 𝔄} (hp : p ∈ L.alg 0 k) (hpp : IsStarProjection p) :
    f p = ∑ j ∈ s, finrank ℂ (L.corner k p (q j)) * f (q j) := by
  classical
  have := L.alg_finite 0 k
  induction hn : finrank ℂ ((L.alg 0 k).toSubalgebra.toSubmodule.map (LinearMap.mulLeft ℂ p))
    using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hp0 : p = 0
    · subst hp0
      rw [hf0]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [corner_zero_left, finrank_bot, zero_mul]
    obtain ⟨q₀, hq₀, hpq₀⟩ := L.exists_isMinimalProjection_mul_eq (L.alg 0 k) hp hpp hp0
    obtain ⟨hq₀B, hq₀q, hq₀0, -⟩ := id hq₀
    have hq₀p : q₀ * p = q₀ := by
      have := congrArg star hpq₀
      rwa [star_mul, hq₀q.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] at this
    have hp'B : p - q₀ ∈ L.alg 0 k := sub_mem hp hq₀B
    have hp' : IsStarProjection (p - q₀) := hq₀q.sub_of_mul_eq_left hpp hq₀p
    have h₁₂ : (p - q₀) * q₀ = 0 := by rw [sub_mul, hpq₀, hq₀q.isIdempotentElem.eq, sub_self]
    have h₂₁ : q₀ * (p - q₀) = 0 := by rw [mul_sub, hq₀p, hq₀q.isIdempotentElem.eq, sub_self]
    have hpp' : p * (p - q₀) = p - q₀ := by rw [mul_sub, hpp.isIdempotentElem.eq, hpq₀]
    have hp'p : (p - q₀) * p = p - q₀ := by rw [sub_mul, hpp.isIdempotentElem.eq, hq₀p]
    have hne' : p - q₀ ≠ p := fun h => hq₀0 (by simpa using h)
    have ih' := ih _ (hn ▸ finrank_map_mulLeft_lt (L.alg 0 k) hp'B hp'.isIdempotentElem hpp' hp'p
      hne') hp'B hp' rfl
    obtain ⟨j₀, hj₀, he⟩ := hall q₀ hq₀
    have hone : ∀ j ∈ s, finrank ℂ (L.corner k q₀ (q j)) = if j = j₀ then 1 else 0 := by
      intro j hj
      split_ifs with hjj
      · rw [hjj]
        exact L.finrank_corner_of_projectionEquiv k hq₀ (hq j₀ hj₀).2.1 he
      · rw [L.corner_eq_bot_of_not_projectionEquiv k hq₀ (hq j hj) fun h => hjj (hne j hj j₀ hj₀
          (h.symm.trans (hq j hj).2.1.isIdempotentElem (hq j₀ hj₀).2.1.isIdempotentElem he)),
          finrank_bot]
    have hterm : ∀ j ∈ s, finrank ℂ (L.corner k p (q j)) * f (q j) =
        finrank ℂ (L.corner k (p - q₀) (q j)) * f (q j) + if j = j₀ then f (q j) else 0 := by
      intro j hj
      have h := L.finrank_corner_add k (q j) hp'B hq₀B hp'.isIdempotentElem
        hq₀q.isIdempotentElem h₁₂ h₂₁
      rw [sub_add_cancel] at h
      rw [h, hone j hj, add_mul, ite_mul, one_mul, zero_mul]
    have hf := hadd _ _ hp'B hq₀B hp' hq₀q h₁₂ h₂₁
    rw [sub_add_cancel] at hf
    rw [hf, ih', hequiv _ _ hq₀q (hq j₀ hj₀).2.1 he, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, Finset.sum_ite_eq' s j₀, if_pos hj₀]

open Classical in
/-- The multiplicity of a vertex in a projection of the level `k`, modulo two; zero off the
level. -/
noncomputable def classMod (k : ℕ) (x : 𝔄) (w : L.PrincipalVertex) : ZMod 2 :=
  if w ∈ L.levelVertices k then (finrank ℂ (L.corner k x (L.repAt k w)) : ZMod 2) else 0

/-- The adjacency operator of the principal graph, modulo two. -/
noncomputable def adjMod (f : L.PrincipalVertex → ZMod 2) (w : L.PrincipalVertex) : ZMod 2 :=
  ∑ u ∈ L.levelVertices (w.1 + 1), f u * (L.wgraph.adj u w : ZMod 2)

/-- The vectors `S j (A) f` of a vector `f`, modulo two. -/
noncomputable def chebMod (f : L.PrincipalVertex → ZMod 2) : ℕ → L.PrincipalVertex → ZMod 2
  | 0 => f
  | 1 => adjMod L f
  | j + 2 => adjMod L (chebMod f (j + 1)) + chebMod f j

/-- `adjMod` is additive. -/
theorem adjMod_add (f g : L.PrincipalVertex → ZMod 2) :
    adjMod L (f + g) = adjMod L f + adjMod L g := by
  funext w
  simp [adjMod, add_mul, Finset.sum_add_distrib]

/-- Powers of `adjMod` are additive. -/
theorem iterate_adjMod_add (k : ℕ) (f g : L.PrincipalVertex → ZMod 2) :
    (adjMod L)^[k] (f + g) = (adjMod L)^[k] f + (adjMod L)^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, adjMod_add, ih]

/-- The Chebyshev sequence is additive in its vector. -/
theorem chebMod_add (f g : L.PrincipalVertex → ZMod 2) :
    ∀ j, chebMod L (f + g) j = chebMod L f j + chebMod L g j
  | 0 => rfl
  | 1 => adjMod_add L f g
  | j + 2 => by
    simp only [chebMod, chebMod_add f g (j + 1), chebMod_add f g j, adjMod_add]
    abel

/-- The representative of a vertex on one of its levels is a minimal projection. -/
theorem isMinimalProjection_repAt {k : ℕ} {w : L.PrincipalVertex}
    (hw : w ∈ L.levelVertices k) : IsMinimalProjection (L.alg 0 k) (L.repAt k w) := by
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
  rw [L.repAt_eq ht]
  exact L.isMinimalProjection_levelRep' w ht

/-- Distinct vertices of a level have inequivalent representatives. -/
theorem eq_of_repAt_projectionEquiv {k : ℕ} {v w : L.PrincipalVertex}
    (hv : v ∈ L.levelVertices k) (hw : w ∈ L.levelVertices k)
    (h : ProjectionEquiv (L.alg 0 k) (L.repAt k v) (L.repAt k w)) : v = w := by
  obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hv
  obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hw
  rw [L.repAt_eq ht, L.repAt_eq hs] at h
  exact L.eq_of_levelRep_projectionEquiv ht hs h

/-- The representatives of a level list its classes of minimal projections. -/
theorem exists_repAt_projectionEquiv {k : ℕ} {q : 𝔄} (hq : IsMinimalProjection (L.alg 0 k) q) :
    ∃ v ∈ L.levelVertices k, ProjectionEquiv (L.alg 0 k) q (L.repAt k v) := by
  obtain ⟨v, t, ht, h⟩ := L.exists_levelRep_projectionEquiv hq
  exact ⟨v, L.mem_levelVertices.2 ⟨t, ht⟩, by rwa [L.repAt_eq ht]⟩

/-- A further Jones projection does not change the classes. -/
theorem classMod_mul_e {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    classMod L (k + 2) (x * L.e (k + 1)) = classMod L k x := by
  funext w
  unfold classMod
  by_cases hw : w ∈ L.levelVertices (k + 2)
  · rw [if_pos hw]
    obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
    rcases t with _ | t
    · rw [if_neg fun h => by obtain ⟨s, hs⟩ := L.mem_levelVertices.1 h; omega,
        L.repAt_eq ht]
      obtain ⟨hg, hgI⟩ := L.isMinimalProjection_out w (k := k + 2) (by omega)
      have ha : x * L.e (k + 1) ∈ L.basicIdeal (k + 2) :=
        Submodule.subset_span ⟨x, L.mem_alg_zero_of_le (by omega) hx, 1, one_mem _,
          by rw [mul_one]; rfl⟩
      have h0 : L.corner (k + 2) (x * L.e (k + 1)) (L.levelRep w 0) = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := (L.mem_corner _).1 hy
        change x * L.e (k + 1) * z * w.2.out.1 ∈ _
        rw [L.mul_eq_zero_of_mem_basicIdeal (L.mul_mem_basicIdeal' hz ha) hg hgI]
        exact zero_mem _
      rw [h0, finrank_bot, Nat.cast_zero]
    · have hwk : w.1 + 2 * t = k := by omega
      rw [if_pos (L.mem_levelVertices.2 ⟨t, hwk⟩), L.repAt_eq ht, L.repAt_eq hwk,
        L.levelRep_succ w hwk, finrank_corner_mul_e_mul_e L k hx
          (L.isMinimalProjection_levelRep' w hwk).1]
  · rw [if_neg hw, if_neg fun h => hw ?_]
    obtain ⟨s, hs⟩ := L.mem_levelVertices.1 h
    exact L.mem_levelVertices.2 ⟨s + 1, by omega⟩

/-- The classes on the next level. -/
theorem adjMod_classMod {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) (hxp : IsStarProjection x) :
    adjMod L (classMod L k x) = classMod L (k + 1) x := by
  classical
  funext w
  have hnear : ∀ u : L.PrincipalVertex, (L.wgraph.adj u w : ZMod 2) ≠ 0 →
      w.1 = u.1 + 1 ∨ u.1 = w.1 + 1 := fun u hu => by
    by_contra hc
    rw [not_or] at hc
    exact hu (by rw [show L.wgraph.adj u w = 0 from L.adj_eq_zero_of_fst hc.1 hc.2, Nat.cast_zero])
  have hsum : adjMod L (classMod L k x) w =
      ∑ u ∈ L.levelVertices k, classMod L k x u * (L.wgraph.adj u w : ZMod 2) := by
    rw [adjMod, ← Finset.sum_filter_of_ne (p := fun u => u ∈ L.levelVertices k) fun u _ hu => by
      by_contra hc
      exact hu (by rw [classMod, if_neg hc, zero_mul])]
    refine Finset.sum_subset (fun u hu => (Finset.mem_filter.1 hu).2) fun u hu hu' => ?_
    by_contra hne
    obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hu
    refine hu' (Finset.mem_filter.2 ⟨L.mem_levelVertices.2 ?_, hu⟩)
    rcases hnear u (right_ne_zero_of_mul hne) with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  rw [hsum]
  by_cases hw : w ∈ L.levelVertices (k + 1)
  · obtain ⟨s, hs⟩ := L.mem_levelVertices.1 hw
    have h : finrank ℂ (L.corner (k + 1) x (L.repAt (k + 1) w)) =
        ∑ u ∈ L.levelVertices k, finrank ℂ (L.corner k x (L.repAt k u)) *
          finrank ℂ (L.corner (k + 1) (L.repAt k u) (L.repAt (k + 1) w)) :=
      finrank_corner_map_eq_sum L L (StarAlgHom.id ℂ 𝔄)
      (fun y hy => L.mem_alg_zero_of_le (Nat.le_succ k) hy) (L.levelVertices k) (L.repAt k)
      (fun _ hu => isMinimalProjection_repAt L hu)
      (fun _ hu _ hv => eq_of_repAt_projectionEquiv L hu hv) hx hxp
      (t := L.repAt (k + 1) w) (isMinimalProjection_repAt L hw).2.1.isSelfAdjoint.star_eq
      (fun r hr _ => exists_repAt_projectionEquiv L hr)
    rw [classMod, if_pos hw, h, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hu
    rw [classMod, if_pos hu, Nat.cast_mul, L.repAt_eq hs, L.repAt_eq ht,
      L.finrank_corner_levelRep ht hs]
    rfl
  · rw [classMod, if_neg hw]
    refine Finset.sum_eq_zero fun u hu => ?_
    by_contra hne
    obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hu
    apply hw
    rcases hnear u (right_ne_zero_of_mul hne) with h | h
    · exact L.mem_levelVertices.2 ⟨t, by omega⟩
    · exact L.mem_levelVertices.2 ⟨t + 1, by omega⟩

/-- The classes on all higher levels. -/
theorem iterate_adjMod_classMod {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) (hxp : IsStarProjection x)
    (j : ℕ) : (adjMod L)^[j] (classMod L k x) = classMod L (k + j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih,
      adjMod_classMod L (L.mem_alg_zero_of_le (by omega) hx) hxp]
    rfl

open Classical in
/-- The classes of the representative of a vertex on its own depth. -/
theorem classMod_out (v : L.PrincipalVertex) :
    classMod L v.1 v.2.out.1 = fun w => if w = v then 1 else 0 := by
  funext w
  have hv : v ∈ L.levelVertices v.1 := L.mem_levelVertices.2 ⟨0, by omega⟩
  have hrep : L.repAt v.1 v = v.2.out.1 := L.repAt_eq (t := 0) (by omega)
  unfold classMod
  by_cases hw : w = v
  · rw [hw, if_pos hv, hrep, L.finrank_corner_of_projectionEquiv v.1 v.2.out.2.1 v.2.out.2.1.2.1
      (ProjectionEquiv.refl _ v.2.out.2.1.1 v.2.out.2.1.2.1), Nat.cast_one, if_pos rfl]
  · rw [if_neg hw]
    split_ifs with hwl
    · rw [L.corner_eq_bot_of_not_projectionEquiv v.1 v.2.out.2.1 (isMinimalProjection_repAt L hwl)
        fun h => hw (eq_of_repAt_projectionEquiv L hv hwl (hrep ▸ h)).symm, finrank_bot,
        Nat.cast_zero]
    · rfl

/-- The only minimal projection of `A 0 0` is the unit. -/
theorem eq_one_of_isMinimalProjection {q : 𝔄} (hq : IsMinimalProjection (L.alg 0 0) q) :
    q = 1 := by
  obtain ⟨hqA, hqp, hq0, -⟩ := id hq
  rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hqA
  obtain ⟨c, rfl⟩ := hqA
  have h := hqp.isIdempotentElem.eq
  rw [← map_mul] at h
  have : Nontrivial 𝔄 := ⟨⟨_, 0, hq0⟩⟩
  have hc : c ≠ 0 := fun hc => hq0 (by rw [hc, map_zero])
  rw [mul_right_cancel₀ hc (((algebraMap ℂ 𝔄).injective h).trans (one_mul c).symm), map_one]

variable {L}

/-- Multiplication of `shift^a x` by a projection of `A 0 (2 a)` preserves the product and the
adjoint. -/
theorem mul_shiftPow_mul (hst : L.IsStandard) {a k : ℕ} {y : 𝔄} (hy : y ∈ L.alg 0 (2 * a))
    (hyp : IsStarProjection y) {x x' : 𝔄} (hx : x ∈ L.alg 0 k) :
    y * L.shiftPow a x * (y * L.shiftPow a x') = y * L.shiftPow a (x * x') ∧
      star (y * L.shiftPow a x) = y * L.shiftPow a (star x) := by
  have hcomm : ∀ z ∈ L.alg 0 k, y * L.shiftPow a z = L.shiftPow a z * y := fun z hz => by
    refine hst 0 (2 * a) (2 * a) (k + 2 * a) le_rfl (Nat.zero_le _) (by omega) y hy _ ?_
    rw [shiftPow_apply]
    simpa using (iterate_shift_mem_iff (L := L) a (i := 0) (j := k) (x := z)).2 hz
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_assoc y (L.shiftPow a x), ← mul_assoc (L.shiftPow a x) y, ← hcomm x hx,
      mul_assoc y (L.shiftPow a x), ← mul_assoc y, hyp.isIdempotentElem.eq]
  · rw [star_mul, hyp.isSelfAdjoint.star_eq, ← map_star, ← hcomm _ (star_mem hx)]

/-- The shifted product of a projection is a projection of the higher level. -/
theorem isStarProjection_mul_shiftPow (hst : L.IsStandard) {a k : ℕ} {y : 𝔄}
    (hy : y ∈ L.alg 0 (2 * a)) (hyp : IsStarProjection y) {x : 𝔄} (hx : x ∈ L.alg 0 k)
    (hxp : IsStarProjection x) : IsStarProjection (y * L.shiftPow a x) := by
  obtain ⟨h1, h2⟩ := mul_shiftPow_mul hst hy hyp hx (x' := x)
  exact ⟨by rw [IsIdempotentElem, h1, hxp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, h2, hxp.isSelfAdjoint.star_eq]⟩

/-- The shifted product lies in the higher level. -/
theorem mul_shiftPow_mem {a k : ℕ} {y : 𝔄} (hy : y ∈ L.alg 0 (2 * a)) {x : 𝔄}
    (hx : x ∈ L.alg 0 k) : y * L.shiftPow a x ∈ L.alg 0 (2 * a + k) := by
  refine mul_mem (L.mem_alg_zero_of_le (by omega) hy) ?_
  rw [shiftPow_apply]
  exact L.alg_mono (0 + 2 * a) (k + 2 * a) 0 (2 * a + k) (Nat.zero_le _) (by omega)
    ((iterate_shift_mem_iff (L := L) a).2 hx)

/-- The multiplicities of a shifted product are linear in the multiplicities of the factor. -/
theorem finrank_corner_mul_shiftPow_eq_sum (hst : L.IsStandard) {a k : ℕ} {y : 𝔄}
    (hy : y ∈ L.alg 0 (2 * a)) (hyp : IsStarProjection y) {x : 𝔄} (hx : x ∈ L.alg 0 k)
    (hxp : IsStarProjection x) {t : 𝔄} (ht : star t = t) :
    finrank ℂ (L.corner (2 * a + k) (y * L.shiftPow a x) t) = ∑ u ∈ L.levelVertices k,
      finrank ℂ (L.corner k x (L.repAt k u)) *
        finrank ℂ (L.corner (2 * a + k) (y * L.shiftPow a (L.repAt k u)) t) :=
  eq_sum_finrank_corner_mul L k (L.levelVertices k) (L.repAt k)
    (fun _ hu => isMinimalProjection_repAt L hu)
    (fun _ hu _ hv => eq_of_repAt_projectionEquiv L hu hv)
    (fun r hr => exists_repAt_projectionEquiv L hr)
    (fun p => finrank ℂ (L.corner (2 * a + k) (y * L.shiftPow a p) t))
    (by
      rw [map_zero, mul_zero, corner_zero_left, finrank_bot]) (fun p p' hp hp' hpp hpp' h₁ h₂ => by
      have := L.finrank_corner_add (2 * a + k) t (mul_shiftPow_mem hy hp)
        (mul_shiftPow_mem hy hp') (isStarProjection_mul_shiftPow hst hy hyp hp hpp).isIdempotentElem
        (isStarProjection_mul_shiftPow hst hy hyp hp' hpp').isIdempotentElem
        (by rw [(mul_shiftPow_mul hst hy hyp hp).1, h₁, map_zero, mul_zero])
        (by rw [(mul_shiftPow_mul hst hy hyp hp').1, h₂, map_zero, mul_zero])
      rwa [← mul_add, ← map_add] at this)
    (fun p p' hpp hpp' he => by
      obtain ⟨v, hv, h1, h2⟩ := he
      obtain ⟨m1, s1⟩ := mul_shiftPow_mul hst hy hyp hv (x' := star v)
      obtain ⟨m2, -⟩ := mul_shiftPow_mul hst hy hyp (star_mem hv) (x' := v)
      have e : ProjectionEquiv (L.alg 0 (2 * a + k)) (y * L.shiftPow a p)
          (y * L.shiftPow a p') :=
        ⟨y * L.shiftPow a v, mul_shiftPow_mem hy hv, by rw [s1, m2, h1], by rw [s1, m1, h2]⟩
      have hp : p ∈ L.alg 0 k := h1 ▸ mul_mem (star_mem hv) hv
      have hp' : p' ∈ L.alg 0 k := h2 ▸ mul_mem hv (star_mem hv)
      exact finrank_corner_eq_of_projectionEquiv_left L _
        (isStarProjection_mul_shiftPow hst hy hyp hp hpp)
        (isStarProjection_mul_shiftPow hst hy hyp hp' hpp') ht e)
    hx hxp

/-- The classes of a shifted product are linear in the classes of the factor. -/
theorem classMod_mul_shiftPow (hst : L.IsStandard) {a k : ℕ} {y : 𝔄}
    (hy : y ∈ L.alg 0 (2 * a)) (hyp : IsStarProjection y) {x : 𝔄} (hx : x ∈ L.alg 0 k)
    (hxp : IsStarProjection x) (w : L.PrincipalVertex) :
    classMod L (2 * a + k) (y * L.shiftPow a x) w = ∑ u ∈ L.levelVertices k,
      classMod L k x u * classMod L (2 * a + k) (y * L.shiftPow a (L.repAt k u)) w := by
  classical
  by_cases hw : w ∈ L.levelVertices (2 * a + k)
  swap
  · simp [classMod, hw]
  rw [classMod, if_pos hw, finrank_corner_mul_shiftPow_eq_sum hst hy hyp hx hxp
    (isMinimalProjection_repAt L hw).2.1.isSelfAdjoint.star_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [classMod, if_pos hu, classMod, if_pos hw, Nat.cast_mul]

/-- Jones projections raise a projection and its shifted product alike. -/
theorem exists_raise {a k : ℕ} {y : 𝔄} (hy : y ∈ L.alg 0 (2 * a))
    {x : 𝔄} (hx : x ∈ L.alg 0 k) (hxp : IsStarProjection x) (s : ℕ) :
    ∃ z ∈ L.alg 0 (k + 2 * s), IsStarProjection z ∧ classMod L (k + 2 * s) z = classMod L k x ∧
      classMod L (2 * a + (k + 2 * s)) (y * L.shiftPow a z) =
        classMod L (2 * a + k) (y * L.shiftPow a x) := by
  induction s with
  | zero => exact ⟨x, hx, hxp, rfl, rfl⟩
  | succ s ih =>
    obtain ⟨z, hz, hzp, h1, h2⟩ := ih
    refine ⟨z * L.e (k + 2 * s + 1), mul_mem (L.mem_alg_zero_of_le (by omega) hz)
      (L.e_succ_mem_alg_zero (k + 2 * s)), L.isStarProjection_mul_e _ hz hzp, ?_, ?_⟩
    · rw [← h1]
      exact classMod_mul_e L hz
    · rw [← h2, map_mul, shiftPow_apply a (L.e _), iterate_shift_e a (by omega), ← mul_assoc,
        show k + 2 * s + 1 + 2 * a = 2 * a + (k + 2 * s) + 1 by omega]
      exact classMod_mul_e L (mul_shiftPow_mem hy hz)

open Classical in
/-- **Left multiplication by an even vertex.** Up to level `2 p`, one matrix modulo two carries
the even Chebyshev vectors of the base vertex to those of the vertex `v`. -/
theorem exists_matrix_chebMod (hst : L.IsStandard) {v : L.PrincipalVertex} {a : ℕ}
    (hv : v.1 = 2 * a) (p : ℕ) :
    ∃ M : L.PrincipalVertex → L.PrincipalVertex → ZMod 2, ∀ j k, Even (j + k) → j + k ≤ 2 * p →
      ∀ w, ((adjMod L)^[k] (chebMod L (fun x => if x = v then 1 else 0) j)) w =
        ∑ u ∈ L.levelVertices (2 * p),
          ((adjMod L)^[k] (chebMod L (fun x => if x = L.wgraph.base then 1 else 0) j)) u *
            M u w := by
  refine ⟨fun u w => classMod L (2 * a + 2 * p) (v.2.out.1 * L.shiftPow a (L.repAt (2 * p) u)) w,
    ?_⟩
  have hbase : ∀ k, Even k → k ≤ 2 * p → ∀ w,
      ((adjMod L)^[k] (fun x => if x = v then 1 else 0)) w =
        ∑ u ∈ L.levelVertices (2 * p),
          ((adjMod L)^[k] (fun x => if x = L.wgraph.base then 1 else 0)) u *
            classMod L (2 * a + 2 * p) (v.2.out.1 * L.shiftPow a (L.repAt (2 * p) u)) w := by
    intro k hk hkp w
    obtain ⟨hyA, hyp, -, -⟩ := (L.isMinimalProjection_out v hv).1
    have hb : L.wgraph.base.2.out.1 = 1 :=
      eq_one_of_isMinimalProjection L L.wgraph.base.2.out.2.1
    have h1 : (fun x => if x = L.wgraph.base then (1 : ZMod 2) else 0) = classMod L 0 1 := by
      rw [← hb]
      exact (classMod_out L L.wgraph.base).symm
    have h2 : (fun x => if x = v then (1 : ZMod 2) else 0) = classMod L (2 * a) v.2.out.1 := by
      rw [← hv]
      exact (classMod_out L v).symm
    have h0 : (1 : 𝔄) ∈ L.alg 0 0 := one_mem _
    simp only [h1, h2, iterate_adjMod_classMod L h0 (IsStarProjection.one 𝔄),
      iterate_adjMod_classMod L hyA hyp, Nat.zero_add]
    obtain ⟨t, ht⟩ := hk
    obtain ⟨z, hz, hzp, e1, e2⟩ := exists_raise hyA
      (L.mem_alg_zero_of_le (Nat.zero_le k) h0) (IsStarProjection.one 𝔄) (p - t)
    rw [map_one, mul_one] at e2
    rw [show k + 2 * (p - t) = 2 * p by omega] at hz e1 e2
    rw [← e1, ← e2]
    exact classMod_mul_shiftPow hst hyA hyp hz hzp w
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro k hk hkp
    simpa [chebMod] using hbase k (by simpa using hk) (by omega)
  | one =>
    intro k hk hkp w
    simp only [chebMod, ← Function.iterate_succ_apply]
    exact hbase (k + 1) (by rwa [Nat.add_comm]) (by omega) w
  | more j ih0 ih1 =>
    intro k hk hkp w
    have hk' : Even (j + k) := by
      rw [show j + 2 + k = j + k + 2 by omega] at hk
      simpa [Nat.even_add] using hk
    simp only [chebMod, iterate_adjMod_add, ← Function.iterate_succ_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    rw [ih1 (k + 1) (by rwa [show j + 1 + (k + 1) = j + 2 + k by omega]) (by omega) w,
      ih0 k hk' (by omega) w]

open Classical in
/-- **Parity transfer.** If a sum of even Chebyshev vectors vanishes modulo two at the base
vertex, so does it at every even vertex. -/
theorem sum_chebMod_eq_zero (hst : L.IsStandard) {v : L.PrincipalVertex} (hv : Even v.1)
    (S : Finset ℕ) (hS : ∀ j ∈ S, Even j)
    (h : ∀ w, ∑ j ∈ S, chebMod L (fun x => if x = L.wgraph.base then 1 else 0) j w = 0)
    (w : L.PrincipalVertex) :
    ∑ j ∈ S, chebMod L (fun x => if x = v then 1 else 0) j w = 0 := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨M, hM⟩ := exists_matrix_chebMod hst (v := v) (a := a) (by omega) (S.sup id)
  have hj : ∀ j ∈ S, chebMod L (fun x => if x = v then 1 else 0) j w =
      ∑ u ∈ L.levelVertices (2 * S.sup id),
        chebMod L (fun x => if x = L.wgraph.base then 1 else 0) j u * M u w := fun j hj =>
    hM j 0 (by simpa using hS j hj)
      (by have := Finset.le_sup (f := id) hj; simp only [id] at this ⊢; omega) w
  rw [Finset.sum_congr rfl hj, Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.sum_mul, h u, zero_mul]

end FarTopology.Subf
