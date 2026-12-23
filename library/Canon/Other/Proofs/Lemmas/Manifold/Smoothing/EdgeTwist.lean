import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgePlace
import Mathlib.Topology.LocallyFinite

/-!
# Twisting along all edges at once

A family of homeomorphisms of the plane, one for each edge of the grid and each level, that are
the identity outside compact subsets of the annulus `1/2 < |z| < 3/2` and at the levels up to some
`ε > 0`, gives a motion of the part of space where the round level is less than one: on the collar
of each edge it moves the direction by the homeomorphism of its level, elsewhere it is the
identity. The collars of different edges stay a definite distance apart, so the motion is
continuous.

## Main results

* `Canon.Smoothing.exists_edgeTwist`: the motion exists.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {e : (Fin 2 → ℤ) → E3 → N}
  (W : ∀ k, CellWall (e k))

/-- The point of given collar coordinates on an edge. -/
private def edgePoint (i : (Fin 2 → ℤ) × Fin 2) (p : ℂ × ℝ) : E3 :=
  edgePlace i.1 i.2 (collarPoint (W i.1).width (W (i.1 + Pi.single i.2 1)).width p)

open Classical in
/-- The motion by given maps of the plane in the collar of every edge. -/
private def twist (T : (Fin 2 → ℤ) × Fin 2 → ℝ → ℂ → ℂ) (x : E3) : E3 :=
  if h : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x then
    edgePoint W h.choose (T h.choose h.choose_spec.choose.2 h.choose_spec.choose.1,
      h.choose_spec.choose.2)
  else x

private theorem width_bounds (k : Fin 2 → ℤ) :
    0 < (W k).width ∧ (W k).width ≤ 1 / 2 :=
  ⟨(W k).width_pos, by linarith [(W k).width_le]⟩

private theorem edgePoint_spec {i : (Fin 2 → ℤ) × Fin 2} {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    roundLevel gridCentre W (edgePoint W i p) = p.2 ∧ edgePoint W i p ∈ gridDomain gridCentre W ∧
      ∃ y : E3, edgePlace i.1 i.2 y = edgePoint W i p ∧ y 1 ∈ Ioo (3 / 4 : ℝ) (17 / 4) ∧
        |y 0| < 5 ∧ |y 2| < 1 / 8 := by
  obtain ⟨ha, ha'⟩ := width_bounds W i.1
  obtain ⟨hb, hb'⟩ := width_bounds W (i.1 + Pi.single i.2 1)
  obtain ⟨hy, hlev, hrad, -⟩ := collarPoint_spec ha ha' hb hb' hp
  refine ⟨(roundLevel_edgePlace W _ _ hy.1.1 hy.1.2.1 hy.1.2.2.1).trans hlev,
    (edgePlace_mem_of_mem_edgeBand W _ _ hy).1, _, rfl, ?_⟩
  have key := mt (edgeLevel_le_neg_one ha ha' hb hb' hy.1.2.2.1) hy.1.2.2.2.not_ge
  simp only [not_or, mem_Icc, not_and, not_le] at key
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨⟨?_, ?_⟩, k3, ?_⟩
  · exact lt_of_not_ge fun h => (k1 (by linarith [hy.1.1])).not_ge h
  · exact lt_of_not_ge fun h => (k2 h).not_ge (by linarith [hy.1.2.1])
  · rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2]

/-- The collars of two different edges are a quarter or more apart. -/
private theorem eq_of_dist_edgePoint_lt {i i' : (Fin 2 → ℤ) × Fin 2} {p p' : ℂ × ℝ}
    (hp : p ∈ collarDomain) (hp' : p' ∈ collarDomain)
    (h : dist (edgePoint W i p) (edgePoint W i' p') < 1 / 4) : i = i' := by
  obtain ⟨-, -, y, hy, ⟨s1, s2⟩, -, t⟩ := edgePoint_spec W (i := i) hp
  obtain ⟨-, -, y', hy', ⟨s1', s2'⟩, -, t'⟩ := edgePoint_spec W (i := i') hp'
  obtain ⟨t1, t2⟩ := abs_lt.1 t
  obtain ⟨t1', t2'⟩ := abs_lt.1 t'
  obtain ⟨k, j⟩ := i
  obtain ⟨k', j'⟩ := i'
  rw [dist_eq_norm, ← hy, ← hy'] at h
  have hco : ∀ l, |Cone.planeProj (edgePlace k j y) l - Cone.planeProj (edgePlace k' j' y') l| <
      1 / 4 := fun l => by
    refine lt_of_le_of_lt ?_ h
    rw [← PiLp.sub_apply, ← map_sub]
    fin_cases l
    · simpa [Cone.planeProj_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (edgePlace k j y - edgePlace k' j' y') 1
    · simpa [Cone.planeProj_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (edgePlace k j y - edgePlace k' j' y') 2
  obtain ⟨h1, h2⟩ := planeProj_edgePlace k j y
  obtain ⟨h1', h2'⟩ := planeProj_edgePlace k' j' y'
  obtain ⟨u1, u2⟩ := abs_lt.1 (hco j)
  obtain ⟨v1, v2⟩ := abs_lt.1 (hco j.rev)
  simp only [gridCentre_apply] at h1 h2 h1' h2'
  have hint : ∀ {m n : ℤ}, |5 * (m : ℝ) - 5 * n| < 5 → m = n := fun {m n} hmn => by
    by_contra hne
    have : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at hmn
    linarith
  by_cases hj : j = j'
  · subst hj
    refine Prod.ext (funext fun l => ?_) rfl
    rcases eq_or_eq_rev l j with r | r <;>
      rw [r] <;> refine hint (abs_lt.2 ⟨?_, ?_⟩) <;> linarith
  · obtain rfl : j' = j.rev := (eq_or_eq_rev j' j).resolve_left (Ne.symm hj)
    simp only [Fin.rev_rev] at h2'
    exfalso
    rcases lt_trichotomy (k j) (k' j) with hk | hk | hk
    · have : (k j : ℝ) + 1 ≤ k' j := by exact_mod_cast hk
      linarith
    · rw [hk] at h1
      linarith
    · have : (k' j : ℝ) + 1 ≤ k j := by exact_mod_cast hk
      linarith

variable {T : (Fin 2 → ℤ) × Fin 2 → ℝ → ℂ → ℂ}

private theorem twist_edgePoint {i : (Fin 2 → ℤ) × Fin 2} {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    twist W T (edgePoint W i p) = edgePoint W i (T i p.2 p.1, p.2) := by
  classical
  have h : ∃ i', ∃ q ∈ collarDomain, edgePoint W i' q = edgePoint W i p := ⟨i, p, hp, rfl⟩
  obtain ⟨hq, he⟩ := h.choose_spec.choose_spec
  have key : ∀ i' q, q ∈ collarDomain → edgePoint W i' q = edgePoint W i p → i' = i ∧ q = p := by
    intro i' q hq' he'
    obtain rfl : i' = i := eq_of_dist_edgePoint_lt W hq' hp (by rw [he', dist_self]; norm_num)
    exact ⟨rfl, injOn_collarPoint (width_bounds W i'.1).1 (width_bounds W i'.1).2
      (width_bounds W (i'.1 + Pi.single i'.2 1)).1 (width_bounds W (i'.1 + Pi.single i'.2 1)).2
      hq' hp (edgePlace_injective i'.1 i'.2 he')⟩
  obtain ⟨hi, hp'⟩ := key _ _ hq he
  rw [twist, dif_pos h, hp', hi]

private theorem twist_of_not {x : E3} (h : ¬∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x) :
    twist W T x = x :=
  dif_neg h

/-- Homeomorphisms of the plane that move only compact parts of the annulus, at levels above a
positive one, give a motion along the edges of the part of space with round level less than
one. -/
theorem exists_edgeTwist {T : (Fin 2 → ℤ) → Fin 2 → ℝ → ℂ ≃ₜ ℂ}
    {K : (Fin 2 → ℤ) → Fin 2 → Set ℂ}
    (hT : ∀ k j, Continuous fun p : ℝ × ℂ => T k j p.1 p.2) (hK : ∀ k j, IsCompact (K k j))
    (hKA : ∀ k j, ∀ z ∈ K k j, 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2)
    (hfix : ∀ k j r, ∀ z ∉ K k j, T k j r z = z) {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ k j, ∀ r ≤ ε, ∀ z, T k j r z = z) :
    ∃ τ : E3 → E3,
      let S := gridDomain gridCentre W ∩ {x | roundLevel gridCentre W x < 1}
      ContinuousOn τ S ∧ InjOn τ S ∧ MapsTo τ S S ∧
      (∀ x ∈ S, roundLevel gridCentre W (τ x) = roundLevel gridCentre W x) ∧
      (∀ x, roundLevel gridCentre W x ≤ ε → τ x = x) ∧
      (∀ k j, ∀ p ∈ collarDomain,
        τ (edgePlace k j (collarPoint (W k).width (W (k + Pi.single j 1)).width p)) =
          edgePlace k j (collarPoint (W k).width (W (k + Pi.single j 1)).width
            (T k j p.2 p.1, p.2))) ∧
      ∀ x, ‖τ x - x‖ ≤ 20 := by
  set F : (Fin 2 → ℤ) × Fin 2 → ℝ → ℂ → ℂ := fun i r z => T i.1 i.2 r z with hF
  set G : (Fin 2 → ℤ) × Fin 2 → ℝ → ℂ → ℂ := fun i r z => (T i.1 i.2 r).symm z with hG
  -- the maps preserve the annulus
  have hmaps : ∀ (k : Fin 2 → ℤ) (j : Fin 2) {p : ℂ × ℝ}, p ∈ collarDomain →
      (T k j p.2 p.1, p.2) ∈ collarDomain := fun k j p hp => by
    refine ⟨?_, hp.2⟩
    by_cases h : T k j p.2 p.1 ∈ K k j
    · exact hKA k j _ h
    · have := (T k j p.2).injective (hfix k j p.2 _ h)
      show T k j p.2 p.1 ∈ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2}
      rw [this]
      exact hp.1
  refine ⟨twist W F, ?_, ?_, ?_, ?_, ?_, fun k j p hp => twist_edgePoint W (i := (k, j)) hp, ?_⟩
  · -- continuity
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      obtain ⟨ha, ha'⟩ := width_bounds W i.1
      obtain ⟨hb, hb'⟩ := width_bounds W (i.1 + Pi.single i.2 1)
      set a := (W i.1).width
      set b := (W (i.1 + Pi.single i.2 1)).width
      set q : E3 → ℂ × ℝ := fun y =>
        (planeOfComplex.symm (Cone.planeProj (edgeCoord a b y)), edgeLevel a b y) with hq
      have hqc : ContinuousOn q (edgeBand a b) :=
        (planeOfComplex.symm.continuous.comp_continuousOn
          (Cone.planeProj.continuous.comp_continuousOn
          (contDiffOn_edgeCoord ha ha' hb hb').continuousOn)).prodMk
          (contDiff_edgeLevel ha ha' hb hb').continuous.continuousOn
      have hqinv : ∀ y ∈ edgeBand a b, collarPoint a b (q y) = y := fun y hy => by
        show edgeCollar a b (Cone.join (edgeLevel a b y,
          planeOfComplex (planeOfComplex.symm (Cone.planeProj (edgeCoord a b y))))) = y
        rw [LinearIsometryEquiv.apply_symm_apply, ← edgeCoord_zero (a := a) (b := b) y,
          Cone.join_planeProj, edgeCollar_edgeCoord ha ha' hb hb' hy]
      obtain ⟨hy, hlev, -, hcoord⟩ := collarPoint_spec ha ha' hb hb' hp
      have hqp : q (collarPoint a b p) = p := by
        show (_, _) = p
        rw [hcoord, hlev, Cone.planeProj_join, LinearIsometryEquiv.symm_apply_apply]
      have hO : IsOpen (edgeBand a b ∩ q ⁻¹' collarDomain) :=
        hqc.isOpen_inter_preimage (isOpen_edgeBand ha ha' hb hb') isOpen_collarDomain
      set Φ := (edgePlaceDiffeomorph i.1 i.2).toHomeomorph
      have hmem : collarPoint a b p ∈ edgeBand a b ∩ q ⁻¹' collarDomain :=
        ⟨hy, by rw [mem_preimage, hqp]; exact hp⟩
      show ContinuousAt _ (Φ (collarPoint a b p))
      rw [← Φ.comp_continuousAt_iff']
      refine ContinuousAt.congr (f := fun y => edgePlace i.1 i.2
        (collarPoint a b (T i.1 i.2 (q y).2 (q y).1, (q y).2))) ?_
        (eventually_of_mem (hO.mem_nhds hmem) fun y hy' => ?_)
      · have h1 : ContinuousAt q (collarPoint a b p) :=
          hqc.continuousAt ((isOpen_edgeBand ha ha' hb hb').mem_nhds hy)
        have h2 : ContinuousAt (fun y => (T i.1 i.2 (q y).2 (q y).1, (q y).2))
            (collarPoint a b p) :=
          ((hT i.1 i.2).continuousAt.comp (h1.snd.prodMk h1.fst)).prodMk h1.snd
        have h3 : ContinuousAt (collarPoint a b) (T i.1 i.2 p.2 p.1, p.2) :=
          (continuousOn_collarPoint ha ha' hb hb').continuousAt
            (isOpen_collarDomain.mem_nhds (hmaps i.1 i.2 hp))
        exact Φ.continuous.continuousAt.comp (h3.comp_of_eq h2 (by rw [hqp]))
      · have := twist_edgePoint W (T := F) (i := i) hy'.2
        show _ = twist W F (edgePlace i.1 i.2 y)
        conv_rhs => rw [← hqinv y hy'.1]
        exact this.symm
    · -- away from the collars the motion is the identity nearby
      set r := (roundLevel gridCentre W x + 1) / 2 with hr
      have hr1 : r < 1 := by linarith [show roundLevel gridCentre W x < 1 from hx.2]
      set C : (Fin 2 → ℤ) × Fin 2 → Set E3 := fun i =>
        edgePoint W i '' (K i.1 i.2 ×ˢ Icc ε r)
      have hsub : ∀ i : (Fin 2 → ℤ) × Fin 2, K i.1 i.2 ×ˢ Icc ε r ⊆ collarDomain :=
        fun i p hp => ⟨hKA _ _ _ hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hclosed : IsClosed (⋃ i, C i) := by
        refine LocallyFinite.isClosed_iUnion (fun z => ⟨_, ball_mem_nhds z (ε := 1 / 8)
          (by norm_num), Set.Subsingleton.finite fun i hi i' hi' => ?_⟩) fun i => ?_
        · obtain ⟨_, ⟨p, hp, rfl⟩, hd⟩ := hi
          obtain ⟨_, ⟨p', hp', rfl⟩, hd'⟩ := hi'
          refine eq_of_dist_edgePoint_lt W (hsub i hp) (hsub i' hp') ?_
          linarith [dist_triangle_right (edgePoint W i p) (edgePoint W i' p') z,
            mem_ball.1 hd, mem_ball.1 hd']
        · refine (((hK i.1 i.2).prod isCompact_Icc).image_of_continuousOn ?_).isClosed
          exact (edgePlaceDiffeomorph i.1 i.2).continuous.comp_continuousOn
            ((continuousOn_collarPoint (width_bounds W _).1 (width_bounds W _).2
              (width_bounds W _).1 (width_bounds W _).2).mono (hsub i))
      refine continuousAt_id.congr_of_eventuallyEq ?_
      have hxC : x ∉ ⋃ i, C i := fun hxC => by
        obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hxC
        exact h ⟨i, p, hsub i hp, he⟩
      filter_upwards [hclosed.isOpen_compl.mem_nhds hxC,
        (isOpen_lt (contDiff_roundLevel gridCentre_pairwise W).continuous continuous_const).mem_nhds
          (show roundLevel gridCentre W x < r by linarith [show roundLevel gridCentre W x < 1
            from hx.2])] with y hyC hyr
      by_cases hy : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = y
      · obtain ⟨i, p, hp, rfl⟩ := hy
        rw [twist_edgePoint W hp, id]
        have : T i.1 i.2 p.2 p.1 = p.1 := by
          by_cases hz : p.1 ∈ K i.1 i.2
          · refine hlow _ _ _ (le_of_not_gt fun hgt => hyC (mem_iUnion.2 ⟨i, p, ⟨hz, hgt.le, ?_⟩,
              rfl⟩)) _
            exact ((edgePoint_spec W hp).1.symm.trans_lt hyr).le
          · exact hfix _ _ _ _ hz
        rw [hF]
        simp only [this]
      · exact twist_of_not W hy
  · -- the inverse is the motion by the inverse maps
    refine LeftInvOn.injOn (f₁' := twist W G) fun x _ => ?_
    by_cases h : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [twist_edgePoint W hp, twist_edgePoint W (hmaps i.1 i.2 hp)]
      simp [hG]
    · rw [twist_of_not W h, twist_of_not W h]
  · intro x hx
    by_cases h : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [twist_edgePoint W hp]
      have h' := edgePoint_spec W (i := i) (hmaps i.1 i.2 hp)
      refine ⟨h'.2.1, ?_⟩
      show roundLevel gridCentre W _ < 1
      rw [h'.1]
      exact hp.2.2
    · rwa [twist_of_not W h]
  · intro x _
    by_cases h : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [twist_edgePoint W hp, (edgePoint_spec W hp).1]
      exact (edgePoint_spec W (i := i) (hmaps i.1 i.2 hp)).1
    · rw [twist_of_not W h]
  · intro x hx
    by_cases h : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [(edgePoint_spec W hp).1] at hx
      rw [twist_edgePoint W hp, hF]
      simp only [hlow i.1 i.2 p.2 hx p.1]
    · exact twist_of_not W h
  · intro x
    by_cases h : ∃ i, ∃ p ∈ collarDomain, edgePoint W i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [twist_edgePoint W hp]
      obtain ⟨-, -, y, hy, ⟨a1, a2⟩, a0, a3⟩ := edgePoint_spec W (i := i) hp
      obtain ⟨-, -, z, hz, ⟨b1, b2⟩, b0, b3⟩ :=
        edgePoint_spec W (i := i) (hmaps i.1 i.2 hp)
      have he : ‖edgePlace i.1 i.2 z - edgePlace i.1 i.2 y‖ = ‖z - y‖ := by
        rw [edgePlace, edgePlace, add_sub_add_right_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
      show ‖edgePoint W i (T i.1 i.2 p.2 p.1, p.2) - edgePoint W i p‖ ≤ 20
      rw [← hy, ← hz, he]
      refine pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero |>.1 ?_
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply]
      obtain ⟨c1, c2⟩ := abs_lt.1 a0
      obtain ⟨c3, c4⟩ := abs_lt.1 b0
      obtain ⟨c5, c6⟩ := abs_lt.1 a3
      obtain ⟨c7, c8⟩ := abs_lt.1 b3
      nlinarith
    · rw [twist_of_not W h, sub_self, norm_zero]
      norm_num

end Canon.Smoothing

end
