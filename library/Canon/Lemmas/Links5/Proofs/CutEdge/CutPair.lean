/-
The two maps that cut an edge.
-/
import Canon.Lemmas.Links5.Proofs.CutEdge.CutMap

/-!
# The maps that cut an edge

The half turn of the box of an edge exchanges its ends.  The map of the first short edge and the
turned map of the second one cut the edge in the sense of `Canon.Clasper.IsEdgeCut`.

## Main definitions and results

* `Links5.CutEdge.cutPair`: the two maps.
* `Links5.CutEdge.isEdgeCut_cutPair`: they cut the edge.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent leafPlace edgeTurn joint slab edgeRegion cutDomain IsEdgeCut)
open Clasper.ModelBridge

variable {d : Bool → Constituent × Bool} {X : ℝ}

/-- The two maps that cut an edge. -/
def cutPair (d : Bool → Constituent × Bool) (X : ℝ) (b : Bool) : V → V :=
  if b then boxFlip true ∘ cutMap (d ∘ not) X ∘ boxFlip true else cutMap d X

/-- The half turn of the box of an edge exchanges the ends of its band. -/
theorem boxFlip_edgeFlat (d : Bool → Constituent × Bool) (q : V) :
    boxFlip true (edgeFlat (d ∘ not) q) =
      edgeFlat d (planeFlip ((d false).2 == (d true).2) q) := by
  have hsw : ((d true).2 == (d false).2) = ((d false).2 == (d true).2) := by
    cases (d true).2 <;> cases (d false).2 <;> rfl
  simp only [edgeFlat_eq, comp_apply, Bool.not_false, Bool.not_true, hsw]
  set b := (d false).2 == (d true).2 with hb
  have key : ∀ r : V, boxFlip true (sideTurn (d true).2 r) =
      sideTurn (d false).2 (boxFlip b r) := fun r => by
    rw [hb]
    cases (d true).2 <;> cases (d false).2 <;> ext i <;> fin_cases i <;>
      simp [boxFlip, sideTurn, twistSign]
  have hp : planeFlip b q 0 = 26 / 5 - q 0 := by simp [planeFlip]
  rcases lt_trichotomy (q 0) (13 / 5) with h | h | h
  · rw [edgeBack, if_pos h.le, edgeBack, if_neg (by rw [hp]; linarith), planeFlip_planeFlip, key]
  · rw [edgeBack, if_pos h.le, edgeBack, if_pos (by rw [hp]; linarith), key,
      halfBack_planeFlip _ (d true).1 b (by rw [h]; norm_num)]
  · rw [edgeBack, if_neg (by linarith), edgeBack, if_pos (by rw [hp]; linarith), key,
      boxFlip_boxFlip]

theorem alongEdge_end : alongEdge (27 / 10) = 3 / 8 := by
  have e : edgeU (-3 / 8) = 5 / 2 := by rw [edgeU_eq_middle (by norm_num)]; norm_num
  rw [alongEdge, if_neg (by norm_num), show (26 / 5 - 27 / 10 : ℝ) = 5 / 2 by norm_num,
    armRun_eq_edgeX (by norm_num), ← e, edgeX_props.2.1]
  ring

/-- The place of the band where the cut is made. -/
theorem bendRun_mem {u : ℝ} (h : 23 / 10 ≤ u) (h' : u < 41 / 5) :
    23 / 10 ≤ bendRun u ∧ bendRun u < 27 / 10 := by
  have h1 := strictMono_bendRun.monotone h
  have h2 := strictMono_bendRun h'
  rw [bendRun_eq_self le_rfl] at h1
  rw [bendRun_eq_line (by norm_num : (12 / 5 : ℝ) ≤ 41 / 5)] at h2
  exact ⟨h1, by linarith⟩

theorem cutDomain_bounds {p : V} (hp : p ∈ cutDomain false slab) :
    -6 ≤ p 0 ∧ |p 1| ≤ 2 ∧ |p 2| ≤ 2 := by
  rcases hp with hp | ⟨r, ⟨h0, h1, h2⟩, rfl⟩
  · obtain ⟨h0, h1, h2⟩ := mem_edgeRegion_iff.1 hp
    exact ⟨(abs_le.1 h0).1, h1, h2⟩
  · rw [leafPlace_false]
    refine ⟨?_, ?_, ?_⟩
    · simp
      linarith [h0.2]
    · simpa using abs_le.2 h2
    · simpa using abs_le.2 h1

theorem sideTurn_mem_edgeRegion (s : Bool) (p : V) :
    sideTurn s p ∈ edgeRegion ↔ p ∈ edgeRegion := by
  cases s <;> simp [mem_edgeRegion_iff, sideTurn, twistSign]

theorem boxFlip_mem_edgeRegion (p : V) : boxFlip true p ∈ edgeRegion ↔ p ∈ edgeRegion := by
  simp [mem_edgeRegion_iff, boxFlip, twistSign, and_comm]

/-- The first map goes into the box of the edge, before its second half. -/
theorem cutMap_bounds (hX : 0 ≤ X) (d : Bool → Constituent × Bool) {p : V}
    (hp : p ∈ cutDomain false slab) :
    cutMap d X p ∈ edgeRegion ∧ cutMap d X p 0 < 3 / 8 := by
  obtain ⟨h0, h1, h2⟩ := cutDomain_bounds hp
  rcases cutMap_cases hX d p with ⟨h, e⟩ | ⟨-, r, h3, h4, -, e⟩
  · have h5 : boxRun (p 0) = p 0 := (boxRun_props _).1 (by
      rw [abs_le]; constructor <;> linarith [settle_props.1])
    rw [e, mem_edgeRegion_iff]
    simp only [boxSqueeze]
    refine ⟨⟨?_, abs_boxSide_le hX h1, abs_boxSide_le hX h2⟩, ?_⟩
    · simp [h5, abs_le]
      constructor <;> linarith
    · simp [h5]
      linarith
  · obtain ⟨h5, h6⟩ := bendRun_mem (u := 26 / 5 - r 0) (by linarith) (by linarith)
    have h7 : (bendMap (planeFlip (!(d false).2) r)) 0 = bendRun (26 / 5 - r 0) := by
      simp [bendMap, planeFlip]
    obtain ⟨b0, b1, b2⟩ := edgeBack_bounds (d false).1 (d true).1 ((d false).2 == (d true).2)
      (q := bendMap (planeFlip (!(d false).2) r)) (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [e, bandMap, comp_apply, edgeFlat_eq, comp_apply, sideTurn_mem_edgeRegion,
        mem_edgeRegion_iff]
      exact ⟨b0.le, b1.le, b2.le⟩
    · rw [e, bandMap_zero, ← alongEdge_end]
      exact strictMono_alongEdge h6

/-- A point of the boxes without the hole lies off the middle of the plane. -/
theorem lt_norm_of_leafMap (hX : 1 ≤ X) {a : Constituent × Bool} {p r : V}
    (hp : p ∈ cutDomain false Constituent.leaf.region) (h : leafMap a r = boxSqueeze X p) :
    (11 / 10) ^ 2 < r 0 ^ 2 + r 1 ^ 2 := by
  by_contra hr
  have h1 : ‖(planeChart r).2‖ ≤ 11 / 10 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [sq] using hr
  have h2 := shortMap_hole a (holeDist_holeMap_lt h1)
  rw [show shortMap a (holeMap r) = boxSqueeze X p from h] at h2
  have h3 : (10 - boxRun (p 0)) ^ 2 + boxSide X (p 0) (p 2) ^ 2 < 1 / 4 := h2
  have hs : 1 ≤ settle X :=
    (settle_eq_self (x := 1) (by norm_num)).symm.trans_le (strictMono_settle.monotone hX)
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq
    (by nlinarith [sq_nonneg (boxSide X (p 0) (p 2))] : (10 - boxRun (p 0)) ^ 2 < (1 / 2) ^ 2)
    (by norm_num))
  have a3 := abs_lt_of_sq_lt_sq
    (by nlinarith [sq_nonneg (10 - boxRun (p 0))] : boxSide X (p 0) (p 2) ^ 2 < (1 / 2) ^ 2)
    (by norm_num)
  have e0 : boxRun (p 0) = p 0 := strictMono_boxRun.injective ((boxRun_props _).1 (by
    rw [abs_of_pos (by linarith)]; linarith [settle_props.1]))
  have e2 : boxSide X (p 0) (p 2) = p 2 :=
    (strictMono_of_exists_hasDerivAt (exists_hasDerivAt_boxSide (zero_le_one.trans hX)
      (p 0))).injective (boxSide_eq_self (zero_le_one.trans hX) (by linarith))
  rw [e0] at h3 a1 a2
  rw [e2] at h3
  rcases hp with hp | ⟨m, ⟨-, hm⟩, rfl⟩
  · linarith [(abs_le.1 (mem_edgeRegion_iff.1 hp).1).2]
  · rw [leafPlace_false] at h3
    have hm' : 1 / 4 ≤ m 0 ^ 2 + m 1 ^ 2 := hm
    simp at h3
    linarith

/-- The images of the two short edges and their leaves are disjoint. -/
theorem cutMap_ne (hX : 1 ≤ X) (d : Bool → Constituent × Bool) {p q : V}
    (hp : p ∈ cutDomain false Constituent.leaf.region)
    (hq : q ∈ cutDomain false Constituent.leaf.region) :
    cutMap d X p ≠ boxFlip true (cutMap (d ∘ not) X q) := by
  intro h
  have hX0 := zero_le_one.trans hX
  have hsub := Canon.Clasper.cutDomain_mono (b := false)
    (Canon.ClasperModels.region_subset_slab (by decide : Constituent.leaf ≠ .node))
  have h0 : cutMap d X p 0 = -cutMap (d ∘ not) X q 0 := by
    rw [h]
    simp [boxFlip]
  have bp := (cutMap_bounds hX0 d (hsub hp)).2
  have bq := (cutMap_bounds hX0 (d ∘ not) (hsub hq)).2
  rcases cutMap_cases hX0 d p with ⟨h1, e1⟩ | ⟨-, r, r1, r2, r3, e1⟩
  · have : boxRun (p 0) < -9 / 8 := boxRun_start ▸ strictMono_boxRun h1
    have e : cutMap d X p 0 = boxRun (p 0) := by rw [e1]; rfl
    linarith
  rcases cutMap_cases hX0 (d ∘ not) q with ⟨h1, e2⟩ | ⟨-, s, s1, s2, s3, e2⟩
  · have : boxRun (q 0) < -9 / 8 := boxRun_start ▸ strictMono_boxRun h1
    have e : cutMap (d ∘ not) X q 0 = boxRun (q 0) := by rw [e2]; rfl
    linarith
  have h1 := lt_norm_of_leafMap hX hp r3
  have h2 := lt_norm_of_leafMap hX hq s3
  rw [e1, e2, bandMap, bandMap, comp_apply, comp_apply, comp_apply, comp_apply,
    boxFlip_edgeFlat] at h
  have h3 := injOn_univ.1 (isPosEmbedding_edgeFlat d).injOn h
  set b := (d false).2 == (d true).2
  set t := !(d false).2
  set t' := !((d ∘ not) false).2
  have g0 := congrArg (fun v : V => v 0) h3
  have g1 := congrArg (fun v : V => v 1) h3
  have g2 := congrArg (fun v : V => v 2) h3
  simp [bendMap, planeFlip] at g0 g1 g2
  have u1 := bendRun_mem (u := 26 / 5 - r 0) (by linarith) (by linarith)
  have u2 := bendRun_mem (u := 26 / 5 - s 0) (by linarith) (by linarith)
  have far : ∀ u, 5 / 2 < bendRun u → 12 / 5 < u := fun u hu => by
    by_contra hn
    have := strictMono_bendRun.monotone (not_lt.1 hn)
    rw [bendRun_eq_line le_rfl] at this
    linarith
  have v1 := far (26 / 5 - r 0) (by linarith)
  have v2 := far (26 / 5 - s 0) (by linarith)
  rw [bendTilt_eq_one (by linarith), bendTilt_eq_one (by linarith)] at g2
  rw [bendRun_eq_line v1.le, bendRun_eq_line v2.le] at g0
  have w1 := abs_bendHeight_lt (h := -(twistSign t * r 2)) v1.le
  have w2 := abs_bendHeight_lt (h := -(twistSign t' * s 2)) v2.le
  generalize bendHeight (26 / 5 - r 0) (-(twistSign t * r 2)) = H₁ at g2 w1
  generalize bendHeight (26 / 5 - s 0) (-(twistSign t' * s 2)) = H₂ at g2 w2
  obtain ⟨a1, a2⟩ := abs_lt.1 w1
  obtain ⟨b1, b2⟩ := abs_lt.1 w2
  have q1 : r 1 ^ 2 = (twistSign t * r 1) ^ 2 := by
    rw [mul_pow, sq (twistSign t), twistSign_mul, one_mul]
  have q2 : s 1 ^ 2 = (twistSign t * r 1) ^ 2 := by
    rw [g1, mul_pow, mul_pow, sq (twistSign b), sq (twistSign t'), twistSign_mul, twistSign_mul,
      one_mul, one_mul]
  have hv : |twistSign t * r 1| ≤ 1 / 10 := by
    rw [abs_le]
    rcases twistSign_eq b with e | e <;> rw [e] at g1 g2 <;> constructor <;> linarith
  have hv2 : (twistSign t * r 1) ^ 2 ≤ (1 / 10) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hv).1])
    (abs_le.1 hv).2
  have far' : ∀ x y : ℝ, x < 1 → (11 / 10) ^ 2 < x ^ 2 + y → y ≤ (1 / 10) ^ 2 → x < -1 := by
    intro x y hx hxy hy
    by_contra hn
    have := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 ⟨not_lt.1 hn, hx.le⟩)
    linarith
  have c1 := far' (r 0) _ (by linarith) h1 (q1.trans_le hv2)
  have c2 := far' (s 0) _ (by linarith) h2 (q2.trans_le hv2)
  linarith

/-! ### The second half -/

theorem isPosEmbedding_boxFlip (b : Bool) : IsPosEmbedding univ (boxFlip b) :=
  ⟨fun _ _ => (contDiff_boxFlip b).contDiffAt, fun p _ => posDerivAt_boxFlip b p,
    injOn_univ.2 (LeftInverse.injective (boxFlip_boxFlip b))⟩

theorem edgeTurn_true (r : V) : edgeTurn true r = boxFlip true (edgeTurn false r) := by
  ext i
  fin_cases i <;> simp [edgeTurn, boxFlip, twistSign]

theorem leafPlace_true (r : V) : leafPlace true r = boxFlip true (leafPlace false r) := by
  ext i
  fin_cases i <;> simp [leafPlace, edgeTurn, boxFlip, twistSign]

theorem boxFlip_mem_cutDomain {S : Set V} {p : V} (hp : p ∈ cutDomain true S) :
    boxFlip true p ∈ cutDomain false S := by
  rcases hp with hp | ⟨r, hr, rfl⟩
  · exact .inl ((boxFlip_mem_edgeRegion p).2 hp)
  · exact .inr ⟨r, hr, by rw [leafPlace_true, boxFlip_boxFlip]⟩

/-- The two maps cut the edge. -/
theorem isEdgeCut_cutPair (hX : 1 ≤ X) (d : Bool → Constituent × Bool) :
    IsEdgeCut (cutPair d X) := by
  have hX0 := zero_le_one.trans hX
  have hfix : ∀ (d : Bool → Constituent × Bool), ∀ p ∈ edgeTurn false '' joint,
      cutMap d X p = p := by
    rintro d _ ⟨r, ⟨h0, -, -⟩, rfl⟩
    have e : edgeTurn false r 0 = -r 0 := rfl
    rcases cutMap_cases hX0 d (edgeTurn false r) with ⟨-, e'⟩ | ⟨h, -⟩
    · rw [e']
      have h1 : boxRun (edgeTurn false r 0) = edgeTurn false r 0 := (boxRun_props _).1 (by
        rw [e, abs_neg, abs_of_nonneg (by linarith [h0.1])]
        linarith [settle_props.1, h0.2])
      ext i
      fin_cases i
      · exact h1
      · exact boxSide_eq_self' (by rw [e]; linarith [h0.1])
      · exact boxSide_eq_self' (by rw [e]; linarith [h0.1])
    · rw [e] at h
      linarith [h0.1]
  have hjoint : ∀ {p : V}, p ∈ edgeTurn true '' joint → 4 ≤ p 0 := by
    rintro _ ⟨r, ⟨h0, -, -⟩, rfl⟩
    exact h0.1
  have hturn : ∀ {p : V} (b : Bool), p ∈ edgeTurn b '' joint →
      boxFlip true p ∈ edgeTurn (!b) '' joint := by
    rintro _ b ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    cases b
    · exact edgeTurn_true r
    · rw [edgeTurn_true, boxFlip_boxFlip]
      rfl
  refine ⟨fun b => ?_, fun b p hp => ?_, fun b p hp => ?_, fun b => disjoint_left.2 ?_,
    disjoint_left.2 ?_⟩
  · cases b
    · exact (isPosEmbedding_cutMap hX0 d).isPositiveEmbeddingOn
    · exact ((isPosEmbedding_boxFlip true).comp ((isPosEmbedding_cutMap hX0 (d ∘ not)).comp
        (isPosEmbedding_boxFlip true) (mapsTo_univ _ _)) (mapsTo_univ _ _)).isPositiveEmbeddingOn
  · cases b
    · exact hfix d p hp
    · show boxFlip true (cutMap (d ∘ not) X (boxFlip true p)) = p
      rw [hfix _ _ (hturn true hp), boxFlip_boxFlip]
  · cases b
    · exact (cutMap_bounds hX0 d hp).1
    · exact (boxFlip_mem_edgeRegion _).2 (cutMap_bounds hX0 _ (boxFlip_mem_cutDomain hp)).1
  · rintro _ ⟨p, hp, rfl⟩ h
    cases b
    · have h1 : 4 ≤ cutMap d X p 0 := hjoint h
      linarith [(cutMap_bounds hX0 d hp).2]
    · have h1 := hjoint (hturn false h)
      have h2 := (cutMap_bounds hX0 (d ∘ not) (boxFlip_mem_cutDomain hp)).2
      rw [cutPair, if_pos rfl, comp_apply, comp_apply, boxFlip_boxFlip] at h1
      linarith
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact cutMap_ne hX d hp (boxFlip_mem_cutDomain hq) h.symm

end Links5.CutEdge
