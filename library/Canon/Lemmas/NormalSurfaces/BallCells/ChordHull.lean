/-
Hulls of subsets of the circle, and the chords that bound them.
-/
import Canon.Lemmas.Topology.BallCuts
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Chord hulls in the disc

A region of a face is modelled by the convex hull, in the round disc, of its part on the rim.
Regions whose parts on the rim are separated by two points have disjoint hulls, a hull splits
along each of its chords, and a hull is a disc bounded by its part on the rim and the chords
across its gaps.

* `NormalSurfaces.ChordHull.side`: the signed side of a chord.
* `NormalSurfaces.ChordHull.exists_side`: the two arcs beside a chord lie on its two sides.
* `NormalSurfaces.ChordHull.disjoint_convexHull`: separated parts of the rim have disjoint hulls.
* `NormalSurfaces.ChordHull.convexHull_eq_union_sides`: the split along a chord.
* `NormalSurfaces.ChordHull.isBallPair_convexHull`: a hull is a disc with the expected rim.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric

/-- The plane of the round model of a face. -/
abbrev NormalSurfaces.E₂ : Type := EuclideanSpace ℝ (Fin 2)

namespace NormalSurfaces.ChordHull

/-- Twice the signed area of the triangle `a b x`: its sign tells the side of the chord from `a`
to `b` on which `x` lies. -/
def side (a b x : E₂) : ℝ :=
  (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)

variable {a b x p q : E₂} {U W : Set E₂}

/-- The first end lies on the chord. -/
@[simp] theorem side_left (a b : E₂) : side a b a = 0 := by simp [side]

/-- The second end lies on the chord. -/
@[simp] theorem side_right (a b : E₂) : side a b b = 0 := by simp [side]; ring

/-- Reversing a chord exchanges its sides. -/
theorem side_swap (a b x : E₂) : side b a x = -side a b x := by simp [side]; ring

/-- The side is affine in the point. -/
theorem side_combo {s t : ℝ} (h : s + t = 1) (a b p q : E₂) :
    side a b (s • p + t • q) = s * side a b p + t * side a b q := by
  obtain rfl : t = 1 - s := by linarith
  simp [side]
  ring

/-- The side is affine along each line. -/
theorem side_lineMap (a b p q : E₂) (r : ℝ) :
    side a b (AffineMap.lineMap p q r) = (1 - r) * side a b p + r * side a b q := by
  rw [AffineMap.lineMap_apply_module]
  exact side_combo (by ring) a b p q

/-- The side is continuous in the point. -/
theorem continuous_side (a b : E₂) : Continuous (side a b) := by
  unfold side
  fun_prop

/-- The closed positive side of a chord is convex. -/
theorem convex_nonneg (a b : E₂) : Convex ℝ {x | 0 ≤ side a b x} := by
  intro p hp q hq s t hs ht hst
  simp only [mem_ofPred_eq] at hp hq ⊢
  rw [side_combo hst]
  positivity

/-- The closed negative side of a chord is convex. -/
theorem convex_nonpos (a b : E₂) : Convex ℝ {x | side a b x ≤ 0} := by
  intro p hp q hq s t hs ht hst
  simp only [mem_ofPred_eq] at hp hq ⊢
  rw [side_combo hst]
  nlinarith

/-- The open positive side of a chord is convex. -/
theorem convex_pos (a b : E₂) : Convex ℝ {x | 0 < side a b x} := by
  intro p hp q hq s t hs ht hst
  simp only [mem_ofPred_eq] at hp hq ⊢
  rw [side_combo hst]
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  · nlinarith [mul_pos hs hp, mul_nonneg ht hq.le]

/-- A point of the plane where the side vanishes is on the line of the chord. -/
theorem exists_lineMap_of_side_eq_zero (hab : a ≠ b) (h : side a b x = 0) :
    ∃ r : ℝ, x = AffineMap.lineMap a b r := by
  unfold side at h
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := fun h1 => hab <| by
      ext i; fin_cases i <;> simp <;> linarith
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    have hx : x 0 = a 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact sub_eq_zero.1 (h.resolve_left h1)
    ext i; fin_cases i
    · simp [h0, hx]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp
      linarith

/-- The points of the disc on the line of a chord are those of the chord. -/
theorem mem_segment_of_side_eq_zero (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (hx : ‖x‖ ≤ 1) (h : side a b x = 0) : x ∈ segment ℝ a b := by
  obtain ⟨r, rfl⟩ := exists_lineMap_of_side_eq_zero hab h
  rw [segment_eq_image_lineMap]
  refine mem_image_of_mem _ ⟨le_of_not_gt fun hr => ?_, le_of_not_gt fun hr => ?_⟩
  · have hne : AffineMap.lineMap a b r ≠ b := by
      intro e
      have := (AffineMap.lineMap_injective ℝ hab) (e.trans (AffineMap.lineMap_apply_one a b).symm)
      linarith
    have hin : a ∈ openSegment ℝ (AffineMap.lineMap a b r) b := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨-r / (1 - r), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      have : (1 : ℝ) - r ≠ 0 := by linarith
      match_scalars <;> field_simp <;> ring
    have := openSegment_subset_ball_of_ne (z := (0 : E₂)) (r := 1)
      (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hb.le) hne hin
    rw [mem_ball_zero_iff] at this
    linarith
  · have hne : a ≠ AffineMap.lineMap a b r := by
      intro e
      have := (AffineMap.lineMap_injective ℝ hab) ((AffineMap.lineMap_apply_zero a b).trans e)
      linarith
    have hin : b ∈ openSegment ℝ a (AffineMap.lineMap a b r) := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨1 / r, ⟨by positivity, (div_lt_one (by linarith)).2 hr⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      have : r ≠ 0 := by linarith
      match_scalars <;> field_simp
      ring
    have := openSegment_subset_ball_of_ne (z := (0 : E₂)) (r := 1)
      (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hx) hne hin
    rw [mem_ball_zero_iff] at this
    linarith

/-- A chord meets the circle only in its ends. -/
theorem eq_or_eq_of_mem_segment (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : x ∈ segment ℝ a b)
    (hx : ‖x‖ = 1) : x = a ∨ x = b := by
  by_contra hne
  push Not at hne
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same] at h
    exact hne.1 h
  have := openSegment_subset_ball_of_ne (z := (0 : E₂)) (r := 1) (mem_closedBall_zero_iff.2 ha.le)
    (mem_closedBall_zero_iff.2 hb.le) hab
    (mem_openSegment_of_ne_left_right hne.1.symm hne.2.symm h)
  rw [mem_ball_zero_iff] at this
  linarith

/-- The circle reaches both sides of every chord. -/
theorem exists_side_pos (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ∃ u : E₂, ‖u‖ = 1 ∧ 0 < side a b u := by
  obtain ⟨n, hn⟩ : ∃ n : E₂, n = !₂[-(b 1 - a 1), b 0 - a 0] := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := fun e => hab <| by
    rw [hn] at e
    have e0 := congrArg (fun v : E₂ => v 0) e
    have e1 := congrArg (fun v : E₂ => v 1) e
    simp at e0 e1
    ext i; fin_cases i <;> simp <;> linarith
  refine ⟨‖n‖⁻¹ • n, by simp [norm_smul, hn0], ?_⟩
  have hsq : ‖n‖ ^ 2 = (b 1 - a 1) ^ 2 + (b 0 - a 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hn, Fin.sum_univ_two]
    simp
    ring
  have hpos : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have hA : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq a
    rw [ha, Fin.sum_univ_two] at this
    simpa using this.symm
  have hlt : -(b 1 - a 1) * a 0 + (b 0 - a 0) * a 1 < ‖n‖ := by
    have h := EuclideanSpace.norm_sq_eq b
    rw [hb, Fin.sum_univ_two] at h
    simp at h
    by_contra hle
    push Not at hle
    have hkey : ((b 1 - a 1) * a 1 + (b 0 - a 0) * a 0) ^ 2 ≤ 0 := by
      have h2 : ‖n‖ ^ 2 ≤ (-(b 1 - a 1) * a 0 + (b 0 - a 0) * a 1) ^ 2 :=
        pow_le_pow_left₀ hpos.le hle 2
      have h3 : (-(b 1 - a 1) * a 0 + (b 0 - a 0) * a 1) ^ 2 +
          ((b 1 - a 1) * a 1 + (b 0 - a 0) * a 0) ^ 2 =
          ((b 1 - a 1) ^ 2 + (b 0 - a 0) ^ 2) * (a 0 ^ 2 + a 1 ^ 2) := by ring
      rw [hA, mul_one, ← hsq] at h3
      linarith
    have hzero : (b 1 - a 1) * a 1 + (b 0 - a 0) * a 0 = 0 := by
      nlinarith [sq_nonneg ((b 1 - a 1) * a 1 + (b 0 - a 0) * a 0)]
    nlinarith [pow_pos hpos 2]
  have e : side a b (‖n‖⁻¹ • n) =
      ‖n‖⁻¹ * ‖n‖ ^ 2 - (-(b 1 - a 1) * a 0 + (b 0 - a 0) * a 1) := by
    rw [hsq, side, hn]
    simp
    ring
  rw [e, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  linarith

/-- A connected part of the circle without the ends of a chord lies on one side. -/
theorem side_pos_or_neg (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) {P : Set E₂}
    (hP : IsPreconnected P) (hsub : P ⊆ sphere 0 1 \ {a, b}) :
    (∀ u ∈ P, 0 < side a b u) ∨ ∀ u ∈ P, side a b u < 0 := by
  by_contra h
  push Not at h
  obtain ⟨⟨u, hu, hu0⟩, v, hv, hv0⟩ := h
  obtain ⟨w, hw, hw0⟩ :=
    hP.intermediate_value hu hv (continuous_side a b).continuousOn ⟨hu0, hv0⟩
  obtain ⟨hws, hwab⟩ := hsub hw
  rw [mem_sphere_zero_iff_norm] at hws
  rcases eq_or_eq_of_mem_segment ha hb (mem_segment_of_side_eq_zero ha hb hab hws.le hw0) hws
    with e | e <;> simp [e] at hwab

/-- The two arcs beside a chord lie on opposite sides; the chord may be directed so that the first
lies on the positive side. -/
theorem exists_side (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) {P Q : Set E₂}
    (hP : IsPreconnected P) (hQ : IsPreconnected Q) (hPQ : P ∪ Q = sphere 0 1 \ {a, b}) :
    ∃ a' b' : E₂, a' ≠ b' ∧ ({a', b'} : Set E₂) = {a, b} ∧ (∀ u ∈ P, 0 < side a' b' u) ∧
      ∀ u ∈ Q, side a' b' u < 0 := by
  have key : ∀ {c d : E₂}, ‖c‖ = 1 → ‖d‖ = 1 → c ≠ d → ({c, d} : Set E₂) = {a, b} →
      ∃ u ∈ P ∪ Q, 0 < side c d u := by
    intro c d hc hd hcd hset
    obtain ⟨u, hu, hpos⟩ := exists_side_pos hc hd hcd
    refine ⟨u, hPQ ▸ ⟨mem_sphere_zero_iff_norm.2 hu, fun hm => ?_⟩, hpos⟩
    rw [← hset] at hm
    rcases hm with rfl | rfl <;> simp at hpos
  obtain ⟨u, hu, hu0⟩ := key ha hb hab rfl
  obtain ⟨v, hv, hv0⟩ := key hb ha hab.symm (pair_comm b a)
  rw [side_swap, neg_pos] at hv0
  rcases side_pos_or_neg ha hb hab hP (subset_union_left.trans hPQ.subset) with h | h <;>
    rcases side_pos_or_neg ha hb hab hQ (subset_union_right.trans hPQ.subset) with h' | h'
  · exact absurd hv0 (hv.elim (h v) (h' v)).le.not_gt
  · exact ⟨a, b, hab, rfl, h, h'⟩
  · refine ⟨b, a, hab.symm, pair_comm b a, fun w hw => ?_, fun w hw => ?_⟩ <;> rw [side_swap]
    exacts [neg_pos.2 (h w hw), neg_lt_zero.2 (h' w hw)]
  · exact absurd hu0 (hu.elim (h u) (h' u)).le.not_gt

/-- Sets on the two sides of a chord have disjoint hulls. -/
theorem disjoint_convexHull (hU : ∀ u ∈ U, side a b u ≤ 0) (hW : ∀ w ∈ W, 0 < side a b w) :
    Disjoint (convexHull ℝ U) (convexHull ℝ W) :=
  disjoint_left.2 fun x hx hx' => by
    have h₁ : side a b x ≤ 0 := convexHull_min hU (convex_nonpos a b) hx
    have h₂ : 0 < side a b x := convexHull_min hW (convex_pos a b) hx'
    linarith

/-- Parts of the circle separated by two points have disjoint hulls. -/
theorem disjoint_convexHull_of_separated (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    {P Q : Set E₂} (hP : IsPreconnected P) (hQ : IsPreconnected Q)
    (hPQ : P ∪ Q = sphere 0 1 \ {a, b}) (hU : U ⊆ Q ∪ {a, b}) (hW : W ⊆ P) :
    Disjoint (convexHull ℝ U) (convexHull ℝ W) := by
  obtain ⟨a', b', -, hset, hP', hQ'⟩ := exists_side ha hb hab hP hQ hPQ
  refine disjoint_convexHull (a := a') (b := b') (fun u hu => ?_) fun w hw => hP' w (hW hw)
  rcases hU hu with h | h
  · exact (hQ' u h).le
  · rw [← hset] at h
    rcases h with rfl | rfl <;> simp

/-- The hull of a part of the disc splits along each chord with both ends in that part. -/
theorem convexHull_eq_union_sides (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (hU : U ⊆ closedBall 0 1) (haU : a ∈ U) (hbU : b ∈ U) :
    convexHull ℝ U =
      convexHull ℝ {u ∈ U | 0 ≤ side a b u} ∪ convexHull ℝ {u ∈ U | side a b u ≤ 0} := by
  refine subset_antisymm (fun x hx => ?_) (union_subset (convexHull_mono (sep_subset _ _))
    (convexHull_mono (sep_subset _ _)))
  have hsplit : U = {u ∈ U | 0 ≤ side a b u} ∪ {u ∈ U | side a b u ≤ 0} := by
    ext u
    exact ⟨fun h => (le_total 0 (side a b u)).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim (·.1) (·.1)⟩
  have hne₁ : {u ∈ U | 0 ≤ side a b u}.Nonempty := ⟨a, haU, (side_left a b).ge⟩
  have hne₂ : {u ∈ U | side a b u ≤ 0}.Nonempty := ⟨a, haU, (side_left a b).le⟩
  rw [hsplit, convexHull_union hne₁ hne₂, mem_convexJoin] at hx
  obtain ⟨p, hp, q, hq, hxpq⟩ := hx
  have hp0 : 0 ≤ side a b p := convexHull_min (fun u hu => hu.2) (convex_nonneg a b) hp
  have hq0 : side a b q ≤ 0 := convexHull_min (fun u hu => hu.2) (convex_nonpos a b) hq
  rw [segment_eq_image_lineMap] at hxpq
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hxpq
  obtain ⟨r₀, hr₀, hr₀0⟩ : ∃ r₀ ∈ Icc (0 : ℝ) 1, side a b (AffineMap.lineMap p q r₀) = 0 :=
    intermediate_value_Icc' zero_le_one
      (((continuous_side a b).comp AffineMap.lineMap_continuous).continuousOn)
      ⟨by simpa using hq0, by simpa using hp0⟩
  have hball : ∀ {y}, y ∈ convexHull ℝ U → ‖y‖ ≤ 1 := fun {y} hy =>
    mem_closedBall_zero_iff.1 (convexHull_min hU (convex_closedBall _ _) hy)
  have hmem := (convex_convexHull ℝ U).lineMap_mem (convexHull_mono (sep_subset U _) hp)
    (convexHull_mono (sep_subset U _) hq) hr₀
  have hz := mem_segment_of_side_eq_zero ha hb hab (hball hmem) hr₀0
  rcases le_total r r₀ with hle | hle
  · left
    refine (convex_convexHull ℝ _).segment_subset hp ?_ ?_ (y := AffineMap.lineMap p q r₀)
    · exact segment_subset_convexHull (show a ∈ {u ∈ U | 0 ≤ side a b u} from
        ⟨haU, (side_left a b).ge⟩) ⟨hbU, (side_right a b).ge⟩ hz
    · have hmem' : AffineMap.lineMap p q r ∈ AffineMap.lineMap p q '' segment ℝ (0 : ℝ) r₀ :=
        mem_image_of_mem _ (by rw [segment_eq_uIcc]; exact mem_uIcc.2 (Or.inl ⟨hr0, hle⟩))
      rwa [image_segment, AffineMap.lineMap_apply_zero] at hmem'
  · right
    refine (convex_convexHull ℝ _).segment_subset ?_ hq ?_ (x := AffineMap.lineMap p q r₀)
    · exact segment_subset_convexHull (show a ∈ {u ∈ U | side a b u ≤ 0} from
        ⟨haU, (side_left a b).le⟩) ⟨hbU, (side_right a b).le⟩ hz
    · have hmem' : AffineMap.lineMap p q r ∈ AffineMap.lineMap p q '' segment ℝ r₀ (1 : ℝ) :=
        mem_image_of_mem _ (by rw [segment_eq_uIcc]; exact mem_uIcc.2 (Or.inl ⟨hle, hr1⟩))
      rwa [image_segment, AffineMap.lineMap_apply_one] at hmem'

/-- A hull meets the circle only in the set itself. -/
theorem convexHull_inter_sphere (hU : U ⊆ sphere 0 1) :
    convexHull ℝ U ∩ sphere 0 1 = U := by
  refine subset_antisymm (fun x ⟨hx, hxs⟩ => ?_) (subset_inter (subset_convexHull ℝ U) hU)
  obtain ⟨ι, _, z, w, hz, -, hw, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  by_contra hne
  have h1 : ∀ i, inner ℝ x (z i) < (1 : ℝ) := fun i => by
    have hzi := mem_sphere_zero_iff_norm.1 (hU (hz (mem_range_self i)))
    refine lt_of_le_of_ne ?_ fun e => hne ?_
    · calc inner ℝ x (z i) ≤ ‖x‖ * ‖z i‖ := real_inner_le_norm x (z i)
        _ = 1 := by rw [mem_sphere_zero_iff_norm.1 hxs, hzi, one_mul]
    · exact ((inner_eq_one_iff_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hxs) hzi).1 e) ▸
        hz (mem_range_self i)
  have : (1 : ℝ) = ∑ i, w i * inner ℝ x (z i) := by
    calc (1 : ℝ) = inner ℝ x x := by
          rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hxs, one_pow]
      _ = inner ℝ x (∑ i, w i • z i) := by rw [hwx]
      _ = ∑ i, w i * inner ℝ x (z i) := by simp [inner_sum, inner_smul_right]
  have hlt : ∑ i, w i * inner ℝ x (z i) < ∑ i, w i := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun i _ => by nlinarith [hw i, h1 i]
    by_contra he
    simp [Finset.not_nonempty_iff_eq_empty.1 he] at hw1
  linarith

/-- A hull of three points of the circle has an inside. -/
theorem interior_convexHull_nonempty (hU : U ⊆ sphere 0 1) {c : E₂} (haU : a ∈ U) (hbU : b ∈ U)
    (hcU : c ∈ U) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (interior (convexHull ℝ U)).Nonempty := by
  have ha := mem_sphere_zero_iff_norm.1 (hU haU)
  have hb := mem_sphere_zero_iff_norm.1 (hU hbU)
  have hc := mem_sphere_zero_iff_norm.1 (hU hcU)
  have hs : side a b c ≠ 0 := fun h => by
    rcases eq_or_eq_of_mem_segment ha hb (mem_segment_of_side_eq_zero ha hb hab hc.le h) hc
      with e | e
    exacts [hca e, hcb e]
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have hli : LinearIndependent ℝ ![b - a, c - a] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e0 := congrArg (fun v : E₂ => v 0) hst
    have e1 := congrArg (fun v : E₂ => v 1) hst
    simp at e0 e1
    have hs' : s * side a b c = 0 := by
      unfold side
      linear_combination (c 1 - a 1) * e0 - (c 0 - a 0) * e1
    have ht' : t * side a b c = 0 := by
      unfold side
      linear_combination (b 0 - a 0) * e1 - (b 1 - a 1) * e0
    exact ⟨(mul_eq_zero.1 hs').resolve_right hs, (mul_eq_zero.1 ht').resolve_right hs⟩
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨a, subset_affineSpan ℝ U haU, trivial⟩
  rw [AffineSubspace.direction_top, direction_affineSpan, eq_top_iff,
    ← hli.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact vsub_mem_vectorSpan ℝ hbU haU
  · exact vsub_mem_vectorSpan ℝ hcU haU

/-- In the plane the hull of a compact set is compact, by Carathéodory's theorem. -/
theorem isCompact_convexHull (hU : IsCompact U) : IsCompact (convexHull ℝ U) := by
  classical
  have himg : convexHull ℝ U = (fun d : (Fin 3 → ℝ) × (Fin 3 → E₂) => ∑ i, d.1 i • d.2 i) ''
      (stdSimplex ℝ (Fin 3) ×ˢ pi univ fun _ => U) := by
    refine subset_antisymm (fun x hx => ?_) ?_
    · rw [_root_.convexHull_eq_union] at hx
      obtain ⟨t, hx⟩ := mem_iUnion.1 hx
      obtain ⟨htU, hx⟩ := mem_iUnion.1 hx
      obtain ⟨hind, hxt⟩ := mem_iUnion.1 hx
      have hcard : t.card ≤ 3 := by
        have := hind.card_le_finrank_succ
        rw [Fintype.card_coe] at this
        refine this.trans ?_
        have hle := Submodule.finrank_le (vectorSpan ℝ (range (Subtype.val : t → E₂)))
        rw [finrank_euclideanSpace_fin] at hle
        omega
      rw [Finset.mem_convexHull'] at hxt
      obtain ⟨w, hw, hw1, hwx⟩ := hxt
      obtain ⟨z₀, hz₀⟩ : t.Nonempty := Finset.nonempty_of_ne_empty fun e => by simp [e] at hw1
      let j : t ↪ Fin 3 := t.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
      let z : Fin 3 → E₂ := Function.extend j Subtype.val fun _ => z₀
      let v : Fin 3 → ℝ := Function.extend j (fun u : t => w u) 0
      have hv : ∀ u, v (j u) = w u := j.injective.extend_apply _ _
      have hz : ∀ u, z (j u) = u := j.injective.extend_apply _ _
      have hv0 : ∀ i ∉ range j, v i = 0 := fun i hi => Function.extend_apply' _ _ _ hi
      have hsum : ∀ {M : Type} [AddCommMonoid M] (F : Fin 3 → M), (∀ i ∉ range j, F i = 0) →
          ∑ i, F i = ∑ u, F (j u) := fun F hF =>
        (Fintype.sum_of_injective j j.injective (fun u => F (j u)) F hF fun _ => rfl).symm
      refine ⟨(v, z), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
      · by_cases hi : i ∈ range j
        · obtain ⟨u, rfl⟩ := hi
          exact le_of_le_of_eq (hw u u.2) (hv u).symm
        · exact (hv0 i hi).ge
      · rw [hsum v hv0, Finset.sum_congr rfl fun u _ => hv u]
        exact (Finset.sum_coe_sort t w).trans hw1
      · by_cases hi : i ∈ range j
        · obtain ⟨u, rfl⟩ := hi
          show z (j u) ∈ U
          rw [hz u]
          exact htU u.2
        · show z i ∈ U
          rw [show z i = z₀ from Function.extend_apply' _ _ _ hi]
          exact htU hz₀
      · show ∑ i, v i • z i = x
        rw [hsum (fun i => v i • z i) fun i hi => by simp [hv0 i hi]]
        simp only [hv, hz]
        exact (Finset.sum_coe_sort t fun u => w u • u).trans hwx
    · rintro _ ⟨⟨v, z⟩, ⟨hv, hz⟩, rfl⟩
      exact (convex_convexHull ℝ U).sum_mem (fun i _ => hv.1 i) hv.2 fun i _ =>
        subset_convexHull ℝ U (hz i trivial)
  rw [himg]
  exact ((isCompact_stdSimplex ℝ (Fin 3)).prod (isCompact_univ_pi fun _ => hU)).image (by fun_prop)

/-- The points of the edge of a hull are the points of the set and those of its chords with no
point of the set beyond. -/
theorem mem_frontier_convexHull_iff (hU : U ⊆ sphere 0 1) (hUc : IsCompact U)
    (hint : (interior (convexHull ℝ U)).Nonempty) :
    x ∈ frontier (convexHull ℝ U) ↔
      x ∈ U ∨ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (∀ u ∈ U, 0 ≤ side a b u) ∧ x ∈ segment ℝ a b := by
  have hK : IsClosed (convexHull ℝ U) := (isCompact_convexHull hUc).isClosed
  have hcv : Convex ℝ (convexHull ℝ U) := convex_convexHull ℝ U
  have hKb : convexHull ℝ U ⊆ closedBall 0 1 :=
    convexHull_min (hU.trans sphere_subset_closedBall) (convex_closedBall _ _)
  rw [hK.frontier_eq]
  constructor
  · rintro ⟨hx, hxi⟩
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hxi
    have hle : ∀ u ∈ U, f u ≤ f x := by
      intro u hu
      have hu' : u ∈ closure (interior (convexHull ℝ U)) := by
        rw [hcv.closure_interior_eq_closure_of_nonempty_interior hint]
        exact subset_closure (subset_convexHull ℝ U hu)
      exact le_on_closure (f := f) (g := fun _ => f x) (fun y hy => (hf y hy).le)
        f.continuous.continuousOn continuousOn_const hu'
    obtain ⟨ι, _, z, w, hz, -, hw, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hzU : ∀ i, z i ∈ U := fun i => hz (mem_range_self i)
    have heq : ∀ i, f (z i) = f x := by
      intro i
      have hsum : ∑ j, w j * (f x - f (z j)) = 0 := by
        have := congrArg f hwx
        simp only [map_sum, map_smul, smul_eq_mul] at this
        simp [mul_sub, ← Finset.sum_mul, hw1, this]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw j).le (sub_nonneg.2 (hle _ (hzU j)))).1 hsum i (Finset.mem_univ i)
      linarith [(mul_eq_zero.1 this).resolve_left (hw i).ne']
    by_cases hall : ∀ i j, z i = z j
    · left
      obtain ⟨i⟩ : Nonempty ι := not_isEmpty_iff.1 fun _ => by simp at hw1
      have : x = z i := by rw [← hwx]; simp [fun j => hall j i, ← Finset.sum_smul, hw1]
      exact this ▸ hzU i
    right
    push Not at hall
    obtain ⟨i, j, hij⟩ := hall
    obtain ⟨n, hn⟩ : ∃ n : E₂, n = !₂[-(z j 1 - z i 1), z j 0 - z i 0] := ⟨_, rfl⟩
    have hD : 0 < (z j 0 - z i 0) ^ 2 + (z j 1 - z i 1) ^ 2 := by
      by_contra h
      push Not at h
      refine hij ?_
      ext k
      fin_cases k <;> simp <;> nlinarith [sq_nonneg (z j 0 - z i 0), sq_nonneg (z j 1 - z i 1)]
    have hprop : ∀ p, ((z j 0 - z i 0) ^ 2 + (z j 1 - z i 1) ^ 2) * (f p - f x) =
        side (z i) (z j) p * f n := by
      intro p
      have hvec : ((z j 0 - z i 0) ^ 2 + (z j 1 - z i 1) ^ 2) • (p - z i) =
          ((z j 0 - z i 0) * (p 0 - z i 0) + (z j 1 - z i 1) * (p 1 - z i 1)) • (z j - z i) +
            side (z i) (z j) p • n := by
        ext k
        fin_cases k <;> simp [side, hn] <;> ring
      have := congrArg f hvec
      simpa [heq] using this
    have hfn : f n ≠ 0 := fun h0 => by
      obtain ⟨y, hy⟩ := hint
      have := hprop y
      rw [h0, mul_zero, mul_eq_zero] at this
      rcases this with h | h
      · exact hD.ne' h
      · linarith [hf y hy]
    have hside : ∀ p, f p = f x → side (z i) (z j) p = 0 := fun p hp => by
      have := hprop p
      rw [hp, sub_self, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hfn
    have hxs := mem_segment_of_side_eq_zero (mem_sphere_zero_iff_norm.1 (hU (hzU i)))
      (mem_sphere_zero_iff_norm.1 (hU (hzU j))) hij (mem_closedBall_zero_iff.1 (hKb hx))
      (hside x rfl)
    rcases hfn.lt_or_gt with hn' | hn'
    · refine ⟨z i, hzU i, z j, hzU j, hij, fun u hu => ?_, hxs⟩
      nlinarith [hprop u, hle u hu]
    · refine ⟨z j, hzU j, z i, hzU i, hij.symm, fun u hu => ?_, segment_symm ℝ (z i) (z j) ▸ hxs⟩
      rw [side_swap]
      nlinarith [hprop u, hle u hu]
  · rintro (hx | ⟨a, ha, b, hb, hab, hpos, hx⟩)
    · refine ⟨subset_convexHull ℝ U hx, fun h => ?_⟩
      have := interior_mono hKb h
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
      linarith [mem_sphere_zero_iff_norm.1 (hU hx)]
    · have hxK : x ∈ convexHull ℝ U :=
        segment_subset_convexHull ha hb hx
      refine ⟨hxK, fun h => ?_⟩
      have hx0 : side a b x = 0 := by
        rw [segment_eq_image_lineMap] at hx
        obtain ⟨r, -, rfl⟩ := hx
        simp [side_lineMap]
      obtain ⟨u, -, hu⟩ := exists_side_pos (mem_sphere_zero_iff_norm.1 (hU hb))
        (mem_sphere_zero_iff_norm.1 (hU ha)) hab.symm
      have hev : ∀ᶠ t : ℝ in nhds 0, AffineMap.lineMap x u t ∈ convexHull ℝ U :=
        (AffineMap.lineMap_continuous.tendsto (0 : ℝ)).eventually <| by
          simpa using mem_interior_iff_mem_nhds.1 h
      obtain ⟨t, ht, ht0⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have : 0 ≤ side a b (AffineMap.lineMap x u t) := convexHull_min hpos (convex_nonneg a b) ht
      rw [side_swap] at hu
      rw [side_lineMap, hx0, mul_zero, zero_add] at this
      nlinarith [show (0 : ℝ) < t from ht0]

/-- The hull of a compact part of the circle with at least three points is a disc, its rim being
the part with the chords across the gaps. -/
theorem isBallPair_convexHull (hU : U ⊆ sphere 0 1) (hUc : IsCompact U)
    (hint : (interior (convexHull ℝ U)).Nonempty) :
    BallCut.IsBallPair E₂ (convexHull ℝ U)
      (U ∪ ⋃ a ∈ U, ⋃ b ∈ U, ⋃ (_ : a ≠ b ∧ ∀ u ∈ U, 0 ≤ side a b u), segment ℝ a b) := by
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (rfl : Module.finrank ℝ E₂ = _)
    (convex_convexHull ℝ U) (isCompact_convexHull hUc) hint (convex_closedBall (0 : E₂) 1)
    (isCompact_closedBall _ _) (by simp [interior_closedBall])
  refine ⟨e, fun y => ?_⟩
  rw [← mem_sphere_zero_iff_norm (a := (e y : E₂)), ← frontier_closedBall (0 : E₂) one_ne_zero,
    ← he y, mem_frontier_convexHull_iff hU hUc hint]
  simp only [mem_union, mem_iUnion]
  exact or_congr Iff.rfl ⟨fun ⟨a, ha, b, hb, ⟨h1, h2⟩, h3⟩ => ⟨a, ha, b, hb, h1, h2, h3⟩,
    fun ⟨a, ha, b, hb, h1, h2, h3⟩ => ⟨a, ha, b, hb, ⟨h1, h2⟩, h3⟩⟩

end NormalSurfaces.ChordHull
