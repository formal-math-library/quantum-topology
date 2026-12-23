/-
The star charts of a Y-graph as one chart of the planar model.
-/
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Planar

/-!
# The planar chart of a Y-graph

For an atlas of a Y-graph with node `n`, with the band at slot `k` of the node going to the leaf
`leafAt k`, the star chart of the node and those of the leaves, moved by the symmetries of the
bands, fit together to one injective chart on the planar model.

## Main definitions and results

* `Manifold3.KKT.NormalForm.planeMap`: the chart.
* `Manifold3.KKT.NormalForm.planeMap_eq_node`, `Manifold3.KKT.NormalForm.planeMap_eq_leaf`: it is
  the star chart of the node near the node and of the leaves further out.
* `Manifold3.KKT.NormalForm.contMDiffAt_planeMap`, `Manifold3.KKT.NormalForm.injOn_planeMap`,
  `Manifold3.KKT.NormalForm.bijective_mfderiv_planeMap`: it is an embedding.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Clasper

/-- The coordinates of the leaf at the slot `k`, in terms of those of the node. -/
def leafCoord (b : Bool) (k : Fin 3) (p : (ℝ × ℂ)) : (ℝ × ℂ) :=
  stdFlip b (p.1, (starRingEnd ℂ) (slotDir k) * p.2)

/-- The part of the model around the band and the leaf at the slot `k`. -/
def farStrip (k : Fin 3) : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ 17 / 10 < slotRe k p.2 ∧ slotRe k p.2 < 63 / 10 ∧ |slotIm k p.2| < 11 / 5 ∧
    2 / 5 < ‖p.2 - leafCentre k‖}

theorem isOpen_farStrip (k : Fin 3) : IsOpen (farStrip k) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt continuous_const ((continuous_slotRe k).comp continuous_snd)).inter
      ((isOpen_lt ((continuous_slotRe k).comp continuous_snd) continuous_const).inter
        ((isOpen_lt ((continuous_slotIm k).comp continuous_snd).abs continuous_const).inter
          (isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm))))

theorem slotRot_slotCoord (k : Fin 3) (p : (ℝ × ℂ)) :
    slotRot k (p.1, (starRingEnd ℂ) (slotDir k) * p.2) = p :=
  Prod.ext rfl (slotDir_mul_conj_cancel k p.2)

theorem mem_bandZone_of_farStrip {k : Fin 3} {p : (ℝ × ℂ)} (hp : p ∈ farStrip k) : p ∈ bandZone k :=
  ⟨hp.2.1.le, hp.2.2.2.1.le⟩

theorem eq_of_mem_farStrip {k l : Fin 3} {p : (ℝ × ℂ)} (hk : p ∈ farStrip k) (hl : p ∈ farStrip l) :
    k = l :=
  slot_eq_of_mem_bandZone (mem_bandZone_of_farStrip hk) (mem_bandZone_of_farStrip hl)

theorem slotCoord_slotRot (j : Fin 3) (q : (ℝ × ℂ)) :
    slotRe j (slotRot j q).2 = q.2.re ∧ slotIm j (slotRot j q).2 = q.2.im := by
  simp [slotRe, slotIm, slotRot, conj_slotDir_mul_cancel]

theorem norm_eq_slot (k : Fin 3) (ζ : ℂ) : ‖ζ‖ = ‖(starRingEnd ℂ) (slotDir k) * ζ‖ := by
  rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul]

/-- The directions of two slots make an angle of a third of a turn. -/
theorem slot_coords_of_ne {j k : Fin 3} (h : j ≠ k) (ζ : ℂ) :
    ∃ s : ℝ, (s = Real.sqrt 3 / 2 ∨ s = -(Real.sqrt 3 / 2)) ∧
      slotRe k ζ = -1 / 2 * slotRe j ζ - s * slotIm j ζ ∧
      slotIm k ζ = -1 / 2 * slotIm j ζ + s * slotRe j ζ := by
  obtain ⟨s, hs, hd⟩ : ∃ s : ℝ, (s = Real.sqrt 3 / 2 ∨ s = -(Real.sqrt 3 / 2)) ∧
      slotDir k = slotDir j * ⟨-1 / 2, -s⟩ := by
    rcases slotDir_eq_mul_of_ne h with hd | hd
    · exact ⟨_, Or.inr rfl, by rw [neg_neg]; exact hd⟩
    · exact ⟨_, Or.inl rfl, hd⟩
  have hz : (starRingEnd ℂ) (slotDir k) * ζ =
      (⟨-1 / 2, s⟩ : ℂ) * ((starRingEnd ℂ) (slotDir j) * ζ) := by
    rw [hd, map_mul, show (starRingEnd ℂ) (⟨-1 / 2, -s⟩ : ℂ) = ⟨-1 / 2, s⟩ from
      Complex.ext rfl (neg_neg s)]
    ring
  refine ⟨s, hs, ?_, ?_⟩ <;>
    simp only [slotRe, slotIm, hz, Complex.mul_re, Complex.mul_im]

/-- Near a band the domain of the node is the box around the band. -/
theorem slotRe_lt_of_mem_nodeDomain {k : Fin 3} {p : (ℝ × ℂ)} (hk : p ∈ farStrip k)
    (hn : p ∈ nodeDomain) : slotRe k p.2 < 7 / 2 := by
  rcases hn with ⟨-, hn⟩ | hn
  · rw [norm_eq_slot k] at hn
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hn)).2
    unfold slotRe
    linarith
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hn
    obtain ⟨e1, e2⟩ := slotCoord_slotRot j q
    rcases eq_or_ne j k with rfl | hjk
    · rw [e1]; exact hq.2.2.1
    · obtain ⟨s, hs, h1, h2⟩ := slot_coords_of_ne hjk (slotRot j q).2
      rw [e1, e2] at h1 h2
      obtain ⟨-, hq1, hq2, hq3⟩ := hq
      rw [abs_lt] at hq3
      have h3 : Real.sqrt 3 < 7 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      rw [h1]
      rcases hs with rfl | rfl <;> nlinarith

/-- A point of the model is in the domain of the node or in the part around a band. -/
theorem mem_nodeDomain_or_farStrip {p : (ℝ × ℂ)} (hp : p ∈ planeModel) :
    p ∈ nodeDomain ∨ ∃ k, p ∈ farStrip k := by
  obtain ⟨⟨hh, hn | ⟨k, a, b, c⟩⟩, hr⟩ := hp
  · exact Or.inl (Or.inl ⟨hh, hn⟩)
  · by_cases h : slotRe k p.2 < 7 / 2
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, (p.1, (starRingEnd ℂ) (slotDir k) * p.2),
        ⟨hh, a, h, c⟩, slotRot_slotCoord k p⟩))
    · exact Or.inr ⟨k, hh, lt_of_lt_of_le (by norm_num) (le_of_not_gt h), b, c, hr k⟩

theorem farStrip_subset_planeModel (k : Fin 3) : farStrip k ⊆ planeModel := by
  rintro p ⟨hh, a, b, c, d⟩
  refine ⟨⟨hh, Or.inr ⟨k, lt_trans (by norm_num) a, b, c⟩⟩, fun l => ?_⟩
  rcases eq_or_ne k l with rfl | hkl
  · exact d
  · obtain ⟨s, hs, h1, -⟩ := slot_coords_of_ne hkl p.2
    rw [norm_sub_leafCentre l]
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re, lt_abs]
    right
    change 2 / 5 < -(slotRe l p.2 - 26 / 5)
    rw [abs_lt] at c
    have h3 : Real.sqrt 3 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rcases hs with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 3]

theorem nodeDomain_subset_planeModel : nodeDomain ⊆ planeModel := by
  rintro p (⟨hh, hn⟩ | hn)
  · refine ⟨⟨hh, Or.inl hn⟩, fun k => ?_⟩
    have h1 : ‖leafCentre k‖ = 26 / 5 := by simp [leafCentre, norm_slotDir]
    have h2 := norm_sub_norm_le (leafCentre k) p.2
    rw [norm_sub_rev] at h2
    linarith
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hn
    obtain ⟨e1, e2⟩ := slotCoord_slotRot j q
    refine ⟨⟨hq.1, Or.inr ⟨j, by rw [e1]; exact hq.2.1, by rw [e1]; linarith [hq.2.2.1],
      by rw [e2]; exact hq.2.2.2⟩⟩, fun l => ?_⟩
    rw [norm_sub_leafCentre l]
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re, lt_abs]
    right
    change 2 / 5 < -(slotRe l (slotRot j q).2 - 26 / 5)
    obtain ⟨-, hq1, hq2, hq3⟩ := hq
    rcases eq_or_ne j l with rfl | hjl
    · rw [e1]; linarith
    · obtain ⟨s, hs, h1, -⟩ := slot_coords_of_ne hjl (slotRot j q).2
      rw [e1, e2] at h1
      rw [abs_lt] at hq3
      have h3 : Real.sqrt 3 < 7 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rcases hs with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 3]

theorem contDiff_stdFlip (b : Bool) : ContDiff ℝ ∞ (stdFlip b) := by
  cases b
  · rw [show stdFlip false = fun p : (ℝ × ℂ) => (p.1, (26 / 5 : ℂ) - p.2) from funext fun p => rfl]
    exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  · rw [show stdFlip true = fun p : (ℝ × ℂ) => (-p.1, (26 / 5 : ℂ) - Complex.conjCLE p.2) from
      funext fun p => rfl]
    exact contDiff_fst.neg.prodMk
      (contDiff_const.sub (Complex.conjCLE.contDiff.comp contDiff_snd))

theorem contDiff_leafCoord (b : Bool) (k : Fin 3) : ContDiff ℝ ∞ (leafCoord b k) :=
  (contDiff_stdFlip b).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

theorem slotRot_stdFlip_leafCoord (b : Bool) (k : Fin 3) (p : (ℝ × ℂ)) :
    slotRot k (stdFlip b (leafCoord b k p)) = p := by
  rw [leafCoord, stdFlip_stdFlip, slotRot_slotCoord]

theorem leafCoord_slotRot_stdFlip (b : Bool) (k : Fin 3) (p : (ℝ × ℂ)) :
    leafCoord b k (slotRot k (stdFlip b p)) = p := by
  simp only [leafCoord, slotRot, conj_slotDir_mul_cancel, Prod.mk.eta, stdFlip_stdFlip]

theorem leafCoord_mem_leafDomain (b : Bool) {k : Fin 3} {p : (ℝ × ℂ)} (hp : p ∈ farStrip k) :
    leafCoord b k p ∈ leafDomain := by
  obtain ⟨hh, a, c, d, e⟩ := hp
  rw [norm_sub_leafCentre] at e
  unfold slotRe at a c
  unfold slotIm at d
  set u := (starRingEnd ℂ) (slotDir k) * p.2
  have hn : ∀ z : ℂ, z.re = 26 / 5 - u.re → |z.im| = |u.im| →
      ‖z‖ < 3 ∨ (0 < z.re ∧ z.re < 7 / 2) := by
    intro z hz hzi
    by_cases h : 0 < z.re
    · exact Or.inr ⟨h, by linarith⟩
    · left
      have h2 := Complex.norm_le_abs_re_add_abs_im z
      rw [hzi] at h2
      have h4 : |z.re| < 11 / 10 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h5 : |u.im| < 11 / 5 := d
      by_contra h3
      have h6 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h7 : z.im ^ 2 = u.im ^ 2 := by rw [← sq_abs, hzi, sq_abs]
      nlinarith [abs_nonneg u.im, sq_abs u.im, sq_abs z.re, abs_nonneg z.re]
  have hre : (leafCoord b k p).2.re = 26 / 5 - u.re ∧ |(leafCoord b k p).2.im| = |u.im| ∧
      |(leafCoord b k p).1| = |p.1| ∧ ‖(leafCoord b k p).2‖ = ‖u - ((26 / 5 : ℝ) : ℂ)‖ := by
    have key : leafCoord b k p = stdFlip b (p.1, u) := rfl
    rw [key]
    clear_value u
    cases b
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stdFlip, norm_sub_rev, abs_neg]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [stdFlip]
      · simp [stdFlip]
      · simp [stdFlip]
      · have h : (starRingEnd ℂ) ((26 / 5 : ℝ) : ℂ) = ((26 / 5 : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [norm_sub_rev u, ← Complex.norm_conj (((26 / 5 : ℝ) : ℂ) - u), map_sub, h]
        simp [stdFlip]
  obtain ⟨r1, r2, r3, r4⟩ := hre
  refine ⟨?_, by rw [r4]; exact e⟩
  rcases hn _ r1 r2 with h | ⟨h, h'⟩
  · exact Or.inl ⟨r3.trans_lt hh, h⟩
  · exact Or.inr ⟨r3.trans_lt hh, h, h', r2.trans_lt d⟩

/-- The core of a leaf in the planar model lies in its strip. -/
theorem leafLoop_mem_farStrip (k : Fin 3) (u : ℝ) : leafLoop k u ∈ farStrip k := by
  have h : (starRingEnd ℂ) (slotDir k) * (leafLoop k u).2 =
      ((26 / 5 : ℝ) : ℂ) - Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I) := by
    show (starRingEnd ℂ) (slotDir k) * (leafCentre k + -slotDir k * _) = _
    rw [mul_add, leafCentre, mul_left_comm, mul_comm _ (slotDir k), slotDir_mul_conj, mul_one,
      ← mul_assoc, mul_neg, mul_comm _ (slotDir k), slotDir_mul_conj]
    ring
  refine ⟨by simp [leafLoop, loop], ?_, ?_, ?_, (leafLoop_mem k u).2 k⟩
  all_goals
    simp only [slotRe, slotIm, h, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · linarith [Real.cos_le_one (2 * Real.pi * u)]
  · linarith [Real.neg_one_le_cos (2 * Real.pi * u)]
  · rw [abs_lt]
    constructor <;>
      linarith [Real.sin_le_one (2 * Real.pi * u), Real.neg_one_le_sin (2 * Real.pi * u)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
  (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (n : Fin nn) (leafAt : Fin 3 → Fin nl)

open Classical in
/-- The star charts of the node `n` and of its leaves as one map of the planar model. -/
def planeMap (p : (ℝ × ℂ)) : M :=
  if p ∈ nodeDomain then χ (Sum.inr (Sum.inr n)) p
  else if h : ∃ k, p ∈ farStrip k then
    χ (Sum.inl (leafAt h.choose))
      (leafCoord (twist (ends (Sum.inr (Sum.inr (n, h.choose)))).1) h.choose p)
  else χ (Sum.inr (Sum.inr n)) p

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem planeMap_eq_node {p : (ℝ × ℂ)} (hp : p ∈ nodeDomain) :
    planeMap ends twist χ n leafAt p = χ (Sum.inr (Sum.inr n)) p := if_pos hp

variable {ends twist χ n leafAt}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
  (hslot : ∀ k, (ends (Sum.inl (leafAt k))).1 = (ends (Sum.inr (Sum.inr (n, k)))).1)

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M] in
include hslot in
/-- The other end of the band at a slot of the node is the leaf. -/
theorem eq_leaf_of_edge_eq {k : Fin 3} {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hy : y ≠ Sum.inr (Sum.inr (n, k)))
    (he : (ends y).1 = (ends (Sum.inr (Sum.inr (n, k)))).1) : y = Sum.inl (leafAt k) := by
  refine ends.injective (Prod.ext (he.trans (hslot k).symm) ?_)
  have h1 : (ends y).2 ≠ (ends (Sum.inr (Sum.inr (n, k)))).2 := fun h =>
    hy (ends.injective (Prod.ext he h))
  have h2 : (ends (Sum.inl (leafAt k))).2 ≠ (ends (Sum.inr (Sum.inr (n, k)))).2 := fun h =>
    Sum.inl_ne_inr (ends.injective (Prod.ext (hslot k) h))
  revert h1 h2
  cases (ends y).2 <;> cases (ends (Sum.inl (leafAt k))).2 <;>
    cases (ends (Sum.inr (Sum.inr (n, k)))).2 <;> simp

include h hslot in
/-- Around the band and the leaf at a slot the map is the star chart of the leaf. -/
theorem planeMap_eq_leaf {k : Fin 3} {p : (ℝ × ℂ)} (hp : p ∈ farStrip k) :
    planeMap ends twist χ n leafAt p = χ (Sum.inl (leafAt k))
      (leafCoord (twist (ends (Sum.inr (Sum.inr (n, k)))).1) k p) := by
  by_cases hn : p ∈ nodeDomain
  · rw [planeMap_eq_node _ _ _ _ _ hn]
    refine (h.2.2.2.2.2.2.1 (Sum.inr (Sum.inr n)) (Sum.inl (leafAt k)) p _ hn
      (leafCoord_mem_leafDomain _ hp)).2 (Or.inr ⟨Sum.inr (Sum.inr (n, k)), Sum.inl (leafAt k),
        Sum.inr_ne_inl, (hslot k).symm, rfl, rfl,
        (p.1, (starRingEnd ℂ) (slotDir k) * p.2),
        ⟨hp.1, hp.2.1, slotRe_lt_of_mem_nodeDomain hp hn, hp.2.2.2.1⟩,
        (slotRot_slotCoord k p).symm, ?_⟩)
    exact (slotRot_zero _).symm
  · have hex : ∃ k, p ∈ farStrip k := ⟨k, hp⟩
    rw [planeMap, if_neg hn, dif_pos hex, eq_of_mem_farStrip hex.choose_spec hp]

include h hslot in
/-- The map is smooth on the model. -/
theorem contMDiffAt_planeMap {p : (ℝ × ℂ)} (hp : p ∈ planeModel) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ (planeMap ends twist χ n leafAt) p := by
  rcases mem_nodeDomain_or_farStrip hp with hn | ⟨k, hk⟩
  · exact ((h.1 (Sum.inr (Sum.inr n))).contMDiffAt
      (isOpen_nodeDomain.mem_nhds hn)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_nodeDomain.mem_nhds hn) fun y hy => planeMap_eq_node _ _ _ _ _ hy)
  · refine (((h.1 (Sum.inl (leafAt k))).contMDiffAt
      (isOpen_leafDomain.mem_nhds (leafCoord_mem_leafDomain _ hk))).comp p
        (contDiff_leafCoord _ k).contMDiff.contMDiffAt).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_farStrip k).mem_nhds hk) fun y hy => planeMap_eq_leaf h hslot hy)

include h hslot in
/-- The map is injective on the model. -/
theorem injOn_planeMap : InjOn (planeMap ends twist χ n leafAt) planeModel := by
  have hedge := fun {k y} => eq_leaf_of_edge_eq (k := k) (y := y) hslot
  have hnode : ∀ p ∈ nodeDomain, ∀ p' ∈ nodeDomain,
      χ (Sum.inr (Sum.inr n)) p = χ (Sum.inr (Sum.inr n)) p' → p = p' := by
    intro p hp p' hp' he
    rcases (h.2.2.2.2.2.2.1 (Sum.inr (Sum.inr n)) (Sum.inr (Sum.inr n)) p p' hp hp').1 he with ⟨-,
        e⟩ | ⟨x, y, hxy, hed, hx, hy, -⟩
    · exact e
    · rcases x with l | d | ⟨v, k⟩ <;> simp [endConstituent] at hx
      obtain rfl : n = v := hx.symm
      rw [hedge (Ne.symm hxy) hed.symm] at hy
      simp [endConstituent] at hy
  have hmix : ∀ p ∈ nodeDomain, ∀ k, ∀ p' ∈ farStrip k,
      χ (Sum.inr (Sum.inr n)) p = χ (Sum.inl (leafAt k))
        (leafCoord (twist (ends (Sum.inr (Sum.inr (n, k)))).1) k p') → p = p' := by
    intro p hp k p' hp' he
    rcases (h.2.2.2.2.2.2.1 (Sum.inr (Sum.inr n)) (Sum.inl (leafAt k)) p _ hp
      (leafCoord_mem_leafDomain _ hp')).1 he with
      ⟨e, -⟩ | ⟨x, y, hxy, hed, hx, hy, q, -, rfl, e2⟩
    · exact absurd e Sum.inr_ne_inl
    · rcases x with l | d | ⟨v, j⟩ <;> simp [endConstituent] at hx
      obtain rfl : n = v := hx.symm
      have hy1 := hedge (Ne.symm hxy) hed.symm
      rcases y with l | d | ⟨v, i⟩ <;> simp [endConstituent] at hy
      subst hy
      rw [Sum.inl.injEq] at hy1
      have hjk : j = k := by
        have h1 := hslot j
        rw [← hy1, hslot k] at h1
        by_contra hne
        refine Sum.inr_ne_inl (hedge (k := k) (y := Sum.inr (Sum.inr (n, j))) (fun e => hne ?_)
            h1.symm)
        simpa using e
      subst hjk
      have e3 : slotRot 0 (stdFlip (twist (ends (Sum.inr (Sum.inr (n, j)))).1) q) =
          leafCoord (twist (ends (Sum.inr (Sum.inr (n, j)))).1) j p' := e2.symm
      rw [slotRot_zero] at e3
      calc slotRot (endSlot (Sum.inr (Sum.inr (n, j)) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)) q
          = slotRot j q := rfl
        _ = p' := by
          rw [← stdFlip_stdFlip (twist (ends (Sum.inr (Sum.inr (n, j)))).1) q, e3,
            slotRot_stdFlip_leafCoord]
  have hfar : ∀ k, ∀ p ∈ farStrip k, ∀ l, ∀ p' ∈ farStrip l,
      χ (Sum.inl (leafAt k)) (leafCoord (twist (ends (Sum.inr (Sum.inr (n, k)))).1) k p) =
        χ (Sum.inl (leafAt l)) (leafCoord (twist (ends (Sum.inr (Sum.inr (n, l)))).1) l p') →
      p = p' := by
    intro k p hp l p' hp' he
    rcases (h.2.2.2.2.2.2.1 _ _ _ _ (leafCoord_mem_leafDomain _ hp)
      (leafCoord_mem_leafDomain _ hp')).1 he with ⟨e, e'⟩ | ⟨x, y, hxy, hed, hx, hy, -⟩
    · have hkl : k = l := by
        have h1 := hslot k
        rw [Sum.inl.inj e, hslot l] at h1
        by_contra hne
        have := hedge (k := k) (y := Sum.inr (Sum.inr (n, l)))
          (fun e => hne (Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj e))).2.symm) h1
        exact Sum.inr_ne_inl this
      subst hkl
      rw [← slotRot_stdFlip_leafCoord (twist (ends (Sum.inr (Sum.inr (n, k)))).1) k p, e',
        slotRot_stdFlip_leafCoord]
    · rcases x with a | d | ⟨v, i⟩ <;> simp [endConstituent] at hx
      rcases y with b | d | ⟨v, i⟩ <;> simp [endConstituent] at hy
      subst hx hy
      have := hedge (k := k) (y := Sum.inl (leafAt l)) Sum.inl_ne_inr (hed.symm.trans (hslot k))
      exact absurd this.symm hxy
  intro p hp p' hp' he
  rcases mem_nodeDomain_or_farStrip hp with hn | ⟨k, hk⟩ <;>
    rcases mem_nodeDomain_or_farStrip hp' with hn' | ⟨l, hl⟩
  · rw [planeMap_eq_node _ _ _ _ _ hn, planeMap_eq_node _ _ _ _ _ hn'] at he
    exact hnode p hn p' hn' he
  · rw [planeMap_eq_node _ _ _ _ _ hn, planeMap_eq_leaf h hslot hl] at he
    exact hmix p hn l p' hl he
  · rw [planeMap_eq_leaf h hslot hk, planeMap_eq_node _ _ _ _ _ hn'] at he
    exact (hmix p' hn' k p hk he.symm).symm
  · rw [planeMap_eq_leaf h hslot hk, planeMap_eq_leaf h hslot hl] at he
    exact hfar k p hk l p' hl he

include h in
/-- The differential of a star chart is bijective. -/
theorem bijective_mfderiv_chart (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {q : (ℝ × ℂ)}
    (hq : q ∈ chartDomain c) : Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (χ c) q) := by
  obtain ⟨A, hA, -⟩ := (h.2.1 c q hq).2
  have he : (⇑(mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (χ c) q)) = ⇑A := funext fun v => (hA v).symm
  rw [he]
  exact A.bijective

include h hslot in
/-- The differential of the map is bijective on the model. -/
theorem bijective_mfderiv_planeMap {p : (ℝ × ℂ)} (hp : p ∈ planeModel) :
    Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (planeMap ends twist χ n leafAt) p) := by
  rcases mem_nodeDomain_or_farStrip hp with hn | ⟨k, hk⟩
  · have he : planeMap ends twist χ n leafAt =ᶠ[𝓝 p] χ (Sum.inr (Sum.inr n)) :=
      eventually_of_mem (isOpen_nodeDomain.mem_nhds hn) fun y hy =>
        planeMap_eq_node ends twist χ n leafAt hy
    rw [he.mfderiv_eq]
    exact bijective_mfderiv_chart h _ hn
  · set b := twist (ends (Sum.inr (Sum.inr (n, k)))).1
    set c : Fin nl ⊕ Fin nd ⊕ Fin nn := Sum.inl (leafAt k)
    have he : planeMap ends twist χ n leafAt =ᶠ[𝓝 p] χ c ∘ leafCoord b k :=
      eventually_of_mem ((isOpen_farStrip k).mem_nhds hk) fun y hy => planeMap_eq_leaf h hslot hy
    rw [he.mfderiv_eq,
      mfderiv_comp p (((h.1 c).contMDiffAt
        (isOpen_leafDomain.mem_nhds (leafCoord_mem_leafDomain b hk))).mdifferentiableAt (by simp))
        ((contDiff_leafCoord b k).contMDiff.mdifferentiableAt (by simp))]
    refine (bijective_mfderiv_chart h c (leafCoord_mem_leafDomain b hk)).comp ?_
    rw [mfderiv_eq_fderiv]
    have hg : ContDiff ℝ ∞ fun q : (ℝ × ℂ) => slotRot k (stdFlip b q) :=
      (contDiff_slotRot k).comp (contDiff_stdFlip b)
    have h1 := ((hg.differentiable (by simp) (leafCoord b k p)).hasFDerivAt.comp p
      ((contDiff_leafCoord b k).differentiable (by simp) p).hasFDerivAt).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq
        (Eventually.of_forall fun y => slotRot_stdFlip_leafCoord b k y))
    have hinj : Function.Injective (fderiv ℝ (leafCoord b k) p) := fun v w hvw => by
      have := congrArg (fderiv ℝ (fun q : (ℝ × ℂ) => slotRot k (stdFlip b q)) (leafCoord b k p)) hvw
      have hv := congrArg (fun L : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) => L v) h1
      have hw := congrArg (fun L : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) => L w) h1
      exact hv.symm.trans (this.trans hw)
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (leafCoord b k) p).toLinearMap) hinj⟩

include h hslot in
/-- The image of the model lies in the union of the images of the star charts. -/
theorem planeMap_mem_iUnion {p : (ℝ × ℂ)} (hp : p ∈ planeModel) :
    planeMap ends twist χ n leafAt p ∈ ⋃ c, χ c '' chartDomain c := by
  rcases mem_nodeDomain_or_farStrip hp with hn | ⟨k, hk⟩
  · rw [planeMap_eq_node _ _ _ _ _ hn]
    exact mem_iUnion.2 ⟨Sum.inr (Sum.inr n), mem_image_of_mem _ hn⟩
  · rw [planeMap_eq_leaf h hslot hk]
    exact mem_iUnion.2 ⟨Sum.inl (leafAt k), mem_image_of_mem _ (leafCoord_mem_leafDomain _ hk)⟩

end Manifold3.KKT.NormalForm

end
