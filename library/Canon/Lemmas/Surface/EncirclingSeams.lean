/-
Seams of the standard pair of pants one of which goes around both holes.
-/
import Canon.Lemmas.Surface.HalfTwistModel
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Seams around both holes

The segments from the left hole to the right one and to the outer circle, and an arc from the
right hole around both holes to the outer circle, are seams of the standard pair of pants.  The
loop they form winds around a hole, so they do not bound a triangle: no continuous map of the
standard pair of pants into itself which permutes the three lowest points carries the standard
seams onto them.

## Main results

* `Surface.Planar.isPantsSeams_encirclingSeams`.
* `Surface.PantsModel.image_standardSeams_ne_encirclingSeams`.
-/

open Metric Set

noncomputable section

namespace Surface.Planar

/-- The number clamped to the unit interval. -/
def clamp (v : ℝ) : ℝ :=
  max 0 (min 1 v)

theorem clamp_mem (v : ℝ) : clamp v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_of_le_zero {v : ℝ} (h : v ≤ 0) : clamp v = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clamp_of_one_le {v : ℝ} (h : 1 ≤ v) : clamp v = 1 := by
  rw [clamp, min_eq_left h, max_eq_right zero_le_one]

theorem clamp_of_mem {v : ℝ} (h : v ∈ Icc (0 : ℝ) 1) : clamp v = v := by
  rw [clamp, min_eq_right h.2, max_eq_right h.1]

theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

/-- The path from the right hole below it, up around both holes and down to the outer circle,
through the corners `(1.7, -0.5)`, `(1.7, 0.7)`, `(-1.7, 0.7)` and `(-1.7, -0.5)`. -/
def encirclingPath (u : ℝ) : ℂ :=
  ⟨1 + 7 / 10 * clamp u - 17 / 5 * clamp (u - 2) + 17 / 10 * clamp (u - 4),
    -1 / 2 + 6 / 5 * clamp (u - 1) - 6 / 5 * clamp (u - 3) - 3 / 2 * clamp (u - 4)⟩

/-- The arc from the right hole around both holes to the outer circle. -/
def encirclingArc : Set ℂ :=
  encirclingPath '' Icc 0 5

/-- The seams with the arc around both holes in place of the segment from the right hole to the
outer circle. -/
def encirclingSeams : Set (Set ℂ) :=
  {segment ℝ leftPoint rightPoint, segment ℝ leftPoint outerPoint, encirclingArc}

theorem continuous_encirclingPath : Continuous encirclingPath := by
  have h := continuous_clamp
  unfold encirclingPath
  exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun u : ℝ =>
    ((1 + 7 / 10 * clamp u - 17 / 5 * clamp (u - 2) + 17 / 10 * clamp (u - 4) : ℝ),
      (-1 / 2 + 6 / 5 * clamp (u - 1) - 6 / 5 * clamp (u - 3) - 3 / 2 * clamp (u - 4) : ℝ)))

/-- The five straight pieces of the path. -/
theorem encirclingPath_cases {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 5) :
    (u ≤ 1 ∧ (encirclingPath u).re = 1 + 7 / 10 * u ∧ (encirclingPath u).im = -1 / 2) ∨
    (1 ≤ u ∧ u ≤ 2 ∧ (encirclingPath u).re = 17 / 10 ∧
      (encirclingPath u).im = -1 / 2 + 6 / 5 * (u - 1)) ∨
    (2 ≤ u ∧ u ≤ 3 ∧ (encirclingPath u).re = 17 / 10 - 17 / 5 * (u - 2) ∧
      (encirclingPath u).im = 7 / 10) ∨
    (3 ≤ u ∧ u ≤ 4 ∧ (encirclingPath u).re = -17 / 10 ∧
      (encirclingPath u).im = 7 / 10 - 6 / 5 * (u - 3)) ∨
    (4 ≤ u ∧ (encirclingPath u).re = -17 / 10 + 17 / 10 * (u - 4) ∧
      (encirclingPath u).im = -1 / 2 - 3 / 2 * (u - 4)) := by
  obtain ⟨h0, h5⟩ := hu
  simp only [encirclingPath]
  rcases le_total u 1 with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    rw [clamp_of_mem ⟨h0, h1⟩, clamp_of_le_zero (v := u - 1) (by linarith),
      clamp_of_le_zero (v := u - 2) (by linarith), clamp_of_le_zero (v := u - 3) (by linarith),
      clamp_of_le_zero (v := u - 4) (by linarith)]
    constructor <;> ring
  rw [clamp_of_one_le h1]
  rcases le_total u 2 with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
    rw [clamp_of_mem (v := u - 1) ⟨by linarith, by linarith⟩,
      clamp_of_le_zero (v := u - 2) (by linarith), clamp_of_le_zero (v := u - 3) (by linarith),
      clamp_of_le_zero (v := u - 4) (by linarith)]
    constructor <;> ring
  rw [clamp_of_one_le (v := u - 1) (by linarith)]
  rcases le_total u 3 with h3 | h3
  · refine Or.inr (Or.inr (Or.inl ⟨h2, h3, ?_⟩))
    rw [clamp_of_mem (v := u - 2) ⟨by linarith, by linarith⟩,
      clamp_of_le_zero (v := u - 3) (by linarith), clamp_of_le_zero (v := u - 4) (by linarith)]
    constructor <;> ring
  rw [clamp_of_one_le (v := u - 2) (by linarith)]
  rcases le_total u 4 with h4 | h4
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, ?_⟩)))
    rw [clamp_of_mem (v := u - 3) ⟨by linarith, by linarith⟩,
      clamp_of_le_zero (v := u - 4) (by linarith)]
    constructor <;> ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, ?_⟩)))
    rw [clamp_of_one_le (v := u - 3) (by linarith),
      clamp_of_mem (v := u - 4) ⟨by linarith, by linarith⟩]
    constructor <;> ring

theorem injOn_encirclingPath : InjOn encirclingPath (Icc 0 5) := by
  intro u hu v hv h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rcases encirclingPath_cases hu with ⟨a, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ |
      ⟨a, e, f⟩ <;>
    rcases encirclingPath_cases hv with ⟨c, g, k⟩ | ⟨c, d, g, k⟩ | ⟨c, d, g, k⟩ | ⟨c, d, g, k⟩ |
      ⟨c, g, k⟩ <;>
    linarith [hu.1, hu.2, hv.1, hv.2]

theorem encirclingPath_zero : encirclingPath 0 = rightPoint := by
  rcases encirclingPath_cases (u := 0) (by norm_num) with
    ⟨-, e, f⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> try linarith
  apply Complex.ext <;> simp [e, f, rightPoint]
  norm_num

theorem encirclingPath_five : encirclingPath 5 = outerPoint := by
  rcases encirclingPath_cases (u := 5) (by norm_num) with
    ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨-, e, f⟩ <;> try linarith
  apply Complex.ext <;> simp [e, f, outerPoint] <;> norm_num

theorem rightPoint_mem_encirclingArc : rightPoint ∈ encirclingArc :=
  ⟨0, by norm_num, encirclingPath_zero⟩

theorem outerPoint_mem_encirclingArc : outerPoint ∈ encirclingArc :=
  ⟨5, by norm_num, encirclingPath_five⟩

theorem encirclingPath_mem_open {u : ℝ} (h0 : 0 < u) (h5 : u < 5) :
    encirclingPath u ∈ openHoledDisc 2 pantsHoles := by
  rcases encirclingPath_cases ⟨h0.le, h5.le⟩ with
      ⟨a, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, e, f⟩ <;>
    refine sq_bounds ?_ ?_ ?_ <;> rw [e, f] <;> nlinarith

theorem isPantsArc_encirclingArc : IsPantsArc encirclingArc rightPoint outerPoint := by
  have hmem : ∀ t : unitInterval, 5 * (t : ℝ) ∈ Icc (0 : ℝ) 5 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  refine ⟨fun t => encirclingPath (5 * (t : ℝ)), ?_, ?_, by simp [encirclingPath_zero],
    by simp [encirclingPath_five], fun t ht0 ht1 => ?_⟩
  · refine (Continuous.isClosedEmbedding
      (continuous_encirclingPath.comp (by fun_prop)) fun s t h => ?_).isEmbedding
    have := injOn_encirclingPath (hmem s) (hmem t) h
    exact Subtype.ext (by linarith)
  · refine subset_antisymm (range_subset_iff.2 fun t => mem_image_of_mem _ (hmem t)) ?_
    rintro _ ⟨u, ⟨h0, h5⟩, rfl⟩
    exact ⟨⟨u / 5, by linarith, by linarith⟩, congrArg encirclingPath (by ring)⟩
  · have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht0 (Subtype.ext e.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht1 (Subtype.ext e)
    exact encirclingPath_mem_open (by linarith) (by linarith)

/-- The three arcs are seams. -/
theorem isPantsSeams_encirclingSeams : IsPantsSeams encirclingSeams := by
  refine ⟨_, _, _, isPantsArc_leftRight, isPantsArc_leftOuter, isPantsArc_encirclingArc,
    ?_, ?_, ?_, rfl⟩
  · refine subset_antisymm ?_ (singleton_subset_iff.2
      ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    rintro z ⟨ha, hb⟩
    rw [segment_eq_image_lineMap] at ha hb
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := ha
    obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := hb
    rw [Complex.ext_iff] at h
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h
    rw [mem_singleton_iff, Complex.ext_iff]
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint]
    obtain ⟨h₁, h₂⟩ := h
    constructor <;> nlinarith
  all_goals
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨right_mem_segment ℝ _ _,
      by first | exact rightPoint_mem_encirclingArc | exact outerPoint_mem_encirclingArc⟩)
    rintro z ⟨ha, u, hu, rfl⟩
    rw [segment_eq_image_lineMap] at ha
    obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := ha
    rw [Complex.ext_iff] at h
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [mem_singleton_iff, Complex.ext_iff]
    simp [rightPoint, outerPoint]
    rcases encirclingPath_cases hu with
      ⟨a, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, e, f⟩ <;>
      constructor <;> linarith [hu.1, hu.2]

/-- The translated arc avoids the half line from `0` through `1 - i`. -/
theorem mul_mem_slitPlane {z : ℂ} (hz : z ∈ encirclingArc) :
    (-1 - Complex.I) * (z + 1) ∈ Complex.slitPlane := by
  obtain ⟨u, hu, rfl⟩ := hz
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im]
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  rcases encirclingPath_cases hu with
      ⟨a, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, e, f⟩ <;>
    rw [e, f] at h₁ h₂ <;> linarith [hu.1, hu.2]

end Surface.Planar

namespace Surface.PantsModel

open Planar

/-- A continuous logarithm along an image of a segment changes as a branch of the logarithm
does. -/
theorem log_sub_eq {g W : ℂ → ℂ} (hg : Continuous g) (hgW : ∀ z, Complex.exp (g z) = W z)
    {K : Set ℂ} {B : ℂ → ℂ} (hB : ContinuousOn B K) (hBK : ∀ w ∈ K, Complex.exp (B w) = w)
    {a b : ℂ} (hK : ∀ z ∈ segment ℝ a b, W z ∈ K) :
    g b - g a = B (W b) - B (W a) := by
  have hW : Continuous W := by
    rw [show W = fun z => Complex.exp (g z) from funext fun z => (hgW z).symm]
    exact Complex.continuous_exp.comp hg
  have hcover := Complex.isCoveringMap_exp
  have he := hcover.eqOn_of_comp_eqOn (s := segment ℝ a b) (convex_segment a b).isPreconnected
    (g₁ := g) (g₂ := fun z => B (W z) + (g a - B (W a))) hg.continuousOn
    ((hB.comp hW.continuousOn fun z hz => hK z hz).add continuousOn_const)
    (fun z hz => Subtype.ext (by
      show Complex.exp (g z) = Complex.exp (B (W z) + (g a - B (W a)))
      rw [Complex.exp_add, Complex.exp_sub, hBK _ (hK z hz),
        hBK _ (hK a (left_mem_segment ℝ a b)), hgW, hgW,
        div_self (hgW a ▸ Complex.exp_ne_zero _), mul_one]))
    (left_mem_segment ℝ a b) (by ring)
  have := he (right_mem_segment ℝ a b)
  rw [this]
  ring

/-- No continuous map of the model which permutes the lowest points carries the standard seams
onto the seams around both holes. -/
theorem image_standardSeams_ne_encirclingSeams {χ : ℂ → Pants}
    (hc : ContinuousOn χ (holedDisc 2 pantsHoles)) (hinj : InjOn χ (vertices 2 pantsHoles))
    (hv : MapsTo χ (vertices 2 pantsHoles) eSurface.markedPoints) :
    (fun s => χ '' s) '' standardSeams ≠ (fun s => lift '' s) '' encirclingSeams := by
  intro hT
  -- the filled triangle, parametrised by the plane
  let Δ : ℂ → ℂ := fun z =>
    AffineMap.lineMap leftPoint (AffineMap.lineMap rightPoint outerPoint (clamp z.im) : ℂ)
      (clamp z.re)
  have hΔc : Continuous Δ := by
    have h := continuous_clamp
    simp only [Δ, AffineMap.lineMap_apply_module]
    fun_prop
  have hΔ : ∀ z, Δ z ∈ holedDisc 2 pantsHoles := by
    intro z
    obtain ⟨hu0, hu1⟩ := clamp_mem z.re
    obtain ⟨hv0, hv1⟩ := clamp_mem z.im
    have him : (Δ z).im ≤ -1 / 2 := by
      simp [Δ, AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint]
      nlinarith [mul_nonneg hu0 hv0]
    have hball : ∀ w ∈ ({leftPoint, rightPoint, outerPoint} : Set ℂ), w ∈ closedBall (0 : ℂ) 2 := by
      intro w hw
      have h := (vertices_subset (vertices_eq ▸ show w ∈ ({outerPoint, leftPoint, rightPoint} :
        Set ℂ) by simp at hw ⊢; tauto)).1
      rw [carrier_eq] at h
      exact h.1
    refine ⟨(convex_closedBall 0 2).lineMap_mem (hball _ (by simp))
      ((convex_closedBall 0 2).lineMap_mem (hball _ (by simp)) (hball _ (by simp))
        (clamp_mem z.im)) (clamp_mem z.re), ?_⟩
    simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop,
      mem_ball, dist_eq_norm, not_exists, not_and, not_lt]
    intro a ha
    have h := Complex.abs_im_le_norm (Δ z - a)
    rcases ha with rfl | rfl <;>
      simp [abs_of_nonpos (a := (Δ z).im) (by linarith)] at h ⊢ <;> linarith
  -- its image, moved so that the left hole is about the origin, and a logarithm
  let W : ℂ → ℂ := fun z => (χ (Δ z) : ℂ) + 1
  have hW0 : ∀ z, W z ≠ 0 := by
    intro z h
    have hm : (χ (Δ z) : ℂ) ∈ holedDisc 2 pantsHoles := carrier_eq.subset (χ (Δ z)).2
    refine hm.2 ?_
    simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop,
      mem_ball, dist_eq_norm]
    exact ⟨-1, Or.inl rfl, by rw [sub_neg_eq_add]; simp only [W] at h; rw [h]; simp⟩
  have hWc : Continuous W :=
    (continuous_subtype_val.comp (hc.comp_continuous hΔc hΔ)).add continuous_const
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z => ⟨W z, hW0 z⟩, hWc.subtype_mk _⟩ : C(ℂ, {z : ℂ // z ≠ 0})) 0
    (Complex.log (W 0)) (Subtype.ext (Complex.exp_log (hW0 0)))
  have hGW : ∀ z, Complex.exp (G z) = W z := fun z => congrArg Subtype.val (congrFun hG z)
  -- the three changes of the logarithm along the seams
  let B : ℂ → ℂ := fun w => Complex.log ((-1 - Complex.I) * w) - Complex.log (-1 - Complex.I)
  have hc0 : (-1 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  let δ : ℂ → ℂ → ℂ := fun p q =>
    if p = leftPoint then
      (if q = rightPoint then Complex.log (rightPoint + 1) - Complex.log (leftPoint + 1)
        else Complex.log (outerPoint + 1) - Complex.log (leftPoint + 1))
    else if p = rightPoint then
      (if q = leftPoint then Complex.log (leftPoint + 1) - Complex.log (rightPoint + 1)
        else B (outerPoint + 1) - B (rightPoint + 1))
    else
      (if q = leftPoint then Complex.log (leftPoint + 1) - Complex.log (outerPoint + 1)
        else B (rightPoint + 1) - B (outerPoint + 1))
  have hLR : leftPoint ≠ rightPoint := fun e => by
    have := congrArg Complex.re e
    simp [leftPoint, rightPoint] at this
    norm_num at this
  have hLO : leftPoint ≠ outerPoint := fun e => by
    have := congrArg Complex.re e
    simp [leftPoint, outerPoint] at this
  have hRO : rightPoint ≠ outerPoint := fun e => by
    have := congrArg Complex.re e
    simp [rightPoint, outerPoint] at this
  have edge : ∀ {a b : ℂ}, a ≠ b → a ∈ vertices 2 pantsHoles → b ∈ vertices 2 pantsHoles →
      segment ℝ a b ∈ standardSeams → ∀ {a' b' : ℂ}, Δ a' = a → Δ b' = b →
      Δ '' segment ℝ a' b' ⊆ segment ℝ a b → G b' - G a' = δ (χ a) (χ b) := by
    intro a b hab ha hb hs a' b' ha' hb' hsub
    obtain ⟨A, hA, he⟩ : χ '' segment ℝ a b ∈ (fun s => lift '' s) '' encirclingSeams :=
      hT ▸ mem_image_of_mem _ hs
    have hval : ∀ z ∈ segment ℝ a b, (χ z : ℂ) ∈ A := by
      intro z hz
      obtain ⟨w, hw, hwe⟩ : χ z ∈ lift '' A := he.symm.subset (mem_image_of_mem χ hz)
      rw [← hwe, val_lift ((seams_subset isPantsSeams_encirclingSeams hA).1 hw)]
      exact hw
    have hK : ∀ z ∈ segment ℝ a' b', W z ∈ (fun w => w + 1) '' A := fun z hz =>
      mem_image_of_mem _ (hval _ (hsub (mem_image_of_mem Δ hz)))
    have hWa : W a' = (χ a : ℂ) + 1 := by simp [W, ha']
    have hWb : W b' = (χ b : ℂ) + 1 := by simp [W, hb']
    have hp := hval a (left_mem_segment ℝ a b)
    have hq := hval b (right_mem_segment ℝ a b)
    have hpv : (χ a : ℂ) ∈ vertices 2 pantsHoles := hv ha
    have hqv : (χ b : ℂ) ∈ vertices 2 pantsHoles := hv hb
    have hpq : (χ a : ℂ) ≠ χ b := fun h => hab (hinj ha hb (Subtype.ext h))
    rw [vertices_eq] at hpv hqv
    simp only [mem_insert_iff, mem_singleton_iff] at hpv hqv
    have him : ∀ {p q : ℂ}, p.im ≤ -1 / 2 → q.im ≤ -1 / 2 → ∀ w ∈ segment ℝ p q,
        w + 1 ∈ Complex.slitPlane := fun {p q} h h' w hw => Or.inr (by
      have : w.im ≤ -1 / 2 := (convex_halfSpace_im_le (-1 / 2 : ℝ)).segment_subset h h' hw
      simp only [Complex.add_im, Complex.one_im, add_zero]
      linarith)
    simp only [encirclingSeams, mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · rw [log_sub_eq G.continuous hGW (B := Complex.log) (fun w hw => ?_) (fun w hw => ?_) hK,
        hWa, hWb]
      · obtain ⟨pa, pb⟩ : ((χ a : ℂ) = leftPoint ∨ (χ a : ℂ) = rightPoint) ∧
            ((χ b : ℂ) = leftPoint ∨ (χ b : ℂ) = rightPoint) := by
          have hno : outerPoint ∉ segment ℝ leftPoint rightPoint := fun h => by
            rw [segment_eq_image_lineMap] at h
            obtain ⟨t, -, ht⟩ := h
            have := congrArg Complex.im ht
            simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at this
            nlinarith
          exact ⟨hpv.resolve_left fun e => hno (e ▸ hp),
            hqv.resolve_left fun e => hno (e ▸ hq)⟩
        rcases pa with pa | pa <;> rcases pb with pb | pb <;>
          simp [pa, pb] at hpq <;> simp [δ, pa, pb, hLR.symm]
      all_goals
        obtain ⟨v, hv', rfl⟩ := hw
        have hs' := him (by simp [leftPoint]; norm_num) (by simp [rightPoint]; norm_num) v hv'
      · exact (continuousAt_clog hs').continuousWithinAt
      · exact Complex.exp_log (Complex.slitPlane_ne_zero hs')
    · rw [log_sub_eq G.continuous hGW (B := Complex.log) (fun w hw => ?_) (fun w hw => ?_) hK,
        hWa, hWb]
      · obtain ⟨pa, pb⟩ : ((χ a : ℂ) = outerPoint ∨ (χ a : ℂ) = leftPoint) ∧
            ((χ b : ℂ) = outerPoint ∨ (χ b : ℂ) = leftPoint) := by
          have hno : rightPoint ∉ segment ℝ leftPoint outerPoint := fun h => by
            rw [segment_eq_image_lineMap] at h
            obtain ⟨t, -, ht⟩ := h
            have h1 := congrArg Complex.re ht
            have h2 := congrArg Complex.im ht
            simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h1 h2
            nlinarith
          refine ⟨?_, ?_⟩
          · rcases hpv with h | h | h
            exacts [Or.inl h, Or.inr h, absurd (h ▸ hp) hno]
          · rcases hqv with h | h | h
            exacts [Or.inl h, Or.inr h, absurd (h ▸ hq) hno]
        rcases pa with pa | pa <;> rcases pb with pb | pb <;>
          simp [pa, pb] at hpq <;> simp [δ, pa, pb, hLO.symm, hRO.symm]
      all_goals
        obtain ⟨v, hv', rfl⟩ := hw
        have hs' := him (by simp [leftPoint]; norm_num) (by simp [outerPoint]; norm_num) v hv'
      · exact (continuousAt_clog hs').continuousWithinAt
      · exact Complex.exp_log (Complex.slitPlane_ne_zero hs')
    · rw [log_sub_eq G.continuous hGW (B := B) (fun w hw => ?_) (fun w hw => ?_) hK, hWa, hWb]
      · obtain ⟨pa, pb⟩ : ((χ a : ℂ) = outerPoint ∨ (χ a : ℂ) = rightPoint) ∧
            ((χ b : ℂ) = outerPoint ∨ (χ b : ℂ) = rightPoint) := by
          have hno : leftPoint ∉ encirclingArc := by
            rintro ⟨u, hu, h⟩
            have h1 := congrArg Complex.re h
            have h2 := congrArg Complex.im h
            simp [leftPoint] at h1 h2
            rcases encirclingPath_cases hu with
                ⟨a, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, e, f⟩ <;>
              linarith [hu.1, hu.2]
          refine ⟨?_, ?_⟩
          · rcases hpv with h | h | h
            exacts [Or.inl h, absurd (h ▸ hp) hno, Or.inr h]
          · rcases hqv with h | h | h
            exacts [Or.inl h, absurd (h ▸ hq) hno, Or.inr h]
        rcases pa with pa | pa <;> rcases pb with pb | pb <;>
          simp [pa, pb] at hpq <;>
            simp [δ, pa, pb, hLR.symm, hLO.symm, hRO.symm]
      all_goals
        obtain ⟨v, hv', rfl⟩ := hw
        have hs' := mul_mem_slitPlane hv'
      · exact (((continuousAt_clog hs').comp (continuousAt_id.const_mul _)).sub
          continuousAt_const).continuousWithinAt
      · rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero hs'),
          Complex.exp_log hc0, mul_div_cancel_left₀ _ hc0]
  have hseg : ∀ {p q : ℂ}, ∀ z ∈ segment ℝ p q,
      (p.re = q.re → z.re = p.re) ∧ (p.im = q.im → z.im = p.im) := by
    intro p q z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact ⟨fun h => by simp [AffineMap.lineMap_apply_module, ← h]; ring,
      fun h => by simp [AffineMap.lineMap_apply_module, ← h]; ring⟩
  have hval : ∀ z : ℂ, (z.im = 0 → Δ z ∈ segment ℝ leftPoint rightPoint) ∧
      (z.re = 1 → Δ z ∈ segment ℝ rightPoint outerPoint) ∧
      (z.im = 1 → Δ z ∈ segment ℝ leftPoint outerPoint) ∧ (z.re = 0 → Δ z = leftPoint) := by
    intro z
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [Δ, h, clamp_of_le_zero le_rfl, clamp_of_one_le le_rfl,
        AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] <;>
      (rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ (clamp_mem _))
  have h1 := edge hLR (by simp [vertices_eq]) (by simp [vertices_eq]) (by simp [standardSeams])
    (a' := 0) (b' := 1) (by simp [Δ, clamp_of_le_zero])
    (by simp [Δ, clamp_of_le_zero, clamp_of_one_le])
    (image_subset_iff.2 fun z hz => (hval z).1 ((hseg z hz).2 (by simp)))
  have h2 := edge hRO (by simp [vertices_eq]) (by simp [vertices_eq]) (by simp [standardSeams])
    (a' := 1) (b' := 1 + Complex.I) (by simp [Δ, clamp_of_le_zero, clamp_of_one_le])
    (by simp [Δ, clamp_of_one_le])
    (image_subset_iff.2 fun z hz => (hval z).2.1
      (by simpa using (hseg z hz).1 (by simp)))
  have h3 := edge hLO (by simp [vertices_eq]) (by simp [vertices_eq]) (by simp [standardSeams])
    (a' := Complex.I) (b' := 1 + Complex.I) (by simp [Δ, clamp_of_le_zero])
    (by simp [Δ, clamp_of_one_le])
    (image_subset_iff.2 fun z hz => (hval z).2.2.1
      (by simpa using (hseg z hz).2 (by simp)))
  have h4 : G Complex.I - G 0 = 0 := by
    rw [log_sub_eq G.continuous hGW (a := (0 : ℂ)) (b := Complex.I) (K := {W 0})
      (B := fun _ => Complex.log (W 0)) continuousOn_const
      (fun w hw => by rw [hw]; exact Complex.exp_log (hW0 0)) fun z hz => ?_, sub_self]
    have hz0 : z.re = 0 := by simpa using (hseg z hz).1 (by simp)
    simp [W, (hval z).2.2.2 hz0, (hval 0).2.2.2 (by simp)]
  have hsum : δ (χ leftPoint) (χ rightPoint) + δ (χ rightPoint) (χ outerPoint) -
      δ (χ leftPoint) (χ outerPoint) = 0 := by
    rw [← h1, ← h2, ← h3]
    linear_combination h4
  -- the sum has a nonzero imaginary part
  have hmain : 0 < (Complex.log (rightPoint + 1) - Complex.log (outerPoint + 1) +
      B (outerPoint + 1) - B (rightPoint + 1)).im := by
    have e1 : -(Real.pi / 2) ≤ (rightPoint + 1).arg :=
      Complex.neg_pi_div_two_le_arg_iff.2 (Or.inl (by simp [rightPoint]))
    have e2 : (outerPoint + 1).arg < 0 := Complex.arg_neg_iff.2 (by simp [outerPoint])
    have e3 : ((-1 - Complex.I) * (rightPoint + 1)).arg < -(Real.pi / 2) :=
      not_le.1 fun h => by
        have := Complex.neg_pi_div_two_le_arg_iff.1 h
        simp [rightPoint] at this
        norm_num at this
    have e4 : Real.pi / 2 < ((-1 - Complex.I) * (outerPoint + 1)).arg :=
      not_le.1 fun h => by
        have := Complex.arg_le_pi_div_two_iff.1 h
        simp [outerPoint] at this
        norm_num at this
    simp [B, Complex.log_im]
    linarith [Real.pi_pos]
  have hperm : ∀ v ∈ ({leftPoint, rightPoint, outerPoint} : Set ℂ),
      (χ v : ℂ) = leftPoint ∨ (χ v : ℂ) = rightPoint ∨ (χ v : ℂ) = outerPoint := by
    intro v hv'
    have h : (χ v : ℂ) ∈ vertices 2 pantsHoles :=
      hv (vertices_eq ▸ by simp at hv' ⊢; tauto)
    rw [vertices_eq] at h
    simp at h
    tauto
  have hne : ∀ v w, v ∈ vertices 2 pantsHoles → w ∈ vertices 2 pantsHoles → v ≠ w →
      (χ v : ℂ) ≠ χ w := fun v w h h' hvw e => hvw (hinj h h' (Subtype.ext e))
  have n1 := hne _ _ (by simp [vertices_eq]) (by simp [vertices_eq]) hLR
  have n2 := hne _ _ (by simp [vertices_eq]) (by simp [vertices_eq]) hLO
  have n3 := hne _ _ (by simp [vertices_eq]) (by simp [vertices_eq]) hRO
  rcases hperm leftPoint (by simp) with p | p | p <;>
    rcases hperm rightPoint (by simp) with q | q | q <;>
    rcases hperm outerPoint (by simp) with r | r | r <;>
    simp [p, q, r] at n1 n2 n3 <;>
    simp [δ, p, q, r, hLR.symm, hLO.symm, hRO.symm] at hsum <;>
    (have := congrArg Complex.im hsum; simp at this hmain; linarith)

end Surface.PantsModel
