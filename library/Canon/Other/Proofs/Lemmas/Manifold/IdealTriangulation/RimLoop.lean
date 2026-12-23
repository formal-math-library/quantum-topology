import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimMatching
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Canon.Other.Proofs.Lemmas.Topology.CircleArcs
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Arcs across a triangle and the discs they cut off

The rim of the standard triangle is run periodically on the line, the `k`-th side over
`(k, k + 1)`. An arc across the triangle whose ends are at two times less than a period apart cuts
off a disc with the part of the rim between them; disjoint arcs do not interleave on the rim, and
two such discs are disjoint when neither part of the rim holds an end of the other arc.

## Main declarations

* `Canon.rimPeriodic`: the periodic rim.
* `Canon.IsFaceArc`: an arc across the triangle between two sides.
* `Canon.exists_disc_of_rim_ends`, `Canon.IsFaceArc.exists_disc`: the disc cut off.
* `Canon.IsFaceArc.exists_mem_of_interleaved`: arcs with interleaved ends meet.
* `Canon.IsFaceArc.disjoint_disc`: separated discs are disjoint.
-/

noncomputable section

open Set Metric Function Topology
open scoped Real

namespace Canon

/-- The rim of the standard triangle with period `3`, the `k`-th side over `(k, k + 1)`. -/
def rimPeriodic (t : ℝ) : EuclideanPlane := rimPath (3 * Int.fract (t / 3))

lemma continuous_rimPeriodic : Continuous rimPeriodic := by
  have h : Continuous ((fun s : ℝ => rimPath (3 * s)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (continuous_rimPath.comp (by fun_prop)).continuousOn
      (by simp [rimPath_three])
  exact h.comp (f := fun t : ℝ => t / 3) (by fun_prop)

lemma rimPeriodic_add_period (t : ℝ) (m : ℤ) : rimPeriodic (t + 3 * m) = rimPeriodic t := by
  rw [rimPeriodic, rimPeriodic, add_div, mul_div_cancel_left₀ _ (three_ne_zero (α := ℝ)),
    Int.fract_add_intCast]

lemma rimPeriodic_eq_rimPath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) : rimPeriodic t = rimPath t := by
  rcases ht.2.lt_or_eq with h | rfl
  · rw [rimPeriodic,
      Int.fract_eq_self.2 ⟨by linarith [ht.1], by rw [div_lt_one three_pos]; exact h⟩,
      mul_div_cancel₀ _ (three_ne_zero (α := ℝ))]
  · simp [rimPeriodic, rimPath_three]

lemma rimPeriodic_eq_iff {s t : ℝ} : rimPeriodic s = rimPeriodic t ↔ ∃ m : ℤ, s = t + 3 * m := by
  refine ⟨fun h => ?_, by rintro ⟨m, rfl⟩; exact rimPeriodic_add_period t m⟩
  have hI : ∀ x : ℝ, 3 * Int.fract (x / 3) ∈ Ico (0 : ℝ) 3 := fun x =>
    ⟨by linarith [Int.fract_nonneg (x / 3)], by linarith [Int.fract_lt_one (x / 3)]⟩
  have h' := injOn_rimPath (hI s) (hI t) h
  refine ⟨⌊s / 3⌋ - ⌊t / 3⌋, ?_⟩
  have hs := Int.floor_add_fract (s / 3)
  have ht := Int.floor_add_fract (t / 3)
  push_cast
  linarith

/-- Less than a period apart the rim passes no point twice. -/
lemma eq_of_rimPeriodic_eq {s t : ℝ} (h : |s - t| < 3)
    (e : rimPeriodic s = rimPeriodic t) : s = t := by
  obtain ⟨m, rfl⟩ := rimPeriodic_eq_iff.1 e
  rw [add_sub_cancel_left, abs_lt] at h
  have h₁ : (-1 : ℝ) < m := by linarith
  have h₂ : (m : ℝ) < 1 := by linarith
  norm_cast at h₁ h₂
  obtain rfl : m = 0 := by omega
  simp

lemma rimPeriodic_mem_boundary (t : ℝ) : rimPeriodic t ∈ stdTriangle \ stdTriangleInterior :=
  range_rimPath.subset (mem_image_of_mem _
    ⟨by linarith [Int.fract_nonneg (t / 3)], by linarith [Int.fract_lt_one (t / 3)]⟩)

/-- The rim passes every boundary point of the triangle in each period. -/
lemma exists_rimPeriodic_eq (a : ℝ) {z : EuclideanPlane}
    (hz : z ∈ stdTriangle \ stdTriangleInterior) : ∃ t ∈ Ico a (a + 3), rimPeriodic t = z := by
  obtain ⟨t, ht, rfl⟩ := range_rimPath.superset hz
  rw [← rimPeriodic_eq_rimPath ht]
  exact ⟨toIcoMod three_pos a t, toIcoMod_mem_Ico _ _ _,
    rimPeriodic_eq_iff.2 ⟨-toIcoDiv three_pos a t, by
      rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩⟩

/-- An arc inside the triangle between two points of the rim and the rim between them bound a
disc in the triangle, whose inner points are inner points of the triangle off the arc. -/
theorem exists_disc_of_rim_ends {u : ℝ → EuclideanPlane} (hc : ContinuousOn u (Icc 0 1))
    (hi : InjOn u (Icc 0 1)) (hm : MapsTo u (Ioo 0 1) stdTriangleInterior) {a b : ℝ}
    (hab : a < b) (hba : b < a + 3) (h0 : u 0 = rimPeriodic a) (h1 : u 1 = rimPeriodic b) :
    ∃ G : ℂ → EuclideanPlane, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' sphere 0 1 = u '' Icc 0 1 ∪ rimPeriodic '' Icc a b ∧
      G '' ball 0 1 ⊆ stdTriangleInterior ∧ IsOpen (G '' ball 0 1) := by
  have hend : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → u s = rimPeriodic t → s = 0 ∨ s = 1 :=
    fun {s t} hs h => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with h' | h' | h'
      exacts [.inl h', .inr h', absurd (h ▸ hm h') (rimPeriodic_mem_boundary t).2]
  have htri : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → u s ∈ stdTriangle := fun {s} hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    exacts [h0 ▸ (rimPeriodic_mem_boundary a).1, h1 ▸ (rimPeriodic_mem_boundary b).1,
      stdTriangleInterior_subset (hm h)]
  set A : ℝ → ℂ := fun s => planeToComplex (rimPeriodic (b + s * (a - b)))
  set U : ℝ → ℂ := fun s => planeToComplex (u s)
  have hA : (fun s : ℝ => b + s * (a - b)) '' Icc 0 1 = Icc a b := by
    refine Subset.antisymm ?_ fun t ht => ⟨(b - t) / (b - a), ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      constructor <;> nlinarith [hs.1, hs.2]
    · exact div_nonneg (by linarith [ht.2]) (by linarith)
    · rw [div_le_one (by linarith)]; linarith [ht.1]
    · have hne : (b - a) ≠ 0 := by linarith
      show b + (b - t) / (b - a) * (a - b) = t
      rw [show a - b = -(b - a) by ring, mul_neg, div_mul_cancel₀ _ hne]
      ring
  have e₁ : U 1 = A 0 := by simp [U, A, h1]
  have e₂ : A 1 = U 0 := by simp [U, A, h0]
  have hAc : ContinuousOn A (Icc 0 1) :=
    (planeToComplex.continuous.comp (continuous_rimPeriodic.comp (by fun_prop))).continuousOn
  have hAi : InjOn A (Icc 0 1) := fun s hs t ht e => by
    have := eq_of_rimPeriodic_eq (by
      rw [abs_lt]; constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]) (planeToComplex.injective e)
    have h' : (s - t) * (a - b) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h' <;> linarith
  have hUc : ContinuousOn U (Icc 0 1) := planeToComplex.continuous.comp_continuousOn hc
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A s ≠ U t := fun s hs t ht e => by
    have e' := planeToComplex.injective e
    rcases hend ht e'.symm with rfl | rfl
    · have := eq_of_rimPeriodic_eq (by rw [abs_lt]; constructor <;> nlinarith [hs.1, hs.2])
        (e'.trans h0)
      nlinarith [hs.2]
    · have := eq_of_rimPeriodic_eq (by rw [abs_lt]; constructor <;> nlinarith [hs.1, hs.2])
        (e'.trans h1)
      nlinarith [hs.1]
  obtain ⟨P, hPc, hPi, hPγ, hPo, hPb, hPf⟩ :=
    exists_jordan_disc_param (continuous_joinCurve e₁ e₂ hUc hAc)
      (injective_joinCurve e₁ e₂ (planeToComplex.injective.comp_injOn hi) hAi hd)
  rw [range_joinCurve e₁ e₂] at hPf
  have hin : P '' ball 0 1 ⊆ complexTriangle := by
    have hfr : frontier (P '' ball 0 1) ⊆ complexTriangle := by
      rw [hPf]
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      exacts [mem_image_of_mem _ (htri hs),
        mem_image_of_mem _ (rimPeriodic_mem_boundary _).1]
    obtain ⟨H, -, hHc, -⟩ := exists_homeomorph_complexTriangle
    have hcompl : IsPreconnected complexTriangleᶜ := by
      rw [← hHc, ← image_compl_eq H.bijective]
      exact (isPreconnected_compl_closedBall 0 1).image _ H.continuous.continuousOn
    exact subset_closure.trans (closure_subset_of_frontier_subset
      (isCompact_stdTriangle.image planeToComplex.continuous).isBounded hcompl hPo hPb hfr)
  set G : ℂ → EuclideanPlane := planeToComplex.symm ∘ P
  have hopen : IsOpen (G '' ball 0 1) := by
    rw [image_comp]
    exact planeToComplex.symm.toHomeomorph.isOpenMap _ hPo
  refine ⟨G, planeToComplex.symm.continuous.comp_continuousOn hPc,
    planeToComplex.symm.injective.comp_injOn hPi, ?_, ?_, hopen⟩
  · have hS : P '' sphere 0 1 = U '' Icc 0 1 ∪ A '' Icc 0 1 := by
      rw [← range_joinCurve e₁ e₂]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, (hPγ ⟨z, hz⟩).symm⟩
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), hPγ z⟩
    rw [image_comp, hS, image_union, image_image, image_image, ← hA, image_image]
    simp [U, A]
  · rw [← interior_stdTriangle]
    refine interior_maximal ?_ hopen
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hin (mem_image_of_mem P hz)
    show planeToComplex.symm (P z) ∈ stdTriangle
    rw [← e]
    simpa using hw

/-- An arc across the triangle between points of two different open sides. -/
structure IsFaceArc (u : ℝ → EuclideanPlane) : Prop where
  continuousOn : ContinuousOn u (Icc 0 1)
  injOn : InjOn u (Icc 0 1)
  mapsTo : MapsTo u (Ioo 0 1) stdTriangleInterior
  exists_sides : ∃ k l, k ≠ l ∧ u 0 ∈ stdTriangleSide k ∧ u 1 ∈ stdTriangleSide l

namespace IsFaceArc

variable {u v : ℝ → EuclideanPlane}

/-- A face arc stays in the closed triangle. -/
lemma mapsTo_stdTriangle (hu : IsFaceArc u) : MapsTo u (Icc 0 1) stdTriangle := fun t ht => by
  obtain ⟨k, l, -, h0, h1⟩ := hu.exists_sides
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
  exacts [stdTriangleSide_subset k h0, stdTriangleSide_subset l h1,
    stdTriangleInterior_subset (hu.mapsTo h)]

/-- Where a face arc meets the rim it is at an end. -/
lemma eq_end_of_rimPeriodic (hu : IsFaceArc u) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : u s = rimPeriodic t) : s = 0 ∨ s = 1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with h' | h' | h'
  exacts [.inl h', .inr h', absurd (h ▸ hu.mapsTo h') (rimPeriodic_mem_boundary t).2]

/-- The reversed face arc. -/
lemma reverse (hu : IsFaceArc u) : IsFaceArc fun t => u (1 - t) where
  continuousOn := hu.continuousOn.comp (by fun_prop) fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  injOn s hs t ht h := by
    have := hu.injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
    linarith
  mapsTo t ht := hu.mapsTo ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exists_sides := by
    obtain ⟨k, l, h, h0, h1⟩ := hu.exists_sides
    exact ⟨l, k, h.symm, by simpa using h1, by simpa using h0⟩

/-- Face arcs with interleaved ends meet. -/
theorem exists_mem_of_interleaved (hu : IsFaceArc u) (hv : IsFaceArc v) {a b c d : ℝ}
    (h0 : u 0 = rimPeriodic a) (h1 : u 1 = rimPeriodic b) (hc : v 0 = rimPeriodic c)
      (hd : v 1 = rimPeriodic d)
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hda : d < a + 3) :
    ∃ s ∈ Icc (0 : ℝ) 1, v s ∈ u '' Icc 0 1 := by
  obtain ⟨H, hHb, hHc, -⟩ := exists_homeomorph_complexTriangle
  set φ := H.symm
  have hφi : φ '' complexTriangleInterior = ball 0 1 := by simp [φ, ← hHb, image_image]
  have hφc : φ '' complexTriangle = closedBall 0 1 := by simp [φ, ← hHc, image_image]
  set F : EuclideanPlane → ℂ := φ ∘ planeToComplex
  have hF : Continuous F := φ.continuous.comp planeToComplex.continuous
  have hFi : Injective F := φ.injective.comp planeToComplex.injective
  have hball : F '' stdTriangleInterior = ball 0 1 := by
    rw [← hφi, complexTriangleInterior, image_comp]
  have hcl : F '' stdTriangle = closedBall 0 1 := by rw [← hφc, complexTriangle, image_comp]
  have hrim : F '' (stdTriangle \ stdTriangleInterior) = sphere 0 1 := by
    rw [image_sdiff hFi, hball, hcl, closedBall_sdiff_ball]
  have hr : ∀ t, ‖F (rimPeriodic t)‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.1 (hrim.subset (mem_image_of_mem F (rimPeriodic_mem_boundary t)))
  have hd' : IsDiscArc fun s => F (u s) := {
    continuousOn := hF.comp_continuousOn hu.continuousOn
    injOn := hFi.comp_injOn hu.injOn
    norm_zero := by rw [h0]; exact hr a
    norm_one := by rw [h1]; exact hr b
    mapsTo := fun t ht => hball.subset (mem_image_of_mem F (hu.mapsTo ht)) }
  obtain ⟨s, hs, r, hr', e⟩ := exists_mem_discArc_of_parts hd'
    (K₁ := (fun t => F (rimPeriodic t)) '' Ioo a b)
    (K₂ := (fun t => F (rimPeriodic t)) '' Ioo b (a + 3))
    (isPreconnected_Ioo.image _ (hF.comp continuous_rimPeriodic).continuousOn)
    (isPreconnected_Ioo.image _ (hF.comp continuous_rimPeriodic).continuousOn) (by
      refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
          refine ⟨mem_sphere_zero_iff_norm.2 (hr t), ?_⟩ <;>
          rintro (e | e) <;>
          simp only [h0, h1, mem_singleton_iff] at e <;>
          have := eq_of_rimPeriodic_eq (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
            (hFi e)
            <;> linarith [ht.1, ht.2]
      · obtain ⟨w, hw, rfl⟩ := hrim.superset hz.1
        obtain ⟨t, ht, rfl⟩ := exists_rimPeriodic_eq a hw
        have hta : t ≠ a := fun e => hz.2 (.inl (by simp only [h0, e]))
        have htb : t ≠ b := fun e => hz.2 (.inr (by simp only [mem_singleton_iff, h1, e]))
        rcases lt_or_gt_of_ne htb with h | h
        · exact .inl ⟨t, ⟨lt_of_le_of_ne ht.1 hta.symm, h⟩, rfl⟩
        · exact .inr ⟨t, ⟨h, ht.2⟩, rfl⟩)
    (hF.comp_continuousOn hv.continuousOn)
    (fun t ht => hcl.subset (mem_image_of_mem F (hv.mapsTo_stdTriangle ht)))
    ⟨c, ⟨hac, hcb⟩, by simp only [hc, Function.comp_apply]⟩
    ⟨d, ⟨hbd, hda⟩, by simp only [hd, Function.comp_apply]⟩
  exact ⟨s, hs, r, hr', hFi e⟩

/-- An arc across the triangle and the rim between its ends bound a disc in the triangle, whose
inner points are inner points of the triangle off the arc. -/
theorem exists_disc (hu : IsFaceArc u) {a b : ℝ} (hab : a < b) (hba : b < a + 3)
    (h0 : u 0 = rimPeriodic a) (h1 : u 1 = rimPeriodic b) :
    ∃ G : ℂ → EuclideanPlane, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' sphere 0 1 = u '' Icc 0 1 ∪ rimPeriodic '' Icc a b ∧
      G '' ball 0 1 ⊆ stdTriangleInterior ∧ IsOpen (G '' ball 0 1) :=
  exists_disc_of_rim_ends hu.continuousOn hu.injOn hu.mapsTo hab hba h0 h1

end IsFaceArc

/-- Two closed parts of the rim are disjoint when neither holds the first end of the other. -/
lemma disjoint_rimPeriodic_Icc {a b a' b' : ℝ}
    (h : rimPeriodic a' ∉ rimPeriodic '' Icc a b) (h' : rimPeriodic a ∉ rimPeriodic '' Icc a' b') :
    Disjoint (rimPeriodic '' Icc a b) (rimPeriodic '' Icc a' b') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  obtain ⟨m, rfl⟩ := rimPeriodic_eq_iff.1 e
  rcases le_or_gt a (a' - 3 * m) with h₁ | h₁
  · refine h ⟨a' - 3 * m, ⟨h₁, by linarith [ht'.1, ht.2]⟩, ?_⟩
    exact rimPeriodic_eq_iff.2 ⟨-m, by push_cast; ring⟩
  · refine h' ⟨a + 3 * m, ⟨by linarith, by linarith [ht'.2, ht.1]⟩, ?_⟩
    exact rimPeriodic_eq_iff.2 ⟨m, rfl⟩

/-- The closed disc cut off is the closure of the open one. -/
lemma frontier_image_ball_subset {G : ℂ → EuclideanPlane} (hG : ContinuousOn G (closedBall 0 1))
    (ho : IsOpen (G '' ball 0 1)) : frontier (G '' ball 0 1) ⊆ G '' sphere 0 1 := by
  have hcl : closure (G '' ball 0 1) ⊆ G '' closedBall 0 1 := closure_minimal
    (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hG).isClosed
  rw [ho.frontier_eq]
  rintro x ⟨hx, hxb⟩
  obtain ⟨z, hz, rfl⟩ := hcl hx
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact absurd (mem_image_of_mem G (mem_ball_zero_iff.2 h)) hxb
  · exact mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h)

namespace IsFaceArc

variable {u v : ℝ → EuclideanPlane} {a b a' b' : ℝ} {G G' : ℂ → EuclideanPlane}

/-- An arc off the rim part and the arc of a disc cut off stays out of this disc. -/
lemma disjoint_disc_image (hv : IsFaceArc v) (hG : ContinuousOn G (closedBall 0 1))
    (hS : G '' sphere 0 1 = u '' Icc 0 1 ∪ rimPeriodic '' Icc a b)
    (hb : G '' ball 0 1 ⊆ stdTriangleInterior) (ho : IsOpen (G '' ball 0 1))
    (huv : Disjoint (u '' Icc 0 1) (v '' Icc 0 1))
    (hends : ∀ s ∈ ({0, 1} : Set ℝ), v s ∉ rimPeriodic '' Icc a b) :
    Disjoint (G '' closedBall 0 1) (v '' Icc 0 1) := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, v s ∉ G '' sphere 0 1 := fun s hs h => by
    rcases hS.subset h with h | ⟨t, ht, e⟩
    · exact huv.notMem_of_mem_left h (mem_image_of_mem v hs)
    · rcases hv.eq_end_of_rimPeriodic hs e.symm with rfl | rfl
      exacts [hends 0 (by simp) ⟨t, ht, e⟩, hends 1 (by simp) ⟨t, ht, e⟩]
  refine disjoint_right.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, e⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  swap
  · exact hI s hs ⟨z, mem_sphere_zero_iff_norm.2 h, e⟩
  have hzb : v s ∈ G '' ball 0 1 := ⟨z, mem_ball_zero_iff.2 h, e⟩
  have hsub : v '' Icc 0 1 ⊆ G '' ball 0 1 :=
    (isPreconnected_Icc.image v hv.continuousOn).subset_of_closure_inter_subset ho
      ⟨v s, mem_image_of_mem v hs, hzb⟩ fun x hx => by
        obtain ⟨hxc, r, hr, rfl⟩ := hx
        by_contra hxb
        exact hI r hr (frontier_image_ball_subset hG ho (ho.frontier_eq.superset ⟨hxc, hxb⟩))
  obtain ⟨k, l, -, h0, -⟩ := hv.exists_sides
  exact (stdTriangleSide_subset_boundary k h0).2
    (hb (hsub (mem_image_of_mem v (left_mem_Icc.2 zero_le_one))))

/-- Discs cut off by disjoint arcs, neither holding an end of the other arc, are disjoint. -/
theorem disjoint_disc (hu : IsFaceArc u) (hv : IsFaceArc v) (h0 : u 0 = rimPeriodic a)
    (h0' : v 0 = rimPeriodic a')
    (hG : ContinuousOn G (closedBall 0 1))
    (hS : G '' sphere 0 1 = u '' Icc 0 1 ∪ rimPeriodic '' Icc a b)
    (hb : G '' ball 0 1 ⊆ stdTriangleInterior) (ho : IsOpen (G '' ball 0 1))
    (hG' : ContinuousOn G' (closedBall 0 1))
    (hS' : G' '' sphere 0 1 = v '' Icc 0 1 ∪ rimPeriodic '' Icc a' b')
    (hb' : G' '' ball 0 1 ⊆ stdTriangleInterior) (ho' : IsOpen (G' '' ball 0 1))
    (huv : Disjoint (u '' Icc 0 1) (v '' Icc 0 1))
    (hends : ∀ s ∈ ({0, 1} : Set ℝ), v s ∉ rimPeriodic '' Icc a b)
    (hends' : ∀ s ∈ ({0, 1} : Set ℝ), u s ∉ rimPeriodic '' Icc a' b') :
    Disjoint (G '' closedBall 0 1) (G' '' closedBall 0 1) := by
  have hv' := hv.disjoint_disc_image hG hS hb ho huv hends
  have hu' := hu.disjoint_disc_image hG' hS' hb' ho' huv.symm hends'
  have hK : Disjoint (rimPeriodic '' Icc a b) (rimPeriodic '' Icc a' b') :=
    disjoint_rimPeriodic_Icc (h0' ▸ hends 0 (by simp)) (h0 ▸ hends' 0 (by simp))
  have hrim : ∀ {t : ℝ} {H : ℂ → EuclideanPlane}, H '' ball 0 1 ⊆ stdTriangleInterior →
      rimPeriodic t ∉ H '' ball 0 1 := fun hH h => (rimPeriodic_mem_boundary _).2 (hH h)
  have hfr : ∀ x ∈ frontier (G' '' ball 0 1), x ∉ G '' closedBall 0 1 := by
    intro x hx hxD
    rcases hS'.subset (frontier_image_ball_subset hG' ho' hx) with h | ⟨t, ht, rfl⟩
    · exact hv'.notMem_of_mem_left hxD h
    obtain ⟨z, hz, e⟩ := hxD
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact hrim hb ⟨z, mem_ball_zero_iff.2 h, e⟩
    rcases hS.subset ⟨z, mem_sphere_zero_iff_norm.2 h, e⟩ with h | h
    · exact hu'.notMem_of_mem_right h (image_mono sphere_subset_closedBall
        (hS'.superset (.inr (mem_image_of_mem _ ht))))
    · exact hK.notMem_of_mem_left h (mem_image_of_mem _ ht)
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨z', hz', rfl⟩ := hx'
  rcases (mem_closedBall_zero_iff.1 hz').lt_or_eq with h' | h'
  swap
  · rcases hS'.subset (mem_image_of_mem G' (mem_sphere_zero_iff_norm.2 h')) with h | ⟨t, ht, e⟩
    · exact hv'.notMem_of_mem_left hx h
    · obtain ⟨z, hz, ez⟩ := hx
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact hrim hb ⟨z, mem_ball_zero_iff.2 h, ez.trans e.symm⟩
      rcases hS.subset ⟨z, mem_sphere_zero_iff_norm.2 h, ez.trans e.symm⟩ with h | h
      · exact hu'.notMem_of_mem_right h ⟨z', hz', e.symm⟩
      · exact hK.notMem_of_mem_left h (mem_image_of_mem _ ht)
  have hconn : IsPreconnected (G '' closedBall 0 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.image G hG
  have hsub : G '' closedBall 0 1 ⊆ G' '' ball 0 1 :=
    hconn.subset_of_closure_inter_subset ho' ⟨_, hx, ⟨z', mem_ball_zero_iff.2 h', rfl⟩⟩
      fun y hy => by
        by_contra hyb
        exact hfr y (ho'.frontier_eq.superset ⟨hy.1, hyb⟩) hy.2
  have := hsub (image_mono sphere_subset_closedBall
    (hS.superset (.inl (mem_image_of_mem u (left_mem_Icc.2 zero_le_one)))))
  rw [h0] at this
  exact hrim hb' this

end IsFaceArc

end Canon

end
