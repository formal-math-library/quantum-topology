/-
The centre lines of a closed cut of a crossing.
-/
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold
import Canon.Lemmas.Skein.LinkingSign.TripleCores

/-!
# The centre lines of a closed cut of a crossing

A cut of a crossing of a family of bands of a manifold (`Skein.KauffmanSphere.IsCrossingCutM`)
is closed up again by two strips of the box of the crossing, seen through the chart: the two
strands of the crossing or the two bands of one of its smoothings.  The centre lines of the
family of bands so obtained are the centre lines of the bands away from the crossing, those of
the two strips of the cut and the images of the centre lines of the two strips of the box.

This file describes these centre lines inside the image of the open cube of half-side `3`: if
the centre lines of the cut are, between the box and the cube, the images of the cores
`Skein.KauffmanSphere.crossArcs` of the standard crossing, and if the centre lines of the two
strips of the box are the part in the box of the cores `K` of one of the three standard
pictures, then a point of the cube is sent by the chart to a centre line of the closed cut
exactly when it lies in `K`.  Off the image of the box the centre lines of all closings of a cut
are the same.  These are the hypotheses on the sets under which a linking transport of one
closing is moved to another one (`Skein.IsOrientedBall.exists_isLinkingTransport_of_model`).

## Main results

* `Skein.KauffmanSphere.IsCrossingCutM.crossArcs_inter_crossBox`: the centre lines of the two
  strands of the crossing which close a cut are the part in the box of the cores of the
  standard crossing.
* `Skein.KauffmanSphere.IsCrossingCutM.smoothingArcs_inter_crossBox`: the centre lines of the
  two bands of a smoothing which close a cut are the part in the box of the cores of the
  smoothing.
* `Skein.KauffmanSphere.IsCrossingCutM.apply_mem_closing_iff`: the centre lines of a closed cut
  inside the image of the cube.
* `Skein.KauffmanSphere.mem_closing_iff_of_notMem`,
  `Skein.KauffmanSphere.mem_closing_iff_mem_closing`: off the image of the box the centre lines
  of a closed cut are those of the cut.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

namespace KauffmanSphere

/-! ### The centre lines of the strands of the crossing -/

/-- The centre lines of the strands through the faces `0` and `2` are the part in the box of the
core of the upper band of the crossing. -/
theorem image_boxStrand_core_over {d : Fin 4} (hd : d = 0 ∨ d = 2) :
    (fun u : ℝ => boxStrand d (u, 0)) '' Icc (-(5 / 2)) (5 / 2) =
      {p | p 1 = 0 ∧ p 2 = hill (p 0)} ∩ crossBox := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, fun k => abs_boxStrand_le d (by norm_num) (abs_le.2 hu) (by simp) k⟩
    rcases hd with rfl | rfl
    · show boxStrand 0 (u, 0) 1 = 0 ∧ boxStrand 0 (u, 0) 2 = hill (boxStrand 0 (u, 0) 0)
      rw [boxStrand_zero]
      simp
    · show boxStrand 2 (u, 0) 1 = 0 ∧ boxStrand 2 (u, 0) 2 = hill (boxStrand 2 (u, 0) 0)
      rw [boxStrand_two]
      simp
  · rintro ⟨⟨h1, h2⟩, hbox⟩
    have hb0 := abs_le.1 (hbox 0)
    rcases hd with rfl | rfl
    · refine ⟨-p 0, ⟨by linarith [hb0.2], by linarith [hb0.1]⟩, ?_⟩
      show boxStrand 0 (-p 0, 0) = p
      rw [boxStrand_zero]
      refine ext3 ?_ ?_ ?_
      · simp
      · simp [h1]
      · simp [h2]
    · refine ⟨p 0, ⟨hb0.1, hb0.2⟩, ?_⟩
      show boxStrand 2 (p 0, 0) = p
      rw [boxStrand_two]
      refine ext3 ?_ ?_ ?_
      · simp
      · simp [h1]
      · simp [h2]

/-- The centre lines of the strands through the faces `1` and `3` are the part in the box of the
core of the lower band of the crossing. -/
theorem image_boxStrand_core_under {d : Fin 4} (hd : d = 1 ∨ d = 3) :
    (fun u : ℝ => boxStrand d (u, 0)) '' Icc (-(5 / 2)) (5 / 2) =
      {p | p 0 = 0 ∧ p 2 = -hill (p 1)} ∩ crossBox := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, fun k => abs_boxStrand_le d (by norm_num) (abs_le.2 hu) (by simp) k⟩
    rcases hd with rfl | rfl
    · show boxStrand 1 (u, 0) 0 = 0 ∧ boxStrand 1 (u, 0) 2 = -hill (boxStrand 1 (u, 0) 1)
      rw [boxStrand_one]
      simp
    · show boxStrand 3 (u, 0) 0 = 0 ∧ boxStrand 3 (u, 0) 2 = -hill (boxStrand 3 (u, 0) 1)
      rw [boxStrand_three]
      simp
  · rintro ⟨⟨h1, h2⟩, hbox⟩
    have hb1 := abs_le.1 (hbox 1)
    rcases hd with rfl | rfl
    · refine ⟨-p 1, ⟨by linarith [hb1.2], by linarith [hb1.1]⟩, ?_⟩
      show boxStrand 1 (-p 1, 0) = p
      rw [boxStrand_one]
      refine ext3 ?_ ?_ ?_
      · simp [h1]
      · simp
      · simp [h2]
    · refine ⟨p 1, ⟨hb1.1, hb1.2⟩, ?_⟩
      show boxStrand 3 (p 1, 0) = p
      rw [boxStrand_three]
      refine ext3 ?_ ?_ ?_
      · simp [h1]
      · simp
      · simp [h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ : E3 → M} {m : ℕ} {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M}
  {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}

/-- **The centre lines of the strands which close a cut.**  If every strip of a cut ends on the
face opposite to a face on which a strip begins, the centre lines of the two strands of the
crossing which enter the box through the faces on which the strips end are the part in the box
of the cores of the standard crossing. -/
theorem IsCrossingCutM.crossArcs_inter_crossBox
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) (π : Equiv.Perm (Fin 2))
    (hopp : ∀ k, dS (π k) = dE k + 2) :
    crossArcs ∩ crossBox =
      ⋃ k, (fun r : ℝ => boxStrand (dE k) (strandShift r, 0)) '' Icc (-(9 / 4)) (9 / 4) := by
  -- one strip ends on a face of the upper band, the other one on a face of the lower band
  have hpar : ((dE 0 = 0 ∨ dE 0 = 2) ∧ (dE 1 = 1 ∨ dE 1 = 3)) ∨
      ((dE 0 = 1 ∨ dE 0 = 3) ∧ (dE 1 = 0 ∨ dE 1 = 2)) := by
    have h1 : dE 0 ≠ dE 1 := fun e => absurd (hcut.finish_injective e) (by decide)
    have h2 : dE 0 + 2 ≠ dE 1 := fun e => hcut.start_ne_finish (π 0) 1 ((hopp 0).trans e)
    generalize dE 0 = a at h1 h2 ⊢
    generalize dE 1 = b at h1 h2 ⊢
    revert a b
    decide
  have himg : ∀ d : Fin 4,
      (fun r : ℝ => boxStrand d (strandShift r, 0)) '' Icc (-(9 / 4)) (9 / 4) =
        (fun u : ℝ => boxStrand d (u, 0)) '' Icc (-(5 / 2)) (5 / 2) := fun d => by
    rw [← image_strandShift, image_image]
  have hunion : (⋃ k, (fun r : ℝ => boxStrand (dE k) (strandShift r, 0)) ''
      Icc (-(9 / 4)) (9 / 4)) =
      (fun u : ℝ => boxStrand (dE 0) (u, 0)) '' Icc (-(5 / 2)) (5 / 2) ∪
        (fun u : ℝ => boxStrand (dE 1) (u, 0)) '' Icc (-(5 / 2)) (5 / 2) := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union, himg]
  rw [hunion, crossArcs, union_inter_distrib_right]
  rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [image_boxStrand_core_over h0, image_boxStrand_core_under h1]
  · rw [image_boxStrand_core_under h0, image_boxStrand_core_over h1, union_comm]

/-- **The centre lines of the bands of a smoothing which close a cut.**  Let `μ` be the pairing
of the four faces of the box by a smoothing with cores `C`, as in
`Skein.KauffmanSphere.exists_pairing_of_smoothing`, and let every strip of a cut end on a face
paired with the face on which the strip which `π` assigns to it begins.  The centre lines of the
two bands of the smoothing around the corners between these faces are the part in the box of
`C`. -/
theorem IsCrossingCutM.smoothingArcs_inter_crossBox
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) (π : Equiv.Perm (Fin 2))
    {T C : Set E3} {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3)
    (hpair : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ d →
      T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
      C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ d)))
        (smoothingRegion (axis d') (axis (μ d'))))
    (hπ : ∀ k, dS (π k) = μ (dE k)) :
    C ∩ crossBox =
      ⋃ k, (fun r : ℝ => smoothingStrip (axis (dE k)) (axis (dS (π k))) (r, 0)) ''
        Icc (-(9 / 4)) (9 / 4) := by
  have hperp : ∀ k, dS (π k) = dE k + 1 ∨ dS (π k) = dE k + 3 := fun k => by
    rw [hπ k]
    exact hμ _
  have h10 : dE 1 ≠ dE 0 := fun e => absurd (hcut.finish_injective e) (by decide)
  have h1μ : dE 1 ≠ μ (dE 0) := fun e => hcut.start_ne_finish (π 0) 1 (by rw [hπ 0, e])
  obtain ⟨-, hCeq, -⟩ := hpair (dE 0) (dE 1) h10 h1μ
  rw [← hπ 0, ← hπ 1] at hCeq
  have himg := fun k => image_smoothingStrip_core (hperp k)
  rw [hCeq, union_inter_distrib_right]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, mem_union, himg]

/-! ### The centre lines of a closed cut -/

omit [TopologicalSpace M] in
/-- **Off the box the centre lines of a closed cut are those of the cut.**  A point off the
image of the box of the crossing lies on no centre line of a strip of the box. -/
theorem mem_closing_iff_of_notMem {d d' : Fin 2 → Fin 4} {σ : Fin 2 → ℝ × ℝ → E3}
    (hσ : ∀ k, IsBoxStrip (σ k) (d k) (d' k)) {A : Set M} {x : M} (hx : x ∉ φ '' crossBox) :
    x ∈ A ∪ ⋃ k, (fun r : ℝ => φ (σ k (r, 0))) '' Icc (-(9 / 4)) (9 / 4) ↔ x ∈ A := by
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨k, r, hr, rfl⟩ := mem_iUnion.1 h
      exact absurd ⟨_, (hσ k).mem_crossBox r 0 (abs_le.2 hr) (by simp), rfl⟩ hx
  · exact fun h => Or.inl h

omit [TopologicalSpace M] in
/-- **Off the box two closings of a cut have the same centre lines.** -/
theorem mem_closing_iff_mem_closing {d₁ d₁' d₂ d₂' : Fin 2 → Fin 4}
    {σ₁ σ₂ : Fin 2 → ℝ × ℝ → E3} (hσ₁ : ∀ k, IsBoxStrip (σ₁ k) (d₁ k) (d₁' k))
    (hσ₂ : ∀ k, IsBoxStrip (σ₂ k) (d₂ k) (d₂' k)) {A : Set M} {x : M}
    (hx : x ∉ φ '' crossBox) :
    x ∈ A ∪ ⋃ k, (fun r : ℝ => φ (σ₁ k (r, 0))) '' Icc (-(9 / 4)) (9 / 4) ↔
      x ∈ A ∪ ⋃ k, (fun r : ℝ => φ (σ₂ k (r, 0))) '' Icc (-(9 / 4)) (9 / 4) :=
  (mem_closing_iff_of_notMem hσ₁ hx).trans (mem_closing_iff_of_notMem hσ₂ hx).symm

/-- **The centre lines of a closed cut inside the cube.**  Let a cut of a crossing be closed by
two strips `σ k` of the box, from the face on which the strip `k` of the cut ends to the face on
which the strip `π k` begins.  Suppose that, between the box and the open cube of half-side `3`,
the chart sends a point to a centre line of the cut exactly when the point lies on the cores of
the standard crossing, and that the centre lines of the two strips of the box are the part in
the box of the cores `K` of the standard crossing or of one of its two smoothings.  Then the
chart sends a point of the cube to a centre line of the closed cut exactly when the point lies
in `K`. -/
theorem IsCrossingCutM.apply_mem_closing_iff (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hinj : InjOn φ standardBall)
    (hcores : ∀ q : E3, (∀ k, |q k| < 3) → q ∉ crossBox →
      (φ q ∈ coreSet bZ ∪ ⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k) ↔ q ∈ crossArcs))
    (π : Equiv.Perm (Fin 2)) {σ : Fin 2 → ℝ × ℝ → E3}
    (hσ : ∀ k, IsBoxStrip (σ k) (dE k) (dS (π k))) {K : Set E3}
    (hK : K = crossArcs ∨ K = zeroArcs ∨ K = inftyArcs)
    (hKσ : K ∩ crossBox = ⋃ k, (fun r : ℝ => σ k (r, 0)) '' Icc (-(9 / 4)) (9 / 4))
    {q : E3} (hq : ∀ k, |q k| < 3) :
    φ q ∈ coreSet bZ ∪ (⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k)) ∪
        ⋃ k, (fun r : ℝ => φ (σ k (r, 0))) '' Icc (-(9 / 4)) (9 / 4) ↔ q ∈ K := by
  have hqB : q ∈ standardBall := fun k => (hq k).le
  have hσmem : ∀ k r, r ∈ Icc (-(9 / 4) : ℝ) (9 / 4) → σ k (r, 0) ∈ crossBox := fun k r hr =>
    (hσ k).mem_crossBox r 0 (abs_le.2 hr) (by simp)
  -- the centre lines of the strips of the box
  have hbox : φ q ∈ (⋃ k, (fun r : ℝ => φ (σ k (r, 0))) '' Icc (-(9 / 4)) (9 / 4)) ↔
      q ∈ K ∩ crossBox := by
    rw [hKσ]
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨k, r, hr, hrq⟩
      exact ⟨k, r, hr, hinj (crossBox_subset_standardBall (hσmem k r hr)) hqB hrq⟩
    · rintro ⟨k, r, hr, rfl⟩
      exact ⟨k, r, hr, rfl⟩
  by_cases hqbox : q ∈ crossBox
  · -- in the box only the strips of the box have centre lines, and the ends of the cut
    constructor
    · rintro ((hZ | hΛ) | hS)
      · obtain ⟨j, s, hjs⟩ := hZ
        exact absurd ⟨q, hqbox, hjs.symm⟩ (hcut.band_notMem j s 0 (by simp))
      · obtain ⟨k, x, hx, hxq⟩ := mem_iUnion.1 hΛ
        have hxq' : Λ k (x, 0) = φ q := hxq
        have hx0 : x = 0 ∨ x = len k := by
          by_contra hne
          rw [not_or] at hne
          exact hcut.notMem k x 0 (lt_of_le_of_ne hx.1 (Ne.symm hne.1))
            (lt_of_le_of_ne hx.2 hne.2) (by simp) ⟨q, hqbox, hxq'.symm⟩
        refine (hbox.1 (mem_iUnion.2 ?_)).1
        rcases hx0 with rfl | rfl
        · -- the beginning of a strip of the cut is the end of a strip of the box
          refine ⟨π.symm k, 9 / 4, ⟨by norm_num, le_rfl⟩, ?_⟩
          have hstart := hcut.start k 0 0
            (by rw [abs_zero]; exact (half_pos (hcut.lS_pos k)).le) (by simp)
          have e : (9 / 4 + 1 / 4 : ℝ) = 5 / 2 + 0 / lS k := by norm_num
          show φ (σ (π.symm k) (9 / 4, 0)) = φ q
          rw [(hσ (π.symm k)).apply_of_ge (9 / 4) 0 (by norm_num) (by simp),
            Equiv.apply_symm_apply, ← hxq', hstart, e]
        · -- the end of a strip of the cut is the beginning of a strip of the box
          refine ⟨k, -(9 / 4), ⟨le_rfl, by norm_num⟩, ?_⟩
          have hfin := hcut.finish k 0 0
            (by rw [abs_zero]; exact (half_pos (hcut.lE_pos k)).le) (by simp)
          rw [sub_zero] at hfin
          have e : (1 / 4 - -(9 / 4) : ℝ) = 5 / 2 + 0 / lE k := by norm_num
          show φ (σ k (-(9 / 4), 0)) = φ q
          rw [(hσ k).apply_of_le (-(9 / 4)) 0 (by norm_num) (by simp), ← hxq', hfin, e]
      · exact (hbox.1 hS).1
    · exact fun hqK => Or.inr (hbox.2 ⟨hqK, hqbox⟩)
  · -- off the box the three pictures have the cores of the crossing
    have hKc : q ∈ K ↔ q ∈ crossArcs := by
      rcases hK with rfl | rfl | rfl
      · exact Iff.rfl
      · exact mem_smoothing_iff_mem_crossArcs_of_notMem_crossBox (Or.inl rfl) hqbox
      · exact mem_smoothing_iff_mem_crossArcs_of_notMem_crossBox (Or.inr rfl) hqbox
    rw [hKc, ← hcores q hq hqbox]
    constructor
    · rintro (h | hS)
      · exact h
      · exact absurd (hbox.1 hS).2 hqbox
    · exact fun h => Or.inl h

end KauffmanSphere

end Skein
