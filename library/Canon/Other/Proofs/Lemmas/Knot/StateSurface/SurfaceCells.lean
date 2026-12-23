import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Surface

/-!
# The cells of the surface of the all-`A` state

The wall below a circle and the disc that closes it form a compact set. Two such sets are disjoint,
and a band meets one only at an end on its circle.

## Main results

* `Canon.StateSurface.Crossings.depth_lt_depth`: a disc inside another is shallower.
* `Canon.StateSurface.Crossings.stateBand_inter_wallFloor`: a band meets the cells of a circle only
  at an end on that circle.
* `Canon.StateSurface.Crossings.disjoint_wallFloor`
* `Canon.StateSurface.Crossings.le_height_of_isBelowEdge`: below the edge is below the strand.
* `Canon.StateSurface.Crossings.bandPoint_mem_openStateSurface`, `abs_lt_one_of_bandPoint`: the
  band meets the link in its two edges at heights `1` and `-1`.
-/

noncomputable section

open Set Metric

namespace Canon.StateSurface

/-- A point of the band is in the open square. -/
lemma mem_openSquare_of_mem_band {q : (ℝ × ℝ) × ℝ} (hq : q ∈ band) :
    q.1 ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 := by
  have h := abs_add_abs_le_of_mem_band hq
  exact ⟨abs_lt.1 (by linarith [abs_nonneg q.1.2]), abs_lt.1 (by linarith [abs_nonneg q.1.1])⟩

/-- A band meets an arc only at its end on that side. -/
lemma side_mul_eq_one_of_mem_band {q : (ℝ × ℝ) × ℝ} (hq : q ∈ band) {σ : Bool}
    (h : q.1 ∈ cornerArc σ) : side σ * (q.1.1 + q.1.2) = 1 := by
  refine le_antisymm ?_ (bounds_of_mem_cornerArc h).2.2.1
  have := hq.1
  cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] <;>
    linarith [abs_le.1 this]

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- A point lies on the link exactly when a strand passes through it. -/
lemma planeHeight_mem_image_iff {q : (ℝ × ℝ) × ℝ} :
    planeHeightHomeomorph q ∈ L.image ↔
      ∃ i t, L.shadow i t = q.1 ∧ L.curve i t 2 = q.2 := by
  obtain ⟨h1, h2⟩ := groundPoint_planeHeightHomeomorph q
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    refine ⟨i, t, ?_, by rw [ht, h2]⟩
    rw [← h1, ← ht]
    rfl
  · rintro ⟨i, t, ht, hz⟩
    refine mem_iUnion.2 ⟨i, t, ?_⟩
    have h : L.curve i t = planeHeightHomeomorph (L.shadow i t, L.curve i t 2) :=
      (planeHeightHomeomorph.apply_symm_apply _).symm
    rw [h, ht, hz]

/-- A disc inside another is shallower. -/
lemma depth_lt_depth (hfree : ∀ i, ∃ x, X.comp x = i) {x y : Fin D.numCrossings × Fin 4}
    (h : closure (X.stateDisc y) ⊆ X.stateDisc x) : X.depth x < X.depth y := by
  have hcl := X.closure_stateDisc hfree y
  have hlt : ({S | S ∈ range X.stateCircle ∧ S ⊆ X.stateDisc y} : Set (Set (ℝ × ℝ))) ⊂
      {S | S ∈ range X.stateCircle ∧ S ⊆ X.stateDisc x} := by
    refine ⟨fun S hS => ⟨hS.1, hS.2.trans (subset_closure.trans h)⟩, fun hle => ?_⟩
    obtain ⟨q, hq⟩ : (X.stateCircle y).Nonempty :=
      ⟨_, mem_connectedComponentIn (X.slotPoint_mem_stateCurves y)⟩
    have hy : X.stateCircle y ⊆ X.stateDisc y := (hle ⟨mem_range_self y, fun p hp => h (by
      rw [hcl]; exact Or.inr hp)⟩).2
    exact disjoint_left.1 (X.disjoint_stateDisc_stateCircle hfree y) (hy hq) hq
  have := Set.ncard_lt_ncard hlt ((finite_range _).subset fun S hS => hS.1)
  simp only [depth]
  have : (({S | S ∈ range X.stateCircle ∧ S ⊆ X.stateDisc y} : Set (Set (ℝ × ℝ))).ncard : ℝ) <
      ({S | S ∈ range X.stateCircle ∧ S ⊆ X.stateDisc x} : Set (Set (ℝ × ℝ))).ncard := by
    exact_mod_cast this
  linarith

/-- The wall of a circle and the disc that closes it. -/
def wallFloor (x : Fin D.numCrossings × Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  X.stateWall x ∪ X.stateFloor x

/-- The cells of a circle do not depend on the slot that names it. -/
lemma wallFloor_eq_of_stateCircle_eq {x y : Fin D.numCrossings × Fin 4}
    (h : X.stateCircle x = X.stateCircle y) : X.wallFloor x = X.wallFloor y := by
  simp only [wallFloor, stateWall, stateFloor, stateDisc, h, X.depth_congr h]

/-- The cells of a circle form a compact set. -/
theorem isCompact_wallFloor (hfree : ∀ i, ∃ x, X.comp x = i) (x : Fin D.numCrossings × Fin 4) :
    IsCompact (X.wallFloor x) := by
  exact (X.isCompact_stateWall hfree x).union
    ((X.isCompact_closure_stateDisc hfree x).prod isCompact_singleton)

/-- A band meets the cells of a circle only at an end on that circle. -/
theorem stateBand_inter_wallFloor {c : Fin D.numCrossings}
    {x : Fin D.numCrossings × Fin 4} {w : (ℝ × ℝ) × ℝ} (hw : w ∈ band)
    (h : (X.square c w.1, w.2) ∈ X.wallFloor x) :
    ∃ σ, w.1 ∈ cornerArc σ ∧ side σ * (w.1.1 + w.1.2) = 1 ∧
      X.stateCircle x = X.stateCircle (cornerSlot c σ) := by
  rcases h with ⟨h, -, -⟩ | ⟨-, hz : w.2 = X.depth x⟩
  · rcases (X.square_mem_stateCircle_iff c (mem_openSquare_of_mem_band hw) x).1 h with
      ⟨ha, he⟩ | ⟨ha, he⟩
    · exact ⟨true, ha, side_mul_eq_one_of_mem_band hw ha, he⟩
    · exact ⟨false, ha, side_mul_eq_one_of_mem_band hw ha, he⟩
  · linarith [(abs_le.1 hw.2.1).1, X.depth_le x]

/-- The cells of different circles are disjoint. -/
theorem disjoint_wallFloor (hfree : ∀ i, ∃ x, X.comp x = i) {x y : Fin D.numCrossings × Fin 4}
    (h : X.stateCircle x ≠ X.stateCircle y) : Disjoint (X.wallFloor x) (X.wallFloor y) := by
  have hcl := X.closure_stateDisc hfree
  have key : ∀ {x y : Fin D.numCrossings × Fin 4}, X.stateCircle x ≠ X.stateCircle y →
      ∀ q ∈ X.stateWall x, q ∉ X.stateFloor y := by
    rintro x y h q ⟨hq, hz, -⟩ ⟨hq', hz' : q.2 = X.depth y⟩
    rcases X.stateDisc_trichotomy hfree h with hd | hd | hd
    · exact disjoint_left.1 hd (by rw [hcl]; exact Or.inr hq) hq'
    · exact disjoint_left.1 (X.disjoint_stateDisc_stateCircle hfree x) (hd hq') hq
    · linarith [X.depth_lt_depth hfree hd]
  rw [disjoint_left]
  rintro q (hx | hx) (hy | hy)
  · exact disjoint_left.1 (X.disjoint_stateCircle h) hx.1 hy.1
  · exact key h q hx hy
  · exact key h.symm q hy hx
  · obtain ⟨hqx, hzx : q.2 = X.depth x⟩ := hx
    obtain ⟨hqy, hzy : q.2 = X.depth y⟩ := hy
    rcases X.stateDisc_trichotomy hfree h with hd | hd | hd
    · exact disjoint_left.1 hd hqx hqy
    · linarith [X.depth_lt_depth hfree hd]
    · linarith [X.depth_lt_depth hfree hd]

/-- A point of a band, from its coordinates. -/
def bandPoint (c : Fin D.numCrossings) (w : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (X.square c w.1, w.2)

/-- A point of two bands is one point of one band. -/
lemma bandPoint_inj {c d : Fin D.numCrossings} {v w : (ℝ × ℝ) × ℝ} (hv : v ∈ band) (hw : w ∈ band)
    (h : X.bandPoint d w = X.bandPoint c v) : d = c ∧ w = v := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨rfl, e⟩ := X.square_eq_square
    (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hv))
    (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hw)) h1
  exact ⟨rfl, Prod.ext e h2⟩

/-- Two parameters over a point outside the diamonds have one height. -/
lemma height_eq_of_notMem_diamonds {i j : Fin L.numComponents} {s t : ℝ}
    (hd : L.shadow i t ∉ X.diamonds) (h : L.shadow j s = L.shadow i t) :
    L.curve j s 2 = L.curve i t 2 := by
  by_contra hne
  obtain ⟨⟨c, b⟩, hb⟩ : (i, Int.fract t) ∈ range X.strand := by
    refine (X.mem_range _).2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
    refine (L.isDoublePoint_iff_of_eq_add_int i (Int.fract t) ⌊t⌋).1 ?_
    rw [Int.fract_add_floor]
    refine L.isDoublePoint_of_eq (q := (j, s)) h ?_
    rintro ⟨rfl, k, hk⟩
    simp only at hk
    apply hne
    rw [hk, L.curve_add_int]
  obtain ⟨h1, h2⟩ : X.comp (c, b) = i ∧ X.time (c, b) = Int.fract t := Prod.ext_iff.1 hb
  refine hd (mem_iUnion.2 ⟨c, axisPoint D (c, b) 0, ?_, ?_⟩)
  · rw [mem_ofPred_eq]
    rw [axisPoint_norm, abs_zero]
    exact one_pos
  · rw [← X.shadow_axisPoint (c, b) ⌊t⌋, h1, h2, mul_zero, add_zero, Int.fract_add_floor]

/-- A point below the edge is below every strand over it. -/
theorem le_height_of_isBelowEdge {i : Fin L.numComponents} {t z : ℝ}
    (h : X.IsBelowEdge (L.shadow i t) z) : z ≤ L.curve i t 2 := by
  rcases h with ⟨j, s, he, hd, hz⟩ | ⟨c, σ, u, hσ, hu, he, hz⟩
  · rwa [X.height_eq_of_notMem_diamonds hd he] at hz
  · rcases X.height_square (mem_outerSquare_of_norm_le hu) he.symm with ⟨h0, e⟩ | ⟨h0, e⟩
    · rwa [cornerTop_of_snd_eq_zero hσ h0, ← e] at hz
    · rwa [cornerTop_of_fst_eq_zero hσ h0, ← e] at hz

/-- The inside of a band is off the link. -/
theorem bandPoint_mem_openStateSurface {c : Fin D.numCrossings} {w : (ℝ × ℝ) × ℝ} (hw : w ∈ band)
    (hz : |w.2| < 1) : X.bandPoint c w ∈ X.openStateSurface := by
  refine ⟨Or.inl (mem_iUnion.2 ⟨c, w, hw, rfl⟩), fun h => ?_⟩
  obtain ⟨i, t, ht, he⟩ := planeHeight_mem_image_iff.1 h
  rcases X.height_square (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hw)) ht with
    ⟨-, e⟩ | ⟨-, e⟩ <;> rw [show w.2 = L.curve i t 2 from he.symm, e] at hz <;> simp at hz

/-- The two edges of a band are on the link. -/
theorem abs_lt_one_of_bandPoint {c : Fin D.numCrossings} {w : (ℝ × ℝ) × ℝ} (hw : w ∈ band)
    (h : X.bandPoint c w ∈ X.openStateSurface) : |w.2| < 1 := by
  refine hw.2.1.lt_of_ne fun he => h.2 (planeHeight_mem_image_iff.2 ?_)
  have hn := abs_add_abs_le_of_mem_band hw
  have hr := X.radius_pos
  have hu1 : |w.1.1| ≤ 1 := by linarith [abs_nonneg w.1.2]
  have hu2 : |w.1.2| ≤ 1 := by linarith [abs_nonneg w.1.1]
  rcases (abs_eq zero_le_one).1 he with hz | hz
  · have h0 : w.1.2 = 0 := by
      have := hw.2.2
      rw [hz] at this
      linarith
    refine ⟨(X.strand (c, true)).1, (X.strand (c, true)).2 + (D.sign c : ℝ) * (X.radius * w.1.1),
      ?_, ?_⟩
    · simp [bandPoint, square, LinkDiagram.Visits.scaledChart, Link.crossingChart, h0]
    · rw [X.height_visit c true]
      · simp [bandPoint, hz]
      · have hs : |(D.sign c : ℝ)| = 1 := by
          cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]
        rw [abs_mul, hs, one_mul, abs_mul, abs_of_pos hr]
        nlinarith
  · have h0 : w.1.1 = 0 := by
      have := hw.2.2
      rw [hz] at this
      linarith
    refine ⟨(X.strand (c, false)).1, (X.strand (c, false)).2 + -(X.radius * w.1.2), ?_, ?_⟩
    · simp [bandPoint, square, LinkDiagram.Visits.scaledChart, Link.crossingChart, h0, X.meets c]
    · rw [X.height_visit c false]
      · simp [bandPoint, hz]
      · rw [abs_neg, abs_mul, abs_of_pos hr]
        nlinarith

end Crossings

end Canon.StateSurface
