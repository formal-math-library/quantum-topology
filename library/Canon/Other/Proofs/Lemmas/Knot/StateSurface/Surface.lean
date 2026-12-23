import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.CircleDiscs
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.FrameChart

/-!
# The surface of the all-`A` state

For a link in standard position over its crossings: a half twisted band in each square, a wall
from the link and the ends of the bands down along each circle of the all-`A` state, and a disc
that closes each wall at a depth which is smaller for circles further inside. It lives in the
product of the plane with the line of heights.

## Main definitions

* `Canon.StateSurface.Crossings.stateSurface`, `Canon.StateSurface.Crossings.openStateSurface`

## Main results

* `Canon.StateSurface.Crossings.mem_stateSurface_square_iff`,
  `Canon.StateSurface.Crossings.mem_stateSurface_far_iff`
* `Canon.StateSurface.Crossings.isClosed_stateSurface`
-/

noncomputable section

open Set

namespace Canon.StateSurface

/-- A point of the band lies over the diamond. -/
lemma abs_add_abs_le_of_mem_band {q : (ℝ × ℝ) × ℝ} (hq : q ∈ band) : |q.1.1| + |q.1.2| ≤ 1 := by
  obtain ⟨hs, hz, hp⟩ := hq
  have hd : |q.1.1 - q.1.2| ≤ 1 := by
    rw [hp, abs_mul]
    exact mul_le_one₀ hs (abs_nonneg _) hz
  obtain ⟨a, b⟩ := abs_le.1 hs
  obtain ⟨c, d⟩ := abs_le.1 hd
  rcases abs_cases q.1.1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases q.1.2 with ⟨f, -⟩ | ⟨f, -⟩ <;>
    rw [e, f] <;> linarith

/-- An arc lies in the closed quadrant of its side, outside the open diamond. -/
lemma bounds_of_mem_cornerArc {σ : Bool} {u : ℝ × ℝ} (h : u ∈ cornerArc σ) :
    0 ≤ side σ * u.1 ∧ 0 ≤ side σ * u.2 ∧ 1 ≤ side σ * (u.1 + u.2) ∧
      |u.1| + |u.2| = side σ * (u.1 + u.2) := by
  replace h : side σ * (u.1 + u.2) = max |u.1 - u.2| 1 := h
  have h1 := le_max_right |u.1 - u.2| (1 : ℝ)
  obtain ⟨h2, h3⟩ := abs_le.1 (le_max_left |u.1 - u.2| (1 : ℝ))
  rw [← h] at h1 h2 h3
  cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul] at *
  · have ha : u.1 ≤ 0 := by linarith
    have hb : u.2 ≤ 0 := by linarith
    exact ⟨by linarith, by linarith, h1, by rw [abs_of_nonpos ha, abs_of_nonpos hb]; ring⟩
  · have ha : 0 ≤ u.1 := by linarith
    have hb : 0 ≤ u.2 := by linarith
    exact ⟨ha, hb, h1, by rw [abs_of_nonneg ha, abs_of_nonneg hb]⟩

/-- The top of a wall over a point of an arc on the first axis is `1`. -/
lemma cornerTop_of_snd_eq_zero {σ : Bool} {u : ℝ × ℝ} (h : u ∈ cornerArc σ) (hv : u.2 = 0) :
    cornerTop σ u = 1 := by
  have := (bounds_of_mem_cornerArc h).2.2.1
  rw [hv, add_zero] at this
  rw [cornerTop, hv, sub_zero, min_eq_left this, max_eq_right (by norm_num)]

/-- The top of a wall over a point of an arc on the second axis is `-1`. -/
lemma cornerTop_of_fst_eq_zero {σ : Bool} {u : ℝ × ℝ} (h : u ∈ cornerArc σ) (hu : u.1 = 0) :
    cornerTop σ u = -1 := by
  have := (bounds_of_mem_cornerArc h).2.2.1
  rw [hu, zero_add] at this
  rw [cornerTop, hu, zero_sub, mul_neg, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- An arc outside the closed diamond lies on an axis. -/
lemma eq_zero_of_mem_cornerArc {σ : Bool} {u : ℝ × ℝ} (h : u ∈ cornerArc σ)
    (hu : 1 < |u.1| + |u.2|) : u.1 = 0 ∨ u.2 = 0 := by
  obtain ⟨-, -, -, e⟩ := bounds_of_mem_cornerArc h
  rw [e, show side σ * (u.1 + u.2) = max |u.1 - u.2| 1 from h] at hu
  have hp : 1 ≤ |u.1 - u.2| := by
    by_contra hn
    rw [max_eq_right (not_le.1 hn).le] at hu
    exact lt_irrefl _ hu
  replace h : side σ * (u.1 + u.2) = |u.1 - u.2| := Eq.trans h (max_eq_left hp)
  cases σ <;> rcases abs_cases (u.1 - u.2) with ⟨f, -⟩ | ⟨f, -⟩ <;>
    simp only [side, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, f] at h
  exacts [Or.inl (by linarith), Or.inr (by linarith), Or.inr (by linarith), Or.inl (by linarith)]

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- The slot that names the circle through an arc. -/
def cornerSlot (c : Fin D.numCrossings) (σ : Bool) : Fin D.numCrossings × Fin 4 :=
  (c, if σ then 1 else 3)

/-- The height of the disc that closes the wall of a circle: lower the more circles lie inside. -/
def depth (x : Fin D.numCrossings × Fin 4) : ℝ :=
  -2 - ({S | S ∈ range X.stateCircle ∧ S ⊆ X.stateDisc x} : Set (Set (ℝ × ℝ))).ncard

/-- A height over a point of the circles that is not above the strand or the band end there. -/
def IsBelowEdge (p : ℝ × ℝ) (z : ℝ) : Prop :=
  (∃ i t, L.shadow i t = p ∧ p ∉ X.diamonds ∧ z ≤ L.curve i t 2) ∨
    ∃ c σ u, u ∈ cornerArc σ ∧ |u.1| + |u.2| ≤ 1 ∧ X.square c u = p ∧ z ≤ cornerTop σ u

/-- The band at a crossing. -/
def stateBand (c : Fin D.numCrossings) : Set ((ℝ × ℝ) × ℝ) := Prod.map (X.square c) id '' band

/-- The wall below a circle. -/
def stateWall (x : Fin D.numCrossings × Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  {q | q.1 ∈ X.stateCircle x ∧ X.depth x ≤ q.2 ∧ X.IsBelowEdge q.1 q.2}

/-- The disc that closes the wall of a circle. -/
def stateFloor (x : Fin D.numCrossings × Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  closure (X.stateDisc x) ×ˢ {X.depth x}

/-- The surface of the all-`A` state. -/
def stateSurface : Set ((ℝ × ℝ) × ℝ) :=
  (⋃ c, X.stateBand c) ∪ ⋃ x, (X.stateWall x ∪ X.stateFloor x)

/-- The surface of the all-`A` state off the link. -/
def openStateSurface : Set ((ℝ × ℝ) × ℝ) :=
  X.stateSurface \ planeHeightHomeomorph ⁻¹' L.image

/-- Circles lie at depth at most `-2`. -/
lemma depth_le (x : Fin D.numCrossings × Fin 4) : X.depth x ≤ -2 := by
  simp [depth]

/-- A point of a square is in a diamond only as a point of that diamond. -/
lemma square_mem_diamonds_iff {c : Fin D.numCrossings} {u : ℝ × ℝ} (hu : u ∈ outerSquare) :
    X.square c u ∈ X.diamonds ↔ |u.1| + |u.2| < 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨c, u, h, rfl⟩⟩
  obtain ⟨d, hd⟩ := mem_iUnion.1 h
  obtain ⟨w, hw, e⟩ := hd
  obtain ⟨-, rfl⟩ := X.square_eq_square hu (mem_outerSquare_of_norm_le (le_of_lt hw)) e
  exact hw

/-- The height of a strand over a point of a square. -/
lemma height_square {c : Fin D.numCrossings} {u : ℝ × ℝ} (hu : u ∈ outerSquare)
    {i : Fin L.numComponents} {t : ℝ} (h : L.shadow i t = X.square c u) :
    u.2 = 0 ∧ L.curve i t 2 = 1 ∨ u.1 = 0 ∧ L.curve i t 2 = -1 := by
  have hr := X.radius_pos
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hu
  rcases X.meets_chart c u ⟨⟨a1, a2⟩, b1, b2⟩ (i, t) h with
    ⟨h0, hi, k, hk⟩ | ⟨h0, hi, k, hk⟩ <;> simp only at hi hk
  · refine Or.inl ⟨h0, ?_⟩
    rw [show t = _ + ((-k : ℤ) : ℝ) by push_cast; exact eq_add_neg_of_add_eq hk.symm, hi,
      L.curve_add_int, X.height_visit c true _ ?_]
    · rfl
    · have : |(D.sign c : ℝ)| = 1 := by cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]
      rw [abs_mul, this, one_mul, abs_le]
      constructor <;> nlinarith
  · refine Or.inr ⟨h0, ?_⟩
    rw [show t = _ + ((-k : ℤ) : ℝ) by push_cast; exact eq_add_neg_of_add_eq hk.symm, hi,
      L.curve_add_int, X.height_visit c false _ ?_]
    · rfl
    · rw [abs_neg, abs_le]
      constructor <;> nlinarith

/-- The two axes of a square lie on the shadow. -/
lemma exists_shadow_eq_square (c : Fin D.numCrossings) {u : ℝ × ℝ} (h : u.1 = 0 ∨ u.2 = 0) :
    ∃ i t, L.shadow i t = X.square c u := by
  rcases h with h | h
  · refine ⟨(X.strand (c, false)).1, (X.strand (c, false)).2 + -(X.radius * u.2), ?_⟩
    simp [LinkDiagram.Visits.scaledChart, Link.crossingChart, h, X.meets c]
  · refine ⟨(X.strand (c, true)).1, (X.strand (c, true)).2 + (D.sign c : ℝ) * (X.radius * u.1), ?_⟩
    simp [LinkDiagram.Visits.scaledChart, Link.crossingChart, h]

/-- Over an arc in a square, below the edge is below the top of the wall. -/
lemma isBelowEdge_square_iff {c : Fin D.numCrossings} {σ : Bool} {u : ℝ × ℝ} {z : ℝ}
    (hu : u ∈ outerSquare) (hσ : u ∈ cornerArc σ) :
    X.IsBelowEdge (X.square c u) z ↔ z ≤ cornerTop σ u := by
  constructor
  · rintro (⟨i, t, hp, -, hz⟩ | ⟨d, τ, w, hw, hw1, e, hz⟩)
    · rcases X.height_square hu hp with ⟨h0, e⟩ | ⟨h0, e⟩
      · rwa [cornerTop_of_snd_eq_zero hσ h0, ← e]
      · rwa [cornerTop_of_fst_eq_zero hσ h0, ← e]
    · obtain ⟨-, rfl⟩ := X.square_eq_square hu (mem_outerSquare_of_norm_le hw1) e
      rwa [cornerArc_unique hσ hw]
  · intro hz
    rcases le_or_gt (|u.1| + |u.2|) 1 with h | h
    · exact Or.inr ⟨c, σ, u, hσ, h, rfl, hz⟩
    · obtain ⟨i, t, ht⟩ := X.exists_shadow_eq_square c (eq_zero_of_mem_cornerArc hσ h)
      refine Or.inl ⟨i, t, ht, fun hd => h.not_gt ((X.square_mem_diamonds_iff hu).1 hd), ?_⟩
      rcases X.height_square hu ht with ⟨h0, e⟩ | ⟨h0, e⟩
      · rwa [e, ← cornerTop_of_snd_eq_zero hσ h0]
      · rwa [e, ← cornerTop_of_fst_eq_zero hσ h0]

/-- A point at height at most `-1` over the circles is below the edge. -/
lemma isBelowEdge_of_le {p : ℝ × ℝ} (hp : p ∈ X.stateCurves) {z : ℝ} (hz : z ≤ -1) :
    X.IsBelowEdge p z := by
  rcases hp with ⟨hp, hd⟩ | hp
  · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := hp
    exact Or.inl ⟨i, t, rfl, hd, hz.trans (abs_le.1 (X.abs_height_le i t)).1⟩
  · simp only [cuts, mem_iUnion] at hp
    obtain ⟨c, σ, u, ⟨hσ, hu⟩, rfl⟩ := hp
    exact Or.inr ⟨c, σ, u, hσ, hu, rfl, hz.trans (le_max_left _ _)⟩

/-- The depth belongs to the circle. -/
lemma depth_congr {x y : Fin D.numCrossings × Fin 4} (h : X.stateCircle x = X.stateCircle y) :
    X.depth x = X.depth y := by
  simp only [depth, stateDisc, h]

/-- Over a square and above the floors the surface is the band with its two walls. -/
theorem mem_stateSurface_square_iff {c : Fin D.numCrossings} {u : ℝ × ℝ} {z : ℝ}
    (hu' : u ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3) (hz : -2 < z) :
    (X.square c u, z) ∈ X.stateSurface ↔
      (u, z) ∈ cornerSurface fun σ => X.depth (cornerSlot c σ) := by
  have hu : u ∈ outerSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu'
  have hmem : ∀ σ, u ∈ cornerArc σ → X.square c u ∈ X.stateCircle (cornerSlot c σ) := fun σ h =>
    (X.square_mem_stateCircle_iff c hu' _).2 (by
      cases σ
      exacts [Or.inr ⟨h, rfl⟩, Or.inl ⟨h, rfl⟩])
  constructor
  · rintro (hb | hw)
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hb
      obtain ⟨⟨w, z'⟩, hw, e⟩ := hd
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ :=
        X.square_eq_square hu (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hw)) e1
      exact Or.inl (Or.inl hw)
    · obtain ⟨x, ⟨hx, hd, hb⟩ | ⟨-, hd⟩⟩ := mem_iUnion.1 hw
      · have hσ := (X.square_mem_stateCurves_iff c hu).1 (connectedComponentIn_subset _ _ hx)
        have key : ∀ σ, u ∈ cornerArc σ → (u, z) ∈ cornerWall σ (X.depth (cornerSlot c σ)) :=
          fun σ hσ => by
          refine ⟨hσ, ?_, (X.isBelowEdge_square_iff hu hσ).1 hb⟩
          rwa [X.depth_congr ((connectedComponentIn_eq (hmem _ hσ)).trans
            (connectedComponentIn_eq hx).symm)]
        exact hσ.elim (fun h => Or.inl (Or.inr (key true h))) fun h => Or.inr (key false h)
      · exact absurd (X.depth_le x) (not_le.2 (hd ▸ hz))
  · rintro ((hb | hw) | hw)
    · exact Or.inl (mem_iUnion.2 ⟨c, (u, z), hb, rfl⟩)
    all_goals
      obtain ⟨hσ, hd, ht⟩ := hw
      exact Or.inr (mem_iUnion.2 ⟨_, Or.inl ⟨hmem _ hσ, hd,
        (X.isBelowEdge_square_iff hu hσ).2 ht⟩⟩)

/-- Above the floors and away from the bands and cuts the surface hangs below the strands. -/
theorem mem_stateSurface_far_iff (hfree : ∀ i, ∃ x, X.comp x = i) {p : ℝ × ℝ} {z : ℝ}
    (hp : ∀ c, p ∉ X.square c '' {u | |u.1| + |u.2| ≤ 1}) (hz : -2 < z) :
    (p, z) ∈ X.stateSurface ↔ ∃ i t, L.shadow i t = p ∧ z ≤ L.curve i t 2 := by
  constructor
  · rintro (hb | hw)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hb
      obtain ⟨⟨w, z'⟩, hw, e⟩ := hc
      exact absurd ⟨w, abs_add_abs_le_of_mem_band hw, congrArg Prod.fst e⟩ (hp c)
    · obtain ⟨x, ⟨-, -, hb⟩ | ⟨-, hd⟩⟩ := mem_iUnion.1 hw
      · rcases hb with ⟨i, t, ht, -, hzt⟩ | ⟨c, σ, u, -, hu, e, -⟩
        · exact ⟨i, t, ht, hzt⟩
        · exact absurd ⟨u, hu, e⟩ (hp c)
      · exact absurd (X.depth_le x) (not_le.2 (hd ▸ hz))
  · rintro ⟨i, t, rfl, hzt⟩
    have hd : L.shadow i t ∉ X.diamonds := fun h => by
      obtain ⟨c, u, hu, e⟩ := mem_iUnion.1 h
      exact hp c ⟨u, show |u.1| + |u.2| ≤ 1 from le_of_lt hu, e⟩
    obtain ⟨x, hx⟩ :=
      X.exists_mem_stateCircle hfree (Or.inl ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hd⟩)
    exact Or.inr (mem_iUnion.2 ⟨x, Or.inl ⟨hx, (X.depth_le x).trans hz.le,
      Or.inl ⟨i, t, rfl, hd, hzt⟩⟩⟩)

/-- The diamonds are open. -/
lemma isOpen_diamonds : IsOpen X.diamonds := by
  refine isOpen_iUnion fun c => ?_
  have hsub : {u : ℝ × ℝ | |u.1| + |u.2| < 1} ⊆ outerSquare :=
    fun u hu => mem_outerSquare_of_norm_le (le_of_lt hu)
  have hopen : IsOpen {u : ℝ × ℝ | |u.1| + |u.2| < 1} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨e, he, hef⟩ := exists_planeHomeomorph hopen (X.continuous_square c).continuousOn
    ((X.injOn_chart c).mono hsub)
  rw [← hef]
  exact e.isOpen_image_of_subset_source hopen he.ge

/-- A wall is compact. -/
lemma isCompact_stateWall (hfree : ∀ i, ∃ x, X.comp x = i) (x : Fin D.numCrossings × Fin 4) :
    IsCompact (X.stateWall x) := by
  set d := X.depth x
  let edge : Fin L.numComponents → Set ((ℝ × ℝ) × ℝ) := fun i =>
    (fun q : ℝ × ℝ => (L.shadow i q.1, q.2)) ''
      (Icc 0 1 ×ˢ Icc d 1 ∩ {q | q.2 ≤ L.curve i q.1 2})
  let cut : Fin D.numCrossings × Bool → Set ((ℝ × ℝ) × ℝ) := fun y =>
    Prod.map (X.square y.1) id '' (((cornerArc y.2 ∩ {u | |u.1| + |u.2| ≤ 1}) ×ˢ Icc d 1) ∩
      {q | q.2 ≤ cornerTop y.2 q.1})
  have hedge : ∀ i, IsCompact (edge i) := fun i =>
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd
      (((contDiff_euclidean.1 (L.smooth i) 2).continuous).comp continuous_fst))).image
        (((L.contDiff_shadow i).continuous.comp continuous_fst).prodMk continuous_snd)
  have hcut : ∀ y, IsCompact (cut y) := fun y => by
    refine ((IsCompact.prod ?_ isCompact_Icc).inter_right (isClosed_le continuous_snd
      (by unfold cornerTop; fun_prop))).image ((X.continuous_square y.1).prodMap continuous_id)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_cornerArc _).inter (isClosed_le (by fun_prop) continuous_const))
      fun u hu => mem_outerSquare_of_norm_le hu.2
  have e : X.stateWall x = Prod.fst ⁻¹' X.stateCircle x ∩
      (((⋃ i, edge i) ∩ Prod.fst ⁻¹' X.diamondsᶜ) ∪ ⋃ y, cut y) := by
    ext ⟨p, z⟩
    constructor
    · rintro ⟨hp, hd, ⟨i, t, rfl, hnd, hz⟩ | ⟨c, σ, u, hσ, hu, rfl, hz⟩⟩
      · refine ⟨hp, Or.inl ⟨mem_iUnion.2 ⟨i, (Int.fract t, z),
          ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hd,
            hz.trans (abs_le.1 (X.abs_height_le i t)).2⟩, ?_⟩, ?_⟩, hnd⟩⟩
        · show z ≤ L.curve i (Int.fract t) 2
          rwa [← L.curve_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
        · simp only
          rw [← L.shadow_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
      · exact ⟨hp, Or.inr (mem_iUnion.2 ⟨(c, σ), (u, z), ⟨⟨⟨hσ, hu⟩, hd,
          hz.trans (max_le (by norm_num) (min_le_left _ _))⟩, hz⟩, rfl⟩)⟩
    · rintro ⟨hp, ⟨he, hnd⟩ | hy⟩
      · obtain ⟨i, ⟨t, z'⟩, ⟨⟨-, hd, -⟩, hz⟩, e⟩ := mem_iUnion.1 he
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hp, hd, Or.inl ⟨i, t, rfl, hnd, hz⟩⟩
      · obtain ⟨⟨c, σ⟩, ⟨u, z'⟩, ⟨⟨⟨hσ, hu⟩, hd, -⟩, hz⟩, e⟩ := mem_iUnion.1 hy
        simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hp, hd, Or.inr ⟨c, σ, u, hσ, hu, rfl, hz⟩⟩
  rw [e]
  exact (((isCompact_iUnion hedge).inter_right
    (X.isOpen_diamonds.isClosed_compl.preimage continuous_fst)).union
      (isCompact_iUnion hcut)).inter_left
        ((X.isCompact_stateCircle hfree x).isClosed.preimage continuous_fst)

/-- A band is compact. -/
lemma isCompact_stateBand (c : Fin D.numCrossings) : IsCompact (X.stateBand c) := by
  refine IsCompact.image ?_ ((X.continuous_square c).prodMap continuous_id)
  refine ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).of_isClosed_subset ?_
    (fun q hq => (⟨mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hq), abs_le.1 hq.2.1⟩ :
      q ∈ outerSquare ×ˢ Icc (-1 : ℝ) 1))
  unfold band
  simp only [ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop)))

/-- The surface is compact. -/
theorem isCompact_stateSurface (hfree : ∀ i, ∃ x, X.comp x = i) :
    IsCompact X.stateSurface :=
  (isCompact_iUnion X.isCompact_stateBand).union (isCompact_iUnion fun x =>
    (X.isCompact_stateWall hfree x).union
      ((X.isBounded_stateDisc hfree x).isCompact_closure.prod isCompact_singleton))

/-- The surface is closed. -/
theorem isClosed_stateSurface (hfree : ∀ i, ∃ x, X.comp x = i) : IsClosed X.stateSurface :=
  (X.isCompact_stateSurface hfree).isClosed

end Crossings

end Canon.StateSurface
