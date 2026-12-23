/-
Rounding a chord pattern of an ideal triangulation to an arc system.
-/
import Canon.Lemmas.Surface.NormalRealisation.Defs
import Canon.Lemmas.Surface.NormalRealisation.Arc
import Canon.Lemmas.Surface.NormalRealisation.FaceArc
import Mathlib.SetTheory.Cardinal.Order

/-!
# Rounding a chord pattern

The chords of a chord pattern of a smooth ideal triangulation are not the pieces of smooth
curves of the surface: two chords which meet at a point of an edge form a corner there, since
nothing relates the two faces across the edge.  This file rounds the corners.  At every point of
an edge at which two chords meet, a whisker is chosen: a short smooth arc of the surface across
the edge.  Each chord is then replaced by the arc of the triangle which follows the lift of the
whisker at its first end, moves over to the chord, and at the other end moves over to the lift of
the whisker there.  The sizes are chosen so small that the arcs stay in disjoint neighbourhoods
of the chords.  The result is an arc system.

## Main definitions

* `Surface.IdealTriangulation.IsRounding lam face a b σ τ mate W Y ε r`: whiskers `W q` with
  lifts `Y q` at the ends `q` of the chords, of size `ε`, within the radius `r` of the ends.
* `Surface.IdealTriangulation.roundedLift`, `Surface.IdealTriangulation.roundedArc`: the rounded
  chords in the triangles, and their images in the surface.

## Main statements

* `Surface.IdealTriangulation.IsChordPattern.exists_isRounding`: a finite chord pattern of a
  smooth ideal triangulation has a rounding.
* `Surface.IdealTriangulation.IsRounding.isArcSystem`: the rounded chords form an arc system.
* `Surface.IdealTriangulation.IsChordPattern.exists_isArcSystem`: a finite chord pattern is
  rounded to an arc system with the same ends.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

/-- The coordinates of a point of the open side `k` are positive, except the one at the vertex
opposite to the side. -/
theorem sideAt_pos {k : Fin 3} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {i : Fin 3} (hi : i ≠ k + 2) :
    0 < sideAt k t i := by
  obtain ⟨ha, hb⟩ := idealTriangle_pos_of_side (sideAt_mem k h0 h1) (sideAt_add_two k t)
  have hik : i = k ∨ i = k + 1 := by
    fin_cases i <;> fin_cases k <;> simp at hi ⊢
  rcases hik with rfl | rfl
  exacts [ha, hb]

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ g i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min g
    exact ⟨g i₀, hg i₀, hi₀⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E} {P : Type*}
  {face : P → F} {a b : P → Fin 3} {σ τ : P → ℝ} {mate : P × Bool → P × Bool}

/-- The point of the triangle at an end of a chord. -/
def chordPt (face : P → F) (a b : P → Fin 3) (σ τ : P → ℝ) (q : P × Bool) : Fin 3 → ℝ :=
  sideAt (chordSide face a b q).2 (chordParam σ τ q)

namespace IsChordPattern

section

variable (hp : lam.IsChordPattern face a b σ τ mate)
include hp

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The end of a chord is a point of the ideal triangle. -/
theorem chordPt_mem (q : P × Bool) : chordPt face a b σ τ q ∈ idealTriangle :=
  sideAt_mem _ (hp.chordParam_mem q).1 (hp.chordParam_mem q).2

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The only vanishing coordinate of the end of a chord is the one at the vertex opposite to its
side. -/
theorem chordPt_apply_eq_zero_iff (q : P × Bool) (i : Fin 3) :
    chordPt face a b σ τ q i = 0 ↔ i = (chordSide face a b q).2 + 2 := by
  constructor
  · intro h
    by_contra hi
    exact (sideAt_pos (hp.chordParam_mem q).1 (hp.chordParam_mem q).2 hi).ne' h
  · rintro rfl
    exact sideAt_add_two _ _

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The two ends of a chord lie on different sides. -/
theorem chordSide_other_ne (q : P × Bool) :
    (chordSide face a b (q.1, !q.2)).2 ≠ (chordSide face a b q).2 := by
  obtain ⟨p, β⟩ := q
  cases β
  · exact (hp.side_ne p).symm
  · exact hp.side_ne p

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The end of a chord lies above the side of the other end. -/
theorem chordPt_other_pos (q : P × Bool) :
    0 < chordPt face a b σ τ q ((chordSide face a b (q.1, !q.2)).2 + 2) :=
  sideAt_pos (hp.chordParam_mem q).1 (hp.chordParam_mem q).2 fun h =>
    hp.chordSide_other_ne q (add_left_injective 2 h)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- No end is its own mate. -/
theorem mate_ne (q : P × Bool) : mate q ≠ q := fun h =>
  hp.chordSide_mate_ne q (by rw [h])

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two ends at the same point of a triangle are equal. -/
theorem eq_of_chordPt_eq {q q' : P × Bool} (hf : face q.1 = face q'.1)
    (h : chordPt face a b σ τ q = chordPt face a b σ τ q') : q = q' := by
  have h1 : (chordSide face a b q).2 + 2 = (chordSide face a b q').2 + 2 := by
    rw [← hp.chordPt_apply_eq_zero_iff q', ← h, hp.chordPt_apply_eq_zero_iff q]
  have h2 : (chordSide face a b q).2 = (chordSide face a b q').2 := add_left_injective 2 h1
  refine hp.eq_of_chordParam_eq q q' (Prod.ext hf h2) ?_
  have h3 := congrFun h ((chordSide face a b q).2 + 1)
  rw [chordPt, sideAt_add_one, h2, chordPt, sideAt_add_one] at h3
  exact h3

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two ends which are glued to each other are mates. -/
theorem mate_eq_of_sideGlued {q q' : P × Bool}
    (h : SideGlued lam.side ⟨face q.1, ⟨chordPt face a b σ τ q, hp.chordPt_mem q⟩⟩
      ⟨face q'.1, ⟨chordPt face a b σ τ q', hp.chordPt_mem q'⟩⟩) : mate q = q' := by
  obtain ⟨k, l, hne, hside, hk0, hl0, -, hl2⟩ := h
  have hk : k = (chordSide face a b q).2 :=
    add_left_injective 2 ((hp.chordPt_apply_eq_zero_iff q _).1 hk0)
  have hl : l = (chordSide face a b q').2 :=
    add_left_injective 2 ((hp.chordPt_apply_eq_zero_iff q' _).1 hl0)
  subst hk hl
  have hside' : lam.side (chordSide face a b q).1 (chordSide face a b q).2 =
      lam.side (chordSide face a b q').1 (chordSide face a b q').2 := hside
  have hparam : chordParam σ τ (mate q) = chordParam σ τ q' := by
    have h1 : chordPt face a b σ τ q' ((chordSide face a b q').2 + 1) =
        chordPt face a b σ τ q (chordSide face a b q).2 := hl2
    rw [chordPt, sideAt_add_one, chordPt, sideAt_self] at h1
    rw [hp.chordParam_mate, h1]
  rcases lam.side_le_two (chordSide face a b (mate q)) (chordSide face a b q)
    (chordSide face a b q') (hp.side_mate q) hside' with h1 | h1 | h1
  · exact absurd h1 (hp.chordSide_mate_ne q)
  · exact absurd h1 hne
  · exact hp.eq_of_chordParam_eq _ _ h1 hparam

end

variable {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Whiskers at the ends of the chords.**  At every end of a chord of a chord pattern there
is a crossing arc through the point of the end, with a lift to the triangle of the chord which
starts at the end; and the crossing arcs at two mated ends are reverse to each other. -/
theorem exists_whiskers (h : lam.IsSmooth (𝓡∂ 2) o)
    (hp : lam.IsChordPattern face a b σ τ mate) :
    ∃ (W : P × Bool → ℝ → S) (Y : P × Bool → ℝ → Fin 3 → ℝ), ∀ q, lam.IsCrossingArc (W q) ∧
      lam.IsWhiskerLift (chordSide face a b q).1 (chordSide face a b q).2 (chordParam σ τ q)
        (W q) (Y q) ∧ ∀ x, W (mate q) x = W q (-x) := by
  classical
  let _ : LinearOrder (P × Bool) := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ q, ∃ (w : ℝ → S) (y z : ℝ → Fin 3 → ℝ), lam.IsCrossingArc w ∧
      lam.IsWhiskerLift (chordSide face a b q).1 (chordSide face a b q).2 (chordParam σ τ q)
        w y ∧
      lam.IsWhiskerLift (chordSide face a b (mate q)).1 (chordSide face a b (mate q)).2
        (1 - chordParam σ τ q) (fun x => w (-x)) z := fun q =>
    h.exists_whisker (hp.chordSide_mate_ne q).symm (hp.side_mate q).symm
      (hp.chordParam_mem q).1 (hp.chordParam_mem q).2
  choose w y z hw hy hz using key
  refine ⟨fun q => if q ≤ mate q then w q else fun x => w (mate q) (-x),
    fun q => if q ≤ mate q then y q else z (mate q), fun q => ?_⟩
  by_cases hq : q ≤ mate q
  · have hlt : ¬ mate q ≤ q := not_le.2 (lt_of_le_of_ne hq (hp.mate_ne q).symm)
    simp only [if_pos hq, hp.mate_mate, if_neg hlt]
    exact ⟨hw q, hy q, fun _ => trivial⟩
  · have hle : mate q ≤ q := (not_le.1 hq).le
    simp only [if_neg hq, hp.mate_mate, if_pos hle]
    refine ⟨(hw (mate q)).comp_neg, ?_, fun x => by rw [neg_neg]⟩
    have h1 := hz (mate q)
    rw [hp.mate_mate, hp.chordParam_mate, sub_sub_cancel] at h1
    exact h1

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The radius of a chord pattern.**  There is a radius `r > 0` which is at most half of the
height of every end of a chord above the side of the other end, and such that the
`r`-neighbourhoods of two different chords in one triangle are disjoint. -/
theorem exists_radius [Finite P] (hp : lam.IsChordPattern face a b σ τ mate) :
    ∃ r : ℝ, 0 < r ∧
      (∀ q : P × Bool, r ≤ chordPt face a b σ τ q ((chordSide face a b (q.1, !q.2)).2 + 2) / 2) ∧
      ∀ p p', p ≠ p' → face p = face p' →
        Disjoint
          (Metric.thickening r
            (segment ℝ (chordPt face a b σ τ (p, false)) (chordPt face a b σ τ (p, true))))
          (Metric.thickening r
            (segment ℝ (chordPt face a b σ τ (p', false)) (chordPt face a b σ τ (p', true)))) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_pos_forall_le
    (fun q : P × Bool => chordPt face a b σ τ q ((chordSide face a b (q.1, !q.2)).2 + 2) / 2)
    fun q => half_pos (hp.chordPt_other_pos q)
  have hcomp : ∀ x y : Fin 3 → ℝ, IsCompact (segment ℝ x y) := fun x y => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have key : ∀ pp : P × P, ∃ δ : ℝ, 0 < δ ∧ (pp.1 ≠ pp.2 → face pp.1 = face pp.2 →
      Disjoint
        (Metric.thickening δ
          (segment ℝ (chordPt face a b σ τ (pp.1, false)) (chordPt face a b σ τ (pp.1, true))))
        (Metric.thickening δ
          (segment ℝ (chordPt face a b σ τ (pp.2, false))
            (chordPt face a b σ τ (pp.2, true))))) := by
    intro pp
    by_cases hpp : pp.1 ≠ pp.2 ∧ face pp.1 = face pp.2
    · obtain ⟨δ, hδ, hd⟩ := (hp.disjoint pp.1 pp.2 hpp.1 hpp.2).exists_thickenings
        (hcomp _ _) (hcomp _ _).isClosed
      exact ⟨δ, hδ, fun _ _ => hd⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hpp⟩
  choose g hg hgd using key
  obtain ⟨r₂, hr₂, h₂⟩ := exists_pos_forall_le g hg
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q => (min_le_left _ _).trans (h₁ q),
    fun p p' hne hf => ?_⟩
  have hle : min r₁ r₂ ≤ g (p, p') := (min_le_right _ _).trans (h₂ (p, p'))
  exact (hgd (p, p') hne hf).mono (Metric.thickening_mono hle _) (Metric.thickening_mono hle _)

end IsChordPattern

/-- The whiskers `W q`, with the lifts `Y q`, at the ends `q` of the chords of a chord pattern
form a *rounding* of the pattern, of size `ε` and radius `r`: the whiskers are crossing arcs, at
mated ends they are reverse to each other, the lift `Y q` starts at the end `q` of its chord and
is the data of a half arc of size `ε` towards the other end of the chord; on `[0, ε]` the lift
and the points of the chord at its heights stay within the radius `r` of the end; the radius is
at most half of the height of every end above the side of the other end of its chord, and the
neighbourhoods of radius `r` of two chords in one triangle are disjoint. -/
structure IsRounding (lam : IdealTriangulation S F E) (face : P → F) (a b : P → Fin 3)
    (σ τ : P → ℝ) (mate : P × Bool → P × Bool) (W : P × Bool → ℝ → S)
    (Y : P × Bool → ℝ → Fin 3 → ℝ) (ε r : ℝ) : Prop where
  /-- The size is positive. -/
  eps_pos : 0 < ε
  /-- The size is at most a quarter. -/
  eps_le : ε ≤ 1 / 4
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The whiskers are crossing arcs. -/
  isCrossingArc : ∀ q, lam.IsCrossingArc (W q)
  /-- The lift of a whisker starts at the end of its chord. -/
  isWhiskerLift : ∀ q, lam.IsWhiskerLift (chordSide face a b q).1 (chordSide face a b q).2
    (chordParam σ τ q) (W q) (Y q)
  /-- The whiskers at mated ends are reverse to each other. -/
  mate_apply : ∀ q x, W (mate q) x = W q (-x)
  /-- The lift of a whisker is the data of a half arc towards the other end of the chord. -/
  isData : ∀ q, HalfArc.IsData (chordSide face a b q).2 (chordPt face a b σ τ q)
    (chordPt face a b σ τ (q.1, !q.2)) (Y q) ε
  /-- The lift and the points of the chord at its heights stay near the end. -/
  dist_lt : ∀ q, ∀ u ∈ Icc (0 : ℝ) ε, dist (Y q u) (chordPt face a b σ τ q) < r ∧
    dist (chordPt face a b σ τ q +
      (Y q u ((chordSide face a b q).2 + 2) /
        chordPt face a b σ τ (q.1, !q.2) ((chordSide face a b q).2 + 2)) •
      (chordPt face a b σ τ (q.1, !q.2) - chordPt face a b σ τ q)) (chordPt face a b σ τ q) < r
  /-- The radius is at most half of the height of an end above the side of the other end. -/
  radius_le : ∀ q : P × Bool,
    r ≤ chordPt face a b σ τ q ((chordSide face a b (q.1, !q.2)).2 + 2) / 2
  /-- The neighbourhoods of two chords in one triangle are disjoint. -/
  disjoint : ∀ p p', p ≠ p' → face p = face p' →
    Disjoint
      (Metric.thickening r
        (segment ℝ (chordPt face a b σ τ (p, false)) (chordPt face a b σ τ (p, true))))
      (Metric.thickening r
        (segment ℝ (chordPt face a b σ τ (p', false)) (chordPt face a b σ τ (p', true))))

/-- **A finite chord pattern has a rounding.** -/
theorem IsChordPattern.exists_isRounding [Finite P] {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hp : lam.IsChordPattern face a b σ τ mate) :
    ∃ (W : P × Bool → ℝ → S) (Y : P × Bool → ℝ → Fin 3 → ℝ) (ε r : ℝ),
      lam.IsRounding face a b σ τ mate W Y ε r := by
  obtain ⟨W, Y, hWY⟩ := hp.exists_whiskers h
  obtain ⟨r, hr, hr₁, hr₂⟩ := hp.exists_radius
  have key : ∀ q : P × Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      HalfArc.IsData (chordSide face a b q).2 (chordPt face a b σ τ q)
        (chordPt face a b σ τ (q.1, !q.2)) (Y q) ε ∧
      ∀ u ∈ Icc (0 : ℝ) ε, dist (Y q u) (chordPt face a b σ τ q) < r ∧
        dist (chordPt face a b σ τ q +
          (Y q u ((chordSide face a b q).2 + 2) /
            chordPt face a b σ τ (q.1, !q.2) ((chordSide face a b q).2 + 2)) •
          (chordPt face a b σ τ (q.1, !q.2) - chordPt face a b σ τ q))
          (chordPt face a b σ τ q) < r := by
    intro q
    have hlift := (hWY q).2.1
    have hQ : 0 < chordPt face a b σ τ (q.1, !q.2) ((chordSide face a b q).2 + 2) := by
      have h1 := hp.chordPt_other_pos (q.1, !q.2)
      rwa [Bool.not_not] at h1
    exact HalfArc.exists_pos_forall_isData (hp.chordPt_mem q) (hp.chordPt_mem _)
      (sideAt_add_two _ _) hQ hlift.contDiffOn hlift.zero
      (fun x hx => (hlift.lift x hx).1) hlift.pos hlift.deriv_pos hr
  choose δ hδ hall using key
  obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_forall_le δ hδ
  have hε : 0 < min ε₀ (1 / 4) := lt_min hε₀ (by norm_num)
  refine ⟨W, Y, min ε₀ (1 / 4), r, hε, min_le_right _ _, hr, fun q => (hWY q).1,
    fun q => (hWY q).2.1, fun q => (hWY q).2.2, fun q => ?_, fun q => ?_, hr₁, hr₂⟩
  · exact (hall q _ hε ((min_le_left _ _).trans (hle q))).1
  · exact (hall q _ hε ((min_le_left _ _).trans (hle q))).2

/-- The rounded chord `p` in its triangle: the full arc from the first end of the chord to its
second end, along the lifts of the whiskers at the two ends. -/
def roundedLift (face : P → F) (a b : P → Fin 3) (σ τ : P → ℝ) (Y : P × Bool → ℝ → Fin 3 → ℝ)
    (ε : ℝ) (p : P) : ℝ → Fin 3 → ℝ :=
  HalfArc.fullArc (a p) (b p) (chordPt face a b σ τ (p, false)) (chordPt face a b σ τ (p, true))
    (Y (p, false)) (Y (p, true)) ε

/-- The rounded chord `p` in the surface: the image of the rounded chord of the triangle between
the parameters `0` and `1`, continued by the whiskers at its two ends. -/
def roundedArc (lam : IdealTriangulation S F E) (face : P → F) (a b : P → Fin 3) (σ τ : P → ℝ)
    (W : P × Bool → ℝ → S) (Y : P × Bool → ℝ → Fin 3 → ℝ) (ε : ℝ) (p : P) : ℝ → S :=
  lam.faceCurve (face p) (roundedLift face a b σ τ Y ε p) (W (p, false)) (W (p, true))

namespace IsRounding

variable {W : P × Bool → ℝ → S} {Y : P × Bool → ℝ → Fin 3 → ℝ} {ε r : ℝ}

section

variable (hR : lam.IsRounding face a b σ τ mate W Y ε r)
include hR

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The data of the half arc at the first end of a chord. -/
theorem isData_false (p : P) : HalfArc.IsData (a p) (chordPt face a b σ τ (p, false))
    (chordPt face a b σ τ (p, true)) (Y (p, false)) ε :=
  hR.isData (p, false)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The data of the half arc at the second end of a chord. -/
theorem isData_true (p : P) : HalfArc.IsData (b p) (chordPt face a b σ τ (p, true))
    (chordPt face a b σ τ (p, false)) (Y (p, true)) ε :=
  hR.isData (p, true)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A rounded chord starts at the first end of the chord. -/
theorem roundedLift_zero (p : P) :
    roundedLift face a b σ τ Y ε p 0 = chordPt face a b σ τ (p, false) :=
  HalfArc.fullArc_zero (hR.isData_false p)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A rounded chord ends at the second end of the chord. -/
theorem roundedLift_one (p : P) :
    roundedLift face a b σ τ Y ε p 1 = chordPt face a b σ τ (p, true) :=
  HalfArc.fullArc_one (hR.isData_false p) (hR.isData_true p)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A rounded chord is an arc of its face from the whisker at its first end to the whisker at
its second end. -/
theorem isFaceArc (p : P) : lam.IsFaceArc (face p) (roundedLift face a b σ τ Y ε p)
    (W (p, false)) (W (p, true)) (ε / 4) := by
  have hk := hR.isData_false p
  have hl := hR.isData_true p
  have hε := hR.eps_pos
  have hε' := hR.eps_le
  refine ⟨by linarith, by linarith, fun s hs => HalfArc.fullArc_mem hk hl hs,
    fun s hs => HalfArc.contDiffAt_fullArc hk hl hs,
    fun s hs => HalfArc.deriv_fullArc_ne_zero hk hl hs,
    fun s hs => HalfArc.fullArc_pos hk hl hs, hR.isCrossingArc _, hR.isCrossingArc _,
    fun s hs hmem => ?_, fun s hs hmem => ?_⟩
  · obtain ⟨hy, hlift⟩ := (hR.isWhiskerLift (p, false)).lift s ⟨hs.1, by linarith [hs.2]⟩
    rw [← hlift]
    congr 1
    exact Subtype.ext (HalfArc.fullArc_of_le_quarter hk hs.2)
  · obtain ⟨hy, hlift⟩ := (hR.isWhiskerLift (p, true)).lift (1 - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [← hlift]
    congr 1
    exact Subtype.ext (HalfArc.fullArc_of_ge_quarter hk hs.1)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Read from an end, a rounded chord is the whisker of the end, up to the parameter `ε / 4`. -/
theorem arcEnd_eq (q : P × Bool) {x : ℝ} (hx : x ≤ ε / 4) :
    arcEnd (roundedArc lam face a b σ τ W Y ε) q x = W q x := by
  obtain ⟨p, β⟩ := q
  cases β
  · exact (hR.isFaceArc p).faceCurve_of_le hx
  · have h1 := (hR.isFaceArc p).faceCurve_of_ge (s := 1 - x) (by linarith)
    rw [sub_sub_cancel] at h1
    exact h1

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The lift at the second end of a chord stays above half of the height of that end over the
side of the first end. -/
theorem half_lt (p : P) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) ε) :
    chordPt face a b σ τ (p, true) (a p + 2) / 2 < Y (p, true) u (a p + 2) := by
  have h1 := (hR.dist_lt (p, true) u hu).1
  have h2 : r ≤ chordPt face a b σ τ (p, true) (a p + 2) / 2 := hR.radius_le (p, true)
  have h3 := dist_le_pi_dist (Y (p, true) u) (chordPt face a b σ τ (p, true)) (a p + 2)
  rw [Real.dist_eq] at h3
  have h4 := (abs_lt.1 (lt_of_le_of_lt h3 h1)).1
  linarith

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A rounded chord stays in the neighbourhood of radius `r` of its chord. -/
theorem roundedLift_mem_thickening (p : P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    roundedLift face a b σ τ Y ε p s ∈ Metric.thickening r
      (segment ℝ (chordPt face a b σ τ (p, false)) (chordPt face a b σ τ (p, true))) := by
  have hε := hR.eps_pos
  exact HalfArc.fullArc_mem_thickening (hR.isData_false p) (hR.isData_true p) hR.radius_pos
    (fun u hu => hR.dist_lt (p, false) u ⟨hu.1, by linarith [hu.2]⟩)
    (fun u hu => hR.dist_lt (p, true) u ⟨hu.1, by linarith [hu.2]⟩) hs

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The value of a rounded chord at an end. -/
theorem roundedLift_end (p : P) (β : Bool) :
    roundedLift face a b σ τ Y ε p (if β then 1 else 0) = chordPt face a b σ τ (p, β) := by
  cases β
  · simpa using hR.roundedLift_zero p
  · simpa using hR.roundedLift_one p

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **Two points of the rounded chords coincide only at mated ends.** -/
theorem inj (hp : lam.IsChordPattern face a b σ τ mate) (p p' : P) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) (x' : ℝ) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (heq : roundedArc lam face a b σ τ W Y ε p x = roundedArc lam face a b σ τ W Y ε p' x') :
    (p = p' ∧ x = x') ∨ ∃ β β', mate (p, β) = (p', β') ∧ x = (if β then 1 else 0) ∧
      x' = (if β' then 1 else 0) := by
  have hA := hR.isFaceArc p
  have hA' := hR.isFaceArc p'
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Ioo (0 : ℝ) 1 → ∃ β : Bool, s = if β then 1 else 0 := by
    intro s hs hs'
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · exact ⟨false, by simpa using h0.symm⟩
    · rcases eq_or_lt_of_le hs.2 with h1 | h1
      · exact ⟨true, by simpa using h1⟩
      · exact absurd ⟨h0, h1⟩ hs'
  have hzero : ∀ (p₁ : P) (β : Bool),
      roundedLift face a b σ τ Y ε p₁ (if β then 1 else 0)
        ((chordSide face a b (p₁, β)).2 + 2) = 0 := by
    intro p₁ β
    rw [hR.roundedLift_end p₁ β]
    exact sideAt_add_two _ _
  rw [roundedArc, roundedArc, hA.faceCurve_eq_faceMap hx, hA'.faceCurve_eq_faceMap hx'] at heq
  by_cases hin : x ∈ Ioo (0 : ℝ) 1
  · obtain ⟨hf, hpt⟩ := lam.eq_of_faceMap_eq_of_pos (hA.pos x hin) heq
    have hpt' : roundedLift face a b σ τ Y ε p x = roundedLift face a b σ τ Y ε p' x' :=
      congrArg Subtype.val hpt
    left
    by_cases hpp : p = p'
    · subst hpp
      exact ⟨rfl, HalfArc.injOn_fullArc (hR.isData_false p) (hR.isData_true p) (hR.half_lt p)
        hx hx' hpt'⟩
    · exfalso
      have m1 := hR.roundedLift_mem_thickening p hx
      have m2 := hR.roundedLift_mem_thickening p' hx'
      rw [hpt'] at m1
      exact Set.disjoint_left.1 (hR.disjoint p p' hpp hf) m1 m2
  by_cases hin' : x' ∈ Ioo (0 : ℝ) 1
  · exfalso
    obtain ⟨hf, hpt⟩ := lam.eq_of_faceMap_eq_of_pos (hA'.pos x' hin') heq.symm
    have hpt' : roundedLift face a b σ τ Y ε p' x' = roundedLift face a b σ τ Y ε p x :=
      congrArg Subtype.val hpt
    obtain ⟨β, rfl⟩ := hend x hx hin
    have h1 := hA'.pos x' hin' ((chordSide face a b (p, β)).2 + 2)
    rw [hpt', hzero p β] at h1
    exact lt_irrefl _ h1
  obtain ⟨β, rfl⟩ := hend x hx hin
  obtain ⟨β', rfl⟩ := hend x' hx' hin'
  have e1 : (⟨roundedLift face a b σ τ Y ε p (if β then 1 else 0), hA.mem _ hx⟩ : idealTriangle) =
      ⟨chordPt face a b σ τ (p, β), hp.chordPt_mem (p, β)⟩ := Subtype.ext (hR.roundedLift_end p β)
  have e2 : (⟨roundedLift face a b σ τ Y ε p' (if β' then 1 else 0), hA'.mem _ hx'⟩ :
      idealTriangle) = ⟨chordPt face a b σ τ (p', β'), hp.chordPt_mem (p', β')⟩ :=
    Subtype.ext (hR.roundedLift_end p' β')
  rw [e1, e2] at heq
  rcases lam.faceMap_eq_faceMap_iff.1 heq with ⟨hf, hpt⟩ | hglued
  · have h1 : (p, β) = (p', β') :=
      hp.eq_of_chordPt_eq (q := (p, β)) (q' := (p', β')) hf (congrArg Subtype.val hpt)
    left
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, rfl⟩
  · right
    exact ⟨β, β', hp.mate_eq_of_sideGlued (q := (p, β)) (q' := (p', β')) hglued, rfl, rfl⟩

end

/-- **The rounded chords of a rounding of a chord pattern form an arc system.** -/
theorem isArcSystem {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o)
    (hp : lam.IsChordPattern face a b σ τ mate)
    (hR : lam.IsRounding face a b σ τ mate W Y ε r) :
    lam.IsArcSystem (roundedArc lam face a b σ τ W Y ε) face (roundedLift face a b σ τ Y ε) a b
      mate (ε / 4) where
  rho_pos := by linarith [hR.eps_pos]
  rho_lt := by linarith [hR.eps_le]
  contMDiff p := (hR.isFaceArc p).contMDiff h
  mfderiv_ne_zero p s := (hR.isFaceArc p).mfderiv_ne_zero h s
  isEdgeTransverse p := (hR.isFaceArc p).isEdgeTransverse
  continuousOn p := HalfArc.continuousOn_fullArc (hR.isData_false p) (hR.isData_true p)
  lift p s hs := ⟨(hR.isFaceArc p).mem s hs, ((hR.isFaceArc p).faceCurve_eq_faceMap hs).symm⟩
  pos p := (hR.isFaceArc p).pos
  start p := by
    rw [hR.roundedLift_zero p]
    exact sideAt_add_two _ _
  finish p := by
    rw [hR.roundedLift_one p]
    exact sideAt_add_two _ _
  side_ne := hp.side_ne
  mate_ne := hp.mate_ne
  mate_mate := hp.mate_mate
  join q x hx := by
    have hx' := abs_lt.1 hx
    rw [hR.arcEnd_eq _ hx'.2.le, hR.arcEnd_eq _ (by linarith [hx'.1]), hR.mate_apply]
  inj := hR.inj hp

end IsRounding

/-- **A finite chord pattern is rounded to an arc system.**  Let `lam` be a smooth ideal
triangulation and let the chords `p : P`, finitely many, form a chord pattern.  Then there is an
arc system with the same faces, sides and mating, whose arcs have the same ends as the chords:
the lift of the arc `p` starts at the first end of the chord `p` and ends at its second end. -/
theorem IsChordPattern.exists_isArcSystem [Finite P] {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hp : lam.IsChordPattern face a b σ τ mate) :
    ∃ (α : P → ℝ → S) (y : P → ℝ → Fin 3 → ℝ) (ρ : ℝ), lam.IsArcSystem α face y a b mate ρ ∧
      (∀ p, y p 0 = sideAt (a p) (σ p)) ∧ ∀ p, y p 1 = sideAt (b p) (τ p) := by
  obtain ⟨W, Y, ε, r, hR⟩ := hp.exists_isRounding h
  exact ⟨roundedArc lam face a b σ τ W Y ε, roundedLift face a b σ τ Y ε, ε / 4,
    hR.isArcSystem h hp, hR.roundedLift_zero, hR.roundedLift_one⟩

end IdealTriangulation

end Surface
