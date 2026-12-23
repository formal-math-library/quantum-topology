/-
When a set in the regions of a complex draws a pattern.
-/
import Canon.Lemmas.Links5.Proofs.LevelCurve
import Canon.Lemmas.NormalSurfaces.Knottedness.Lift

/-!
# Sets that draw a pattern

A surface in general position draws a pattern: the points that it has on the edges, in their order,
and the pairs of these points that it joins in the regions. A surface in the complex cut along
another one that has no points on the cuts draws a pattern in the complex itself.

## Main definitions

* `Links5.DrawsPattern`: the set has the points and arcs of a pattern.
* `Links5.oldEdge`: the edges of a complex in the complex cut along a surface.

## Main results

* `Links5.DrawsPattern.lift`: what is drawn in the complex itself.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {R : Type*} [TopologicalSpace R]

/-- The set `T` draws the pattern `Q` in the regions `R` of a complex, whose edges are run through
by `edge`: on every edge it has the points of `Q`, at the times `t` and in their order, and in the
regions it joins the points that `Q` joins. -/
structure DrawsPattern (edge : Fin C.size → Ico (0 : ℝ) 1 → R) (T : Set R) (Q : C.Pattern)
    (t : Point Q.count → Ico (0 : ℝ) 1) : Prop where
  /-- The points on an edge are numbered in their order. -/
  lt : ∀ z w, z.1 = w.1 → z.2.1 < w.2.1 → t z < t w
  /-- There are no other points on edges. -/
  mem_iff : ∀ d x, edge d x ∈ T ↔ ∃ z, z.1 = d ∧ t z = x
  /-- The arcs join the same points. -/
  arc : ∀ z w, edge w.1 (t w) ∈ connectedComponentIn T (edge z.1 (t z)) ↔ w = z ∨ w = Q.arc z

/-- The time on an edge with `n + 1` segments at a time on the segment `i`. -/
noncomputable def segTime {n : ℕ} (i : Fin (n + 1)) (x : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨(i + x) / (n + 1), div_nonneg (by have := x.2.1; positivity) (by positivity), by
    rw [div_lt_one (by positivity)]
    have : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.2
    linarith [x.2.2]⟩

/-- Later segments have later times. -/
theorem segTime_lt_segTime {n : ℕ} {i j : Fin (n + 1)} {x y : Ico (0 : ℝ) 1}
    (h : i < j ∨ i = j ∧ x < y) : segTime i x < segTime j y := by
  refine Subtype.mk_lt_mk.2 (div_lt_div_of_pos_right ?_ (by positivity))
  rcases h with h | ⟨rfl, h⟩
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.1 h
    linarith [x.2.2, y.2.1]
  · exact add_lt_add_right (Subtype.mk_lt_mk.1 h) _

/-- Different segments have different times. -/
theorem segTime_injective {n : ℕ} {i j : Fin (n + 1)} {x y : Ico (0 : ℝ) 1}
    (h : segTime i x = segTime j y) : i = j ∧ x = y := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (segTime_lt_segTime (.inl hij)).ne
  · rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact absurd h (segTime_lt_segTime (.inr ⟨rfl, hxy⟩)).ne
    · exact ⟨rfl, rfl⟩
    · exact absurd h (segTime_lt_segTime (.inr ⟨rfl, hxy⟩)).ne'
  · exact absurd h (segTime_lt_segTime (.inl hij)).ne'

/-- The segment at a time on an edge, and the time on it. -/
noncomputable def segAt (n : ℕ) (y : Ico (0 : ℝ) 1) : Fin (n + 1) × Ico (0 : ℝ) 1 :=
  have h0 : 0 ≤ (n + 1) * (y : ℝ) := mul_nonneg (by positivity) y.2.1
  have h1 : (n + 1) * (y : ℝ) < (n + 1 : ℕ) := by
    push_cast
    exact (mul_lt_mul_of_pos_left y.2.2 (by positivity)).trans_eq (mul_one _)
  (⟨⌊(n + 1) * (y : ℝ)⌋₊, (Nat.floor_lt h0).2 h1⟩,
    ⟨(n + 1) * (y : ℝ) - ⌊(n + 1) * (y : ℝ)⌋₊, sub_nonneg.2 (Nat.floor_le h0), by
      linarith [Nat.lt_floor_add_one ((n + 1) * (y : ℝ))]⟩)

/-- Every time on an edge is a time on one segment. -/
theorem segTime_segAt (n : ℕ) (y : Ico (0 : ℝ) 1) : segTime (segAt n y).1 (segAt n y).2 = y := by
  refine Subtype.ext ?_
  show ((⌊(n + 1) * (y : ℝ)⌋₊ : ℝ) + ((n + 1) * (y : ℝ) - ⌊(n + 1) * (y : ℝ)⌋₊)) / (n + 1) = y
  field_simp
  ring

/-- The edges of a complex in the regions of the complex cut along a surface. -/
noncomputable def oldEdge (P : C.Pattern) (edge : Fin (C.cut P).size → Ico (0 : ℝ) 1 → R)
    (d : Fin C.size) (y : Ico (0 : ℝ) 1) : R :=
  edge (cutEquiv P (.seg ⟨d, (segAt (P.count d) y).1⟩)) (segAt (P.count d) y).2

omit [TopologicalSpace R] in
/-- The points of an old edge on a segment. -/
theorem oldEdge_segTime (P : C.Pattern) (edge : Fin (C.cut P).size → Ico (0 : ℝ) 1 → R)
    (x : Place P.count) (y : Ico (0 : ℝ) 1) :
    oldEdge P edge x.1 (segTime x.2 y) = edge (cutEquiv P (.seg x)) y := by
  obtain ⟨h₁, h₂⟩ := segTime_injective (segTime_segAt (P.count x.1) (segTime x.2 y))
  rw [oldEdge, h₁, h₂]

/-- **A surface away from the cuts, seen in the complex.** Its points `e u` are on the segments
`i u` of the old edges. -/
theorem DrawsPattern.of_segments {P Q' : C.Pattern} {Q : (C.cut P).Pattern}
    {edge : Fin (C.cut P).size → Ico (0 : ℝ) 1 → R} {T : Set R} {t : Point Q.count → Ico (0 : ℝ) 1}
    (h : DrawsPattern edge T Q t) {e : Point Q'.count → Point Q.count} (he : e.Bijective)
    {i : ∀ u : Point Q'.count, Fin (P.count u.1 + 1)}
    (hi : ∀ u, (e u).1 = cutEquiv P (.seg ⟨u.1, i u⟩))
    (hlt : ∀ u w, u.1 = w.1 → u.2.1 < w.2.1 →
      (i u).1 < (i w).1 ∨ (i u).1 = (i w).1 ∧ (e u).2.1 < (e w).2.1)
    (harc : ∀ u, e (Q'.arc u) = Q.arc (e u)) :
    DrawsPattern (oldEdge P edge) T Q' fun u => segTime (i u) (t (e u)) := by
  have hedge : ∀ u, oldEdge P edge u.1 (segTime (i u) (t (e u))) = edge (e u).1 (t (e u)) :=
    fun u => by rw [oldEdge_segTime P edge ⟨u.1, i u⟩, hi]
  refine ⟨fun u w h₁ h₂ => ?_, fun d y => ⟨fun hy => ?_, ?_⟩, fun u w => ?_⟩
  · have key : ∀ {d d' : Fin C.size} {i : Fin (P.count d + 1)} {j : Fin (P.count d' + 1)}
        {x y : Ico (0 : ℝ) 1}, d = d' → (i.1 < j.1 ∨ i.1 = j.1 ∧ x < y) →
          segTime i x < segTime j y := by
      rintro d _ i j x y rfl (h | ⟨h, h'⟩)
      · exact segTime_lt_segTime (.inl h)
      · exact segTime_lt_segTime (.inr ⟨Fin.ext h, h'⟩)
    refine key h₁ ((hlt u w h₁ h₂).imp_right fun ⟨h₃, h₄⟩ => ⟨h₃, h.lt _ _ ?_ h₄⟩)
    rw [hi, hi]
    exact congrArg (fun x => cutEquiv P (.seg x)) (Place.ext_val h₁ h₃)
  · obtain ⟨j, x, rfl⟩ : ∃ (j : Fin (P.count d + 1)) (x : Ico (0 : ℝ) 1), segTime j x = y :=
      ⟨_, _, segTime_segAt _ y⟩
    rw [oldEdge_segTime P edge ⟨d, j⟩, h.mem_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨u, rfl⟩ := he.2 z
    obtain ⟨rfl, hij⟩ := Sigma.mk.inj
      (CutDart.seg.inj ((cutEquiv P).injective ((hi u).symm.trans hz)))
    exact ⟨u, rfl, by rw [eq_of_heq hij]⟩
  · rintro ⟨u, rfl, rfl⟩
    rw [hedge, h.mem_iff]
    exact ⟨_, rfl, rfl⟩
  · rw [hedge, hedge, h.arc, ← harc, he.1.eq_iff, he.1.eq_iff]

/-- The lifted pattern is drawn in the complex. -/
theorem DrawsPattern.lift {P : C.Pattern} {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q)
    {edge : Fin (C.cut P).size → Ico (0 : ℝ) 1 → R} {T : Set R} {t : Point Q.count → Ico (0 : ℝ) 1}
    (h : DrawsPattern edge T Q t) : ∃ t', DrawsPattern (oldEdge P edge) T (Pattern.lift hQ) t' := by
  let e : Point (Pattern.lift hQ).count ≃ Point Q.count := (liftPoint hQ).symm
  have hex : ∀ u : Point (Pattern.lift hQ).count, ∃ i : Fin (P.count u.1 + 1),
      ∃ a : Fin (segCount Q ⟨u.1, i⟩), e u = segPoint ⟨⟨u.1, i⟩, a⟩ ∧
        u.2.1 = segOffset Q ⟨u.1, i⟩ + a.1 := fun u => by
    obtain ⟨z, rfl⟩ := (liftPoint hQ).surjective u
    obtain ⟨x, rfl⟩ := hQ.segPoint_surjective z
    have hx := (liftPoint hQ).symm_apply_apply (segPoint x)
    have hv := val_liftPoint_segPoint hQ x
    have h₁ := fst_liftPoint_segPoint hQ x
    generalize liftPoint hQ (segPoint x) = u at hx hv h₁
    obtain ⟨d, m⟩ := u
    obtain ⟨⟨d', i⟩, a⟩ := x
    obtain rfl : d = d' := h₁
    exact ⟨i, a, hx, hv⟩
  choose i a hi hv using hex
  refine ⟨_, h.of_segments e.bijective (fun u => congrArg Sigma.fst (hi u)) ?_ fun u => ?_⟩
  · rintro ⟨d, m⟩ ⟨d', m'⟩ h₁ h₂
    obtain rfl : d = d' := h₁
    rw [hv, hv] at h₂
    rcases lt_trichotomy (i ⟨d, m⟩) (i ⟨d, m'⟩) with hij | hij | hij
    · exact .inl hij
    · refine .inr ⟨congrArg _ hij, ?_⟩
      have e₁ := congrArg (fun i => segOffset Q ⟨d, i⟩) hij
      have e₂ := congrArg (fun z : Point Q.count => z.2.1) (hi ⟨d, m⟩)
      have e₃ := congrArg (fun z : Point Q.count => z.2.1) (hi ⟨d, m'⟩)
      dsimp only [segPoint] at e₁ e₂ e₃ h₂
      omega
    · have e₁ := segOffset_add_le Q hij
      have e₂ := (a ⟨d, m'⟩).2
      dsimp only at e₁ e₂ h₂
      omega
  · exact (liftPoint hQ).symm_apply_eq.2 ((lift_arc hQ _).symm.trans
      (congrArg _ ((liftPoint hQ).apply_symm_apply u))).symm

end Links5
