/-
The first stage: truncated tetrahedra with the edges in the boundary truncated too.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Stage
import Canon.Lemmas.NormalSurfaces.Knottedness.Truncate

/-!
# The start of a hierarchy

In the truncated tetrahedra an edge in the boundary can still lie between two glued hexagons.
These bridges are truncated, so that in the first stage the gluing keeps the kinds across edges.

## Main definitions

* `IsStageData.start`: the first stage.
-/

namespace NormalSurfaces.Knottedness

open Equiv TruncatedTetrahedron

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

namespace TruncatedTetrahedron

/-- An edge between two hexagons is an edge of the tetrahedron, and the turn leads to a triangle
at its ends. -/
theorem long_of_hexagons : ∀ (x : Dart) (a b : Fin 4), region x = .hexagon a →
    region (flip x) = .hexagon b → x.2.1 = x.2.2 ∧ region (rot (rot x)) = .triangle x.1 := by
  decide +kernel

/-- The flip of an edge of the tetrahedron interchanges its ends. -/
theorem flip_of_long : ∀ x : Dart, x.2.1 = x.2.2 →
    (flip x).1 = farEnd x ∧ farEnd (flip x) = x.1 ∧ (flip x).2.1 = (flip x).2.2 := by
  decide +kernel

/-- Short edges separate a hexagon from a triangle. -/
theorem short_regions : ∀ x : Dart, x.2.1 ≠ x.2.2 →
    region x = .triangle x.1 ∨ region (flip x) = .triangle x.1 := by
  decide +kernel

/-- Relabellings keep the ends of edges. -/
theorem ends_mapDart : ∀ (π : Perm (Fin 4)) (x : Dart),
    (mapDart π x).1 = π x.1 ∧ farEnd (mapDart π x) = π (farEnd x) ∧
      heading (mapDart π x) = π (heading x) := by
  decide +kernel

/-- The ends of a dart after the flip. -/
theorem ends_flip : ∀ x : Dart, (flip x).1 = (if x.2.1 = x.2.2 then farEnd x else x.1) := by
  decide +kernel

end TruncatedTetrahedron

namespace Stage

variable (v) in
/-- The edge through the tail of a dart lies in a face without partner. -/
def OnBoundaryEdge (d : Fin n × Dart) : Prop :=
  ∃ p, partner v p = none ∧ v d.1 d.2.1 ∈ faceSet v p ∧ v d.1 (farEnd d.2) ∈ faceSet v p

instance (d : Fin n × Dart) : Decidable (OnBoundaryEdge v d) :=
  inferInstanceAs (Decidable (∃ _ : Fin n × Fin 4, _))

variable (v) in
/-- The bridges of the stage on edges in the boundary. -/
def boundaryBridge (d : Fin (n * 36)) : Bool :=
  decide (kindOf v (dartEquiv n d) = .glued ∧ kindOf v (dartEquiv n (reverse n d)) = .glued ∧
    OnBoundaryEdge v (dartEquiv n d))

/-- The gluing keeps whether the edge of a long dart is in the boundary. -/
theorem onBoundaryEdge_glueFun (h : IsStageData v) {d : Fin n × Dart}
    (hd : kindOf v d = .glued) (hl : d.2.2.1 = d.2.2.2) :
    OnBoundaryEdge v (glueFun v d) ↔ OnBoundaryEdge v d := by
  obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hd
  obtain ⟨hx, hy, -⟩ := ne_of_region_eq_hexagon _ _ hr
  obtain ⟨-, h₂, -⟩ := glueFun_of_matched h hr e
  obtain ⟨f₁, f₂, -⟩ := flip_of_long _ hl
  obtain ⟨g₁, g₂, -⟩ := ends_mapDart (matchPerm h e) (TruncatedTetrahedron.flip d.2)
  simp only [OnBoundaryEdge, h₂, g₁, g₂, f₁, f₂]
  have e₁ : v q.1 (matchPerm h e d.2.1) = v d.1 d.2.1 := (matchFun_spec h e hx).2
  have e₂ : v q.1 (matchPerm h e (farEnd d.2)) = v d.1 (farEnd d.2) := (matchFun_spec h e hy).2
  rw [e₁, e₂]
  exact exists_congr fun p => and_congr_right fun _ => and_comm

/-- A hexagon without partner puts its edges in the boundary. -/
theorem onBoundaryEdge_of_lake {d : Fin n × Dart} {a : Fin 4} (hr : region d.2 = .hexagon a)
    (hp : partner v (d.1, a) = none) : OnBoundaryEdge v d := by
  obtain ⟨hx, hy, -⟩ := ne_of_region_eq_hexagon _ _ hr
  exact ⟨_, hp, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩),
    Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)⟩

/-- The ends of an edge between hexagons seen from its other side. -/
theorem onBoundaryEdge_flip {d : Fin n × Dart} (hl : d.2.2.1 = d.2.2.2) :
    OnBoundaryEdge v (d.1, TruncatedTetrahedron.flip d.2) ↔ OnBoundaryEdge v d := by
  obtain ⟨f₁, f₂, -⟩ := flip_of_long _ hl
  simp only [OnBoundaryEdge, f₁, f₂]
  exact exists_congr fun p => and_congr_right fun _ => and_comm

/-- A bridge lies on an edge of a tetrahedron, with a triangle as third region at its tail. -/
theorem long_of_glued_glued (h : IsStageData v) {d : Fin n × Dart} (h₁ : kindOf v d = .glued)
    (h₂ : kindOf v (d.1, TruncatedTetrahedron.flip d.2) = .glued) :
    d.2.2.1 = d.2.2.2 ∧ region (TruncatedTetrahedron.rot (TruncatedTetrahedron.rot d.2)) =
      .triangle d.2.1 := by
  obtain ⟨a, -, hr, -⟩ := exists_matched_of_kind h h₁
  obtain ⟨b, -, hr', -⟩ := exists_matched_of_kind h h₂
  exact long_of_hexagons _ a b hr hr'

/-- The kinds across the edge of a glued dart, after the boundary bridges are truncated. -/
theorem kindOf_flip_of_glued (h : IsStageData v) {d : Fin n × Dart}
    (hd : kindOf v d = .glued) :
    (if kindOf v (d.1, TruncatedTetrahedron.flip d.2) = .glued ∧ OnBoundaryEdge v d then
        RegionKind.lake else kindOf v (d.1, TruncatedTetrahedron.flip d.2)) =
      if d.2.2.1 = d.2.2.2 then (if OnBoundaryEdge v d then RegionKind.lake else .glued)
      else if OnBoundary v (v d.1 d.2.1) then .lake else .cap := by
  obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hd
  by_cases hl : d.2.2.1 = d.2.2.2
  · rw [if_pos hl]
    cases hr' : region (TruncatedTetrahedron.flip d.2) with
    | triangle b =>
      obtain ⟨-, -, f₃⟩ := flip_of_long _ hl
      simp [TruncatedTetrahedron.region, f₃] at hr'
    | hexagon b =>
      cases hp : partner v (d.1, b) with
      | some r =>
        have : kindOf v (d.1, TruncatedTetrahedron.flip d.2) = .glued := by
          simp [kindOf, hr', hp]
        simp [this]
      | none =>
        have hb : OnBoundaryEdge v d :=
          (onBoundaryEdge_flip hl).1
            (onBoundaryEdge_of_lake (d := (d.1, TruncatedTetrahedron.flip d.2)) hr' hp)
        simp [kindOf, hr', hp, hb]
  · rw [if_neg hl]
    have ht : region (TruncatedTetrahedron.flip d.2) = .triangle d.2.1 :=
      (short_regions _ hl).resolve_left (by rw [hr]; simp)
    simp only [kindOf, ht]
    by_cases hb : OnBoundary v (v d.1 d.2.1) <;> simp [hb]

/-- Gluing keeps whether an edge is one of the tetrahedron, and the vertex at a short one. -/
theorem long_glueFun (h : IsStageData v) {d : Fin n × Dart} (hd : kindOf v d = .glued) :
    ((glueFun v d).2.2.1 = (glueFun v d).2.2.2 ↔ d.2.2.1 = d.2.2.2) ∧
      (d.2.2.1 ≠ d.2.2.2 → v (glueFun v d).1 (glueFun v d).2.1 = v d.1 d.2.1) := by
  obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hd
  obtain ⟨hx, -, -⟩ := ne_of_region_eq_hexagon _ _ hr
  obtain ⟨-, h₂, -⟩ := glueFun_of_matched h hr e
  obtain ⟨g₁, g₂, g₃⟩ := ends_mapDart (matchPerm h e) (TruncatedTetrahedron.flip d.2)
  have hl' : ∀ x : Dart, (farEnd x = heading x ↔ x.2.1 = x.2.2) := fun x =>
    Fin.succAbove_right_inj
  constructor
  · rw [h₂, ← hl', g₂, g₃, (matchPerm h e).injective.eq_iff, hl']
    constructor
    · intro hf
      have := (flip_of_long _ hf).2.2
      rwa [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip d.2) = d.2 from
        flipFun_flipFun _] at this
    · exact fun hf => (flip_of_long _ hf).2.2
  · intro hl
    rw [h₂, g₁, ends_flip, if_neg hl]
    exact (matchFun_spec h e hx).2

/-- The boundary bridges may be truncated. -/
theorem isTruncatable_boundaryBridge (h : IsStageData v) :
    (stage v h).IsTruncatable (boundaryBridge v) := by
  have hb : ∀ d : Fin (n * 36), boundaryBridge v d = true ↔
      kindOf v (dartEquiv n d) = .glued ∧ kindOf v (dartEquiv n (reverse n d)) = .glued ∧
        OnBoundaryEdge v (dartEquiv n d) := fun d => decide_eq_true_iff
  have key : ∀ d : Fin (n * 36), boundaryBridge v (reverse n d) = true ↔
      boundaryBridge v d = true := fun d => by
    have hff : reverse n (reverse n d) = d := (stage v h).flip_flip d
    rw [hb, hb, hff]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₂, h₁, ?_⟩
    · rw [dartEquiv_lift] at h₃ h₁
      exact (onBoundaryEdge_flip (long_of_glued_glued h h₂ h₁).1).1 h₃
    · rw [dartEquiv_lift] at h₂ ⊢
      exact (onBoundaryEdge_flip (long_of_glued_glued h h₁ h₂).1).2 h₃
  refine ⟨fun (d : Fin (n * 36)) => Bool.eq_iff_iff.2 (key d), fun _ _ => rfl,
    fun (d : Fin (n * 36)) hd => ((hb d).1 hd).1, fun (d : Fin (n * 36)) hd => ?_⟩
  obtain ⟨h₁, h₂, -⟩ := (hb d).1 hd
  rw [dartEquiv_lift] at h₂
  show kindOf v (dartEquiv n (turn n (turn n d))) ≠ .glued
  rw [dartEquiv_lift, dartEquiv_lift]
  simp only [kindOf, (long_of_glued_glued h h₁ h₂).2]
  split <;> simp

end Stage

open Stage PatternedComplex

/-- The first stage of a hierarchy. -/
def IsStageData.start (h : IsStageData v) : PatternedComplex :=
  truncate (isTruncatable_boundaryBridge h)

/-- The first stage is vertex capped. -/
theorem IsStageData.isVertexCapped_start (h : IsStageData v) : h.start.IsVertexCapped :=
  IsVertexCapped.truncate _ (isVertexCapped_stage h)

/-- In the first stage the gluing keeps the kinds across edges. -/
theorem IsStageData.kind_flip_glue_start (h : IsStageData v) {d : Fin h.start.size}
    (hd : h.start.kind d = .glued) :
    h.start.kind (h.start.flip (h.start.glue d)) = h.start.kind (h.start.flip d) := by
  refine truncate_kind_flip_glue (isTruncatable_boundaryBridge h) (fun d hd => ?_) hd
  revert d
  show ∀ d : Fin (n * 36), kindOf v (dartEquiv n d) = .glued →
    (if boundaryBridge v (gluePerm h d) = true then RegionKind.lake
        else kindOf v (dartEquiv n (reverse n (gluePerm h d)))) =
      if boundaryBridge v d = true then RegionKind.lake else kindOf v (dartEquiv n (reverse n d))
  intro d hd
  have hg : kindOf v (glueFun v (dartEquiv n d)) = .glued := by
    have := ((stage v h).kind_glue d).trans hd
    change kindOf v (dartEquiv n (gluePerm h d)) = .glued at this
    rwa [dartEquiv_gluePerm] at this
  simp only [boundaryBridge, decide_eq_true_eq, dartEquiv_gluePerm, dartEquiv_lift, hd, hg,
    true_and]
  rw [kindOf_flip_of_glued h hg, kindOf_flip_of_glued h hd]
  obtain ⟨hl₁, hl₂⟩ := long_glueFun h hd
  by_cases hl : (dartEquiv n d).2.2.1 = (dartEquiv n d).2.2.2
  · simp only [hl, hl₁.2 hl, if_true, onBoundaryEdge_glueFun h hd hl]
  · simp only [hl, mt hl₁.1 hl, if_false, hl₂ hl]

end NormalSurfaces.Knottedness
