/-
Marked shadows changed over a disc of a chart, read on a plane picture of the disc.
-/
import Canon.Lemmas.Diagram.EventCurves
import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Diagram.MoveCrossings

/-!
# A change of marked shadows over a disc, read on a plane picture

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and let `γ₁`, `γ₂`
be two core systems of period `2π` with marked shadows `D₁`, `D₂`.  The two systems differ only
over a closed round disc of the base chart `e` of a fibre chart, and over this disc their
shadows are shown by two systems `P₁`, `P₂` of closed plane curves which meet the disc in the
same arcs.  This is the situation after an event of a family of core systems, and the moves of
marked diagrams are read off the plane pictures.

## Main definitions

* `Skein.Fibred.ShowsOverDisc`: a system of plane curves shows the shadows of a system of curves
  of `M` over a closed round disc of a chart.
* `Skein.Fibred.IsEventChange`: the situation described above.

## Main results

* `Skein.Fibred.IsEventChange.symm`, `Skein.Fibred.IsEventChange.congr`: the situation is
  symmetric in the two systems, and the arcs may be described by equivalent predicates.
* `Skein.Fibred.IsEventChange.mem_disc_left`, `eq_iff_left`, `arcSelfMeet_left`, `arcMeet_left`:
  the disc, the double points and the common points of arcs, read on the picture.
* `Skein.Fibred.IsEventChange.overIn_left`: the higher branch passes over, in the chart of the
  disc.
* `Skein.Fibred.IsEventChange.isAhead_iff_left`: the sign of a vertex is the sign of the
  determinant of the velocities of the picture, the higher branch first.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F}
  {e e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ₁ : EuclideanSpace ℝ (Fin 3) → M} {γ γ₁ γ₂ : Fin n → ℝ → M}
  {D₁ D₂ : MarkedDiagram J F n} {P P₁ P₂ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
  {x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {C O : Fin n → ℝ → Prop}

/-! ### Pictures over a disc -/

/-- The system `P` of plane curves **shows the shadows of the curves `γ` of `M` over the closed
disc** with centre `x` and radius `R` of the chart `e`: the curves of `P` are continuous; where
`P l u` lies in the disc, the shadow of `γ l u` lies in the domain of the chart and is `P l u`
in the chart; and where the shadow of `γ l u` lies in the domain of the chart and in the disc,
it is `P l u`. -/
structure ShowsOverDisc (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (γ : Fin n → ℝ → M) (P : Fin n → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Prop where
  /-- The curves of the picture are continuous. -/
  continuous : ∀ l, Continuous (P l)
  /-- Where the picture is in the disc it shows the shadow. -/
  eq_of_mem : ∀ l u, P l u ∈ Metric.closedBall x R →
    p (γ l u) ∈ e.source ∧ e (p (γ l u)) = P l u
  /-- Where the shadow is in the disc the picture shows it. -/
  eq_of_mem' : ∀ l u, p (γ l u) ∈ e.source → e (p (γ l u)) ∈ Metric.closedBall x R →
    P l u = e (p (γ l u))

namespace ShowsOverDisc

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The shadow of a parameter point lies over the disc exactly if the picture is in the disc. -/
theorem mem_symm_image_iff (h : ShowsOverDisc p e γ P x R) (he : e.target = univ) (l : Fin n)
    (u : ℝ) : p (γ l u) ∈ e.symm '' Metric.closedBall x R ↔ P l u ∈ Metric.closedBall x R := by
  constructor
  · rintro ⟨y, hy, hyu⟩
    have hyt : y ∈ e.target := by rw [he]; exact mem_univ _
    have hsrc : p (γ l u) ∈ e.source := by rw [← hyu]; exact e.map_target hyt
    have hey : e (p (γ l u)) = y := by rw [← hyu, e.right_inv hyt]
    rw [h.eq_of_mem' l u hsrc (by rw [hey]; exact hy), hey]
    exact hy
  · intro hu
    obtain ⟨hsrc, heq⟩ := h.eq_of_mem l u hu
    exact ⟨P l u, hu, by rw [← heq, e.left_inv hsrc]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Two parameter points of the disc have the same shadow exactly if they have the same image
in the picture. -/
theorem proj_eq_iff (h : ShowsOverDisc p e γ P x R) {l m : Fin n} {u v : ℝ}
    (hu : P l u ∈ Metric.closedBall x R) (hv : P m v ∈ Metric.closedBall x R) :
    p (γ l u) = p (γ m v) ↔ P l u = P m v := by
  obtain ⟨hsu, heu⟩ := h.eq_of_mem l u hu
  obtain ⟨hsv, hev⟩ := h.eq_of_mem m v hv
  constructor
  · intro heq
    rw [← heu, ← hev, heq]
  · intro heq
    exact e.injOn hsu hsv (by rw [heu, hev, heq])

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- At a parameter point of the open disc the velocity of the shadow read in the chart is the
velocity of the picture. -/
theorem deriv_eq (h : ShowsOverDisc p e γ P x R) {l : Fin n} {u : ℝ}
    (hu : P l u ∈ Metric.ball x R) :
    deriv (fun v => e (p (γ l v))) u = deriv (P l) u := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have h1 : ∀ᶠ v in 𝓝 u, P l v ∈ Metric.ball x R :=
    (h.continuous l).continuousAt.eventually (Metric.isOpen_ball.mem_nhds hu)
  filter_upwards [h1] with v hv
  exact (h.eq_of_mem l v (Metric.ball_subset_closedBall hv)).2

end ShowsOverDisc

/-! ### The change -/

/-- **A change of marked shadows over a disc, read on a plane picture.**  The marked diagrams
`D₁` and `D₂` are marked shadows of the core systems `γ₁` and `γ₂` of period `2π`; `(e, ψ)` and
`(e₁, ψ₁)` are fibre charts, the closed disc of the chart `e₁` is the closed round disc with
centre `x` and radius `R` of the chart `e`, and the two fibre charts order the heights of the
points over the domain of `e` in the same way; the systems `P₁` and `P₂` of plane curves show
the shadows of `γ₁` and `γ₂` over the round disc, which meets both of them in the same arcs
(closed arcs `C`, open arcs `O`); and off the open arcs the curves of `γ₁` and `γ₂` and the
marks of `D₁` and `D₂` are the same. -/
structure IsEventChange (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ₁ : EuclideanSpace ℝ (Fin 3) → M) (γ₁ γ₂ : Fin n → ℝ → M) (D₁ D₂ : MarkedDiagram J F n)
    (P₁ P₂ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (C O : Fin n → ℝ → Prop) : Prop where
  /-- The first diagram is a marked shadow of the first system. -/
  shadow_left : D₁.IsMarkedShadow o p γ₁
  /-- The second diagram is a marked shadow of the second system. -/
  shadow_right : D₂.IsMarkedShadow o p γ₂
  /-- The first system is a core system of period `2π`. -/
  core_left : IsCoreSystem I fun i s => γ₁ i (2 * Real.pi * s)
  /-- The second system is a core system of period `2π`. -/
  core_right : IsCoreSystem I fun i s => γ₂ i (2 * Real.pi * s)
  /-- The chart in which the pictures are drawn is the base chart of a fibre chart. -/
  chart : IsFibreChart o p e ψ
  /-- The chart of the disc is the base chart of a fibre chart. -/
  discChart : IsFibreChart o p e₁ ψ₁
  /-- The chart of the disc is a disc chart of the surface. -/
  isDiscChart : MarkedDiagram.IsDiscChart J e₁
  /-- The closed disc of the chart of the disc is the round disc of the pictures. -/
  disc_eq : MarkedDiagram.disc e₁ = e.symm '' Metric.closedBall x R
  /-- The two fibre charts order the heights in the same way. -/
  height_iff : ∀ y ∈ range ψ, ∀ y' ∈ range ψ,
    (chartHeight ψ₁ y < chartHeight ψ₁ y' ↔ chartHeight ψ y < chartHeight ψ y')
  /-- The first picture shows the shadows of the first system over the disc. -/
  shows_left : ShowsOverDisc p e γ₁ P₁ x R
  /-- The second picture shows the shadows of the second system over the disc. -/
  shows_right : ShowsOverDisc p e γ₂ P₂ x R
  /-- The two pictures differ only inside the disc, which meets them in the same arcs. -/
  changed : CurvesChangedInDisc P₁ P₂ x R C O
  /-- Off the open arcs the two systems agree. -/
  eq_off : ∀ l u, ¬ O l u → γ₂ l u = γ₁ l u
  /-- Off the open arcs the marks agree. -/
  isAhead_iff : ∀ l u, ¬ O l u → (D₂.IsAhead l u ↔ D₁.IsAhead l u)

namespace IsEventChange

/-- The situation of a change over a disc is symmetric in the two systems. -/
theorem symm (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x R C O) :
    IsEventChange o p e ψ e₁ ψ₁ γ₂ γ₁ D₂ D₁ P₂ P₁ x R C O where
  shadow_left := h.shadow_right
  shadow_right := h.shadow_left
  core_left := h.core_right
  core_right := h.core_left
  chart := h.chart
  discChart := h.discChart
  isDiscChart := h.isDiscChart
  disc_eq := h.disc_eq
  height_iff := h.height_iff
  shows_left := h.shows_right
  shows_right := h.shows_left
  changed := h.changed.symm
  eq_off := fun l u hu => (h.eq_off l u hu).symm
  isAhead_iff := fun l u hu => (h.isAhead_iff l u hu).symm

/-- The arcs of a change over a disc may be described by equivalent predicates. -/
theorem congr (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x R C O)
    {C' O' : Fin n → ℝ → Prop} (hC : ∀ l u, C l u ↔ C' l u) (hO : ∀ l u, O l u ↔ O' l u) :
    IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x R C' O' := by
  have hC' : C = C' := funext fun l => funext fun u => propext (hC l u)
  have hO' : O = O' := funext fun l => funext fun u => propext (hO l u)
  rw [← hC', ← hO']
  exact h

variable (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x R C O)
include h

/-- A parameter point is mapped into the closed disc of the chart of the disc by the first
diagram exactly if it lies on the closed arcs. -/
theorem mem_disc_left (l : Fin n) (u : ℝ) : D₁ l u ∈ MarkedDiagram.disc e₁ ↔ C l u := by
  rw [h.disc_eq, ← h.shadow_left.1, h.shows_left.mem_symm_image_iff h.chart.target_eq,
    h.changed.mem_closedBall_left]

/-- A parameter point is mapped into the closed disc of the chart of the disc by the second
diagram exactly if it lies on the closed arcs. -/
theorem mem_disc_right (l : Fin n) (u : ℝ) : D₂ l u ∈ MarkedDiagram.disc e₁ ↔ C l u :=
  h.symm.mem_disc_left l u

/-- Off the open arcs the two diagrams have the same curves and the same marks. -/
theorem off {l : Fin n} {u : ℝ} (hu : ¬ O l u) :
    D₂ l u = D₁ l u ∧ (D₂.IsAhead l u ↔ D₁.IsAhead l u) :=
  ⟨by rw [← h.shadow_right.1, ← h.shadow_left.1, h.eq_off l u hu], h.isAhead_iff l u hu⟩

/-- Two parameter points of the closed arcs have the same image in the first diagram exactly if
they have the same image in the first picture. -/
theorem eq_iff_left {l m : Fin n} {u v : ℝ} (hu : C l u) (hv : C m v) :
    D₁ l u = D₁ m v ↔ P₁ l u = P₁ m v := by
  rw [← h.shadow_left.1, ← h.shadow_left.1]
  exact h.shows_left.proj_eq_iff ((h.changed.mem_closedBall_left l u).2 hu)
    ((h.changed.mem_closedBall_left m v).2 hv)

/-- The double points of an arc of the first diagram which lies on the closed arcs are those of
the first picture. -/
theorem arcSelfMeet_left {i : Fin n} {a b : ℝ} (hC : ∀ u ∈ Icc a b, C i u) :
    D₁.arcSelfMeet i a b =
      {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b ∧ q.1 ≠ q.2 ∧ P₁ i q.1 = P₁ i q.2} := by
  ext q
  simp only [MarkedDiagram.arcSelfMeet, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (h.eq_iff_left (hC _ h1) (hC _ h2)).1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (h.eq_iff_left (hC _ h1) (hC _ h2)).2 h4⟩

/-- The double points of an arc of the second diagram which lies on the closed arcs are those
of the second picture. -/
theorem arcSelfMeet_right {i : Fin n} {a b : ℝ} (hC : ∀ u ∈ Icc a b, C i u) :
    D₂.arcSelfMeet i a b =
      {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b ∧ q.1 ≠ q.2 ∧ P₂ i q.1 = P₂ i q.2} :=
  h.symm.arcSelfMeet_left hC

/-- The common points of two arcs of the first diagram which lie on the closed arcs are those
of the first picture. -/
theorem arcMeet_left {i j : Fin n} {a b a' b' : ℝ} (hC : ∀ u ∈ Icc a b, C i u)
    (hC' : ∀ u ∈ Icc a' b', C j u) :
    D₁.arcMeet i a b j a' b' =
      {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a' b' ∧ P₁ i q.1 = P₁ j q.2} := by
  ext q
  simp only [MarkedDiagram.arcMeet, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h4⟩
    exact ⟨h1, h2, (h.eq_iff_left (hC _ h1) (hC' _ h2)).1 h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨h1, h2, (h.eq_iff_left (hC _ h1) (hC' _ h2)).2 h4⟩

/-- The common points of two arcs of the second diagram which lie on the closed arcs are those
of the second picture. -/
theorem arcMeet_right {i j : Fin n} {a b a' b' : ℝ} (hC : ∀ u ∈ Icc a b, C i u)
    (hC' : ∀ u ∈ Icc a' b', C j u) :
    D₂.arcMeet i a b j a' b' =
      {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a' b' ∧ P₂ i q.1 = P₂ j q.2} :=
  h.symm.arcMeet_left hC hC'

/-- A point of the first system over the closed arcs lies in the image of the fibre chart. -/
theorem mem_range_left {l : Fin n} {u : ℝ} (hu : C l u) : γ₁ l u ∈ range ψ :=
  h.chart.mem_range _ (h.core_left.isInteriorPoint_of_two_pi l u)
    (h.shows_left.eq_of_mem l u ((h.changed.mem_closedBall_left l u).2 hu)).1

/-- **The higher branch passes over.**  At a common point of two branches of the first picture
on the closed arcs, the branch which is higher in the fibre chart passes over the other one in
the first diagram, read in the chart of the disc. -/
theorem overIn_left {l m : Fin n} {u v : ℝ} (hu : C l u) (hv : C m v)
    (heq : P₁ l u = P₁ m v)
    (hlt : chartHeight ψ (γ₁ m v) < chartHeight ψ (γ₁ l u)) : D₁.OverIn e₁ l u m v := by
  have hst : D₁ l u = D₁ m v := (h.eq_iff_left hu hv).2 heq
  have hne : ¬ SameParam l m u v := fun hs => by
    rw [h.core_left.eq_of_sameParam hs] at hlt
    exact lt_irrefl _ hlt
  have hsrc : D₁ l u ∈ e₁.source := by
    obtain ⟨y, -, hy⟩ := (h.mem_disc_left l u).2 hu
    rw [← hy]
    exact e₁.map_target (by rw [h.discChart.target_eq]; exact mem_univ _)
  exact h.shadow_left.2 e₁ ψ₁ h.discChart l m u v hst hne hsrc
    ((h.height_iff _ (h.mem_range_left hv) _ (h.mem_range_left hu)).2 hlt)

/-- The higher branch passes over, in the second diagram. -/
theorem overIn_right {l m : Fin n} {u v : ℝ} (hu : C l u) (hv : C m v)
    (heq : P₂ l u = P₂ m v)
    (hlt : chartHeight ψ (γ₂ m v) < chartHeight ψ (γ₂ l u)) : D₂.OverIn e₁ l u m v :=
  h.symm.overIn_left hu hv heq hlt

/-- **The sign of a vertex, read on the picture.**  At a common point of two branches of the
first picture on the open arcs, the first of them higher in the fibre chart, the marked corner
of the first diagram is bounded by two half-branches ahead or by two half-branches behind
exactly if the determinant of the velocities of the two branches of the picture is positive. -/
theorem isAhead_iff_left {l m : Fin n} {u v : ℝ} (hu : O l u) (hv : O m v)
    (heq : P₁ l u = P₁ m v)
    (hlt : chartHeight ψ (γ₁ m v) < chartHeight ψ (γ₁ l u)) :
    (D₁.IsAhead l u ↔ D₁.IsAhead m v) ↔ 0 < planeDet (deriv (P₁ l) u) (deriv (P₁ m) v) := by
  have hCu := h.changed.closed_of_open hu
  have hCv := h.changed.closed_of_open hv
  have hst : D₁ l u = D₁ m v := (h.eq_iff_left hCu hCv).2 heq
  have hne : ¬ SameParam l m u v := fun hs => by
    rw [h.core_left.eq_of_sameParam hs] at hlt
    exact lt_irrefl _ hlt
  have hsrc : D₁ l u ∈ e.source := by
    rw [← h.shadow_left.1]
    exact (h.shows_left.eq_of_mem l u ((h.changed.mem_closedBall_left l u).2 hCu)).1
  rw [h.shadow_left.isAhead_iff_isAhead_iff h.core_left h.chart hst hne hsrc,
    ← h.shadow_left.chart_comp_eq e l, ← h.shadow_left.chart_comp_eq e m,
    h.shows_left.deriv_eq ((h.changed.mem_ball_left l u).2 hu),
    h.shows_left.deriv_eq ((h.changed.mem_ball_left m v).2 hv)]
  have hpos : 0 < chartHeight ψ (γ₁ l u) - chartHeight ψ (γ₁ m v) := sub_pos.2 hlt
  exact ⟨fun h1 => pos_of_mul_pos_left h1 hpos.le, fun h1 => mul_pos h1 hpos⟩

/-- The sign of a vertex of the second diagram, read on the second picture. -/
theorem isAhead_iff_right {l m : Fin n} {u v : ℝ} (hu : O l u) (hv : O m v)
    (heq : P₂ l u = P₂ m v)
    (hlt : chartHeight ψ (γ₂ m v) < chartHeight ψ (γ₂ l u)) :
    (D₂.IsAhead l u ↔ D₂.IsAhead m v) ↔ 0 < planeDet (deriv (P₂ l) u) (deriv (P₂ m) v) :=
  h.symm.isAhead_iff_left hu hv heq hlt

end IsEventChange

end Skein.Fibred
