/-
The complement of a simple closed curve in a surface has at most two path components.
-/
import Canon.Lemmas.Surface.CurveFlat
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The two sides of a simple closed curve

A simple closed curve of a connected surface is locally a line. So each path component of its
complement has the whole curve in its closure and hence contains one of the two half-discs at any
one point of the curve: there are at most two components.

## Main results

* `Surface.IsSimpleClosedCurve.exists_two_points_joinedIn_compl`
-/

noncomputable section

open Set Metric Topology Complex

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A half of a disc about `0`, cut along the real axis, is path-connected. -/
theorem isPathConnected_halfBall {ε : ℝ} (hε : 0 < ε) (pos : Bool) :
    IsPathConnected (ball (0 : ℂ) ε ∩ {z | if pos then 0 < z.im else z.im < 0}) := by
  refine Convex.isPathConnected ?_ ?_
  · cases pos
    · exact (convex_ball _ _).inter (convex_halfSpace_im_lt 0)
    · exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  · cases pos
    · exact ⟨((-(ε / 2) : ℝ) : ℂ) * I, by simp [abs_of_pos hε]; linarith, by simp [hε]⟩
    · exact ⟨((ε / 2 : ℝ) : ℂ) * I, by simp [abs_of_pos hε]; linarith, by simp [hε]⟩

/-- At each point of a simple closed curve a neighbourhood is cut by the curve into two
path-connected sides, and the curve there lies in the closure of each. -/
theorem IsSimpleClosedCurve.exists_sides [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {β : Set X}
    (hβ : IsSimpleClosedCurve β) {p : X} (hp : p ∈ β) :
    ∃ (U : Set X) (D : Bool → Set X), IsOpen U ∧ p ∈ U ∧ (∀ s, IsPathConnected (D s)) ∧
      (∀ s, D s ⊆ βᶜ) ∧ (U \ β ⊆ D true ∪ D false) ∧ ∀ s, β ∩ U ⊆ closure (D s) := by
  obtain ⟨e, hpe, hp0, himg⟩ := hβ.planarAt hX hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 (hp0 ▸ e.map_source hpe)
  have hline : ∀ z ∈ e.target, (e.symm z ∈ β ↔ z.im = 0) := fun z hz => by
    constructor
    · intro h
      have hm : z ∈ e '' (β ∩ e.source) := ⟨e.symm z, ⟨h, e.map_target hz⟩, e.right_inv hz⟩
      rw [himg] at hm
      exact hm.1
    · intro h
      have hm : z ∈ e '' (β ∩ e.source) := himg.symm ▸ ⟨h, hz⟩
      obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := hm
      rwa [e.left_inv hys]
  have hhalf : ∀ s : Bool, ball (0 : ℂ) ε ∩ {z | if s then 0 < z.im else z.im < 0} ⊆ e.target :=
    fun s => inter_subset_left.trans hball
  refine ⟨e.symm '' ball 0 ε,
    fun s : Bool => e.symm '' (ball (0 : ℂ) ε ∩ {z | if s then 0 < z.im else z.im < 0}),
    e.symm.isOpen_image_of_subset_source isOpen_ball hball,
    ⟨0, mem_ball_self hε, by rw [← hp0, e.left_inv hpe]⟩,
    fun s => (isPathConnected_halfBall hε s).image' (e.continuousOn_symm.mono (hhalf s)),
    ?_, ?_, ?_⟩
  · rintro s _ ⟨z, ⟨hz, hzs⟩, rfl⟩ hzβ
    have h0 := (hline z (hball hz)).1 hzβ
    cases s <;> simp [h0] at hzs
  · rintro _ ⟨⟨z, hz, rfl⟩, hzβ⟩
    have h0 : z.im ≠ 0 := fun h => hzβ ((hline z (hball hz)).2 h)
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inr ⟨z, ⟨hz, by simpa using h⟩, rfl⟩
    · exact Or.inl ⟨z, ⟨hz, by simpa using h⟩, rfl⟩
  · rintro s _ ⟨hyβ, z, hz, rfl⟩
    have h0 := (hline z (hball hz)).1 hyβ
    have hcl : z ∈ closure (ball (0 : ℂ) ε ∩ {z | if s then 0 < z.im else z.im < 0}) := by
      refine isOpen_ball.inter_closure ⟨hz, ?_⟩
      cases s
      · show z ∈ closure {z : ℂ | z.im < 0}
        rw [Complex.closure_setOfPred_im_lt]
        exact h0.le
      · show z ∈ closure {z : ℂ | 0 < z.im}
        rw [Complex.closure_setOfPred_lt_im]
        exact h0.ge
    have hzt : z ∈ e.target := hball hz
    exact (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hzt)).continuousWithinAt
      |>.mem_closure_image hcl

/-- **The complement of a simple closed curve in a connected surface has at most two path
components.** -/
theorem IsSimpleClosedCurve.exists_two_points_joinedIn_compl [T2Space X] [PreconnectedSpace X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {β : Set X}
    (hβ : IsSimpleClosedCurve β) :
    ∃ r₁ r₂ : X, r₁ ∉ β ∧ r₂ ∉ β ∧ ∀ x ∉ β, JoinedIn βᶜ r₁ x ∨ JoinedIn βᶜ r₂ x := by
  let _ : ChartedSpace ℂ X :=
    { atlas := univ
      chartAt := fun x => (hX x).choose
      mem_chart_source := fun x => (hX x).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨γ, hγ, rfl⟩ := hβ
  have hβc : IsClosed (range γ) := (isCompact_range hγ.continuous).isClosed
  have hpre : IsPreconnected (range γ) := isPreconnected_range hγ.continuous
  have hscc : IsSimpleClosedCurve (range γ) := ⟨γ, hγ, rfl⟩
  have hside := fun p (hp : p ∈ range γ) => hscc.exists_sides hX hp
  obtain ⟨U₀, D₀, hU₀, hp₀, hD₀, hD₀β, hD₀cov, -⟩ := hside (γ 1) (mem_range_self _)
  obtain ⟨r₁, hr₁⟩ := (hD₀ true).nonempty
  obtain ⟨r₂, hr₂⟩ := (hD₀ false).nonempty
  refine ⟨r₁, r₂, hD₀β _ hr₁, hD₀β _ hr₂, fun x hx => ?_⟩
  set C := pathComponentIn (range γ)ᶜ x with hC
  have hCo : IsOpen C := hβc.isOpen_compl.pathComponentIn x
  have hxC : x ∈ C := mem_pathComponentIn_self hx
  have hCsub : C ⊆ (range γ)ᶜ := pathComponentIn_subset
  have hDC : ∀ {D : Set X}, IsPathConnected D → D ⊆ (range γ)ᶜ → (D ∩ C).Nonempty → D ⊆ C := by
    rintro D hD hDsub ⟨z, hzD, hzC⟩ y hy
    exact JoinedIn.trans hzC ((hD.joinedIn z hzD y hy).mono hDsub)
  -- some point of the curve is in the closure of the component
  have hne : (range γ ∩ closure C).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hclosed : IsClosed C := by
      refine closure_subset_iff_isClosed.1 fun y hy => ?_
      have hy' : y ∈ (range γ)ᶜ := fun h => (eq_empty_iff_forall_notMem.1 hempty y) ⟨h, hy⟩
      obtain ⟨z, hzy, hzC⟩ := mem_closure_iff.1 hy _ (hβc.isOpen_compl.pathComponentIn y)
        (mem_pathComponentIn_self hy')
      exact JoinedIn.trans hzC hzy.symm
    have huniv := IsClopen.eq_univ ⟨hclosed, hCo⟩ ⟨x, hxC⟩
    exact hCsub (huniv.symm ▸ mem_univ (γ 1)) (mem_range_self _)
  -- hence all of them
  have hall : range γ ⊆ closure C := by
    have hopen : ∀ p ∈ range γ ∩ closure C, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
        range γ ∩ U ⊆ closure C := by
      rintro p ⟨hpβ, hpC⟩
      obtain ⟨U, D, hU, hpU, hD, hDβ, hcov, hcl⟩ := hside p hpβ
      obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.1 hpC U hU hpU
      obtain ⟨s, hzs⟩ : ∃ s, z ∈ D s :=
        (hcov ⟨hzU, hCsub hzC⟩).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      exact ⟨U, hU, hpU, (hcl s).trans (closure_mono (hDC (hD s) (hDβ s) ⟨z, hzs, hzC⟩))⟩
    choose U hU hpU hUsub using hopen
    refine fun y hy => ?_
    by_contra hyC
    obtain ⟨z, hzβ, hz1, hz2⟩ := hpre (⋃ (p : X) (h : p ∈ range γ ∩ closure C), U p h)
      (closure C)ᶜ (isOpen_iUnion fun p => isOpen_iUnion fun h => hU p h) isClosed_closure.isOpen_compl
      (fun w hw => by
        by_cases h : w ∈ closure C
        · exact Or.inl (mem_iUnion₂.2 ⟨w, ⟨hw, h⟩, hpU w ⟨hw, h⟩⟩)
        · exact Or.inr h)
      (hne.mono fun w hw => ⟨hw.1, mem_iUnion₂.2 ⟨w, hw, hpU w hw⟩⟩) ⟨y, hy, hyC⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz1
    exact hz2 (hUsub p hp ⟨hzβ, hzp⟩)
  obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.1 (hall (mem_range_self 1)) U₀ hU₀ hp₀
  rcases hD₀cov ⟨hzU, hCsub hzC⟩ with h | h
  · exact Or.inl (hDC (hD₀ true) (hD₀β _) ⟨z, h, hzC⟩ hr₁).symm
  · exact Or.inr (hDC (hD₀ false) (hD₀β _) ⟨z, h, hzC⟩ hr₂).symm

end Surface
