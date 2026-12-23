/-
A stack of a ribbon diagram without annular ribbons and a diagram whose ribbons are nowhere
horizontal has no annular ribbon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentationStack

/-!
# Stacks with a diagram whose ribbons are nowhere horizontal

An annular ribbon of a ribbon diagram is horizontal at its highest point and at its lowest
point. So if the ribbons of one of the two diagrams of a stack are nowhere horizontal, an
annular ribbon of the stack lies in the half of the other diagram and comes from an annular
ribbon of that diagram.

## Main results

* `RibbonGraphB.Diagram.exists_mem_of_annular`: if the ribbon points of a diagram are split into
  a part that is nowhere horizontal and lies on one side of a height, and a part that lies on
  the other side, every point of an annular ribbon is in the second part.
* `RibbonGraphB.Diagram.IsStack.annular_eq_false_of_rising_right`,
  `RibbonGraphB.Diagram.IsStack.annular_eq_false_of_rising_left`: a stack of a diagram without
  annular ribbons and a diagram whose ribbons are nowhere horizontal has no annular ribbon.
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B E : Boundary C}

/-- Let the ribbon points of the diagram `H`, with their directions, lie in the union of two sets
`P` and `Q`, where the directions in `P` are nowhere horizontal, the points of `P` have heights
`t` with `ε * c ≤ ε * t` and those of `Q` heights `t` with `ε * t ≤ ε * c`. Then every point of
an annular ribbon of `H` is a point of `Q`: the function `ε * t` has a largest value along the
ribbon, there the ribbon is horizontal, and so is it wherever it meets `P`. -/
theorem exists_mem_of_annular (H : Diagram A B) {r : Fin H.graph.ribbons}
    (hr : H.graph.annular r = true) (ε c : ℝ) (hε : ε ≠ 0)
    {P Q : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)} (hPQ : H.figure.1 ⊆ P ∪ Q)
    (hP : ∀ z ∈ P, z.2.1.2.2 ≠ 0) (hP' : ∀ z ∈ P, ε * c ≤ ε * z.1.2.2)
    (hQ : ∀ z ∈ Q, ε * z.1.2.2 ≤ ε * c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ Q, z.1 = H.strand r s := by
  have hcont : Continuous fun s => ε * (H.strand r s).2.2 :=
    continuous_const.mul (H.strand_contDiff r).continuous.snd.snd
  have hper : ∀ s, H.strand r (Int.fract s) = H.strand r s := by
    intro s
    have e1 : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]
      ring
    rw [e1, H.strand_add_intCast hr]
  -- the point of the figure at a parameter
  have hfig : ∀ s ∈ Icc (0 : ℝ) 1,
      (H.strand r s, (1 * outward (H.graph.dir r)) • deriv (H.strand r) s,
        (1 : ℝ) • H.framing r s + (0 : ℝ) • deriv (H.strand r) s, H.colouring.ribbon r) ∈
        H.figure.1 :=
    fun s hs => ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  -- at a largest value of `ε * t` the ribbon is horizontal, so its point is not in `P`
  have hmax : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ s', ε * (H.strand r s').2.2 ≤ ε * (H.strand r s).2.2) →
        ∃ z ∈ Q, z.1 = H.strand r s := by
    intro s hs hle
    have hd : HasDerivAt (H.strand r) (deriv (H.strand r) s) s :=
      ((H.strand_contDiff r).differentiable (by simp)).differentiableAt.hasDerivAt
    have hd' : HasDerivAt (fun s => ε * (H.strand r s).2.2)
        (ε * (deriv (H.strand r) s).2.2) s := by
      have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd
      exact h1.const_mul ε
    have hloc : IsLocalMax (fun s => ε * (H.strand r s).2.2) s :=
      Filter.Eventually.of_forall hle
    have h0 : (deriv (H.strand r) s).2.2 = 0 := by
      have := hloc.hasDerivAt_eq_zero hd'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hε
      · exact h
    rcases hPQ (hfig s hs) with hz | hz
    · exact absurd (by simp [h0]) (hP _ hz)
    · exact ⟨_, hz, rfl⟩
  -- a largest value of `ε * t` along the ribbon
  obtain ⟨s₀, hs₀, hs₀max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    hcont.continuousOn
  have hglob : ∀ s', ε * (H.strand r s').2.2 ≤ ε * (H.strand r s₀).2.2 := by
    intro s'
    rw [← hper s']
    exact hs₀max ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩
  obtain ⟨z₀, hz₀, e₀⟩ := hmax s₀ hs₀ hglob
  have hle₀ : ε * (H.strand r s₀).2.2 ≤ ε * c := by
    rw [← e₀]
    exact hQ z₀ hz₀
  rcases hPQ (hfig s hs) with hz | hz
  · exact hmax s hs fun s' => (hglob s').trans (hle₀.trans (hP' _ hz))
  · exact ⟨_, hz, rfl⟩

namespace IsStack

variable {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}

/-- A closed curve in a half of the cube all of whose points are ribbon points of a diagram
retracted onto this half comes from an annular ribbon of the diagram. -/
private theorem exists_annular_of_forall_squeeze (top : Bool) (X : Diagram A B)
    {A' B' : Boundary C} (H : Diagram A' B') {r : Fin H.graph.ribbons}
    (hr : H.graph.annular r = true)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ z ∈ X.figure.1, squeeze top z.1 = H.strand r s) :
    ∃ r', X.graph.annular r' = true := by
  have hper : ∀ s, H.strand r (Int.fract s) = H.strand r s := by
    intro s
    have e1 : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]
      ring
    rw [e1, H.strand_add_intCast hr]
  have hinj : Function.Injective (unsqueeze top) := fun p q e => by
    rw [← squeeze_unsqueeze top p, e, squeeze_unsqueeze]
  have hsub : range (unsqueeze top ∘ H.strand r) ⊆ ⋃ r', X.strand r' '' Icc 0 1 := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨z, hz, e⟩ := h (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    rw [← image_fst_figure, Function.comp_apply, ← hper s, ← e, unsqueeze_squeeze]
    exact mem_image_of_mem _ hz
  obtain ⟨r', hr', -⟩ := X.exists_annular_of_range_subset
    ((contDiff_unsqueeze top).continuous.comp (H.strand_contDiff r).continuous)
    (fun s => congrArg (unsqueeze top) ((H.annular_periodic r hr).1 s))
    (fun s s' e => H.exists_int_of_strand_eq hr (hinj e)) hsub
  exact ⟨r', hr'⟩

/-- **A stack below a diagram whose ribbons are nowhere horizontal.** If the lower diagram of a
stack has no annular ribbon and the ribbons of the upper diagram are nowhere horizontal, the
stack has no annular ribbon. -/
theorem annular_eq_false_of_rising_right (hS : F.IsStack G H)
    (hF : ∀ r, F.graph.annular r = false) (hG : ∀ z ∈ G.figure.1, z.2.1.2.2 ≠ 0)
    (r : Fin H.graph.ribbons) : H.graph.annular r = false := by
  by_contra hr
  have hr' : H.graph.annular r = true := by simpa using hr
  have hP : ∀ z ∈ (G.figure.map (squeeze true)).1, z.2.1.2.2 ≠ 0 := by
    rintro _ ⟨z', hz', rfl⟩
    have h1 := hG z' hz'
    simp only [fderiv_squeeze, squeezeL_apply]
    exact div_ne_zero h1 two_ne_zero
  have hP' : ∀ z ∈ (G.figure.map (squeeze true)).1, (1 : ℝ) * (1 / 2) ≤ 1 * z.1.2.2 := by
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨r', s', hs', a, -, b, -, c, rfl⟩ := hz'
    have h1 := (G.strand_height_mem r' hs').1
    simp only [squeeze, level, if_true]
    linarith
  have hQ : ∀ z ∈ (F.figure.map (squeeze false)).1, (1 : ℝ) * z.1.2.2 ≤ 1 * (1 / 2) := by
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨r', s', hs', a, -, b, -, c, rfl⟩ := hz'
    have h1 := (F.strand_height_mem r' hs').2
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    linarith
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ z ∈ F.figure.1, squeeze false z.1 = H.strand r s := by
    intro s hs
    obtain ⟨z, ⟨z', hz', rfl⟩, e⟩ := H.exists_mem_of_annular hr' 1 (1 / 2) one_ne_zero
      (by rw [hS.1, union_comm]) hP hP' hQ hs
    exact ⟨z', hz', e⟩
  obtain ⟨r', hr''⟩ := exists_annular_of_forall_squeeze false F H hr' key
  rw [hF r'] at hr''
  exact absurd hr'' (by simp)

/-- **A stack above a diagram whose ribbons are nowhere horizontal.** If the upper diagram of a
stack has no annular ribbon and the ribbons of the lower diagram are nowhere horizontal, the
stack has no annular ribbon. -/
theorem annular_eq_false_of_rising_left (hS : F.IsStack G H)
    (hG : ∀ r, G.graph.annular r = false) (hF : ∀ z ∈ F.figure.1, z.2.1.2.2 ≠ 0)
    (r : Fin H.graph.ribbons) : H.graph.annular r = false := by
  by_contra hr
  have hr' : H.graph.annular r = true := by simpa using hr
  have hP : ∀ z ∈ (F.figure.map (squeeze false)).1, z.2.1.2.2 ≠ 0 := by
    rintro _ ⟨z', hz', rfl⟩
    have h1 := hF z' hz'
    simp only [fderiv_squeeze, squeezeL_apply]
    exact div_ne_zero h1 two_ne_zero
  have hP' : ∀ z ∈ (F.figure.map (squeeze false)).1, (-1 : ℝ) * (1 / 2) ≤ -1 * z.1.2.2 := by
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨r', s', hs', a, -, b, -, c, rfl⟩ := hz'
    have h1 := (F.strand_height_mem r' hs').2
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    linarith
  have hQ : ∀ z ∈ (G.figure.map (squeeze true)).1, (-1 : ℝ) * z.1.2.2 ≤ -1 * (1 / 2) := by
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨r', s', hs', a, -, b, -, c, rfl⟩ := hz'
    have h1 := (G.strand_height_mem r' hs').1
    simp only [squeeze, level, if_true]
    linarith
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ z ∈ G.figure.1, squeeze true z.1 = H.strand r s := by
    intro s hs
    obtain ⟨z, ⟨z', hz', rfl⟩, e⟩ := H.exists_mem_of_annular hr' (-1) (1 / 2) (by norm_num)
      (by rw [hS.1]) hP hP' hQ hs
    exact ⟨z', hz', e⟩
  obtain ⟨r', hr''⟩ := exists_annular_of_forall_squeeze true G H hr' key
  rw [hG r'] at hr''
  exact absurd hr'' (by simp)

end IsStack

end Diagram

end RibbonGraphB
