/-
Parity of the number of common points of two transverse curve diagrams of the plane or of the
sphere.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.ZMod.Basic
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# Transverse curve diagrams of the plane meet in an even number of points

Two compact subsets of the plane, each of which is a line or a cross in a topological chart near
each of its points, and which meet transversally, have an even number of common points:
`MarkedSurface.even_ncard_inter_of_forall_chart`, and for curve diagrams without marked points
`MarkedSurface.even_ncard_inter_of_transverse`.  The sets carry no parametrisation, so the proof
does not run along a closed curve; it uses checkerboard colourings of complements.

* `MarkedSurface.IsColouring A U χ`: the function `χ` with values in `ZMod 2` is constant near
  each point of `U` off `A` and takes both values near each point of `A` in `U`.
* `MarkedSurface.IsColouring.exists_eq_add`: on a connected open set in which `A` is a line or a
  cross near each of its points, two colourings differ by a constant.
* `MarkedSurface.exists_isColouring_of_left`: a colouring exists on an open set that contains
  the horizontal half-line to the left of each of its points; it is transported along these
  half-lines from a half-plane that does not meet `A`.
* `MarkedSurface.IsColouring.false_of_planarAt_halfLine`: there is no colouring around a point
  where `A` is a closed half-line.
* `MarkedSurface.even_card_of_planarAt_halfLine`: a compact subset of the plane that is a line
  or a cross near its points, except at finitely many points where it is a closed half-line,
  has an even number of these ends.  The plane is slit along the horizontal half-lines to the
  right of the ends; the colouring of the slit plane jumps across each slit, and a vertical
  line far to the right crosses each slit once and ends in regions of the same colour.

For the theorem, the part of the second set in the closure of the black region of a colouring
of the complement of the first set has its ends exactly at the common points.

The same holds on the sphere `OnePoint ℂ`, `MarkedSurface.even_ncard_inter_of_transverse_sphere`:
the complement of a point off both diagrams is a copy of the plane
(`MarkedSurface.exists_isOpenEmbedding_range_eq_compl`), and the local shape of a set passes to
its preimage under an open embedding (`MarkedSurface.PlanarAt.preimage_of_isOpenEmbedding`).
-/

open Topology Filter Set

namespace MarkedSurface

/-! ### Colourings -/

/-- A function that is constant near each point of a preconnected set is constant on the set. -/
theorem eq_of_forall_eventually_eq {X Y : Type*} [TopologicalSpace X] {P : Set X}
    (hP : IsPreconnected P) {f : X → Y} (h : ∀ z ∈ P, ∀ᶠ w in 𝓝 z, f w = f z) {x y : X}
    (hx : x ∈ P) (hy : y ∈ P) : f x = f y := by
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  refine hP.constant (fun z hz => ContinuousAt.continuousWithinAt ?_) hx hy
  exact continuousAt_const.congr ((h z hz).mono fun w hw => hw.symm)

/-- The function `χ` is a *checkerboard colouring* of the complement of `A` in `U`: it is
constant near each point of `U` off `A`, and it takes both values, off `A`, in every
neighbourhood of each point of `A` in `U`. -/
def IsColouring (A U : Set ℂ) (χ : ℂ → ZMod 2) : Prop :=
  (∀ z ∈ U, z ∉ A → ∀ᶠ w in 𝓝 z, χ w = χ z) ∧
    ∀ a ∈ U, a ∈ A → ∀ V ∈ 𝓝 a, ∃ w ∈ V, ∃ w' ∈ V, w ∉ A ∧ w' ∉ A ∧ χ w ≠ χ w'

namespace IsColouring

variable {A U U' P : Set ℂ} {χ χ' : ℂ → ZMod 2}

theorem mono (h : IsColouring A U χ) (hU : U' ⊆ U) : IsColouring A U' χ :=
  ⟨fun z hz => h.1 z (hU hz), fun a ha => h.2 a (hU ha)⟩

theorem union (h : IsColouring A U χ) (h' : IsColouring A U' χ) : IsColouring A (U ∪ U') χ :=
  ⟨fun z hz => hz.elim (h.1 z) (h'.1 z), fun a ha => ha.elim (h.2 a) (h'.2 a)⟩

theorem add_const (h : IsColouring A U χ) (c : ZMod 2) : IsColouring A U fun z => χ z + c :=
  ⟨fun z hz hzA => (h.1 z hz hzA).mono fun w hw => by simp only [hw], fun a ha haA V hV => by
    obtain ⟨w, hw, w', hw', hwA, hw'A, hne⟩ := h.2 a ha haA V hV
    exact ⟨w, hw, w', hw', hwA, hw'A, fun heq => hne (add_right_cancel heq)⟩⟩

/-- A function that agrees off `A` with a colouring on an open set is a colouring there. -/
theorem congr (h : IsColouring A U χ) (hU : IsOpen U) (hA : IsClosed A)
    (heq : ∀ z ∈ U, z ∉ A → χ' z = χ z) : IsColouring A U χ' := by
  refine ⟨fun z hz hzA => ?_, fun a ha haA V hV => ?_⟩
  · filter_upwards [hU.mem_nhds hz, hA.isOpen_compl.mem_nhds hzA, h.1 z hz hzA] with w hw hwA hw'
    rw [heq w hw hwA, hw', heq z hz hzA]
  · obtain ⟨w, hw, w', hw', hwA, hw'A, hne⟩ :=
      h.2 a ha haA (V ∩ U) (inter_mem hV (hU.mem_nhds ha))
    refine ⟨w, hw.1, w', hw'.1, hwA, hw'A, ?_⟩
    rwa [heq w hw.2 hwA, heq w' hw'.2 hw'A]

/-- A colouring is constant on a preconnected set that does not meet `A`. -/
theorem eq_of_isPreconnected (h : IsColouring A U χ) (hP : IsPreconnected P) (hPU : P ⊆ U)
    (hPA : ∀ z ∈ P, z ∉ A) {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) : χ x = χ y :=
  eq_of_forall_eventually_eq hP (fun z hz => h.1 z (hPU hz) (hPA z hz)) hx hy

/-- The zero function is a colouring of the complement of `A` on that complement. -/
theorem zero_compl (A : Set ℂ) : IsColouring A Aᶜ fun _ => 0 :=
  ⟨fun _ _ _ => Eventually.of_forall fun _ => rfl, fun _ ha haA => (ha haA).elim⟩

end IsColouring


/-! ### Colourings in charts -/

section charts

variable {A U : Set ℂ} {χ χ' : ℂ → ZMod 2}

/-- A point whose coordinates are close to those of `w₀` lies in a ball around `w₀`. -/
theorem mem_ball_of_abs_re_add_abs_im_lt {w w₀ : ℂ} {r : ℝ}
    (h : |(w - w₀).re| + |(w - w₀).im| < r) : w ∈ Metric.ball w₀ r := by
  rw [Metric.mem_ball, Complex.dist_eq]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt h

/-- The image of a chart at `a` contains a disc around the origin whose preimage lies in a
given open neighbourhood of `a`. -/
theorem exists_ball_subset_chart (e : OpenPartialHomeomorph ℂ ℂ) {a : ℂ} (hae : a ∈ e.source)
    (he0 : e a = 0) (hU : IsOpen U) (ha : a ∈ U) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ e.target ∧ e.source ∩ e ⁻¹' Metric.ball 0 r ⊆ U := by
  have hG : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have h0 : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' U := by
    rw [← he0]
    exact ⟨e.map_source hae, by rwa [mem_preimage, e.left_inv hae]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG 0 h0
  refine ⟨r, hr, fun w hw => (hball hw).1, fun z hz => ?_⟩
  have := (hball hz.2).2
  rwa [mem_preimage, e.left_inv hz.1] at this

/-- The image under a chart of a neighbourhood of a point contains a disc around the image of
the point. -/
theorem exists_ball_subset_image_chart (e : OpenPartialHomeomorph ℂ ℂ) {a : ℂ}
    (hae : a ∈ e.source) {V : Set ℂ} (hV : V ∈ 𝓝 a) :
    ∃ ε > 0, ∀ w ∈ Metric.ball (e a) ε, ∃ z ∈ V, z ∈ e.source ∧ e z = w := by
  have h1 : e '' (V ∩ e.source) ∈ 𝓝 (e a) := by
    rw [← e.map_nhds_eq hae]
    exact image_mem_map (inter_mem hV (e.open_source.mem_nhds hae))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hball hw
  exact ⟨z, hz.1, hz.2, rfl⟩

/-- A set that is contained in the cross in a chart has empty interior near the point. -/
theorem exists_notMem_of_planarAt {a : ℂ} {L : Set ℂ} (hL : L ⊆ cross) (h : PlanarAt A a L)
    {V : Set ℂ} (hV : V ∈ 𝓝 a) : ∃ z ∈ V, z ∉ A := by
  obtain ⟨e, hae, he0, hAe⟩ := h
  rw [image_inter_source_eq_iff] at hAe
  obtain ⟨ε, hε, hball⟩ := exists_ball_subset_image_chart e hae hV
  have hw : (⟨ε / 3, ε / 3⟩ : ℂ) ∈ Metric.ball (e a) ε := by
    rw [he0]
    refine mem_ball_of_abs_re_add_abs_im_lt ?_
    simp only [sub_zero, abs_of_pos (div_pos hε three_pos)]
    linarith
  obtain ⟨z, hzV, hze, hzw⟩ := hball _ hw
  refine ⟨z, hzV, fun hzA => ?_⟩
  have h1 := hL ((hAe z hze).1 hzA)
  rw [hzw] at h1
  rcases h1 with h1 | h1 <;> simp only at h1 <;> linarith

/-- A colouring is constant on the preimage under a chart of a preconnected set that does not
meet the model of `A`. -/
theorem IsColouring.eq_of_chart (h : IsColouring A U χ) (e : OpenPartialHomeomorph ℂ ℂ)
    {L : Set ℂ} (hAe : ∀ x ∈ e.source, (x ∈ A ↔ e x ∈ L)) {Q : Set ℂ} (hQ : IsPreconnected Q)
    (hQt : Q ⊆ e.target) (hQU : e.source ∩ e ⁻¹' Q ⊆ U) (hQL : ∀ w ∈ Q, w ∉ L) {x y : ℂ}
    (hx : x ∈ e.source) (hxQ : e x ∈ Q) (hy : y ∈ e.source) (hyQ : e y ∈ Q) : χ x = χ y := by
  have hP : IsPreconnected (e.source ∩ e ⁻¹' Q) := by
    rw [← e.symm_image_eq_source_inter_preimage hQt]
    exact hQ.image _ (e.continuousOn_symm.mono hQt)
  exact h.eq_of_isPreconnected hP hQU (fun z hz hzA => hQL _ hz.2 ((hAe z hz.1).1 hzA))
    ⟨hx, hxQ⟩ ⟨hy, hyQ⟩

/-- A colouring takes different values on the preimages under a chart of two preconnected sets
that do not meet the model of `A` and that together cover, off the model, a disc around a point
of the model. -/
theorem IsColouring.ne_of_chart (h : IsColouring A U χ) (e : OpenPartialHomeomorph ℂ ℂ)
    {L : Set ℂ} (hAe : ∀ x ∈ e.source, (x ∈ A ↔ e x ∈ L)) {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρt : Metric.ball w₀ ρ ⊆ e.target) (hw₀ : w₀ ∈ L) (hw₀U : e.symm w₀ ∈ U)
    {Q Q' : Set ℂ} (hQ : IsPreconnected Q) (hQ' : IsPreconnected Q') (hQt : Q ⊆ e.target)
    (hQ't : Q' ⊆ e.target) (hQU : e.source ∩ e ⁻¹' Q ⊆ U) (hQ'U : e.source ∩ e ⁻¹' Q' ⊆ U)
    (hQL : ∀ w ∈ Q, w ∉ L) (hQ'L : ∀ w ∈ Q', w ∉ L)
    (hcov : ∀ w ∈ Metric.ball w₀ ρ, w ∉ L → w ∈ Q ∨ w ∈ Q') {x y : ℂ}
    (hx : x ∈ e.source) (hxQ : e x ∈ Q) (hy : y ∈ e.source) (hyQ : e y ∈ Q') : χ x ≠ χ y := by
  intro hxy
  have hw₀t : w₀ ∈ e.target := hρt (Metric.mem_ball_self hρ)
  have ha's : e.symm w₀ ∈ e.source := e.map_target hw₀t
  have ha'A : e.symm w₀ ∈ A := (hAe _ ha's).2 (by rwa [e.right_inv hw₀t])
  have hV : e.source ∩ e ⁻¹' Metric.ball w₀ ρ ∈ 𝓝 (e.symm w₀) :=
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨ha's, by rw [mem_preimage, e.right_inv hw₀t]; exact Metric.mem_ball_self hρ⟩
  obtain ⟨w, hw, w', hw', hwA, hw'A, hne⟩ := h.2 _ hw₀U ha'A _ hV
  have key : ∀ z ∈ e.source ∩ e ⁻¹' Metric.ball w₀ ρ, z ∉ A → χ z = χ x := by
    intro z hz hzA
    rcases hcov _ hz.2 (fun hL => hzA ((hAe z hz.1).2 hL)) with hzQ | hzQ
    · exact h.eq_of_chart e hAe hQ hQt hQU hQL hz.1 hzQ hx hxQ
    · rw [hxy]
      exact h.eq_of_chart e hAe hQ' hQ't hQ'U hQ'L hz.1 hzQ hy hyQ
  exact hne ((key w hw hwA).trans (key w' hw' hw'A).symm)

/-- A point with coordinates `x`, `y` lies in the disc of radius `r` if `|x| + |y| < r`. -/
theorem mk_mem_ball_zero {x y r : ℝ} (h : |x| + |y| < r) :
    (⟨x, y⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r :=
  mem_ball_of_abs_re_add_abs_im_lt (by simpa using h)

/-- Near a point where `A` is a line in a chart, two colourings differ by a constant. -/
theorem IsColouring.eventually_eq_add_of_planarAt_line (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    (h : IsColouring A U χ) (h' : IsColouring A U χ') (hL : PlanarAt A a {z | z.im = 0}) :
    ∃ c : ZMod 2, ∀ᶠ w in 𝓝 a, w ∉ A → χ w = χ' w + c := by
  obtain ⟨e, hae, he0, hAe⟩ := hL
  rw [image_inter_source_eq_iff] at hAe
  obtain ⟨r, hr, hrt, hrU⟩ := exists_ball_subset_chart e hae he0 hU ha
  set Dp : Set ℂ := Metric.ball 0 r ∩ {w | 0 < w.im} with hDp
  set Dm : Set ℂ := Metric.ball 0 r ∩ {w | w.im < 0} with hDm
  have hDpc : IsPreconnected Dp :=
    ((convex_ball 0 r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hDmc : IsPreconnected Dm :=
    ((convex_ball 0 r).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hDpt : Dp ⊆ e.target := fun w hw => hrt hw.1
  have hDmt : Dm ⊆ e.target := fun w hw => hrt hw.1
  have hDpU : e.source ∩ e ⁻¹' Dp ⊆ U := fun z hz => hrU ⟨hz.1, hz.2.1⟩
  have hDmU : e.source ∩ e ⁻¹' Dm ⊆ U := fun z hz => hrU ⟨hz.1, hz.2.1⟩
  have hDpL : ∀ w ∈ Dp, w ∉ {z : ℂ | z.im = 0} := fun w hw h0 => hw.2.ne' h0
  have hDmL : ∀ w ∈ Dm, w ∉ {z : ℂ | z.im = 0} := fun w hw h0 => hw.2.ne h0
  have hqp : (⟨0, r / 2⟩ : ℂ) ∈ Dp :=
    ⟨mk_mem_ball_zero (by rw [abs_zero, abs_of_pos (half_pos hr)]; linarith), half_pos hr⟩
  have hqm : (⟨0, -(r / 2)⟩ : ℂ) ∈ Dm :=
    ⟨mk_mem_ball_zero (by rw [abs_zero, abs_neg, abs_of_pos (half_pos hr)]; linarith),
      neg_lt_zero.2 (half_pos hr)⟩
  have hxp : e.symm ⟨0, r / 2⟩ ∈ e.source := e.map_target (hDpt hqp)
  have hxm : e.symm ⟨0, -(r / 2)⟩ ∈ e.source := e.map_target (hDmt hqm)
  have hexp : e (e.symm ⟨0, r / 2⟩) ∈ Dp := by rwa [e.right_inv (hDpt hqp)]
  have hexm : e (e.symm ⟨0, -(r / 2)⟩) ∈ Dm := by rwa [e.right_inv (hDmt hqm)]
  have hcov : ∀ w ∈ Metric.ball (0 : ℂ) r, w ∉ {z : ℂ | z.im = 0} → w ∈ Dp ∨ w ∈ Dm := by
    intro w hw hw0
    rcases lt_or_gt_of_ne (hw0 : w.im ≠ 0) with hlt | hgt
    · exact Or.inr ⟨hw, hlt⟩
    · exact Or.inl ⟨hw, hgt⟩
  have h0U : e.symm 0 ∈ U := by rwa [← he0, e.left_inv hae]
  have hne : ∀ ψ : ℂ → ZMod 2, IsColouring A U ψ →
      ψ (e.symm ⟨0, r / 2⟩) ≠ ψ (e.symm ⟨0, -(r / 2)⟩) := fun ψ hψ =>
    hψ.ne_of_chart e hAe hr hrt (show (0 : ℂ).im = 0 from Complex.zero_im) h0U hDpc hDmc hDpt
      hDmt hDpU hDmU hDpL hDmL hcov hxp hexp hxm hexm
  refine ⟨χ (e.symm ⟨0, r / 2⟩) - χ' (e.symm ⟨0, r / 2⟩), ?_⟩
  have hV : e.source ∩ e ⁻¹' Metric.ball 0 r ∈ 𝓝 a :=
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hae, by rw [mem_preimage, he0]; exact Metric.mem_ball_self hr⟩
  have key : ∀ a b a' b' : ZMod 2, a ≠ b → a' ≠ b' → b = b' + (a - a') := by decide
  filter_upwards [hV] with w hw hwA
  rcases hcov _ hw.2 (fun hL => hwA ((hAe w hw.1).2 hL)) with hwp | hwm
  · rw [h.eq_of_chart e hAe hDpc hDpt hDpU hDpL hw.1 hwp hxp hexp,
      h'.eq_of_chart e hAe hDpc hDpt hDpU hDpL hw.1 hwp hxp hexp]
    ring
  · rw [h.eq_of_chart e hAe hDmc hDmt hDmU hDmL hw.1 hwm hxm hexm,
      h'.eq_of_chart e hAe hDmc hDmt hDmU hDmL hw.1 hwm hxm hexm]
    exact key _ _ _ _ (hne χ h) (hne χ' h')

/-- Near a point where `A` is a cross in a chart, two colourings differ by a constant. -/
theorem IsColouring.eventually_eq_add_of_planarAt_cross (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    (h : IsColouring A U χ) (h' : IsColouring A U χ') (hL : PlanarAt A a cross) :
    ∃ c : ZMod 2, ∀ᶠ w in 𝓝 a, w ∉ A → χ w = χ' w + c := by
  obtain ⟨e, hae, he0, hAe⟩ := hL
  rw [image_inter_source_eq_iff] at hAe
  obtain ⟨r, hr, hrt, hrU⟩ := exists_ball_subset_chart e hae he0 hU ha
  have hr3 : 0 < r / 3 := by positivity
  have hr2 : 0 < r / 2 := half_pos hr
  set Q₁ : Set ℂ := Metric.ball 0 r ∩ ({w | 0 < w.re} ∩ {w | 0 < w.im}) with hQ₁
  set Q₂ : Set ℂ := Metric.ball 0 r ∩ ({w | w.re < 0} ∩ {w | 0 < w.im}) with hQ₂
  set Q₃ : Set ℂ := Metric.ball 0 r ∩ ({w | w.re < 0} ∩ {w | w.im < 0}) with hQ₃
  set Q₄ : Set ℂ := Metric.ball 0 r ∩ ({w | 0 < w.re} ∩ {w | w.im < 0}) with hQ₄
  have hc₁ : IsPreconnected Q₁ := ((convex_ball 0 r).inter
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))).isPreconnected
  have hc₂ : IsPreconnected Q₂ := ((convex_ball 0 r).inter
    ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0))).isPreconnected
  have hc₃ : IsPreconnected Q₃ := ((convex_ball 0 r).inter
    ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_lt 0))).isPreconnected
  have hc₄ : IsPreconnected Q₄ := ((convex_ball 0 r).inter
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0))).isPreconnected
  have hs₁ : Q₁ ⊆ Metric.ball 0 r := inter_subset_left
  have hs₂ : Q₂ ⊆ Metric.ball 0 r := inter_subset_left
  have hs₃ : Q₃ ⊆ Metric.ball 0 r := inter_subset_left
  have hs₄ : Q₄ ⊆ Metric.ball 0 r := inter_subset_left
  have hL₁ : ∀ w ∈ Q₁, w ∉ cross := fun w hw hc =>
    hc.elim (fun h0 => hw.2.1.ne' h0) fun h0 => hw.2.2.ne' h0
  have hL₂ : ∀ w ∈ Q₂, w ∉ cross := fun w hw hc =>
    hc.elim (fun h0 => hw.2.1.ne h0) fun h0 => hw.2.2.ne' h0
  have hL₃ : ∀ w ∈ Q₃, w ∉ cross := fun w hw hc =>
    hc.elim (fun h0 => hw.2.1.ne h0) fun h0 => hw.2.2.ne h0
  have hL₄ : ∀ w ∈ Q₄, w ∉ cross := fun w hw hc =>
    hc.elim (fun h0 => hw.2.1.ne' h0) fun h0 => hw.2.2.ne h0
  have hq₁ : (⟨r / 3, r / 3⟩ : ℂ) ∈ Q₁ :=
    ⟨mk_mem_ball_zero (by rw [abs_of_pos hr3]; linarith), hr3, hr3⟩
  have hq₂ : (⟨-(r / 3), r / 3⟩ : ℂ) ∈ Q₂ :=
    ⟨mk_mem_ball_zero (by rw [abs_neg, abs_of_pos hr3]; linarith), neg_lt_zero.2 hr3, hr3⟩
  have hq₃ : (⟨-(r / 3), -(r / 3)⟩ : ℂ) ∈ Q₃ :=
    ⟨mk_mem_ball_zero (by rw [abs_neg, abs_of_pos hr3]; linarith), neg_lt_zero.2 hr3,
      neg_lt_zero.2 hr3⟩
  have hq₄ : (⟨r / 3, -(r / 3)⟩ : ℂ) ∈ Q₄ :=
    ⟨mk_mem_ball_zero (by rw [abs_neg, abs_of_pos hr3]; linarith), hr3, neg_lt_zero.2 hr3⟩
  -- a colouring is constant on the preimage of each quadrant
  have val : ∀ Q : Set ℂ, IsPreconnected Q → Q ⊆ Metric.ball 0 r → (∀ w ∈ Q, w ∉ cross) →
      ∀ q ∈ Q, ∀ ψ : ℂ → ZMod 2, IsColouring A U ψ → ∀ w ∈ e.source, e w ∈ Q →
        ψ w = ψ (e.symm q) := by
    intro Q hQc hQs hQL q hq ψ hψ w hw hwQ
    exact hψ.eq_of_chart e hAe hQc (hQs.trans hrt) (fun z hz => hrU ⟨hz.1, hQs hz.2⟩) hQL hw hwQ
      (e.map_target (hrt (hQs hq))) (by rwa [e.right_inv (hrt (hQs hq))])
  -- and takes different values on the two quadrants along an arm of the cross
  have arm : ∀ w₀ : ℂ, w₀ ∈ cross → |w₀.re| + |w₀.im| ≤ r / 2 → ∀ Q Q' : Set ℂ,
      IsPreconnected Q → IsPreconnected Q' → Q ⊆ Metric.ball 0 r → Q' ⊆ Metric.ball 0 r →
      (∀ w ∈ Q, w ∉ cross) → (∀ w ∈ Q', w ∉ cross) →
      (∀ w ∈ Metric.ball w₀ (r / 2), w ∉ cross → w ∈ Q ∨ w ∈ Q') → ∀ q ∈ Q, ∀ q' ∈ Q',
      ∀ ψ : ℂ → ZMod 2, IsColouring A U ψ → ψ (e.symm q) ≠ ψ (e.symm q') := by
    intro w₀ hw₀ hw₀r Q Q' hQc hQ'c hQs hQ's hQL hQ'L hcov q hq q' hq' ψ hψ
    have hsub : Metric.ball w₀ (r / 2) ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball' (by
        rw [Complex.dist_eq, sub_zero]
        linarith [Complex.norm_le_abs_re_add_abs_im w₀])
    have hw₀b : w₀ ∈ Metric.ball (0 : ℂ) r := hsub (Metric.mem_ball_self hr2)
    exact hψ.ne_of_chart e hAe hr2 (hsub.trans hrt) hw₀
      (hrU ⟨e.map_target (hrt hw₀b), by rwa [mem_preimage, e.right_inv (hrt hw₀b)]⟩) hQc hQ'c
      (hQs.trans hrt) (hQ's.trans hrt) (fun z hz => hrU ⟨hz.1, hQs hz.2⟩)
      (fun z hz => hrU ⟨hz.1, hQ's hz.2⟩) hQL hQ'L hcov (e.map_target (hrt (hQs hq)))
      (by rwa [e.right_inv (hrt (hQs hq))]) (e.map_target (hrt (hQ's hq')))
      (by rwa [e.right_inv (hrt (hQ's hq'))])
  -- the three arms used
  have h14 : ∀ ψ : ℂ → ZMod 2, IsColouring A U ψ →
      ψ (e.symm ⟨r / 3, r / 3⟩) ≠ ψ (e.symm ⟨r / 3, -(r / 3)⟩) := by
    refine arm ⟨r / 2, 0⟩ (Or.inr rfl) (by simp [abs_of_pos hr2]) Q₁ Q₄ hc₁ hc₄ hs₁ hs₄ hL₁ hL₄
      (fun w hw hwc => ?_) _ hq₁ _ hq₄
    have hsub : Metric.ball (⟨r / 2, 0⟩ : ℂ) (r / 2) ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball' (by
        rw [Complex.dist_eq, sub_zero]
        have := Complex.norm_le_abs_re_add_abs_im (⟨r / 2, 0⟩ : ℂ)
        simp only [abs_of_pos hr2, abs_zero, add_zero] at this
        linarith)
    have hre : 0 < w.re := by
      have h1 := (Complex.abs_re_le_norm (w - ⟨r / 2, 0⟩)).trans_lt
        (by rw [← Complex.dist_eq]; exact Metric.mem_ball.1 hw)
      rw [Complex.sub_re, abs_lt] at h1
      linarith [h1.1]
    rcases lt_or_gt_of_ne (fun h0 => hwc (Or.inr h0) : w.im ≠ 0) with hlt | hgt
    · exact Or.inr ⟨hsub hw, hre, hlt⟩
    · exact Or.inl ⟨hsub hw, hre, hgt⟩
  have h12 : ∀ ψ : ℂ → ZMod 2, IsColouring A U ψ →
      ψ (e.symm ⟨r / 3, r / 3⟩) ≠ ψ (e.symm ⟨-(r / 3), r / 3⟩) := by
    refine arm ⟨0, r / 2⟩ (Or.inl rfl) (by simp [abs_of_pos hr2]) Q₁ Q₂ hc₁ hc₂ hs₁ hs₂ hL₁ hL₂
      (fun w hw hwc => ?_) _ hq₁ _ hq₂
    have hsub : Metric.ball (⟨0, r / 2⟩ : ℂ) (r / 2) ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball' (by
        rw [Complex.dist_eq, sub_zero]
        have := Complex.norm_le_abs_re_add_abs_im (⟨0, r / 2⟩ : ℂ)
        simp only [abs_of_pos hr2, abs_zero, zero_add] at this
        linarith)
    have him : 0 < w.im := by
      have h1 := (Complex.abs_im_le_norm (w - ⟨0, r / 2⟩)).trans_lt
        (by rw [← Complex.dist_eq]; exact Metric.mem_ball.1 hw)
      rw [Complex.sub_im, abs_lt] at h1
      linarith [h1.1]
    rcases lt_or_gt_of_ne (fun h0 => hwc (Or.inl h0) : w.re ≠ 0) with hlt | hgt
    · exact Or.inr ⟨hsub hw, hlt, him⟩
    · exact Or.inl ⟨hsub hw, hgt, him⟩
  have h23 : ∀ ψ : ℂ → ZMod 2, IsColouring A U ψ →
      ψ (e.symm ⟨-(r / 3), r / 3⟩) ≠ ψ (e.symm ⟨-(r / 3), -(r / 3)⟩) := by
    refine arm ⟨-(r / 2), 0⟩ (Or.inr rfl) (by simp [abs_of_pos hr2]) Q₂ Q₃ hc₂ hc₃ hs₂ hs₃ hL₂
      hL₃ (fun w hw hwc => ?_) _ hq₂ _ hq₃
    have hsub : Metric.ball (⟨-(r / 2), 0⟩ : ℂ) (r / 2) ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball' (by
        rw [Complex.dist_eq, sub_zero]
        have := Complex.norm_le_abs_re_add_abs_im (⟨-(r / 2), 0⟩ : ℂ)
        simp only [abs_neg, abs_of_pos hr2, abs_zero, add_zero] at this
        linarith)
    have hre : w.re < 0 := by
      have h1 := (Complex.abs_re_le_norm (w - ⟨-(r / 2), 0⟩)).trans_lt
        (by rw [← Complex.dist_eq]; exact Metric.mem_ball.1 hw)
      rw [Complex.sub_re, abs_lt] at h1
      linarith [h1.2]
    rcases lt_or_gt_of_ne (fun h0 => hwc (Or.inr h0) : w.im ≠ 0) with hlt | hgt
    · exact Or.inr ⟨hsub hw, hre, hlt⟩
    · exact Or.inl ⟨hsub hw, hre, hgt⟩
  refine ⟨χ (e.symm ⟨r / 3, r / 3⟩) - χ' (e.symm ⟨r / 3, r / 3⟩), ?_⟩
  have hV : e.source ∩ e ⁻¹' Metric.ball 0 r ∈ 𝓝 a :=
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hae, by rw [mem_preimage, he0]; exact Metric.mem_ball_self hr⟩
  have key : ∀ a b a' b' : ZMod 2, a ≠ b → a' ≠ b' → b = b' + (a - a') := by decide
  have key' : ∀ a b c a' b' c' : ZMod 2, a ≠ b → b ≠ c → a' ≠ b' → b' ≠ c' →
      c = c' + (a - a') := by decide
  filter_upwards [hV] with w hw hwA
  have hwc : e w ∉ cross := fun hL => hwA ((hAe w hw.1).2 hL)
  have hre : (e w).re ≠ 0 := fun h0 => hwc (Or.inl h0)
  have him : (e w).im ≠ 0 := fun h0 => hwc (Or.inr h0)
  rcases lt_or_gt_of_ne hre with hre | hre <;> rcases lt_or_gt_of_ne him with him | him
  · rw [val Q₃ hc₃ hs₃ hL₃ _ hq₃ χ h w hw.1 ⟨hw.2, hre, him⟩,
      val Q₃ hc₃ hs₃ hL₃ _ hq₃ χ' h' w hw.1 ⟨hw.2, hre, him⟩]
    exact key' _ _ _ _ _ _ (h12 χ h) (h23 χ h) (h12 χ' h') (h23 χ' h')
  · rw [val Q₂ hc₂ hs₂ hL₂ _ hq₂ χ h w hw.1 ⟨hw.2, hre, him⟩,
      val Q₂ hc₂ hs₂ hL₂ _ hq₂ χ' h' w hw.1 ⟨hw.2, hre, him⟩]
    exact key _ _ _ _ (h12 χ h) (h12 χ' h')
  · rw [val Q₄ hc₄ hs₄ hL₄ _ hq₄ χ h w hw.1 ⟨hw.2, hre, him⟩,
      val Q₄ hc₄ hs₄ hL₄ _ hq₄ χ' h' w hw.1 ⟨hw.2, hre, him⟩]
    exact key _ _ _ _ (h14 χ h) (h14 χ' h')
  · rw [val Q₁ hc₁ hs₁ hL₁ _ hq₁ χ h w hw.1 ⟨hw.2, hre, him⟩,
      val Q₁ hc₁ hs₁ hL₁ _ hq₁ χ' h' w hw.1 ⟨hw.2, hre, him⟩]
    ring

/-- **Uniqueness of colourings.**  On a preconnected open set in which `A` is a line or a cross
near each of its points, two colourings differ by a constant. -/
theorem IsColouring.exists_eq_add (hU : IsOpen U) (hc : IsPreconnected U)
    (heven : ∀ a ∈ U, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross)
    (h : IsColouring A U χ) (h' : IsColouring A U χ') :
    ∃ c : ZMod 2, ∀ z ∈ U, z ∉ A → χ z = χ' z + c := by
  by_cases hne : ∃ z₀ ∈ U, z₀ ∉ A
  swap
  · exact ⟨0, fun z hz hzA => (hne ⟨z, hz, hzA⟩).elim⟩
  obtain ⟨z₀, hz₀, hz₀A⟩ := hne
  refine ⟨χ z₀ - χ' z₀, ?_⟩
  set c := χ z₀ - χ' z₀ with hcdef
  set W : ZMod 2 → Set ℂ := fun c' => {z | ∀ᶠ w in 𝓝 z, w ∉ A → χ w = χ' w + c'} with hWdef
  have hW : ∀ c', IsOpen (W c') := fun c' => isOpen_setOfPred_eventually_nhds
  have hloc : ∀ z ∈ U, ∃ c', z ∈ W c' := by
    intro z hz
    by_cases hzA : z ∈ A
    · rcases heven z hz hzA with hl | hx
      · exact h.eventually_eq_add_of_planarAt_line hU hz h' hl
      · exact h.eventually_eq_add_of_planarAt_cross hU hz h' hx
    · refine ⟨χ z - χ' z, ?_⟩
      change ∀ᶠ w in 𝓝 z, w ∉ A → χ w = χ' w + (χ z - χ' z)
      filter_upwards [h.1 z hz hzA, h'.1 z hz hzA] with w hw hw' _
      rw [hw, hw']
      ring
  have hdisj : ∀ z ∈ U, z ∈ W c → z ∈ W (c + 1) → False := by
    intro z hz h1 h2
    have h3 : ∀ᶠ w in 𝓝 z, (w ∉ A → χ w = χ' w + c) ∧ (w ∉ A → χ w = χ' w + (c + 1)) :=
      h1.and h2
    obtain ⟨w, hw, hwA⟩ : ∃ w ∈ {w | (w ∉ A → χ w = χ' w + c) ∧
        (w ∉ A → χ w = χ' w + (c + 1))}, w ∉ A := by
      by_cases hzA : z ∈ A
      · rcases heven z hz hzA with hl | hx
        · exact exists_notMem_of_planarAt (fun w hw => Or.inr hw) hl h3
        · exact exists_notMem_of_planarAt subset_rfl hx h3
      · exact ⟨z, h3.self_of_nhds, hzA⟩
    have h4 := (hw.1 hwA).symm.trans (hw.2 hwA)
    have key : ∀ a b : ZMod 2, a + b = a + (b + 1) → False := by decide
    exact key _ _ h4
  have hcover : U ⊆ W c ∪ W (c + 1) := by
    intro z hz
    obtain ⟨c', hc'⟩ := hloc z hz
    have key : ∀ a b : ZMod 2, b = a ∨ b = a + 1 := by decide
    rcases key c c' with rfl | rfl
    exacts [Or.inl hc', Or.inr hc']
  have hz₀W : z₀ ∈ W c := by
    change ∀ᶠ w in 𝓝 z₀, w ∉ A → χ w = χ' w + c
    filter_upwards [h.1 z₀ hz₀ hz₀A, h'.1 z₀ hz₀ hz₀A] with w hw hw' _
    rw [hw, hw', hcdef]
    ring
  have hsub : U ⊆ W c := by
    by_contra hnot
    obtain ⟨z₁, hz₁, hz₁W⟩ := not_subset.1 hnot
    have hz₁W' : z₁ ∈ W (c + 1) := (hcover hz₁).resolve_left hz₁W
    obtain ⟨z, hz, hzW, hzW'⟩ :=
      hc (W c) (W (c + 1)) (hW _) (hW _) hcover ⟨z₀, hz₀, hz₀W⟩ ⟨z₁, hz₁, hz₁W'⟩
    exact hdisj z hz hzW hzW'
  intro z hz hzA
  exact Filter.Eventually.self_of_nhds (hsub hz) hzA

/-- A punctured neighbourhood of a point where `A` is a closed half-line in a chart has no
colouring: going once around the point crosses `A` once. -/
theorem IsColouring.false_of_planarAt_halfLine {a : ℂ} (hU : IsOpen U) (ha : a ∈ U)
    (hL : PlanarAt A a {z | z.im = 0 ∧ 0 ≤ z.re}) (h : IsColouring A (U \ {a}) χ) : False := by
  obtain ⟨e, hae, he0, hAe⟩ := hL
  rw [image_inter_source_eq_iff] at hAe
  obtain ⟨r, hr, hrt, hrU⟩ := exists_ball_subset_chart e hae he0 hU ha
  have hr3 : 0 < r / 3 := by positivity
  have hr2 : 0 < r / 2 := half_pos hr
  -- the slit disc is preconnected
  set P : Set ℂ := Metric.ball 0 r ∩ {w | ¬ (w.im = 0 ∧ 0 ≤ w.re)} with hPdef
  have hP : IsPreconnected P := by
    have h1 : IsPreconnected (Metric.ball (0 : ℂ) r ∩ {w | 0 < w.im}) :=
      ((convex_ball 0 r).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have h2 : IsPreconnected (Metric.ball (0 : ℂ) r ∩ {w | w.im < 0}) :=
      ((convex_ball 0 r).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have h3 : IsPreconnected (Metric.ball (0 : ℂ) r ∩ {w | w.re < 0}) :=
      ((convex_ball 0 r).inter (convex_halfSpace_re_lt 0)).isPreconnected
    have hb : ∀ y : ℝ, |y| = r / 3 → (⟨-(r / 3), y⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r := fun y hy =>
      mk_mem_ball_zero (by rw [abs_neg, abs_of_pos hr3, hy]; linarith)
    have m1 : (⟨-(r / 3), r / 3⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {w | 0 < w.im} :=
      ⟨hb _ (abs_of_pos hr3), hr3⟩
    have m3 : (⟨-(r / 3), r / 3⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {w | w.re < 0} :=
      ⟨hb _ (abs_of_pos hr3), neg_lt_zero.2 hr3⟩
    have m3' : (⟨-(r / 3), -(r / 3)⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {w | w.re < 0} :=
      ⟨hb _ (by rw [abs_neg, abs_of_pos hr3]), neg_lt_zero.2 hr3⟩
    have m2 : (⟨-(r / 3), -(r / 3)⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {w | w.im < 0} :=
      ⟨hb _ (by rw [abs_neg, abs_of_pos hr3]), neg_lt_zero.2 hr3⟩
    have h13 := IsPreconnected.union _ m1 m3 h1 h3
    have h123 := IsPreconnected.union _ (mem_union_right _ m3') m2 h13 h2
    convert h123 using 1
    ext w
    simp only [hPdef, mem_inter_iff, mem_ofPred_eq, mem_union, not_and, not_le]
    constructor
    · rintro ⟨hw, hw'⟩
      rcases lt_trichotomy w.im 0 with him | him | him
      · exact Or.inr ⟨hw, him⟩
      · exact Or.inl (Or.inr ⟨hw, hw' him⟩)
      · exact Or.inl (Or.inl ⟨hw, him⟩)
    · rintro ((⟨hw, him⟩ | ⟨hw, hre⟩) | ⟨hw, him⟩)
      · exact ⟨hw, fun h0 => (him.ne' h0).elim⟩
      · exact ⟨hw, fun _ => hre⟩
      · exact ⟨hw, fun h0 => (him.ne h0).elim⟩
  have hPt : P ⊆ e.target := fun w hw => hrt hw.1
  have hPU : e.source ∩ e ⁻¹' P ⊆ U \ {a} := fun z hz =>
    ⟨hrU ⟨hz.1, hz.2.1⟩, fun hza => hz.2.2 (by
      rw [mem_singleton_iff.1 hza, he0]
      exact ⟨Complex.zero_im, le_of_eq Complex.zero_re.symm⟩)⟩
  have hPL : ∀ w ∈ P, w ∉ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := fun w hw => hw.2
  have hsub : Metric.ball (⟨r / 2, 0⟩ : ℂ) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball' (by
      rw [Complex.dist_eq, sub_zero]
      have := Complex.norm_le_abs_re_add_abs_im (⟨r / 2, 0⟩ : ℂ)
      simp only [abs_of_pos hr2, abs_zero, add_zero] at this
      linarith)
  have hw₀b : (⟨r / 2, 0⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r := hsub (Metric.mem_ball_self hr2)
  have hw₀U : e.symm ⟨r / 2, 0⟩ ∈ U \ {a} := by
    refine ⟨hrU ⟨e.map_target (hrt hw₀b), by rwa [mem_preimage, e.right_inv (hrt hw₀b)]⟩, ?_⟩
    intro hza
    have h1 : e (e.symm ⟨r / 2, 0⟩) = 0 := by rw [mem_singleton_iff.1 hza, he0]
    rw [e.right_inv (hrt hw₀b)] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.zero_re] at h2
    linarith
  have hq : (⟨-(r / 3), r / 3⟩ : ℂ) ∈ P :=
    ⟨mk_mem_ball_zero (by rw [abs_neg, abs_of_pos hr3]; linarith), fun h0 => by
      have := h0.1
      simp only at this
      linarith⟩
  exact h.ne_of_chart e hAe hr2 (hsub.trans hrt) ⟨rfl, hr2.le⟩ hw₀U hP hP hPt hPt hPU hPU hPL
    hPL (fun w hw hwL => Or.inl ⟨hsub hw, hwL⟩) (e.map_target (hPt hq))
    (by rwa [e.right_inv (hPt hq)]) (e.map_target (hPt hq)) (by rwa [e.right_inv (hPt hq)]) rfl

/-- Near a point where `A` is a line in a chart there is a colouring: the side of the line. -/
theorem exists_isColouring_of_planarAt_line {a : ℂ} (h : PlanarAt A a {z | z.im = 0}) :
    ∃ V, IsOpen V ∧ a ∈ V ∧ ∃ χ, IsColouring A V χ := by
  obtain ⟨e, hae, he0, hAe⟩ := h
  rw [image_inter_source_eq_iff] at hAe
  refine ⟨e.source, e.open_source, hae, fun z => if 0 < (e z).im then 1 else 0, ?_, ?_⟩
  · intro z hz hzA
    have hne : (e z).im ≠ 0 := fun h0 => hzA ((hAe z hz).2 h0)
    have hc : ContinuousAt (fun w => (e w).im) z :=
      Complex.continuous_im.continuousAt.comp (e.continuousAt hz)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hc.eventually_lt continuousAt_const hlt] with w hw
      simp only [if_neg (not_lt.2 hw.le), if_neg (not_lt.2 hlt.le)]
    · filter_upwards [continuousAt_const.eventually_lt hc hgt] with w hw
      simp only [if_pos hw, if_pos hgt]
  · intro a' ha' ha'A V hV
    obtain ⟨ε, hε, hball⟩ := exists_ball_subset_image_chart e ha' hV
    have him : (e a').im = 0 := (hAe a' ha').1 ha'A
    have hε2 : 0 < ε / 2 := half_pos hε
    have hwp : e a' + ⟨0, ε / 2⟩ ∈ Metric.ball (e a') ε :=
      mem_ball_of_abs_re_add_abs_im_lt (by
        rw [add_sub_cancel_left]
        simp only [abs_zero, abs_of_pos hε2]
        linarith)
    have hwm : e a' + ⟨0, -(ε / 2)⟩ ∈ Metric.ball (e a') ε :=
      mem_ball_of_abs_re_add_abs_im_lt (by
        rw [add_sub_cancel_left]
        simp only [abs_zero, abs_neg, abs_of_pos hε2]
        linarith)
    obtain ⟨w, hwV, hws, hwe⟩ := hball _ hwp
    obtain ⟨w', hw'V, hw's, hw'e⟩ := hball _ hwm
    have h1 : 0 < (e w).im := by
      rw [hwe, Complex.add_im, him, zero_add]
      exact hε2
    have h2 : (e w').im < 0 := by
      rw [hw'e, Complex.add_im, him, zero_add]
      exact neg_lt_zero.2 hε2
    refine ⟨w, hwV, w', hw'V, fun hA => h1.ne' ((hAe w hws).1 hA),
      fun hA => h2.ne ((hAe w' hw's).1 hA), ?_⟩
    simp only [if_pos h1, if_neg (not_lt.2 h2.le)]
    decide

/-- Every disc around a point of the cross contains a point in a quadrant where the product of
the coordinates is positive and a point in a quadrant where it is negative. -/
theorem exists_mul_pos_mul_neg_of_mem_cross {w₀ : ℂ} (h : w₀ ∈ cross) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.ball w₀ ε, ∃ w' ∈ Metric.ball w₀ ε, 0 < w.re * w.im ∧ w'.re * w'.im < 0 := by
  have hδ : 0 < ε / 3 := by positivity
  have hb : ∀ x y : ℝ, |x| = ε / 3 → |y| = ε / 3 → w₀ + ⟨x, y⟩ ∈ Metric.ball w₀ ε := by
    intro x y hx hy
    refine mem_ball_of_abs_re_add_abs_im_lt ?_
    rw [add_sub_cancel_left]
    simp only [hx, hy]
    linarith
  have hp : |ε / 3| = ε / 3 := abs_of_pos hδ
  have hn : |-(ε / 3)| = ε / 3 := by rw [abs_neg, hp]
  rcases h with hre | him
  · by_cases hy : 0 ≤ w₀.im
    · refine ⟨w₀ + ⟨ε / 3, ε / 3⟩, hb _ _ hp hp, w₀ + ⟨-(ε / 3), ε / 3⟩, hb _ _ hn hp, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.add_im, hre, zero_add]
        exact mul_pos hδ (by linarith)
      · simp only [Complex.add_re, Complex.add_im, hre, zero_add]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hδ) (by linarith)
    · refine ⟨w₀ + ⟨-(ε / 3), -(ε / 3)⟩, hb _ _ hn hn, w₀ + ⟨ε / 3, -(ε / 3)⟩, hb _ _ hp hn,
        ?_, ?_⟩
      · simp only [Complex.add_re, Complex.add_im, hre, zero_add]
        exact mul_pos_of_neg_of_neg (neg_lt_zero.2 hδ) (by linarith)
      · simp only [Complex.add_re, Complex.add_im, hre, zero_add]
        exact mul_neg_of_pos_of_neg hδ (by linarith)
  · by_cases hx : 0 ≤ w₀.re
    · refine ⟨w₀ + ⟨ε / 3, ε / 3⟩, hb _ _ hp hp, w₀ + ⟨ε / 3, -(ε / 3)⟩, hb _ _ hp hn, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.add_im, him, zero_add]
        exact mul_pos (by linarith) hδ
      · simp only [Complex.add_re, Complex.add_im, him, zero_add]
        exact mul_neg_of_pos_of_neg (by linarith) (neg_lt_zero.2 hδ)
    · refine ⟨w₀ + ⟨-(ε / 3), -(ε / 3)⟩, hb _ _ hn hn, w₀ + ⟨-(ε / 3), ε / 3⟩, hb _ _ hn hp,
        ?_, ?_⟩
      · simp only [Complex.add_re, Complex.add_im, him, zero_add]
        exact mul_pos_of_neg_of_neg (by linarith) (neg_lt_zero.2 hδ)
      · simp only [Complex.add_re, Complex.add_im, him, zero_add]
        exact mul_neg_of_neg_of_pos (by linarith) hδ

/-- Near a point where `A` is a cross in a chart there is a colouring: the sign of the product
of the coordinates. -/
theorem exists_isColouring_of_planarAt_cross {a : ℂ} (h : PlanarAt A a cross) :
    ∃ V, IsOpen V ∧ a ∈ V ∧ ∃ χ, IsColouring A V χ := by
  obtain ⟨e, hae, he0, hAe⟩ := h
  rw [image_inter_source_eq_iff] at hAe
  refine ⟨e.source, e.open_source, hae, fun z => if 0 < (e z).re * (e z).im then 1 else 0,
    ?_, ?_⟩
  · intro z hz hzA
    have hne : (e z).re * (e z).im ≠ 0 := fun h0 =>
      hzA ((hAe z hz).2 (mul_eq_zero.1 h0))
    have hc : ContinuousAt (fun w => (e w).re * (e w).im) z :=
      (Complex.continuous_re.continuousAt.comp (e.continuousAt hz)).mul
        (Complex.continuous_im.continuousAt.comp (e.continuousAt hz))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hc.eventually_lt continuousAt_const hlt] with w hw
      simp only [if_neg (not_lt.2 hw.le), if_neg (not_lt.2 hlt.le)]
    · filter_upwards [continuousAt_const.eventually_lt hc hgt] with w hw
      simp only [if_pos hw, if_pos hgt]
  · intro a' ha' ha'A V hV
    obtain ⟨ε, hε, hball⟩ := exists_ball_subset_image_chart e ha' hV
    obtain ⟨u, hu, u', hu', h1, h2⟩ :=
      exists_mul_pos_mul_neg_of_mem_cross ((hAe a' ha').1 ha'A) hε
    obtain ⟨w, hwV, hws, hwe⟩ := hball _ hu
    obtain ⟨w', hw'V, hw's, hw'e⟩ := hball _ hu'
    rw [← hwe] at h1
    rw [← hw'e] at h2
    refine ⟨w, hwV, w', hw'V, fun hA => h1.ne' (mul_eq_zero.2 ((hAe w hws).1 hA)),
      fun hA => h2.ne (mul_eq_zero.2 ((hAe w' hw's).1 hA)), ?_⟩
    simp only [if_pos h1, if_neg (not_lt.2 h2.le)]
    decide

/-- Local existence of colourings: a point of the plane has a disc with a colouring, if it is
off the closed set `A` or if `A` is a line or a cross near it. -/
theorem exists_isColouring_ball (hA : IsClosed A) {z : ℂ}
    (hz : z ∈ A → PlanarAt A z {z | z.im = 0} ∨ PlanarAt A z cross) :
    ∃ ρ > 0, ∃ χ, IsColouring A (Metric.ball z ρ) χ := by
  have key : ∃ V, IsOpen V ∧ z ∈ V ∧ ∃ χ, IsColouring A V χ := by
    by_cases hzA : z ∈ A
    · rcases hz hzA with hl | hx
      · exact exists_isColouring_of_planarAt_line hl
      · exact exists_isColouring_of_planarAt_cross hx
    · exact ⟨Aᶜ, hA.isOpen_compl, hzA, _, IsColouring.zero_compl A⟩
  obtain ⟨V, hV, hzV, χ, hχ⟩ := key
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV z hzV
  exact ⟨ρ, hρ, χ, hχ.mono hball⟩

end charts

/-! ### Existence of colourings: transport along horizontal half-lines -/

section existence

variable {A Ω : Set ℂ}

/-- The closed horizontal half-line to the left of the point `⟨x, y⟩`. -/
def leftRay (y x : ℝ) : Set ℂ := {w | w.im = y ∧ w.re ≤ x}

/-- A left half-line is convex. -/
theorem convex_leftRay (y x : ℝ) : Convex ℝ (leftRay y x) := by
  have h : leftRay y x = {w | w.im ≤ y} ∩ {w | y ≤ w.im} ∩ {w | w.re ≤ x} := by
    ext w
    simp only [leftRay, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun hw => ⟨⟨hw.1.le, hw.1.ge⟩, hw.2⟩, fun hw => ⟨le_antisymm hw.1.1 hw.1.2, hw.2⟩⟩
  rw [h]
  exact ((convex_halfSpace_im_le y).inter (convex_halfSpace_im_ge y)).inter
    (convex_halfSpace_re_le x)

/-- A colouring on `T` that vanishes to the left of the line `re z = -N`. -/
def IsLeftColouring (A : Set ℂ) (N : ℝ) (T : Set ℂ) (χ : ℂ → ZMod 2) : Prop :=
  IsColouring A T χ ∧ ∀ w ∈ T, w.re < -N → χ w = 0

/-- One step of the transport: near the point `⟨c, y⟩` of `Ω`, a colouring on a tube around a
left half-line that ends close to that point gives colourings on tubes around all left
half-lines that end close to it. -/
theorem exists_isLeftColouring_step (hA : IsClosed A) (hΩ : IsOpen Ω) {N : ℝ}
    (heven : ∀ a ∈ Ω, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross)
    (hAN : ∀ a ∈ A, -N < a.re) {y c : ℝ} (hc : (⟨c, y⟩ : ℂ) ∈ Ω) :
    ∃ η > 0, ∀ (x₁ ε₁ : ℝ) (χ₁ : ℂ → ZMod 2), 0 < ε₁ → |x₁ - c| < η →
      Metric.thickening ε₁ (leftRay y x₁) ⊆ Ω →
      IsLeftColouring A N (Metric.thickening ε₁ (leftRay y x₁)) χ₁ → ∀ x, |x - c| < η →
      ∃ ε > 0, ∃ χ, Metric.thickening ε (leftRay y x) ⊆ Ω ∧
        IsLeftColouring A N (Metric.thickening ε (leftRay y x)) χ := by
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 hΩ _ hc
  obtain ⟨ρ₂, hρ₂, χc, hχc⟩ := exists_isColouring_ball hA (heven _ hc)
  set ρ := min ρ₁ ρ₂ with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  refine ⟨ρ / 2, half_pos hρ, fun x₁ ε₁ χ₁ hε₁ hx₁ hT₁ hχ₁ x hx => ?_⟩
  by_cases hxx : x ≤ x₁
  · have hmono : Metric.thickening ε₁ (leftRay y x) ⊆ Metric.thickening ε₁ (leftRay y x₁) :=
      Metric.thickening_subset_of_subset ε₁ fun w hw => ⟨hw.1, hw.2.trans hxx⟩
    exact ⟨ε₁, hε₁, χ₁, hmono.trans hT₁, hχ₁.1.mono hmono, fun w hw => hχ₁.2 w (hmono hw)⟩
  rw [not_le] at hxx
  set ε := min ε₁ (ρ / 2) with hεdef
  have hε : 0 < ε := lt_min hε₁ (half_pos hρ)
  set T₁ := Metric.thickening ε₁ (leftRay y x₁) with hT₁def
  set B := Metric.ball (⟨c, y⟩ : ℂ) ρ with hBdef
  set T := Metric.thickening ε (leftRay y x) with hTdef
  have hBΩ : B ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hχcB : IsColouring A B χc := hχc.mono (Metric.ball_subset_ball (min_le_right _ _))
  have hsub : T ⊆ T₁ ∪ B := by
    intro w hw
    obtain ⟨q, hq, hwq⟩ := Metric.mem_thickening_iff.1 hw
    by_cases hq1 : q.re ≤ x₁
    · exact Or.inl (Metric.mem_thickening_iff.2 ⟨q, ⟨hq.1, hq1⟩, hwq.trans_le (min_le_left _ _)⟩)
    · rw [not_le] at hq1
      refine Or.inr ?_
      have h1 : dist q (⟨c, y⟩ : ℂ) < ρ / 2 := by
        rw [Complex.dist_eq]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp only [Complex.sub_re, Complex.sub_im, hq.1, sub_self, abs_zero, add_zero]
        rw [abs_lt] at hx₁ hx ⊢
        exact ⟨by linarith [hx₁.1], by linarith [hx.2, hq.2]⟩
      have h2 : dist w (⟨c, y⟩ : ℂ) < ε + ρ / 2 :=
        (dist_triangle _ _ _).trans_lt (add_lt_add hwq h1)
      exact Metric.mem_ball.2 (h2.trans_le (by linarith [min_le_right ε₁ (ρ / 2)]))
  have hG : IsPreconnected (T₁ ∩ B) :=
    (((convex_leftRay y x₁).thickening ε₁).inter (convex_ball _ _)).isPreconnected
  obtain ⟨δ, hδ⟩ := (hχ₁.1.mono inter_subset_left).exists_eq_add
    (Metric.isOpen_thickening.inter Metric.isOpen_ball) hG (fun a ha => heven a (hT₁ ha.1))
    (hχcB.mono inter_subset_right)
  classical
  set χ : ℂ → ZMod 2 := fun w => if w ∈ T₁ then χ₁ w else χc w + δ with hχdef
  have h1 : IsColouring A T₁ χ :=
    hχ₁.1.congr Metric.isOpen_thickening hA fun w hw _ => if_pos hw
  have h2 : IsColouring A B χ := by
    refine (hχcB.add_const δ).congr Metric.isOpen_ball hA fun w hw hwA => ?_
    by_cases hwT : w ∈ T₁
    · simp only [hχdef, if_pos hwT]
      exact hδ w ⟨hwT, hw⟩ hwA
    · simp only [hχdef, if_neg hwT]
  have h3 : IsColouring A T χ := (h1.union h2).mono hsub
  refine ⟨ε, hε, χ, hsub.trans (union_subset hT₁ hBΩ), h3, fun w hw hwN => ?_⟩
  have hL : IsPreconnected (T ∩ {w | w.re < -N}) :=
    (((convex_leftRay y x).thickening ε).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hbN : (⟨min x₁ (-N) - 1, y⟩ : ℂ).re < -N := by
    change min x₁ (-N) - 1 < -N
    linarith [min_le_right x₁ (-N)]
  have hbx₁ : (⟨min x₁ (-N) - 1, y⟩ : ℂ).re ≤ x₁ := by
    change min x₁ (-N) - 1 ≤ x₁
    linarith [min_le_left x₁ (-N)]
  have hbT₁ : (⟨min x₁ (-N) - 1, y⟩ : ℂ) ∈ T₁ :=
    Metric.self_subset_thickening hε₁ _ ⟨rfl, hbx₁⟩
  have hbT : (⟨min x₁ (-N) - 1, y⟩ : ℂ) ∈ T :=
    Metric.self_subset_thickening hε _ ⟨rfl, hbx₁.trans hxx.le⟩
  have hb : χ ⟨min x₁ (-N) - 1, y⟩ = 0 := by
    simp only [hχdef, if_pos hbT₁]
    exact hχ₁.2 _ hbT₁ hbN
  rw [← hb]
  exact h3.eq_of_isPreconnected hL inter_subset_left
    (fun u hu huA => absurd (hAN u huA) (not_lt.2 hu.2.le)) ⟨hw, hwN⟩ ⟨hbT, hbN⟩

/-- Transport along a horizontal half-line: every point of `Ω` has a tube around the left
half-line that ends at it with a colouring that vanishes on the left. -/
theorem exists_isLeftColouring (hA : IsClosed A) (hΩ : IsOpen Ω) {N : ℝ}
    (heven : ∀ a ∈ Ω, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross)
    (hleft : ∀ z ∈ Ω, ∀ x ≤ z.re, (⟨x, z.im⟩ : ℂ) ∈ Ω) (hN : ∀ z : ℂ, z.re < -N → z ∈ Ω)
    (hAN : ∀ a ∈ A, -N < a.re) {z : ℂ} (hz : z ∈ Ω) :
    ∃ ε > 0, ∃ χ, Metric.thickening ε (leftRay z.im z.re) ⊆ Ω ∧
      IsLeftColouring A N (Metric.thickening ε (leftRay z.im z.re)) χ := by
  set S : Set ℝ := {x | x ≤ z.re ∧ ∃ ε > 0, ∃ χ, Metric.thickening ε (leftRay z.im x) ⊆ Ω ∧
    IsLeftColouring A N (Metric.thickening ε (leftRay z.im x)) χ} with hSdef
  have hx₀ : min z.re (-N - 1) ∈ S := by
    have hsub : Metric.thickening (1 / 2) (leftRay z.im (min z.re (-N - 1))) ⊆
        {w | w.re < -N} := by
      intro w hw
      obtain ⟨q, hq, hwq⟩ := Metric.mem_thickening_iff.1 hw
      have h1 : |(w - q).re| < 1 / 2 :=
        (Complex.abs_re_le_norm _).trans_lt (by rwa [← Complex.dist_eq])
      rw [Complex.sub_re, abs_lt] at h1
      have h2 := hq.2.trans (min_le_right _ _)
      change w.re < -N
      linarith [h1.2]
    exact ⟨min_le_left _ _, 1 / 2, by norm_num, fun _ => 0, fun w hw => hN w (hsub hw),
      (IsColouring.zero_compl A).mono fun w hw hwA =>
        absurd (hAN w hwA) (not_lt.2 (le_of_lt (hsub hw))), fun _ _ _ => rfl⟩
  have hbdd : BddAbove S := ⟨z.re, fun x hx => hx.1⟩
  have hs_le : sSup S ≤ z.re := csSup_le ⟨_, hx₀⟩ fun x hx => hx.1
  obtain ⟨η, hη, hstep⟩ :=
    exists_isLeftColouring_step hA hΩ heven hAN (hleft z hz _ hs_le)
  obtain ⟨x₁, hx₁S, hx₁⟩ := exists_lt_of_lt_csSup ⟨_, hx₀⟩ (sub_lt_self (sSup S) hη)
  have hx₁s : x₁ ≤ sSup S := le_csSup hbdd hx₁S
  obtain ⟨-, ε₁, hε₁, χ₁, hT₁, hχ₁⟩ := hx₁S
  have hclose : |x₁ - sSup S| < η := abs_lt.2 ⟨by linarith, by linarith⟩
  have key : ∀ x ≤ z.re, |x - sSup S| < η → x ∈ S := fun x hx hxs =>
    ⟨hx, hstep x₁ ε₁ χ₁ hε₁ hclose hT₁ hχ₁ x hxs⟩
  have hsz : sSup S = z.re := by
    by_contra hne
    have hlt : sSup S < z.re := lt_of_le_of_ne hs_le hne
    have h1 : min z.re (sSup S + η / 2) ∈ S := by
      refine key _ (min_le_left _ _) (abs_lt.2 ⟨?_, ?_⟩)
      · have : sSup S ≤ min z.re (sSup S + η / 2) := le_min hlt.le (by linarith)
        linarith
      · linarith [min_le_right z.re (sSup S + η / 2)]
    have h2 := le_csSup hbdd h1
    have h3 : sSup S < min z.re (sSup S + η / 2) := lt_min hlt (by linarith)
    linarith
  have h4 : z.re ∈ S := key z.re le_rfl (by rw [hsz, sub_self, abs_zero]; exact hη)
  exact h4.2

/-- **Existence of colourings.**  Let `A` be a closed subset of the plane to the right of the
line `re z = -N`, and let `Ω` be an open set that contains, with each of its points, the
horizontal half-line to the left of it, and that contains the half-plane `re z < -N`.  If `A` is
a line or a cross near each of its points in `Ω`, then the complement of `A` in `Ω` has a
colouring, which vanishes on that half-plane. -/
theorem exists_isColouring_of_left (hA : IsClosed A) (hΩ : IsOpen Ω) {N : ℝ}
    (heven : ∀ a ∈ Ω, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross)
    (hleft : ∀ z ∈ Ω, ∀ x ≤ z.re, (⟨x, z.im⟩ : ℂ) ∈ Ω) (hN : ∀ z : ℂ, z.re < -N → z ∈ Ω)
    (hAN : ∀ a ∈ A, -N < a.re) :
    ∃ χ, IsColouring A Ω χ ∧ ∀ z : ℂ, z.re < -N → χ z = 0 := by
  choose! ε hε χ hT hχ using fun z (hz : z ∈ Ω) =>
    exists_isLeftColouring hA hΩ heven hleft hN hAN hz
  have hself : ∀ z ∈ Ω, z ∈ leftRay z.im z.re := fun z _ => ⟨rfl, le_rfl⟩
  -- the transported values near `z` are those of the colouring on the tube of `z`
  have key : ∀ z ∈ Ω, ∀ z' ∈ Metric.ball z (ε z / 2), z' ∈ Ω → z' ∉ A → χ z' z' = χ z z' := by
    intro z hz z' hz' hz'Ω hz'A
    have hray : leftRay z'.im z'.re ⊆ Metric.thickening (ε z) (leftRay z.im z.re) := by
      intro q hq
      refine Metric.mem_thickening_iff.2 ⟨⟨min q.re z.re, z.im⟩, ⟨rfl, min_le_right _ _⟩, ?_⟩
      rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |(z' - z).re| < ε z / 2 :=
        (Complex.abs_re_le_norm _).trans_lt (by rw [← Complex.dist_eq]; exact hz')
      have h2 : |(z' - z).im| < ε z / 2 :=
        (Complex.abs_im_le_norm _).trans_lt (by rw [← Complex.dist_eq]; exact hz')
      rw [Complex.sub_re, abs_lt] at h1
      rw [Complex.sub_im] at h2
      have h3 : |q.re - min q.re z.re| < ε z / 2 := by
        rw [abs_lt]
        constructor
        · linarith [min_le_left q.re z.re, hε z hz]
        · rcases min_cases q.re z.re with ⟨h, -⟩ | ⟨h, -⟩
          · rw [h]
            linarith [hε z hz]
          · rw [h]
            linarith [hq.2, h1.2]
      simp only [Complex.sub_re, Complex.sub_im, hq.1]
      linarith
    have hray' : leftRay z'.im z'.re ⊆ Metric.thickening (ε z') (leftRay z'.im z'.re) :=
      Metric.self_subset_thickening (hε z' hz'Ω) _
    have hG : IsPreconnected (Metric.thickening (ε z) (leftRay z.im z.re) ∩
        Metric.thickening (ε z') (leftRay z'.im z'.re)) :=
      (((convex_leftRay _ _).thickening _).inter ((convex_leftRay _ _).thickening _)).isPreconnected
    obtain ⟨δ, hδ⟩ := ((hχ z' hz'Ω).1.mono inter_subset_right).exists_eq_add
      (Metric.isOpen_thickening.inter Metric.isOpen_thickening) hG
      (fun a ha => heven a (hT z hz ha.1)) ((hχ z hz).1.mono inter_subset_left)
    have hbN : (⟨min z'.re (-N) - 1, z'.im⟩ : ℂ).re < -N := by
      change min z'.re (-N) - 1 < -N
      linarith [min_le_right z'.re (-N)]
    have hb : (⟨min z'.re (-N) - 1, z'.im⟩ : ℂ) ∈ leftRay z'.im z'.re :=
      ⟨rfl, by change min z'.re (-N) - 1 ≤ z'.re; linarith [min_le_left z'.re (-N)]⟩
    have h1 := hδ _ ⟨hray hb, hray' hb⟩ fun hbA => absurd (hAN _ hbA) (not_lt.2 hbN.le)
    rw [(hχ z' hz'Ω).2 _ (hray' hb) hbN, (hχ z hz).2 _ (hray hb) hbN, zero_add] at h1
    have h2 := hδ z' ⟨hray (hself z' hz'Ω), hray' (hself z' hz'Ω)⟩ hz'A
    rw [h2, ← h1, add_zero]
  have hloc : ∀ z ∈ Ω, IsColouring A (Metric.ball z (ε z / 2) ∩ Ω) fun w => χ w w := by
    intro z hz
    have hsub : Metric.ball z (ε z / 2) ∩ Ω ⊆ Metric.thickening (ε z) (leftRay z.im z.re) :=
      fun w hw => Metric.ball_subset_thickening (hself z hz) _
        (Metric.ball_subset_ball (by linarith [hε z hz]) hw.1)
    exact ((hχ z hz).1.mono hsub).congr (Metric.isOpen_ball.inter hΩ) hA
      fun w hw hwA => key z hz w hw.1 hw.2 hwA
  refine ⟨fun w => χ w w, ⟨fun z hz hzA => ?_, fun a ha haA => ?_⟩, fun z hz => ?_⟩
  · exact (hloc z hz).1 z ⟨Metric.mem_ball_self (half_pos (hε z hz)), hz⟩ hzA
  · exact (hloc a ha).2 a ⟨Metric.mem_ball_self (half_pos (hε a ha)), ha⟩ haA
  · exact (hχ z (hN z hz)).2 z
      (Metric.self_subset_thickening (hε z (hN z hz)) _ (hself z (hN z hz))) hz

end existence

/-! ### A colouring along a slit -/

section slit

variable {A Ω : Set ℂ} {χ : ℂ → ZMod 2} {o : ℂ} {d : ℝ}

/-- An open set in which `A` is a line or a cross near each of its points has a point off
`A`. -/
theorem exists_notMem_of_isOpen {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty)
    (heven : ∀ a ∈ V, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross) :
    ∃ u ∈ V, u ∉ A := by
  obtain ⟨a, ha⟩ := hne
  by_cases haA : a ∈ A
  · rcases heven a ha haA with hl | hx
    · exact exists_notMem_of_planarAt (fun w hw => Or.inr hw) hl (hV.mem_nhds ha)
    · exact exists_notMem_of_planarAt subset_rfl hx (hV.mem_nhds ha)
  · exact ⟨a, ha, haA⟩

/-- The colouring `χ` of the slit plane extends across the slit near its point at distance `t`
from the end `o`. -/
def SlitExtends (A : Set ℂ) (χ : ℂ → ZMod 2) (o : ℂ) (d t : ℝ) : Prop :=
  ∃ ε > 0, ε ≤ min t d ∧ ∃ ψ, IsColouring A (Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε) ψ ∧
    ∀ w ∈ Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε, w ∉ A → w.im ≠ o.im → χ w = ψ w

/-- The colouring `χ` of the slit plane jumps across the slit near its point at distance `t`
from the end `o`. -/
def SlitJumps (A : Set ℂ) (χ : ℂ → ZMod 2) (o : ℂ) (d t : ℝ) : Prop :=
  ∃ ε > 0, ε ≤ min t d ∧ ∃ ψ, IsColouring A (Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε) ψ ∧
    (∀ w ∈ Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε, w ∉ A → o.im < w.im → χ w = ψ w) ∧
    ∀ w ∈ Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε, w ∉ A → w.im < o.im → χ w = ψ w + 1

/-- In a ball around a point of the slit, the imaginary part stays close to that of the slit
and the real part stays to the right of its end. -/
theorem abs_im_sub_lt_of_mem_ball {t ε : ℝ} {w : ℂ}
    (hw : w ∈ Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε) :
    |w.im - o.im| < ε ∧ |w.re - (o.re + t)| < ε := by
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  exact ⟨(Complex.abs_im_le_norm _).trans_lt hw, (Complex.abs_re_le_norm _).trans_lt hw⟩

/-- At each point of the slit the colouring extends or jumps. -/
theorem slitExtends_or_slitJumps (hA : IsClosed A) (hχ : IsColouring A Ω χ) (hd : 0 < d)
    (h1 : ∀ w : ℂ, |w.im - o.im| < d → (w.im = o.im → w.re < o.re) → w ∈ Ω)
    (h3 : ∀ a ∈ A, |a.im - o.im| < d → a ≠ o →
      PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross) {t : ℝ} (ht : 0 < t) :
    SlitExtends A χ o d t ∨ SlitJumps A χ o d t := by
  have hq : (⟨o.re + t, o.im⟩ : ℂ) ≠ o := fun h => by
    have := congrArg Complex.re h
    simp only at this
    linarith
  obtain ⟨ρ, hρ, ψ, hψ⟩ := exists_isColouring_ball hA (z := (⟨o.re + t, o.im⟩ : ℂ))
    fun hqA => h3 _ hqA (by simpa using hd) hq
  set ε := min ρ (min t d) with hεdef
  have hε : 0 < ε := lt_min hρ (lt_min ht hd)
  have hεd : ε ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hεt : ε ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  set B := Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε with hBdef
  have hψB : IsColouring A B ψ := hψ.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hBeven : ∀ a ∈ B, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross := by
    intro a ha haA
    refine h3 a haA ((abs_im_sub_lt_of_mem_ball ha).1.trans_le hεd) fun hao => ?_
    have h4 := (abs_im_sub_lt_of_mem_ball ha).2
    rw [hao, abs_lt] at h4
    linarith [h4.1]
  have hBΩ : ∀ w ∈ B, w.im ≠ o.im → w ∈ Ω := fun w hw hne =>
    h1 w ((abs_im_sub_lt_of_mem_ball hw).1.trans_le hεd) fun h => absurd h hne
  have hup : IsPreconnected (B ∩ {w | o.im < w.im}) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt _)).isPreconnected
  have hlo : IsPreconnected (B ∩ {w | w.im < o.im}) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_lt _)).isPreconnected
  obtain ⟨cp, hcp⟩ := (hχ.mono fun w hw => hBΩ w hw.1 (ne_of_gt hw.2)).exists_eq_add
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)) hup
    (fun a ha => hBeven a ha.1) (hψB.mono inter_subset_left)
  obtain ⟨cm, hcm⟩ := (hχ.mono fun w hw => hBΩ w hw.1 (ne_of_lt hw.2)).exists_eq_add
    (Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)) hlo
    (fun a ha => hBeven a ha.1) (hψB.mono inter_subset_left)
  by_cases hc : cm = cp
  · refine Or.inl ⟨ε, hε, min_le_right _ _, fun w => ψ w + cp, hψB.add_const cp,
      fun w hw hwA hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hc]
      exact hcm w ⟨hw, hlt⟩ hwA
    · exact hcp w ⟨hw, hgt⟩ hwA
  · refine Or.inr ⟨ε, hε, min_le_right _ _, fun w => ψ w + cp, hψB.add_const cp,
      fun w hw hwA hgt => hcp w ⟨hw, hgt⟩ hwA, fun w hw hwA hlt => ?_⟩
    rw [hcm w ⟨hw, hlt⟩ hwA]
    have key : ∀ a b c : ZMod 2, b ≠ c → a + b = a + c + 1 := by decide
    exact key _ _ _ hc

/-- The set of the parameters at which the colouring extends across the slit is open. -/
theorem isOpen_setOf_slitExtends : IsOpen {t | SlitExtends A χ o d t} := by
  refine Metric.isOpen_iff.2 fun t ht => ?_
  obtain ⟨ε, hε, hεt, ψ, hψ, hext⟩ := ht
  refine ⟨ε / 2, half_pos hε, fun t' ht' => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht'
  have hsub : Metric.ball (⟨o.re + t', o.im⟩ : ℂ) (ε / 2) ⊆ Metric.ball ⟨o.re + t, o.im⟩ ε := by
    refine Metric.ball_subset_ball' ?_
    rw [Complex.dist_eq]
    have := Complex.norm_le_abs_re_add_abs_im ((⟨o.re + t', o.im⟩ : ℂ) - ⟨o.re + t, o.im⟩)
    simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, add_zero] at this
    have h2 : |o.re + t' - (o.re + t)| < ε / 2 := by
      rw [abs_lt]
      constructor <;> linarith [ht'.1, ht'.2]
    linarith
  refine ⟨ε / 2, half_pos hε, le_min ?_ ?_, ψ, hψ.mono hsub, fun w hw => hext w (hsub hw)⟩
  · linarith [hεt.trans (min_le_left _ _), ht'.1]
  · linarith [hεt.trans (min_le_right _ _)]

/-- The set of the parameters at which the colouring jumps across the slit is open. -/
theorem isOpen_setOf_slitJumps : IsOpen {t | SlitJumps A χ o d t} := by
  refine Metric.isOpen_iff.2 fun t ht => ?_
  obtain ⟨ε, hε, hεt, ψ, hψ, hup, hlo⟩ := ht
  refine ⟨ε / 2, half_pos hε, fun t' ht' => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht'
  have hsub : Metric.ball (⟨o.re + t', o.im⟩ : ℂ) (ε / 2) ⊆ Metric.ball ⟨o.re + t, o.im⟩ ε := by
    refine Metric.ball_subset_ball' ?_
    rw [Complex.dist_eq]
    have := Complex.norm_le_abs_re_add_abs_im ((⟨o.re + t', o.im⟩ : ℂ) - ⟨o.re + t, o.im⟩)
    simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, add_zero] at this
    have h2 : |o.re + t' - (o.re + t)| < ε / 2 := by
      rw [abs_lt]
      constructor <;> linarith [ht'.1, ht'.2]
    linarith
  refine ⟨ε / 2, half_pos hε, le_min ?_ ?_, ψ, hψ.mono hsub, fun w hw => hup w (hsub hw),
    fun w hw => hlo w (hsub hw)⟩
  · linarith [hεt.trans (min_le_left _ _), ht'.1]
  · linarith [hεt.trans (min_le_right _ _)]

/-- At no point of the slit does the colouring both extend and jump. -/
theorem not_slitExtends_and_slitJumps
    (h3 : ∀ a ∈ A, |a.im - o.im| < d → a ≠ o →
      PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross) {t : ℝ}
    (he : SlitExtends A χ o d t) (hj : SlitJumps A χ o d t) : False := by
  obtain ⟨ε₁, hε₁, hε₁t, ψ₁, hψ₁, hext⟩ := he
  obtain ⟨ε₂, hε₂, hε₂t, ψ₂, hψ₂, hup, hlo⟩ := hj
  set ε := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hεd : ε ≤ d := (min_le_left _ _).trans (hε₁t.trans (min_le_right _ _))
  have hεt : ε ≤ t := (min_le_left _ _).trans (hε₁t.trans (min_le_left _ _))
  set B := Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε with hBdef
  have hB₁ : B ⊆ Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hB₂ : B ⊆ Metric.ball (⟨o.re + t, o.im⟩ : ℂ) ε₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hBeven : ∀ a ∈ B, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross := by
    intro a ha haA
    refine h3 a haA ((abs_im_sub_lt_of_mem_ball ha).1.trans_le hεd) fun hao => ?_
    have h4 := (abs_im_sub_lt_of_mem_ball ha).2
    rw [hao, abs_lt] at h4
    linarith [h4.1]
  obtain ⟨c, hc⟩ := (hψ₁.mono hB₁).exists_eq_add Metric.isOpen_ball
    (convex_ball _ _).isPreconnected hBeven (hψ₂.mono hB₂)
  have hmem : ∀ s : ℝ, |s| < ε → (⟨o.re + t, o.im + s⟩ : ℂ) ∈ B := fun s hs =>
    mem_ball_of_abs_re_add_abs_im_lt (by
      simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add, add_sub_cancel_left]
      exact hs)
  obtain ⟨u, hu, huA⟩ := exists_notMem_of_isOpen (V := B ∩ {w | o.im < w.im})
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
    ⟨⟨o.re + t, o.im + ε / 2⟩, hmem _ (by rw [abs_of_pos (half_pos hε)]; linarith),
      by change o.im < o.im + ε / 2; linarith⟩ fun a ha => hBeven a ha.1
  obtain ⟨v, hv, hvA⟩ := exists_notMem_of_isOpen (V := B ∩ {w | w.im < o.im})
    (Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
    ⟨⟨o.re + t, o.im + -(ε / 2)⟩, hmem _ (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith),
      by change o.im + -(ε / 2) < o.im; linarith⟩ fun a ha => hBeven a ha.1
  have e1 := hc u hu.1 huA
  have e2 := hc v hv.1 hvA
  rw [← hext u (hB₁ hu.1) huA (ne_of_gt hu.2), hup u (hB₂ hu.1) huA hu.2] at e1
  rw [← hext v (hB₁ hv.1) hvA (ne_of_lt hv.2), hlo v (hB₂ hv.1) hvA hv.2] at e2
  have key : ∀ a b c : ZMod 2, a = a + c → b + 1 = b + c → False := by decide
  exact key _ _ _ e1 e2

/-- The colouring does not extend across the whole slit, because `A` is a half-line near the
end of the slit. -/
theorem not_forall_slitExtends (hA : IsClosed A) (hχ : IsColouring A Ω χ) (hd : 0 < d)
    (h1 : ∀ w : ℂ, |w.im - o.im| < d → (w.im = o.im → w.re < o.re) → w ∈ Ω)
    (ho : PlanarAt A o {z | z.im = 0 ∧ 0 ≤ z.re}) (hext : ∀ t > 0, SlitExtends A χ o d t) :
    False := by
  classical
  choose! ε hε hεt ψ hψ hextψ using hext
  set U : Set ℂ := {w | |w.im - o.im| < d} with hUdef
  have hU : IsOpen U :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hoU : o ∈ U := by
    change |o.im - o.im| < d
    rwa [sub_self, abs_zero]
  set χ' : ℂ → ZMod 2 := fun w => if w.im = o.im ∧ o.re < w.re then ψ (w.re - o.re) w else χ w
    with hχ'def
  have hloc : ∀ w₀ ∈ U \ {o}, ∃ V, w₀ ∈ V ∧ IsColouring A V χ' := by
    rintro w₀ ⟨hw₀U, hw₀o⟩
    by_cases him : w₀.im = o.im
    · rcases lt_trichotomy w₀.re o.re with hlt | heq | hgt
      · refine ⟨U ∩ {w | w.re < o.re}, ⟨hw₀U, hlt⟩, ?_⟩
        refine (hχ.mono fun w hw => h1 w hw.1 fun _ => hw.2).congr
          (hU.inter (isOpen_lt Complex.continuous_re continuous_const)) hA fun w hw _ => ?_
        exact if_neg fun h => lt_asymm h.2 hw.2
      · exact (hw₀o (Complex.ext heq him)).elim
      · have ht : 0 < w₀.re - o.re := sub_pos.2 hgt
        have hw₀q : w₀ = ⟨o.re + (w₀.re - o.re), o.im⟩ :=
          Complex.ext (by simp) (by simp [him])
        refine ⟨Metric.ball ⟨o.re + (w₀.re - o.re), o.im⟩ (ε (w₀.re - o.re)), ?_, ?_⟩
        · rw [← hw₀q]
          exact Metric.mem_ball_self (hε _ ht)
        refine (hψ _ ht).congr Metric.isOpen_ball hA fun w hw hwA => ?_
        by_cases hwim : w.im = o.im
        · have hwre : o.re < w.re := by
            have h4 := (abs_im_sub_lt_of_mem_ball hw).2
            rw [abs_lt] at h4
            linarith [h4.1, (hεt _ ht).trans (min_le_left _ _)]
          have ht' : 0 < w.re - o.re := sub_pos.2 hwre
          have hwq : w = ⟨o.re + (w.re - o.re), o.im⟩ :=
            Complex.ext (by simp) (by simp [hwim])
          have hw' : w ∈ Metric.ball (⟨o.re + (w.re - o.re), o.im⟩ : ℂ) (ε (w.re - o.re)) := by
            rw [← hwq]
            exact Metric.mem_ball_self (hε _ ht')
          have hχ'w : χ' w = ψ (w.re - o.re) w := if_pos ⟨hwim, hwre⟩
          rw [hχ'w]
          have e1 := (hψ _ ht').1 w hw' hwA
          have e2 := (hψ _ ht).1 w hw hwA
          have e3 : ∀ᶠ u in 𝓝 w, u ∈ Metric.ball (⟨o.re + (w.re - o.re), o.im⟩ : ℂ)
              (ε (w.re - o.re)) ∧ u ∈ Metric.ball (⟨o.re + (w₀.re - o.re), o.im⟩ : ℂ)
              (ε (w₀.re - o.re)) ∧ u ∉ A :=
            (Metric.isOpen_ball.eventually_mem hw').and
              ((Metric.isOpen_ball.eventually_mem hw).and (hA.isOpen_compl.eventually_mem hwA))
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e1.and (e2.and e3))
          have hu : w + ⟨0, r / 2⟩ ∈ Metric.ball w r :=
            mem_ball_of_abs_re_add_abs_im_lt (by
              rw [add_sub_cancel_left]
              simp only [abs_zero, abs_of_pos (half_pos hr)]
              linarith)
          obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := hball hu
          have huim : (w + ⟨0, r / 2⟩ : ℂ).im ≠ o.im := by
            rw [Complex.add_im, hwim]
            simp only
            linarith
          rw [← hu1, ← hu2, ← hextψ _ ht' _ hu3 hu5 huim, ← hextψ _ ht _ hu4 hu5 huim]
        · have hχ'w : χ' w = χ w := if_neg fun h => hwim h.1
          rw [hχ'w]
          exact hextψ _ ht w hw hwA hwim
    · refine ⟨U ∩ {w | w.im ≠ o.im}, ⟨hw₀U, him⟩, ?_⟩
      exact (hχ.mono fun w hw => h1 w hw.1 fun h => absurd h hw.2).congr
        (hU.inter (isOpen_ne_fun Complex.continuous_im continuous_const)) hA
        fun w hw _ => if_neg fun h => hw.2 h.1
  refine IsColouring.false_of_planarAt_halfLine hU hoU ho (χ := χ') ⟨fun z hz hzA => ?_,
    fun a ha haA => ?_⟩
  · obtain ⟨V, hzV, hV⟩ := hloc z hz
    exact hV.1 z hzV hzA
  · obtain ⟨V, haV, hV⟩ := hloc a ha
    exact hV.2 a haV haA

/-- The colouring of the slit plane jumps across the slit at each of its points. -/
theorem forall_slitJumps (hA : IsClosed A) (hχ : IsColouring A Ω χ) (hd : 0 < d)
    (h1 : ∀ w : ℂ, |w.im - o.im| < d → (w.im = o.im → w.re < o.re) → w ∈ Ω)
    (h3 : ∀ a ∈ A, |a.im - o.im| < d → a ≠ o →
      PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross)
    (ho : PlanarAt A o {z | z.im = 0 ∧ 0 ≤ z.re}) {t : ℝ} (ht : 0 < t) :
    SlitJumps A χ o d t := by
  have hcov : Ioi (0 : ℝ) ⊆ {t | SlitExtends A χ o d t} ∪ {t | SlitJumps A χ o d t} :=
    fun t ht => slitExtends_or_slitJumps hA hχ hd h1 h3 ht
  by_contra hnot
  have hE : SlitExtends A χ o d t := (hcov ht).resolve_right hnot
  by_cases hall : ∀ t' > 0, SlitExtends A χ o d t'
  · exact not_forall_slitExtends hA hχ hd h1 ho hall
  · obtain ⟨t', ht', hnE⟩ := not_forall₂.1 hall
    have hJ : SlitJumps A χ o d t' := (hcov ht').resolve_left hnE
    obtain ⟨s, -, hsE, hsJ⟩ := isPreconnected_Ioi (a := (0 : ℝ)) _ _ isOpen_setOf_slitExtends
      isOpen_setOf_slitJumps hcov ⟨t, ht, hE⟩ ⟨t', ht', hJ⟩
    exact not_slitExtends_and_slitJumps h3 hsE hsJ

end slit

/-! ### Counting flips along a line -/

/-- A function on an interval with values in `ZMod 2` that is locally constant away from a
finite set `F` of interior points and changes its value across each point of `F` differs at the
two ends of the interval by the number of points of `F`. -/
theorem eq_add_card_of_flips {h : ℝ → ZMod 2} (F : Finset ℝ) :
    ∀ a b : ℝ, a ≤ b → (∀ y ∈ F, a < y ∧ y < b) →
      (∀ y ∈ Icc a b, y ∉ F → ∀ᶠ y' in 𝓝 y, h y' = h y) →
      (∀ y ∈ F, ∃ ε > 0, ∃ c, (∀ y', y < y' → y' < y + ε → h y' = c) ∧
        ∀ y', y - ε < y' → y' < y → h y' = c + 1) →
      h b = h a + (F.card : ZMod 2) := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro a b hab _ hconst _
    rw [Finset.card_empty, Nat.cast_zero, add_zero]
    exact eq_of_forall_eventually_eq isPreconnected_Icc
      (fun y hy => hconst y hy (Finset.notMem_empty y)) (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  | insert m F hmax ih =>
    intro a b hab hF hconst hflip
    obtain ⟨ε, hε, c, hup, hlo⟩ := hflip m (Finset.mem_insert_self m F)
    have ham := (hF m (Finset.mem_insert_self m F)).1
    have hmb := (hF m (Finset.mem_insert_self m F)).2
    have hmF : m ∉ F := fun h => lt_irrefl m (hmax m h)
    obtain ⟨u, hau, hFu, hum⟩ : ∃ u, a ≤ u ∧ (∀ y ∈ F, y ≤ u) ∧ u < m :=
      ⟨(insert a F).max' (Finset.insert_nonempty a F),
        Finset.le_max' _ _ (Finset.mem_insert_self a F),
        fun y hy => Finset.le_max' _ _ (Finset.mem_insert_of_mem hy),
        (Finset.max'_lt_iff _ _).2 fun y hy => by
          rcases Finset.mem_insert.1 hy with rfl | hy
          exacts [ham, hmax y hy]⟩
    have hmax' : max u (m - ε) < m := max_lt hum (by linarith)
    have hb'1 : max u (m - ε) < (max u (m - ε) + m) / 2 := by linarith
    have hb'm : (max u (m - ε) + m) / 2 < m := by linarith
    have hub' : u < (max u (m - ε) + m) / 2 := (le_max_left _ _).trans_lt hb'1
    have hεb' : m - ε < (max u (m - ε) + m) / 2 := (le_max_right _ _).trans_lt hb'1
    have e1 : h ((max u (m - ε) + m) / 2) = h a + (F.card : ZMod 2) := by
      refine ih a _ (hau.trans hub'.le)
        (fun y hy => ⟨(hF y (Finset.mem_insert_of_mem hy)).1, (hFu y hy).trans_lt hub'⟩)
        (fun y hy hyF => hconst y ⟨hy.1, hy.2.trans (hb'm.le.trans hmb.le)⟩ fun hyin => ?_)
        fun y hy => hflip y (Finset.mem_insert_of_mem hy)
      rcases Finset.mem_insert.1 hyin with rfl | h'
      exacts [absurd hy.2 (not_le.2 hb'm), hyF h']
    have e2 : h ((max u (m - ε) + m) / 2) = c + 1 := hlo _ hεb' hb'm
    have e3 : h b = c := by
      have hc' : ∀ y ∈ Ioc m b, ∀ᶠ y' in 𝓝 y, h y' = h y := fun y hy =>
        hconst y ⟨ham.le.trans hy.1.le, hy.2⟩ fun hyin => by
          rcases Finset.mem_insert.1 hyin with rfl | h'
          exacts [lt_irrefl _ hy.1, absurd (hmax y h') (not_lt.2 hy.1.le)]
      have hy' : min b (m + ε / 2) ∈ Ioc m b := ⟨lt_min hmb (by linarith), min_le_left _ _⟩
      rw [eq_of_forall_eventually_eq isPreconnected_Ioc hc' (right_mem_Ioc.2 hmb) hy']
      exact hup _ hy'.1 (by linarith [min_le_right b (m + ε / 2)])
    rw [Finset.card_insert_of_notMem hmF, e3, Nat.cast_add, Nat.cast_one, ← add_assoc, ← e1, e2]
    have key : ∀ c : ZMod 2, c = c + 1 + 1 := by decide
    exact key c

/-! ### The number of ends of a planar graph -/

section ends

variable {A : Set ℂ}

/-- A compact subset of the plane that is a line or a cross near each of its points, except at
finitely many points with different heights where it is a closed half-line, has an even number
of these points. -/
theorem even_card_of_injOn_im (hA : IsCompact A) (O : Finset ℂ)
    (hO : ∀ o ∈ O, PlanarAt A o {z | z.im = 0 ∧ 0 ≤ z.re})
    (heven : ∀ a ∈ A, a ∉ O → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross)
    (hinj : Set.InjOn Complex.im (O : Set ℂ)) : Even O.card := by
  have hAc : IsClosed A := hA.isClosed
  have hOA : ∀ o ∈ O, o ∈ A := by
    intro o ho
    obtain ⟨e, hoe, he0, hAe⟩ := hO o ho
    rw [image_inter_source_eq_iff] at hAe
    exact (hAe o hoe).2 (by
      rw [he0]
      exact ⟨Complex.zero_im, le_of_eq Complex.zero_re.symm⟩)
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 < N ∧ ∀ a ∈ A, ‖a‖ < N := by
    obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
    refine ⟨|R| + 1, by positivity, fun a ha => ?_⟩
    have := hR ha
    rw [mem_closedBall_zero_iff] at this
    linarith [le_abs_self R]
  have hre : ∀ a ∈ A, |a.re| < N := fun a ha => (Complex.abs_re_le_norm a).trans_lt (hN a ha)
  have him : ∀ a ∈ A, |a.im| < N := fun a ha => (Complex.abs_im_le_norm a).trans_lt (hN a ha)
  -- the plane slit along the horizontal half-lines to the right of the points of `O`
  set Ω : Set ℂ := {z | ∀ o ∈ O, ¬ (z.im = o.im ∧ o.re ≤ z.re)} with hΩdef
  have hΩ : IsOpen Ω := by
    have h1 : Ω = ⋂ o ∈ O, {z : ℂ | z.im = o.im ∧ o.re ≤ z.re}ᶜ := by
      ext z
      simp only [hΩdef, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    rw [h1]
    exact isOpen_biInter_finset fun o _ =>
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)).isOpen_compl
  have hΩeven : ∀ a ∈ Ω, a ∈ A → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross :=
    fun a ha haA => heven a haA fun haO => ha a haO ⟨rfl, le_rfl⟩
  have hleft : ∀ z ∈ Ω, ∀ x ≤ z.re, (⟨x, z.im⟩ : ℂ) ∈ Ω :=
    fun z hz x hx o ho h => hz o ho ⟨h.1, h.2.trans hx⟩
  have hNΩ : ∀ z : ℂ, z.re < -N → z ∈ Ω := fun z hz o ho h => by
    have := (abs_lt.1 (hre o (hOA o ho))).1
    linarith [h.2]
  have hAN : ∀ a ∈ A, -N < a.re := fun a ha => (abs_lt.1 (hre a ha)).1
  obtain ⟨χ, hχ, hχ0⟩ := exists_isColouring_of_left hAc hΩ hΩeven hleft hNΩ hAN
  -- the colouring vanishes far above and far below
  have hfar : ∀ z : ℂ, N ≤ |z.im| → χ z = 0 := by
    intro z hz
    have hP : IsPreconnected {w : ℂ | w.im = z.im} := by
      have h1 : {w : ℂ | w.im = z.im} = {w | w.im ≤ z.im} ∩ {w | z.im ≤ w.im} := by
        ext w
        exact ⟨fun h => ⟨le_of_eq h, ge_of_eq h⟩, fun h => le_antisymm h.1 h.2⟩
      rw [h1]
      exact ((convex_halfSpace_im_le _).inter (convex_halfSpace_im_ge _)).isPreconnected
    have hPΩ : {w : ℂ | w.im = z.im} ⊆ Ω := fun w hw o ho h => by
      have h2 := him o (hOA o ho)
      rw [← h.1, show w.im = z.im from hw] at h2
      linarith
    have hPA : ∀ w ∈ {w : ℂ | w.im = z.im}, w ∉ A := fun w hw hwA => by
      have h2 := him w hwA
      rw [show w.im = z.im from hw] at h2
      linarith
    rw [hχ.eq_of_isPreconnected hP hPΩ hPA (x := z) (y := ⟨-N - 1, z.im⟩) rfl rfl]
    exact hχ0 _ (by change -N - 1 < -N; linarith)
  -- the heights of the points of `O` are separated
  have hsep : ∀ o ∈ O, ∃ d > 0, ∀ o' ∈ O, o' ≠ o → d ≤ |o'.im - o.im| := by
    intro o ho
    by_cases hne : (O.erase o).Nonempty
    · obtain ⟨o₁, ho₁, hmin⟩ := (O.erase o).exists_min_image (fun o' => |o'.im - o.im|) hne
      refine ⟨|o₁.im - o.im|, abs_pos.2 (sub_ne_zero.2 fun h => (Finset.mem_erase.1 ho₁).1
        (hinj (Finset.mem_coe.2 (Finset.mem_erase.1 ho₁).2) (Finset.mem_coe.2 ho) h)),
        fun o' ho' hne' => hmin o' (Finset.mem_erase.2 ⟨hne', ho'⟩)⟩
    · exact ⟨1, one_pos, fun o' ho' hne' => (hne ⟨o', Finset.mem_erase.2 ⟨hne', ho'⟩⟩).elim⟩
  -- the colouring jumps across each slit
  have hjump : ∀ o ∈ O, ∃ d > 0, ∀ t > 0, SlitJumps A χ o d t := by
    intro o ho
    obtain ⟨d, hd, hdsep⟩ := hsep o ho
    refine ⟨d, hd, fun t ht => forall_slitJumps hAc hχ hd ?_ ?_ (hO o ho) ht⟩
    · intro w hw hwo o' ho' h
      by_cases hoo : o' = o
      · subst hoo
        exact absurd (hwo h.1) (not_lt.2 h.2)
      · have h2 := hdsep o' ho' hoo
        rw [← h.1] at h2
        linarith
    · intro a haA had hao
      exact heven a haA fun haO => by
        have h2 := hdsep a haO hao
        linarith
  choose! d hd hJ using hjump
  -- the colouring along the vertical line `re z = N + 1`
  have hg : Continuous fun y : ℝ => (⟨N + 1, y⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hlineA : ∀ w : ℂ, N ≤ w.re → w ∉ A := fun w hw hwA => by
    have := (abs_lt.1 (hre w hwA)).2
    linarith
  have hkey := eq_add_card_of_flips (h := fun y => χ ⟨N + 1, y⟩) (O.image Complex.im) (-N) N
    (by linarith) ?_ ?_ ?_
  · have h1 : χ ⟨N + 1, N⟩ = 0 := hfar _ (by change N ≤ |N|; exact le_abs_self N)
    have h2 : χ ⟨N + 1, -N⟩ = 0 := hfar _ (by change N ≤ |-N|; rw [abs_neg]; exact le_abs_self N)
    simp only [h1, h2, zero_add] at hkey
    rw [Finset.card_image_of_injOn hinj] at hkey
    exact ZMod.natCast_eq_zero_iff_even.1 hkey.symm
  · intro y hy
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hy
    exact abs_lt.1 (him o (hOA o ho))
  · intro y _ hyF
    have hzΩ : (⟨N + 1, y⟩ : ℂ) ∈ Ω := fun o ho h =>
      hyF (Finset.mem_image.2 ⟨o, ho, h.1.symm⟩)
    exact hg.continuousAt.eventually
      (hχ.1 _ hzΩ (hlineA _ (by change N ≤ N + 1; linarith)))
  · intro y hy
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hy
    have ht : 0 < N + 1 - o.re := by
      have := (abs_lt.1 (hre o (hOA o ho))).2
      linarith
    obtain ⟨ε, hε, -, ψ, hψ, hup, hlo⟩ := hJ o ho _ ht
    have hq : (⟨o.re + (N + 1 - o.re), o.im⟩ : ℂ) = ⟨N + 1, o.im⟩ := by
      congr 1
      ring
    rw [hq] at hψ hup hlo
    set ε' := min ε 1 with hε'def
    have hε' : 0 < ε' := lt_min hε one_pos
    have hB : Metric.ball (⟨N + 1, o.im⟩ : ℂ) ε' ⊆ Metric.ball ⟨N + 1, o.im⟩ ε :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hBA : ∀ w ∈ Metric.ball (⟨N + 1, o.im⟩ : ℂ) ε', w ∉ A := by
      intro w hw
      refine hlineA w ?_
      have h1 : |(w - ⟨N + 1, o.im⟩).re| < ε' :=
        (Complex.abs_re_le_norm _).trans_lt (by rw [← Complex.dist_eq]; exact hw)
      rw [Complex.sub_re, abs_lt] at h1
      linarith [h1.1, min_le_right ε 1]
    have hmem : ∀ y' : ℝ, |y' - o.im| < ε' → (⟨N + 1, y'⟩ : ℂ) ∈ Metric.ball ⟨N + 1, o.im⟩ ε' :=
      fun y' hy' => mem_ball_of_abs_re_add_abs_im_lt (by
        simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add]
        exact hy')
    have hconst : ∀ w ∈ Metric.ball (⟨N + 1, o.im⟩ : ℂ) ε', ψ w = ψ ⟨N + 1, o.im⟩ := fun w hw =>
      hψ.eq_of_isPreconnected (convex_ball _ _).isPreconnected hB hBA hw
        (Metric.mem_ball_self hε')
    refine ⟨ε', hε', ψ ⟨N + 1, o.im⟩, fun y' h1 h2 => ?_, fun y' h1 h2 => ?_⟩
    · have hm := hmem y' (abs_lt.2 ⟨by linarith, by linarith⟩)
      change χ ⟨N + 1, y'⟩ = _
      rw [hup _ (hB hm) (hBA _ hm) h1, hconst _ hm]
    · have hm := hmem y' (abs_lt.2 ⟨by linarith, by linarith⟩)
      change χ ⟨N + 1, y'⟩ = _
      rw [hlo _ (hB hm) (hBA _ hm) h2, hconst _ hm]

/-- A compact subset of the plane that is a line or a cross near each of its points, except at
finitely many points where it is a closed half-line, has an even number of these points. -/
theorem even_card_of_planarAt_halfLine (hA : IsCompact A) (O : Finset ℂ)
    (hO : ∀ o ∈ O, PlanarAt A o {z | z.im = 0 ∧ 0 ≤ z.re})
    (heven : ∀ a ∈ A, a ∉ O → PlanarAt A a {z | z.im = 0} ∨ PlanarAt A a cross) :
    Even O.card := by
  classical
  -- multiplication by `1 + s * I` gives the points of `O` different heights
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    ((O ×ˢ O).image fun p : ℂ × ℂ => (p.2.im - p.1.im) / (p.1.re - p.2.re))
  have hu : (1 + s * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  set g : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (1 + s * Complex.I) hu with hg
  have hgim : ∀ z : ℂ, (g z).im = z.im + s * z.re := fun z => by
    simp [hg]
  have transport : ∀ (L : Set ℂ) (p : ℂ), PlanarAt A p L → PlanarAt (g '' A) (g p) L := by
    rintro L p ⟨e, hp, hp0, hK⟩
    rw [image_inter_source_eq_iff] at hK
    refine ⟨g.symm.toOpenPartialHomeomorph.trans e, by simpa using hp, by simpa using hp0, ?_⟩
    rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : g.symm x ∈ e.source := by simpa using hx
    have hmem : x ∈ g '' A ↔ g.symm x ∈ A :=
      ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, g.symm_apply_apply]; exact hy,
        fun hy => ⟨g.symm x, hy, g.apply_symm_apply x⟩⟩
    rw [hmem, hK _ hx']
    rfl
  have hinj : Set.InjOn Complex.im ((O.image g : Finset ℂ) : Set ℂ) := by
    intro x hx y hy hxy
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [hgim, hgim] at hxy
    by_contra hne
    have hoo : o ≠ o' := fun h => hne (by rw [h])
    by_cases hre : o.re = o'.re
    · exact hoo (Complex.ext hre (by rw [hre] at hxy; linarith))
    · refine hs (Finset.mem_image.2 ⟨(o, o'), Finset.mem_product.2 ⟨ho, ho'⟩, ?_⟩)
      rw [div_eq_iff (sub_ne_zero.2 hre)]
      linarith
  rw [← Finset.card_image_of_injective O g.injective]
  refine even_card_of_injOn_im (hA.image g.continuous) (O.image g) ?_ ?_ hinj
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
    exact transport _ o (hO o ho)
  · rintro x ⟨a, ha, rfl⟩ hx
    have haO : a ∉ O := fun h => hx (Finset.mem_image_of_mem g h)
    exact (heven a ha haO).imp (transport _ a) (transport _ a)

end ends

/-! ### Transverse diagrams meet in an even number of points -/

section transverse

/-- In a chart in which `K₂` is the imaginary axis, if the closure of `B` is, in a disc of the
chart, one of the two closed half-planes bounded by the real axis, then `K₂ ∩ closure B` is a
closed half-line near the centre of the chart. -/
theorem planarAt_halfLine_inter_closure {K₂ B : Set ℂ} {o : ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hoe : o ∈ e.source) (he0 : e o = 0) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hK₂ : ∀ x ∈ e.source, (x ∈ K₂ ↔ (e x).re = 0))
    (hcl : ∀ x ∈ e.source, e x ∈ Metric.ball (0 : ℂ) r → (x ∈ closure B ↔ 0 ≤ s * (e x).im)) :
    PlanarAt (K₂ ∩ closure B) o {z | z.im = 0 ∧ 0 ≤ z.re} := by
  have hs0 : (-(s : ℂ) * Complex.I) ≠ 0 := by
    rcases hs with rfl | rfl <;> simp
  obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hoe (V := Metric.ball (0 : ℂ) r)
    Metric.isOpen_ball (by rw [he0]; exact Metric.mem_ball_self hr)
    (Homeomorph.mulLeft₀ (-(s : ℂ) * Complex.I) hs0)
    (K := K₂ ∩ closure B) (A := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}) fun x hx hxV => by
      rw [mem_inter_iff, hK₂ x hx, hcl x hx hxV]
      change _ ↔ (-(s : ℂ) * Complex.I * e x).im = 0 ∧ 0 ≤ (-(s : ℂ) * Complex.I * e x).re
      have e1 : (-(s : ℂ) * Complex.I * e x).im = -s * (e x).re := by simp
      have e2 : (-(s : ℂ) * Complex.I * e x).re = s * (e x).im := by simp
      rw [e1, e2]
      rcases hs with rfl | rfl <;> simp
  refine ⟨e', h1, ?_, h3⟩
  rw [h2, he0]
  simp

/-- **Parity of intersections, with exceptional points.**  Let `K₁` and `K₂` be compact subsets
of the plane which meet transversally: near a common point they are the two axes in a chart.
Let `K₁` be a line or a cross near each of its points, and `K₂` near each of its points outside
a set `E`, each point of which lies in a preconnected set that does not meet `K₁` and contains
points of arbitrarily negative real part.  Then `K₁` and `K₂` have finitely many common points,
and their number is even. -/
theorem even_ncard_inter_of_forall_chart_off {K₁ K₂ E : Set ℂ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂)
    (h₁ : ∀ p ∈ K₁, PlanarAt K₁ p {z | z.im = 0} ∨ PlanarAt K₁ p cross)
    (hE : ∀ z ∈ E, ∃ P : Set ℂ, IsPreconnected P ∧ z ∈ P ∧ (∀ w ∈ P, w ∉ K₁) ∧
      ∀ N : ℝ, ∃ w ∈ P, w.re < -N)
    (h₂ : ∀ p ∈ K₂, p ∉ E → PlanarAt K₂ p {z | z.im = 0} ∨ PlanarAt K₂ p cross)
    (ht : ∀ p ∈ K₁ ∩ K₂, ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K₁ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (K₂ ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    (K₁ ∩ K₂).Finite ∧ Even (K₁ ∩ K₂).ncard := by
  classical
  -- the common points are isolated
  have hfin : (K₁ ∩ K₂).Finite := by
    have hiso : ∀ p ∈ K₁ ∩ K₂, ∃ V ∈ 𝓝 p, ∀ q ∈ K₁ ∩ K₂, q ∈ V → q = p := by
      intro p hp
      obtain ⟨e, hpe, he0, hK₁e, hK₂e⟩ := ht p hp
      rw [image_inter_source_eq_iff] at hK₁e hK₂e
      refine ⟨e.source, e.open_source.mem_nhds hpe, fun q hq hqe => e.injOn hqe hpe ?_⟩
      rw [he0]
      exact Complex.ext ((hK₂e q hqe).1 hq.2) ((hK₁e q hqe).1 hq.1)
    choose! V hV hVp using hiso
    obtain ⟨t, ht', hcov⟩ := (hK₁.inter_right hK₂.isClosed).elim_nhds_subcover V hV
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcov hq)
    rw [hVp x (ht' x hx) q hq hqx]
    exact hx
  refine ⟨hfin, ?_⟩
  -- a colouring of the complement of `K₁`
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ a ∈ K₁, -N < a.re := by
    obtain ⟨R, hR⟩ := hK₁.isBounded.subset_closedBall 0
    refine ⟨R + 1, fun a ha => ?_⟩
    have h1 := hR ha
    rw [mem_closedBall_zero_iff] at h1
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm a).trans h1)).1
    linarith
  obtain ⟨χ, hχ, hχ0⟩ := exists_isColouring_of_left hK₁.isClosed isOpen_univ (N := N)
    (fun a _ ha => h₁ a ha) (fun _ _ _ _ => mem_univ _) (fun _ _ => mem_univ _) hN
  -- the exceptional points are white
  have hEwhite : ∀ z ∈ E, χ z = 0 := by
    intro z hz
    obtain ⟨P, hP, hzP, hPK, hPleft⟩ := hE z hz
    obtain ⟨w, hwP, hw⟩ := hPleft N
    rw [hχ.eq_of_isPreconnected hP (subset_univ P) hPK hzP hwP, hχ0 w hw]
  set B : Set ℂ := {z | z ∉ K₁ ∧ χ z = 1} with hBdef
  have hopen : ∀ c : ZMod 2, IsOpen {z | z ∉ K₁ ∧ χ z = c} := by
    intro c
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds hz.1, hχ.1 z (mem_univ z) hz.1]
      with w hw hw'
    exact ⟨hw, hw'.trans hz.2⟩
  have hBW : ∀ z : ℂ, z ∉ K₁ → χ z = 0 → z ∉ closure B := by
    intro z hzK hz0 hzB
    obtain ⟨w, hwW, hwB⟩ := mem_closure_iff.1 hzB _ (hopen 0) ⟨hzK, hz0⟩
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    exact h01 (hwW.2.symm.trans hwB.2)
  have hclB : ∀ z ∈ closure B, z ∉ K₁ → z ∈ B := by
    intro z hz hzK
    have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases key (χ z) with h0 | h1
    · exact (hBW z hzK h0 hz).elim
    · exact ⟨hzK, h1⟩
  have hK₁cl : ∀ x ∈ K₁, x ∈ closure B := by
    intro x hx
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨w, hw, w', hw', hwK, hw'K, hne⟩ := hχ.2 x (mem_univ x) hx V hV
    have key : ∀ a b : ZMod 2, a ≠ b → a = 1 ∨ b = 1 := by decide
    rcases key _ _ hne with h1 | h1
    · exact ⟨w, hw, hwK, h1⟩
    · exact ⟨w', hw', hw'K, h1⟩
  -- the part of `K₂` in the closure of the black region ends at the common points
  have hA : IsCompact (K₂ ∩ closure B) := hK₂.inter_right isClosed_closure
  have hO : ∀ o ∈ hfin.toFinset, PlanarAt (K₂ ∩ closure B) o {z | z.im = 0 ∧ 0 ≤ z.re} := by
    intro o ho
    rw [Set.Finite.mem_toFinset] at ho
    obtain ⟨e, hoe, he0, hK₁e, hK₂e⟩ := ht o ho
    rw [image_inter_source_eq_iff] at hK₁e hK₂e
    obtain ⟨r, hr, hrt, -⟩ := exists_ball_subset_chart e hoe he0 isOpen_univ (mem_univ o)
    have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x ∈ e.source, e x ∈ Metric.ball (0 : ℂ) r →
        0 < s * (e x).im → χ x = χ (e.symm ⟨0, s * (r / 2)⟩) := by
      intro s hs x hx hxr hxs
      have hQ : IsPreconnected (Metric.ball (0 : ℂ) r ∩ {w | 0 < s * w.im}) := by
        rcases hs with rfl | rfl
        · simpa using ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
        · simpa using ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_lt 0)).isPreconnected
      have hq : (⟨0, s * (r / 2)⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {w | 0 < s * w.im} := by
        refine ⟨mk_mem_ball_zero ?_, ?_⟩
        · rcases hs with rfl | rfl <;> simp [abs_of_pos (half_pos hr)] <;> linarith
        · change 0 < s * (s * (r / 2))
          rcases hs with rfl | rfl <;> simp <;> linarith
      refine hχ.eq_of_chart e hK₁e hQ (fun w hw => hrt hw.1) (fun _ _ => mem_univ _)
        (fun w hw h0 => ?_) hx ⟨hxr, hxs⟩ (e.map_target (hrt hq.1))
        (by rw [e.right_inv (hrt hq.1)]; exact hq)
      have h1 : 0 < s * w.im := hw.2
      rw [show w.im = 0 from h0, mul_zero] at h1
      exact lt_irrefl _ h1
    have hne : χ (e.symm ⟨0, 1 * (r / 2)⟩) ≠ χ (e.symm ⟨0, -1 * (r / 2)⟩) := by
      intro heq
      have hV : e.source ∩ e ⁻¹' Metric.ball 0 r ∈ 𝓝 o :=
        (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          ⟨hoe, by rw [mem_preimage, he0]; exact Metric.mem_ball_self hr⟩
      obtain ⟨w, hw, w', hw', hwK, hw'K, hne⟩ := hχ.2 o (mem_univ o) ho.1 _ hV
      have key : ∀ x ∈ e.source ∩ e ⁻¹' Metric.ball 0 r, x ∉ K₁ →
          χ x = χ (e.symm ⟨0, 1 * (r / 2)⟩) := by
        intro x hx hxK
        rcases lt_or_gt_of_ne (fun h0 => hxK ((hK₁e x hx.1).2 h0) : (e x).im ≠ 0) with hlt | hgt
        · rw [heq]
          exact hside (-1) (Or.inr rfl) x hx.1 hx.2 (by linarith)
        · exact hside 1 (Or.inl rfl) x hx.1 hx.2 (by linarith)
      exact hne ((key w hw hwK).trans (key w' hw' hw'K).symm)
    have main : ∀ s : ℝ, (s = 1 ∨ s = -1) → χ (e.symm ⟨0, s * (r / 2)⟩) = 1 →
        χ (e.symm ⟨0, -s * (r / 2)⟩) = 0 →
        PlanarAt (K₂ ∩ closure B) o {z | z.im = 0 ∧ 0 ≤ z.re} := by
      intro s hs hblack hwhite
      have hs' : -s = 1 ∨ -s = -1 := by
        rcases hs with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg 1)
      refine planarAt_halfLine_inter_closure e hoe he0 hr hs (fun x hx => hK₂e x hx)
        fun x hx hxr => ?_
      rcases lt_trichotomy (s * (e x).im) 0 with hlt | heq | hgt
      · have hxK : x ∉ K₁ := fun h => by
          have h0 : (e x).im = 0 := (hK₁e x hx).1 h
          rw [h0, mul_zero] at hlt
          exact lt_irrefl _ hlt
        have hx0 : χ x = 0 := by
          rw [hside (-s) hs' x hx hxr (by linarith), hwhite]
        exact ⟨fun hcl => absurd hcl (hBW x hxK hx0), fun h => absurd h (not_le.2 hlt)⟩
      · have him : (e x).im = 0 := by
          rcases hs with rfl | rfl <;> simpa using heq
        exact ⟨fun _ => heq.ge, fun _ => hK₁cl x ((hK₁e x hx).2 him)⟩
      · have hxK : x ∉ K₁ := fun h => by
          have h0 : (e x).im = 0 := (hK₁e x hx).1 h
          rw [h0, mul_zero] at hgt
          exact lt_irrefl _ hgt
        exact ⟨fun _ => hgt.le, fun _ =>
          subset_closure ⟨hxK, by rw [hside s hs x hx hxr hgt, hblack]⟩⟩
    have key : ∀ a b : ZMod 2, a ≠ b → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by decide
    rcases key _ _ hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact main 1 (Or.inl rfl) ha hb
    · exact main (-1) (Or.inr rfl) hb (by rw [neg_neg]; exact ha)
  have heven : ∀ a ∈ K₂ ∩ closure B, a ∉ hfin.toFinset →
      PlanarAt (K₂ ∩ closure B) a {z | z.im = 0} ∨ PlanarAt (K₂ ∩ closure B) a cross := by
    intro a ha haO
    have haK₁ : a ∉ K₁ := fun h => haO (hfin.mem_toFinset.2 ⟨h, ha.1⟩)
    have haB : a ∈ B := hclB a ha.2 haK₁
    have hloc : ∀ L : Set ℂ, PlanarAt K₂ a L → PlanarAt (K₂ ∩ closure B) a L := by
      rintro L ⟨e, hae, he0, hKe⟩
      rw [image_inter_source_eq_iff] at hKe
      refine ⟨e.restrOpen B (hopen 1), ⟨hae, haB⟩, he0, ?_⟩
      rw [image_inter_source_eq_iff]
      rintro x ⟨hx, hxB⟩
      exact ⟨fun h => (hKe x hx).1 h.1, fun h => ⟨(hKe x hx).2 h, subset_closure hxB⟩⟩
    have haE : a ∉ E := fun hE' => hBW a haK₁ (hEwhite a hE') ha.2
    exact (h₂ a ha.1 haE).imp (hloc _) (hloc _)
  have hfinal := even_card_of_planarAt_halfLine hA hfin.toFinset hO heven
  rwa [Set.ncard_eq_toFinset_card _ hfin]

/-- **Parity of intersections.**  Let `K₁` and `K₂` be compact subsets of the plane, each of
which is a line or a cross near each of its points, and which meet transversally: near a common
point they are the two axes in a chart.  Then they have finitely many common points, and their
number is even. -/
theorem even_ncard_inter_of_forall_chart {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂)
    (h₁ : ∀ p ∈ K₁, PlanarAt K₁ p {z | z.im = 0} ∨ PlanarAt K₁ p cross)
    (h₂ : ∀ p ∈ K₂, PlanarAt K₂ p {z | z.im = 0} ∨ PlanarAt K₂ p cross)
    (ht : ∀ p ∈ K₁ ∩ K₂, ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K₁ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (K₂ ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    (K₁ ∩ K₂).Finite ∧ Even (K₁ ∩ K₂).ncard :=
  even_ncard_inter_of_forall_chart_off hK₁ hK₂ h₁ (E := ∅)
    (fun z hz => (notMem_empty z hz).elim) (fun p hp _ => h₂ p hp) ht

/-- Two transverse curve diagrams of the plane without marked points meet in an even number of
points. -/
theorem even_ncard_inter_of_transverse {K₁ K₂ : Set ℂ} (h₁ : IsCurveDiagram (∅ : Set ℂ) K₁)
    (h₂ : IsCurveDiagram (∅ : Set ℂ) K₂) (h : Transverse (∅ : Set ℂ) K₁ K₂) :
    (K₁ ∩ K₂).Finite ∧ Even (K₁ ∩ K₂).ncard :=
  even_ncard_inter_of_forall_chart h₁.isCompact h₂.isCompact
    (fun p hp => h₁.unmarked p hp (notMem_empty p)) (fun p hp => h₂.unmarked p hp (notMem_empty p))
    fun p hp => h.1 p hp (notMem_empty p)

end transverse

/-! ### The sphere -/

section sphere

open scoped OnePoint

/-- A chart of a space, seen through an open embedding `ψ` into the space: a chart of the domain
of `ψ` in which the preimage of each set has the shape of the set. -/
theorem exists_chart_preimage_of_isOpenEmbedding {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] {ψ : T → S} (hψ : IsOpenEmbedding ψ) (e : OpenPartialHomeomorph S ℂ)
    {p : T} (hp : ψ p ∈ e.source) :
    ∃ e' : OpenPartialHomeomorph T ℂ, p ∈ e'.source ∧ e' p = e (ψ p) ∧
      ∀ (K : Set S) (A : Set ℂ), e '' (K ∩ e.source) = A ∩ e.target →
        e' '' (ψ ⁻¹' K ∩ e'.source) = A ∩ e'.target := by
  have : Nonempty T := ⟨p⟩
  refine ⟨(hψ.toOpenPartialHomeomorph ψ).trans e, by simpa using hp, by simp, fun K A hKe => ?_⟩
  rw [image_inter_source_eq_iff] at hKe ⊢
  intro x hx
  have hx' : ψ x ∈ e.source := by simpa using hx
  simpa using hKe (ψ x) hx'

/-- The local shape of a set is inherited by its preimage under an open embedding. -/
theorem PlanarAt.preimage_of_isOpenEmbedding {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] {ψ : T → S} (hψ : IsOpenEmbedding ψ) {K : Set S} {p : T} {A : Set ℂ}
    (h : PlanarAt K (ψ p) A) : PlanarAt (ψ ⁻¹' K) p A := by
  obtain ⟨e, hpe, he0, hKe⟩ := h
  obtain ⟨e', hpe', he', hK⟩ := exists_chart_preimage_of_isOpenEmbedding hψ e hpe
  exact ⟨e', hpe', he'.trans he0, hK K A hKe⟩

/-- A point near which a set is a line or a cross is not an interior point of the set. -/
theorem PlanarAt.notMem_interior {S : Type*} [TopologicalSpace S] {K : Set S} {p : S}
    {A : Set ℂ} (h : PlanarAt K p A) (hA : A ⊆ cross) : p ∉ interior K := by
  intro hp
  obtain ⟨e, hpe, he0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' interior K) :=
    e.isOpen_inter_preimage_symm isOpen_interior
  have h0 : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' interior K := by
    rw [← he0]
    exact ⟨e.map_source hpe, by rwa [mem_preimage, e.left_inv hpe]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hz : ((ε / 2 : ℝ) : ℂ) * (1 + Complex.I) ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    have h2 : ‖(1 : ℂ) + Complex.I‖ ≤ 1 + 1 := by
      refine (norm_add_le _ _).trans ?_
      simp
    have h3 : ‖(1 : ℂ) + Complex.I‖ < 2 := by
      refine lt_of_le_of_ne (by linarith) fun h => ?_
      have h4 := congrArg (fun t : ℝ => t ^ 2) h
      simp only [Complex.sq_norm, Complex.normSq_apply] at h4
      norm_num at h4
    nlinarith
  obtain ⟨hzt, hzK⟩ := hball hz
  have hzA := (hKe _ (e.map_target hzt)).1 (interior_subset hzK)
  rw [e.right_inv hzt] at hzA
  have := hA hzA
  simp only [cross, mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
    Complex.one_re, Complex.I_re, Complex.ofReal_im, Complex.add_im, Complex.one_im,
    Complex.I_im, Complex.mul_im] at this
  rcases this with h | h <;> nlinarith

/-- The complement of a point of the sphere is a copy of the plane. -/
theorem exists_isOpenEmbedding_range_eq_compl (x₀ : OnePoint ℂ) :
    ∃ ψ : ℂ → OnePoint ℂ, IsOpenEmbedding ψ ∧ range ψ = {x₀}ᶜ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, φ ∞ = x₀ := by
    induction x₀ using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe z₀ =>
      exact ⟨sphereInv.trans (Homeomorph.addRight z₀).onePointCongr, by simp [sphereInv_infty]⟩
  refine ⟨fun z => φ z, φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩ h
    rw [mem_singleton_iff, ← hφ] at h
    exact OnePoint.coe_ne_infty z (φ.injective h)
  · intro hx
    have hne : φ.symm x ≠ ∞ := by
      intro h
      apply hx
      rw [mem_singleton_iff, ← hφ, ← h, φ.apply_symm_apply]
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨z, by simp only [hz, φ.apply_symm_apply]⟩

/-- Two transverse curve diagrams of the sphere without marked points meet in an even number of
points: the complement of a point off both diagrams is a copy of the plane. -/
theorem even_ncard_inter_of_transverse_sphere {K₁ K₂ : Set (OnePoint ℂ)}
    (h₁ : IsCurveDiagram (∅ : Set (OnePoint ℂ)) K₁)
    (h₂ : IsCurveDiagram (∅ : Set (OnePoint ℂ)) K₂)
    (h : Transverse (∅ : Set (OnePoint ℂ)) K₁ K₂) :
    (K₁ ∩ K₂).Finite ∧ Even (K₁ ∩ K₂).ncard := by
  -- a point off both diagrams
  have hint : ∀ K : Set (OnePoint ℂ), IsCurveDiagram (∅ : Set (OnePoint ℂ)) K →
      interior K = ∅ := fun K hK =>
    eq_empty_of_forall_notMem fun p hp =>
      (hK.unmarked p (interior_subset hp) (notMem_empty p)).elim
        (fun hl => hl.notMem_interior (fun z hz => Or.inr hz) hp)
        (fun hc => hc.notMem_interior subset_rfl hp)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ K₁ ∪ K₂ := by
    by_contra hall
    push Not at hall
    have hu := interior_union_isClosed_of_interior_empty h₁.isCompact.isClosed (hint K₂ h₂)
    rw [eq_univ_of_forall hall, interior_univ, hint K₁ h₁] at hu
    exact (univ_nonempty (α := OnePoint ℂ)).ne_empty hu
  obtain ⟨ψ, hψ, hrange⟩ := exists_isOpenEmbedding_range_eq_compl x₀
  have hsub : K₁ ∪ K₂ ⊆ range ψ := by
    rw [hrange]
    exact fun x hx hxx => hx₀ (hxx ▸ hx)
  -- the two diagrams in the plane
  have hinter : K₁ ∩ K₂ = ψ '' (ψ ⁻¹' K₁ ∩ ψ ⁻¹' K₂) := by
    rw [← preimage_inter, image_preimage_eq_of_subset]
    exact inter_subset_left.trans (subset_union_left.trans hsub)
  have key := even_ncard_inter_of_forall_chart
    ((hψ.isInducing.isCompact_preimage_iff (subset_union_left.trans hsub)).2 h₁.isCompact)
    ((hψ.isInducing.isCompact_preimage_iff (subset_union_right.trans hsub)).2 h₂.isCompact)
    (fun p hp => (h₁.unmarked _ hp (notMem_empty _)).imp
      (PlanarAt.preimage_of_isOpenEmbedding hψ) (PlanarAt.preimage_of_isOpenEmbedding hψ))
    (fun p hp => (h₂.unmarked _ hp (notMem_empty _)).imp
      (PlanarAt.preimage_of_isOpenEmbedding hψ) (PlanarAt.preimage_of_isOpenEmbedding hψ))
    (fun p hp => by
      obtain ⟨e, hpe, he0, hK₁e, hK₂e⟩ := h.1 _ hp (notMem_empty _)
      obtain ⟨e', hpe', he', hK⟩ := exists_chart_preimage_of_isOpenEmbedding hψ e hpe
      exact ⟨e', hpe', he'.trans he0, hK _ _ hK₁e, hK _ _ hK₂e⟩)
  rw [hinter]
  exact ⟨key.1.image _, by rw [Set.ncard_image_of_injective _ hψ.injective]; exact key.2⟩

end sphere

end MarkedSurface
