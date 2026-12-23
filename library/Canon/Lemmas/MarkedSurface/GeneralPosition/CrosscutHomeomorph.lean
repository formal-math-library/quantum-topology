/-
A crosscut of the square `|re z| + |im z| ≤ 1` from `-1` to `1` is the image of the horizontal
diagonal under a homeomorphism of the plane which is the identity off the open square.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Canon.Lemmas.MarkedSurface.SquareIsotopy
import Canon.Lemmas.MarkedSurface.GeneralPosition.PointPush

/-!
# Straightening a crosscut of the square

The boundary of the square `|re z| + |im z| ≤ 1` is a Jordan curve: its upper and lower halves
are arcs from `-1` to `1`, graphs over the horizontal diagonal.  Its inside is the open square,
so an arc from `-1` to `1` through the open square is a crosscut of it.  The Schoenflies theorem
with a crosscut maps the horizontal diagonal onto any other crosscut by a homeomorphism of the
closed square that fixes the boundary, and the Alexander trick on the square extends it by the
identity to a homeomorphism of the plane.

## Main results

* `MarkedSurface.isArc_graph`: the graph over `[-1, 1]` of a continuous function that vanishes at
  `-1` and `1` is an arc from `-1` to `1`.
* `MarkedSurface.isJordanCurve_diamondCurve`, `MarkedSurface.inside_diamondCurve`,
  `MarkedSurface.cell_diamondCurve`: the boundary of the square is a Jordan curve, its inside is
  the open square, its closed cell the closed square.
* `MarkedSurface.isCut_diamondCurve`: an arc from `-1` to `1` through the open square is a
  crosscut of the boundary of the square.
* `MarkedSurface.exists_homeomorph_crosscut`: the straightening homeomorphism.
-/

open Set Topology Complex

namespace MarkedSurface

/-- The graph over `[-1, 1]` of a continuous function that vanishes at `-1` and at `1` is an arc
from `-1` to `1`. -/
theorem isArc_graph {φ : ℝ → ℝ} (hφ : Continuous φ) (h₁ : φ (-1) = 0) (h₂ : φ 1 = 0) :
    Jordan.IsArc {z : ℂ | |z.re| ≤ 1 ∧ z.im = φ z.re} (-1) 1 := by
  have h := Jordan.IsArc.of_Icc (X := ℂ) (a := -1) (b := 1) (by norm_num)
    (γ := fun t : ℝ => (t : ℂ) + (φ t : ℂ) * I)
    (continuous_ofReal.add ((continuous_ofReal.comp hφ).mul continuous_const)).continuousOn
    (fun s _ t _ hst => by simpa using congrArg Complex.re hst)
  have himg : (fun t : ℝ => (t : ℂ) + (φ t : ℂ) * I) '' Icc (-1) 1 =
      {z : ℂ | |z.re| ≤ 1 ∧ z.im = φ z.re} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa using abs_le.2 ⟨ht.1, ht.2⟩
      · simp
    · rintro ⟨h1, h2⟩
      exact ⟨z.re, abs_le.1 h1, Complex.ext (by simp) (by simp [h2])⟩
  rw [himg] at h
  simpa [h₁, h₂] using h

/-- The boundary of the square `|re z| + |im z| ≤ 1` is the union of its upper and lower
halves. -/
theorem upperEdges_union_lowerEdges :
    {z : ℂ | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|} ∪ {z : ℂ | |z.re| ≤ 1 ∧ z.im = -(1 - |z.re|)} =
      {z : ℂ | |z.re| + |z.im| = 1} := by
  ext z
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h2, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - |z.re|)]
      ring
    · rw [h2, abs_of_nonpos (by linarith : -(1 - |z.re|) ≤ (0 : ℝ))]
      ring
  · intro h
    have h1 : |z.re| ≤ 1 := by linarith [abs_nonneg z.im]
    rcases le_total 0 z.im with h0 | h0
    · left
      rw [abs_of_nonneg h0] at h
      exact ⟨h1, by linarith⟩
    · right
      rw [abs_of_nonpos h0] at h
      exact ⟨h1, by linarith⟩

/-- The upper and lower halves of the boundary of the square meet in the corners `-1` and `1`
only. -/
theorem upperEdges_inter_lowerEdges :
    {z : ℂ | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|} ∩ {z : ℂ | |z.re| ≤ 1 ∧ z.im = -(1 - |z.re|)} =
      {-1, 1} := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, h2⟩, -, h3⟩
    have him : z.im = 0 := by linarith
    have habs : |z.re| = 1 := by linarith
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 habs with h | h
    · right
      exact Complex.ext (by simpa using h) (by simpa using him)
    · left
      exact Complex.ext (by simpa using h) (by simpa using him)
  · rintro (rfl | rfl) <;> simp

/-- The boundary of the square `|re z| + |im z| ≤ 1` is a Jordan curve. -/
theorem isJordanCurve_diamondCurve : Jordan.IsJordanCurve {z : ℂ | |z.re| + |z.im| = 1} := by
  rw [← upperEdges_union_lowerEdges]
  exact Jordan.IsArc.isJordanCurve_union
    (isArc_graph (φ := fun t => 1 - |t|) (by fun_prop) (by norm_num) (by norm_num))
    (isArc_graph (φ := fun t => -(1 - |t|)) (by fun_prop) (by norm_num) (by norm_num)).symm
    upperEdges_inter_lowerEdges

/-- The inside of the boundary of the square is the open square. -/
theorem inside_diamondCurve :
    Jordan.inside {z : ℂ | |z.re| + |z.im| = 1} = {z : ℂ | |z.re| + |z.im| < 1} := by
  have hcont : Continuous fun z : ℂ => |z.re| + |z.im| := by fun_prop
  have hopen : IsOpen {z : ℂ | |z.re| + |z.im| < 1} := isOpen_lt hcont continuous_const
  refine Jordan.IsJordanCurve.inside_eq_of_frontier_subset isJordanCurve_diamondCurve hopen
    ⟨⟨0, by simp⟩, ?_⟩ ?_ ?_ ?_
  · have h : {z : ℂ | |z.re| + |z.im| < 1} = diamondHomeomorph.symm '' Metric.ball 0 1 := by
      rw [Homeomorph.image_symm]
      ext z
      simp [norm_diamondHomeomorph]
    rw [h]
    exact (convex_ball (0 : ℝ × ℝ) 1).isPreconnected.image _
      diamondHomeomorph.symm.continuous.continuousOn
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (le_of_lt hz)
  · intro z hz
    have hcl : z ∈ {z : ℂ | |z.re| + |z.im| ≤ 1} :=
      closure_minimal (fun w hw => le_of_lt hw) (isClosed_le hcont continuous_const) hz.1
    have hint : z ∉ {z : ℂ | |z.re| + |z.im| < 1} := by
      rw [← hopen.interior_eq]
      exact hz.2
    exact le_antisymm hcl (not_lt.1 hint)
  · exact disjoint_left.2 fun z hz hz' => by
      simp only [mem_ofPred_eq] at hz hz'
      linarith

/-- The closed cell of the boundary of the square is the closed square. -/
theorem cell_diamondCurve : Jordan.cell {z : ℂ | |z.re| + |z.im| = 1} = diamond 1 := by
  rw [Jordan.cell, inside_diamondCurve]
  ext z
  simp only [mem_union, mem_ofPred_eq, diamond]
  exact ⟨fun h => h.elim le_of_lt le_of_eq, fun h => lt_or_eq_of_le h⟩

/-- An arc from `-1` to `1` through the open square is a crosscut of the boundary of the square
between its upper and lower halves. -/
theorem isCut_diamondCurve {L : Set ℂ} (hL : Jordan.IsArc L (-1) 1)
    (hin : L ⊆ {z | |z.re| + |z.im| < 1} ∪ {-1, 1}) :
    Jordan.IsCut {z : ℂ | |z.re| + |z.im| = 1} {z : ℂ | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|}
      {z : ℂ | |z.re| ≤ 1 ∧ z.im = -(1 - |z.re|)} L (-1) 1 where
  isJordanCurve := isJordanCurve_diamondCurve
  left := isArc_graph (φ := fun t => 1 - |t|) (by fun_prop) (by norm_num) (by norm_num)
  right := isArc_graph (φ := fun t => -(1 - |t|)) (by fun_prop) (by norm_num) (by norm_num)
  union_eq := upperEdges_union_lowerEdges
  inter_eq := upperEdges_inter_lowerEdges
  arc := hL
  subset := by
    rw [inside_diamondCurve]
    exact hin

/-- The horizontal diagonal of the square is an arc from `-1` to `1`. -/
theorem isArc_diagonal : Jordan.IsArc {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} (-1) 1 := by
  have h := isArc_graph (φ := fun _ => 0) continuous_const rfl rfl
  have hs : {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} =
      {z : ℂ | |z.re| ≤ 1 ∧ z.im = (fun _ : ℝ => (0 : ℝ)) z.re} := by
    ext z
    simp only [mem_ofPred_eq]
    exact and_comm
  rw [hs]
  exact h

/-- The horizontal diagonal of the square runs through the open square, except for its ends. -/
theorem diagonal_subset :
    {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} ⊆ {z : ℂ | |z.re| + |z.im| < 1} ∪ {-1, 1} := by
  rintro z ⟨him, hre⟩
  rcases lt_or_eq_of_le hre with h | h
  · left
    show |z.re| + |z.im| < 1
    rw [him, abs_zero, add_zero]
    exact h
  · right
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h with h | h
    · right
      exact Complex.ext (by simpa using h) (by simpa using him)
    · left
      exact Complex.ext (by simpa using h) (by simpa using him)

/-- **Straightening a crosscut of the square.**  An arc from `-1` to `1` through the open square
`|re z| + |im z| < 1` is the image of the horizontal diagonal under a homeomorphism of the plane
which is the identity off the open square. -/
theorem exists_homeomorph_crosscut {Γ : Set ℂ} (hΓ : Jordan.IsArc Γ (-1) 1)
    (hin : Γ ⊆ {z | |z.re| + |z.im| < 1} ∪ {-1, 1}) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ |z.re| + |z.im| → g z = z) ∧
      g '' {z | z.im = 0 ∧ |z.re| ≤ 1} = Γ := by
  have h := isCut_diamondCurve isArc_diagonal diagonal_subset
  have h' := isCut_diamondCurve hΓ hin
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHL⟩ := h.exists_homeomorph_cell h' (h₀ := id)
    continuousOn_id (injOn_id _) (image_id _) (image_id _) rfl rfl
  rw [cell_diamondCurve] at hHc hHinj hHimg
  have hfix : ∀ z : ℂ, |z.re| + |z.im| = 1 → H z = z := fun z hz => hHeq hz
  obtain ⟨G, G', hG, hG', hl, hr, hout, -, h1⟩ := exists_isotopy_diamond hHc hHinj hHimg hfix
  have hGc : Continuous (G 1) := hG.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨⟨G 1, G' 1, hl 1, hr 1⟩, hGc, hG' 1⟩, fun z hz => ?_, ?_⟩
  · show G 1 z = z
    rcases eq_or_lt_of_le hz with heq | hlt
    · rw [h1 z (le_of_eq heq.symm)]
      exact hfix z heq.symm
    · exact hout 1 z fun hmem => by
        have : |z.re| + |z.im| ≤ 1 := hmem
        linarith
  · rw [← hHL]
    refine image_congr fun z hz => ?_
    show G 1 z = H z
    refine h1 z ?_
    show |z.re| + |z.im| ≤ 1
    rw [hz.1, abs_zero, add_zero]
    exact hz.2

end MarkedSurface
