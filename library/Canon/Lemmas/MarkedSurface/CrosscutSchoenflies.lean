/-
The Schoenflies theorem for a Jordan curve with a crosscut.
-/
import Canon.Lemmas.Jordan.SchoenfliesTheorem

/-!
# The Schoenflies theorem with a crosscut

A crosscut `L` of a Jordan curve `J` divides the closed Jordan domain of `J` into two closed
Jordan domains which meet in `L`.  Applying the Schoenflies theorem to each of them and gluing
along the crosscut extends a homeomorphism between two Jordan curves to a homeomorphism between
their closed Jordan domains that maps a given crosscut of the first onto a given crosscut of the
second.

* `Jordan.IsCut.exists_homeomorph_cell`: the extension.
* `Jordan.IsCut.exists_map_left`, `Jordan.IsCut.exists_glue`: the two steps, for use with other
  homeomorphisms of the two cells.
-/

open Set Topology Complex

namespace MarkedSurface

/-- An arc of a Jordan curve meets a crosscut between its end points in these end points only. -/
theorem _root_.Jordan.IsCut.left_inter_arc {J J₁ J₂ L : Set ℂ} {p q : ℂ}
    (h : Jordan.IsCut J J₁ J₂ L p q) : J₁ ∩ L = {p, q} := by
  ext z
  constructor
  · rintro ⟨hz₁, hzL⟩
    rcases h.subset hzL with hz | hz
    · exact absurd (h.left_subset hz₁) hz.1
    · exact hz
  · rintro (rfl | rfl)
    · exact ⟨h.left.left_mem, h.arc.left_mem⟩
    · exact ⟨h.left.right_mem, h.arc.right_mem⟩

/-- The two cells cut off by a crosscut meet exactly in the crosscut. -/
theorem _root_.Jordan.IsCut.cell_inter_cell {J J₁ J₂ L : Set ℂ} {p q : ℂ}
    (h : Jordan.IsCut J J₁ J₂ L p q) : Jordan.cell (J₁ ∪ L) ∩ Jordan.cell (J₂ ∪ L) = L := by
  refine Subset.antisymm ?_ fun z hz => ⟨Or.inr (Or.inr hz), Or.inr (Or.inr hz)⟩
  rintro z ⟨hz₁, hz₂⟩
  have h₁ : z ∈ J₁ ∪ L := by
    rcases hz₁ with hz | hz
    · exact absurd hz₂ (disjoint_left.1 h.disjoint_inside_cell hz)
    · exact hz
  have h₂ : z ∈ J₂ ∪ L := by
    rcases hz₂ with hz | hz
    · exact absurd hz₁ (disjoint_left.1 h.symm.disjoint_inside_cell hz)
    · exact hz
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · have hz : z ∈ ({p, q} : Set ℂ) := h.inter_eq ▸ (⟨h₁, h₂⟩ : z ∈ J₁ ∩ J₂)
      rcases hz with rfl | rfl
      · exact h.arc.left_mem
      · exact h.arc.right_mem
    · exact h₂
  · exact h₁

/-- The boundary of one cell of a crosscut: a map of the arc of the curve and a map of the
crosscut that agree at the two ends form a map of the boundary curve of the cell. -/
theorem _root_.Jordan.IsCut.exists_map_left {J J₁ J₂ L J' J₁' J₂' L' : Set ℂ}
    {p q p' q' : ℂ} (h : Jordan.IsCut J J₁ J₂ L p q) (h' : Jordan.IsCut J' J₁' J₂' L' p' q')
    {h₀ g : ℂ → ℂ} (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (h₁ : h₀ '' J₁ = J₁')
    (hp : h₀ p = p') (hq : h₀ q = q') (hg : ContinuousOn g L) (hginj : InjOn g L)
    (hgimg : g '' L = L') (hgp : g p = p') (hgq : g q = q') :
    ∃ k : ℂ → ℂ, ContinuousOn k (J₁ ∪ L) ∧ InjOn k (J₁ ∪ L) ∧ k '' (J₁ ∪ L) = J₁' ∪ L' ∧
      EqOn k h₀ J₁ ∧ EqOn k g L := by
  classical
  have hkL : EqOn (fun z => if z ∈ L then g z else h₀ z) g L := fun z hz => if_pos hz
  have hk₁ : EqOn (fun z => if z ∈ L then g z else h₀ z) h₀ J₁ := by
    intro z hz
    by_cases hzL : z ∈ L
    · have hz' : z ∈ ({p, q} : Set ℂ) := h.left_inter_arc ▸ (⟨hz, hzL⟩ : z ∈ J₁ ∩ L)
      simp only [if_pos hzL]
      rcases hz' with rfl | rfl
      · rw [hgp, hp]
      · rw [hgq, hq]
    · simp only [if_neg hzL]
  have hkc : ContinuousOn (fun z => if z ∈ L then g z else h₀ z) (J₁ ∪ L) :=
    ((hc.mono h.left_subset).congr hk₁).union_of_isClosed (hg.congr hkL) h.left.isClosed
      h.arc.isClosed
  have hend : ∀ z ∈ J₁, h₀ z ∈ L' → z = p ∨ z = q := by
    intro z hz hzL'
    have hz' : h₀ z ∈ ({p', q'} : Set ℂ) :=
      h'.left_inter_arc ▸ (⟨h₁ ▸ mem_image_of_mem h₀ hz, hzL'⟩ : h₀ z ∈ J₁' ∩ L')
    rcases hz' with hz' | hz'
    · exact Or.inl (hinj (h.left_subset hz) h.left_mem (hz'.trans hp.symm))
    · exact Or.inr (hinj (h.left_subset hz) h.right_mem (hz'.trans hq.symm))
  have hcross : ∀ x ∈ J₁, ∀ y ∈ L, h₀ x = g y → x = y := by
    intro x hx y hy hxy
    have hgy : g y ∈ L' := hgimg ▸ mem_image_of_mem g hy
    rcases hend x hx (hxy ▸ hgy) with rfl | rfl
    · exact (hginj hy h.arc.left_mem (by rw [← hxy, hp, hgp])).symm
    · exact (hginj hy h.arc.right_mem (by rw [← hxy, hq, hgq])).symm
  refine ⟨fun z => if z ∈ L then g z else h₀ z, hkc, ?_, ?_, hk₁, hkL⟩
  · rintro x (hx | hx) y (hy | hy) hxy
    · rw [hk₁ hx, hk₁ hy] at hxy
      exact hinj (h.left_subset hx) (h.left_subset hy) hxy
    · rw [hk₁ hx, hkL hy] at hxy
      exact hcross x hx y hy hxy
    · rw [hkL hx, hk₁ hy] at hxy
      exact (hcross y hy x hx hxy.symm).symm
    · rw [hkL hx, hkL hy] at hxy
      exact hginj hx hy hxy
  · rw [image_union, hk₁.image_eq, hkL.image_eq, h₁, hgimg]

/-- One cell of a crosscut: maps of the arc and of the crosscut that agree at the ends extend. -/
theorem _root_.Jordan.IsCut.exists_homeomorph_cell_left {J J₁ J₂ L J' J₁' J₂' L' : Set ℂ}
    {p q p' q' : ℂ} (h : Jordan.IsCut J J₁ J₂ L p q) (h' : Jordan.IsCut J' J₁' J₂' L' p' q')
    {h₀ g : ℂ → ℂ} (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (h₁ : h₀ '' J₁ = J₁')
    (hp : h₀ p = p') (hq : h₀ q = q') (hg : ContinuousOn g L) (hginj : InjOn g L)
    (hgimg : g '' L = L') (hgp : g p = p') (hgq : g q = q') :
    ∃ H : ℂ → ℂ, ContinuousOn H (Jordan.cell (J₁ ∪ L)) ∧ InjOn H (Jordan.cell (J₁ ∪ L)) ∧
      H '' Jordan.cell (J₁ ∪ L) = Jordan.cell (J₁' ∪ L') ∧ EqOn H h₀ J₁ ∧ EqOn H g L := by
  obtain ⟨k, hkc, hkinj, hkimg, hk₁, hkL⟩ :=
    h.exists_map_left h' hc hinj h₁ hp hq hg hginj hgimg hgp hgq
  obtain ⟨H, hHc, hHinj, hHimg, hHeq⟩ := Jordan.exists_homeomorph_cell h.isJordanCurve_left
    h'.isJordanCurve_left hkc hkinj hkimg
  exact ⟨H, hHc, hHinj, hHimg, fun z hz => (hHeq (Or.inl hz)).trans (hk₁ hz),
    fun z hz => (hHeq (Or.inr hz)).trans (hkL hz)⟩

/-- Gluing along a crosscut: homeomorphisms of the two cells of a crosscut onto the two cells of
a second crosscut, which agree on the first crosscut and map it onto the second, form a
homeomorphism between the closed Jordan domains. -/
theorem _root_.Jordan.IsCut.exists_glue {J J₁ J₂ L J' J₁' J₂' L' : Set ℂ} {p q p' q' : ℂ}
    (h : Jordan.IsCut J J₁ J₂ L p q) (h' : Jordan.IsCut J' J₁' J₂' L' p' q') {H₁ H₂ : ℂ → ℂ}
    (hH₁c : ContinuousOn H₁ (Jordan.cell (J₁ ∪ L))) (hH₁inj : InjOn H₁ (Jordan.cell (J₁ ∪ L)))
    (hH₁img : H₁ '' Jordan.cell (J₁ ∪ L) = Jordan.cell (J₁' ∪ L'))
    (hH₂c : ContinuousOn H₂ (Jordan.cell (J₂ ∪ L))) (hH₂inj : InjOn H₂ (Jordan.cell (J₂ ∪ L)))
    (hH₂img : H₂ '' Jordan.cell (J₂ ∪ L) = Jordan.cell (J₂' ∪ L'))
    (hL : EqOn H₁ H₂ L) (hLimg : H₁ '' L = L') :
    ∃ H : ℂ → ℂ, ContinuousOn H (Jordan.cell J) ∧ InjOn H (Jordan.cell J) ∧
      H '' Jordan.cell J = Jordan.cell J' ∧ EqOn H H₁ (Jordan.cell (J₁ ∪ L)) ∧
      EqOn H H₂ (Jordan.cell (J₂ ∪ L)) := by
  classical
  have hE₁ : EqOn (fun z => if z ∈ Jordan.cell (J₁ ∪ L) then H₁ z else H₂ z) H₁
      (Jordan.cell (J₁ ∪ L)) := fun z hz => if_pos hz
  have hE₂ : EqOn (fun z => if z ∈ Jordan.cell (J₁ ∪ L) then H₁ z else H₂ z) H₂
      (Jordan.cell (J₂ ∪ L)) := by
    intro z hz
    by_cases hz₁ : z ∈ Jordan.cell (J₁ ∪ L)
    · have hzL : z ∈ L := h.cell_inter_cell ▸
        (⟨hz₁, hz⟩ : z ∈ Jordan.cell (J₁ ∪ L) ∩ Jordan.cell (J₂ ∪ L))
      simp only [if_pos hz₁]
      exact hL hzL
    · simp only [if_neg hz₁]
  have hmem₁ : ∀ z ∈ Jordan.cell (J₁ ∪ L), H₁ z ∈ Jordan.cell (J₁' ∪ L') := fun z hz =>
    hH₁img ▸ mem_image_of_mem H₁ hz
  have hmem₂ : ∀ z ∈ Jordan.cell (J₂ ∪ L), H₂ z ∈ Jordan.cell (J₂' ∪ L') := fun z hz =>
    hH₂img ▸ mem_image_of_mem H₂ hz
  have hcross : ∀ x ∈ Jordan.cell (J₁ ∪ L), ∀ y ∈ Jordan.cell (J₂ ∪ L), H₁ x = H₂ y → x = y := by
    intro x hx y hy hxy
    have hv : H₁ x ∈ L' := h'.cell_inter_cell ▸
      (⟨hmem₁ x hx, hxy ▸ hmem₂ y hy⟩ : H₁ x ∈ Jordan.cell (J₁' ∪ L') ∩ Jordan.cell (J₂' ∪ L'))
    rw [← hLimg] at hv
    obtain ⟨z, hz, hzv⟩ := hv
    have hx' : x = z := hH₁inj hx (Or.inr (Or.inr hz)) hzv.symm
    have hy' : y = z := hH₂inj hy (Or.inr (Or.inr hz)) (by rw [← hL hz, hzv, hxy])
    rw [hx', hy']
  refine ⟨fun z => if z ∈ Jordan.cell (J₁ ∪ L) then H₁ z else H₂ z, ?_, ?_, ?_, hE₁, hE₂⟩
  · rw [← h.cell_union]
    exact (hH₁c.congr hE₁).union_of_isClosed (hH₂c.congr hE₂)
      h.isJordanCurve_left.isCompact_cell.isClosed h.isJordanCurve_right.isCompact_cell.isClosed
  · rw [← h.cell_union]
    rintro x (hx | hx) y (hy | hy) hxy
    · rw [hE₁ hx, hE₁ hy] at hxy
      exact hH₁inj hx hy hxy
    · rw [hE₁ hx, hE₂ hy] at hxy
      exact hcross x hx y hy hxy
    · rw [hE₂ hx, hE₁ hy] at hxy
      exact (hcross y hy x hx hxy.symm).symm
    · rw [hE₂ hx, hE₂ hy] at hxy
      exact hH₂inj hx hy hxy
  · rw [← h.cell_union, image_union, hE₁.image_eq, hE₂.image_eq, hH₁img, hH₂img, h'.cell_union]

/-- **The Schoenflies theorem with a crosscut.**  Let `L` be a crosscut of the Jordan curve
`J = J₁ ∪ J₂` and `L'` a crosscut of the Jordan curve `J' = J₁' ∪ J₂'`.  A homeomorphism `h₀`
from `J` onto `J'` that maps `J₁` onto `J₁'` and `J₂` onto `J₂'` extends to a homeomorphism `H`
between the closed Jordan domains which maps `L` onto `L'`. -/
theorem _root_.Jordan.IsCut.exists_homeomorph_cell {J J₁ J₂ L J' J₁' J₂' L' : Set ℂ}
    {p q p' q' : ℂ} (h : Jordan.IsCut J J₁ J₂ L p q) (h' : Jordan.IsCut J' J₁' J₂' L' p' q')
    {h₀ : ℂ → ℂ} (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (h₁ : h₀ '' J₁ = J₁')
    (h₂ : h₀ '' J₂ = J₂') (hp : h₀ p = p') (hq : h₀ q = q') :
    ∃ H : ℂ → ℂ, ContinuousOn H (Jordan.cell J) ∧ InjOn H (Jordan.cell J) ∧
      H '' Jordan.cell J = Jordan.cell J' ∧ EqOn H h₀ J ∧ H '' L = L' := by
  obtain ⟨g, hg, hginj, hgimg, hgp, hgq⟩ := h.arc.exists_map h'.arc
  obtain ⟨H₁, hH₁c, hH₁inj, hH₁img, hH₁eq, hH₁g⟩ :=
    h.exists_homeomorph_cell_left h' hc hinj h₁ hp hq hg hginj hgimg hgp hgq
  obtain ⟨H₂, hH₂c, hH₂inj, hH₂img, hH₂eq, hH₂g⟩ :=
    h.symm.exists_homeomorph_cell_left h'.symm hc hinj h₂ hp hq hg hginj hgimg hgp hgq
  have hL : EqOn H₁ H₂ L := fun z hz => (hH₁g hz).trans (hH₂g hz).symm
  have hLimg : H₁ '' L = L' := by rw [hH₁g.image_eq, hgimg]
  obtain ⟨H, hHc, hHinj, hHimg, hE₁, hE₂⟩ :=
    h.exists_glue h' hH₁c hH₁inj hH₁img hH₂c hH₂inj hH₂img hL hLimg
  refine ⟨H, hHc, hHinj, hHimg, fun z hz => ?_, ?_⟩
  · rw [← h.union_eq] at hz
    rcases hz with hz | hz
    · exact (hE₁ (Or.inr (Or.inl hz))).trans (hH₁eq hz)
    · exact (hE₂ (Or.inr (Or.inl hz))).trans (hH₂eq hz)
  · rw [← hLimg]
    exact image_congr fun z hz => hE₁ (Or.inr (Or.inr hz))

end MarkedSurface
