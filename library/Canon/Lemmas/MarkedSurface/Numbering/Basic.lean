/-
Numberings of the complement of a curve diagram with values in `ZMod 3`.
-/
import Mathlib.Data.ZMod.Basic
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.StarRigidity
import Canon.Lemmas.MarkedSurface.PlanarParity
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams

/-!
# Numberings of the complement of a curve diagram

A *numbering* of a subset `K` of a surface is a function `χ` with values in `ZMod 3` that
vanishes on `K`, is constant near each point off `K`, takes two values near each point where `K`
is a line, and takes all three values near each crossing of `K`; nothing is asked at marked
points.  On a simply connected surface these are the reductions modulo `3` of the Alexander
numberings of the orientations of `K`: the value changes by `1` across every strand, and at a
crossing both strands are crossed in a consistent direction.

The numberings of a diagram are counted, with weights read off at boundary points, by a ring
homomorphism out of the skein algebra of the closed disc at `q = 1` modulo `2` (file
`Numbering/Hom`).  This file has the definition and the local tools.

* `MarkedSurface.IsNumberingAt M K χ z`, `MarkedSurface.IsNumbering M K b χ`: the conditions at
  a point, and at all points together with the normalisation `χ b = 0`.
* `MarkedSurface.IsNumberingAt.congr`: the condition at a point depends on `K` and `χ` near the
  point only.
* `MarkedSurface.IsNumberingAt.of_chart`: a numbering of a model set in the plane pulls back
  along a chart.
* `MarkedSurface.IsNumberingAt.image`: numberings are carried along by homeomorphisms.
* `MarkedSurface.exists_cross_pattern`: near a crossing a numbering is constant on each of the
  four quadrants of a chart, neighbouring quadrants have different values, and all three values
  occur.
-/

open Topology Filter Set

namespace MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- The function `χ` satisfies at the point `z` the conditions of a *numbering* of the
complement of `K`: it vanishes at `z` if `z` lies on `K`; it is constant near `z` if `z` is off
`K`; and if `z` is a point of `K` that is not marked, then either `K` is a line in a chart at
`z` and `χ` is not constant off `K` near `z`, or `K` is a cross in a chart at `z` and `χ` takes
each of the three values off `K` in every neighbourhood of `z`. -/
def IsNumberingAt (M K : Set S) (χ : S → ZMod 3) (z : S) : Prop :=
  (z ∈ K → χ z = 0) ∧ (z ∉ K → ∀ᶠ w in 𝓝 z, χ w = χ z) ∧
    (z ∈ K → z ∉ M →
      (PlanarAt K z {u | u.im = 0} ∧ ¬ ∃ c, ∀ᶠ w in 𝓝 z, w ∉ K → χ w = c) ∨
        (PlanarAt K z cross ∧ ∀ v, ∃ᶠ w in 𝓝 z, w ∉ K ∧ χ w = v))

/-- The function `χ` is a *numbering* of the complement of `K` on the marked surface `(S, M)`,
normalised at the point `b`: it satisfies the conditions of a numbering at every point, and it
vanishes at `b`. -/
def IsNumbering (M K : Set S) (b : S) (χ : S → ZMod 3) : Prop :=
  χ b = 0 ∧ ∀ z, IsNumberingAt M K χ z

variable {M K K' U : Set S} {χ χ' : S → ZMod 3} {z : S}

/-- A point with a chart in which `K` contains the origin's preimage lies on `K`. -/
theorem PlanarAt.mem_of_zero_mem {A : Set ℂ} (h : PlanarAt K z A) (h0 : (0 : ℂ) ∈ A) : z ∈ K := by
  obtain ⟨e, hz, hz0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  rw [hKe z hz, hz0]
  exact h0

/-- At a point off `K` the conditions of a numbering say that the function is constant near the
point. -/
theorem isNumberingAt_of_notMem (hz : z ∉ K) (h : ∀ᶠ w in 𝓝 z, χ w = χ z) :
    IsNumberingAt M K χ z :=
  ⟨fun hzK => absurd hzK hz, fun _ => h, fun hzK => absurd hzK hz⟩

/-- At a point where `K` is a line in a chart, a function that vanishes at the point and takes
two different values off `K` in every neighbourhood of the point satisfies the conditions of a
numbering. -/
theorem isNumberingAt_of_line (h0 : χ z = 0) (hl : PlanarAt K z {u | u.im = 0}) {c c' : ZMod 3}
    (hne : c ≠ c') (hc : ∃ᶠ w in 𝓝 z, w ∉ K ∧ χ w = c) (hc' : ∃ᶠ w in 𝓝 z, w ∉ K ∧ χ w = c') :
    IsNumberingAt M K χ z := by
  refine ⟨fun _ => h0, fun hz => absurd (hl.mem_of_zero_mem rfl) hz, fun _ _ => Or.inl ⟨hl, ?_⟩⟩
  rintro ⟨a, ha⟩
  obtain ⟨w, ⟨hwK, hw⟩, hwa⟩ := (hc.and_eventually ha).exists
  obtain ⟨w', ⟨hw'K, hw'⟩, hw'a⟩ := (hc'.and_eventually ha).exists
  exact hne (by rw [← hw, ← hw', hwa hwK, hw'a hw'K])

/-- At a point where `K` is a cross in a chart, a function that vanishes at the point and takes
all three values off `K` in every neighbourhood of the point satisfies the conditions of a
numbering. -/
theorem isNumberingAt_of_cross (h0 : χ z = 0) (hx : PlanarAt K z cross)
    (h : ∀ v, ∃ᶠ w in 𝓝 z, w ∉ K ∧ χ w = v) : IsNumberingAt M K χ z :=
  ⟨fun _ => h0, fun hz => absurd (hx.mem_of_zero_mem (Or.inl rfl)) hz, fun _ _ => Or.inr ⟨hx, h⟩⟩

namespace IsNumberingAt

/-- A numbering is not constant off `K` near a point of `K` that is not marked. -/
theorem not_eventually_const (h : IsNumberingAt M K χ z) (hz : z ∈ K) (hzM : z ∉ M) :
    ¬ ∃ c, ∀ᶠ w in 𝓝 z, w ∉ K → χ w = c := by
  rcases h.2.2 hz hzM with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact h1
  · rintro ⟨c, hc⟩
    obtain ⟨w, ⟨hwK, hw⟩, hwc⟩ := ((h1 (c + 1)).and_eventually hc).exists
    rw [hwc hwK] at hw
    exact absurd hw (by simp)

/-- A numbering takes all three values near a crossing that is not marked. -/
theorem frequently_of_cross (h : IsNumberingAt M K χ z) (hzM : z ∉ M) (hx : PlanarAt K z cross)
    (v : ZMod 3) : ∃ᶠ w in 𝓝 z, w ∉ K ∧ χ w = v := by
  rcases h.2.2 (hx.mem_of_zero_mem (Or.inl rfl)) hzM with ⟨⟨e₁, h1, h2, h3⟩, -⟩ | ⟨-, h1⟩
  · obtain ⟨e₂, g1, g2, g3⟩ := hx
    exact (not_line_and_cross e₁ e₂ h1 h2 h3 g1 g2 g3).elim
  · exact h1 v

/-- The conditions of a numbering at a point depend only on the set and on the function near
the point. -/
theorem congr (h : IsNumberingAt M K χ z) (hU : IsOpen U) (hz : z ∈ U) (hK : K ∩ U = K' ∩ U)
    (hχ : ∀ w ∈ U, χ' w = χ w) : IsNumberingAt M K' χ' z := by
  have hmem : ∀ w ∈ U, (w ∈ K' ↔ w ∈ K) := fun w hw =>
    ⟨fun hw' => ((hK ▸ (⟨hw', hw⟩ : w ∈ K' ∩ U) : w ∈ K ∩ U)).1,
      fun hw' => ((hK ▸ (⟨hw', hw⟩ : w ∈ K ∩ U) : w ∈ K' ∩ U)).1⟩
  have hUz : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  refine ⟨fun hzK => ?_, fun hzK => ?_, fun hzK hzM => ?_⟩
  · rw [hχ z hz]
    exact h.1 ((hmem z hz).1 hzK)
  · filter_upwards [h.2.1 fun h' => hzK ((hmem z hz).2 h'), hUz] with w hw hwU
    rw [hχ w hwU, hχ z hz, hw]
  · rcases h.2.2 ((hmem z hz).1 hzK) hzM with ⟨hl, hn⟩ | ⟨hx, hv⟩
    · refine Or.inl ⟨hl.of_inter_eq hU hz hK, ?_⟩
      rintro ⟨c, hc⟩
      refine hn ⟨c, ?_⟩
      filter_upwards [hc, hUz] with w hw hwU hwK
      rw [← hχ w hwU]
      exact hw fun h' => hwK ((hmem w hwU).1 h')
    · refine Or.inr ⟨hx.of_inter_eq hU hz hK, fun v => ?_⟩
      refine ((hv v).and_eventually hUz).mono ?_
      rintro w ⟨⟨hwK, hw⟩, hwU⟩
      exact ⟨fun h' => hwK ((hmem w hwU).1 h'), by rw [hχ w hwU, hw]⟩

/-- Adding a constant off a closed set `K` to a numbering of its complement gives a numbering. -/
theorem add_const [DecidablePred (· ∈ K)] (h : IsNumberingAt M K χ z) (hK : IsClosed K)
    (c : ZMod 3) : IsNumberingAt M K (fun w => if w ∈ K then 0 else χ w + c) z := by
  refine ⟨fun hzK => if_pos hzK, fun hzK => ?_, fun hzK hzM => ?_⟩
  · filter_upwards [h.2.1 hzK, hK.isOpen_compl.mem_nhds hzK] with w hw hwK
    rw [if_neg hwK, if_neg hzK, hw]
  · rcases h.2.2 hzK hzM with ⟨hl, hn⟩ | ⟨hx, hv⟩
    · refine Or.inl ⟨hl, ?_⟩
      rintro ⟨a, ha⟩
      refine hn ⟨a - c, ?_⟩
      filter_upwards [ha] with w hw hwK
      have := hw hwK
      rw [if_neg hwK] at this
      rw [← this, add_sub_cancel_right]
    · refine Or.inr ⟨hx, fun v => ?_⟩
      refine (hv (v - c)).mono ?_
      rintro w ⟨hwK, hw⟩
      refine ⟨hwK, ?_⟩
      change (if w ∈ K then 0 else χ w + c) = v
      rw [if_neg hwK, hw, sub_add_cancel]

/-- A numbering of a model set `A` in the plane pulls back along a chart `e` in which `K` is
`A`, to a function that is the model function in the chart near the point. -/
theorem of_chart (e : OpenPartialHomeomorph S ℂ) (hz : z ∈ e.source) {A : Set ℂ}
    {F : ℂ → ZMod 3} (hK : ∀ w ∈ e.source, (w ∈ K ↔ e w ∈ A))
    (hχ : ∀ᶠ w in 𝓝 z, χ w = F (e w)) (hF : IsNumberingAt ∅ A F (e z)) :
    IsNumberingAt M K χ z := by
  have hs : ∀ᶠ w in 𝓝 z, w ∈ e.source := e.open_source.mem_nhds hz
  have hplanar : ∀ L : Set ℂ, PlanarAt A (e z) L → PlanarAt K z L := by
    rintro L ⟨e', h1, h2, h3⟩
    rw [image_inter_source_eq_iff] at h3
    refine ⟨e.trans e', ⟨hz, h1⟩, h2, ?_⟩
    rw [image_inter_source_eq_iff]
    rintro w ⟨hw, hw'⟩
    exact (hK w hw).trans (h3 (e w) hw')
  refine ⟨fun hzK => ?_, fun hzK => ?_, fun hzK _ => ?_⟩
  · rw [hχ.self_of_nhds]
    exact hF.1 ((hK z hz).1 hzK)
  · have h1 := hF.2.1 fun h' => hzK ((hK z hz).2 h')
    filter_upwards [(e.continuousAt hz).eventually h1, hχ] with w hw hw'
    rw [hw', hw, hχ.self_of_nhds]
  · rcases hF.2.2 ((hK z hz).1 hzK) (notMem_empty _) with ⟨hl, hn⟩ | ⟨hx, hv⟩
    · refine Or.inl ⟨hplanar _ hl, ?_⟩
      rintro ⟨c, hc⟩
      refine hn ⟨c, ?_⟩
      rw [e.eventually_nhds _ hz]
      filter_upwards [hc, hχ, hs] with w hw hw' hws hwA
      rw [← hw']
      exact hw fun h' => hwA ((hK w hws).1 h')
    · refine Or.inr ⟨hplanar _ hx, fun v => ?_⟩
      have hsymm : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
        have := e.continuousAt_symm (e.map_source hz)
        rwa [ContinuousAt, e.left_inv hz] at this
      have ht : ∀ᶠ u in 𝓝 (e z), u ∈ e.target := e.open_target.mem_nhds (e.map_source hz)
      refine hsymm.frequently (((hv v).and_eventually ((hsymm.eventually hχ).and ht)).mono ?_)
      rintro u ⟨⟨huA, hu⟩, hu', hut⟩
      refine ⟨fun h' => huA ?_, by rw [hu', e.right_inv hut, hu]⟩
      have := (hK _ (e.map_target hut)).1 h'
      rwa [e.right_inv hut] at this

/-- A homeomorphism carries a numbering of the complement of `K` to a numbering of the
complement of the image of `K`. -/
theorem image (g : S ≃ₜ T) (h : IsNumberingAt M K χ z) :
    IsNumberingAt (g '' M) (g '' K) (fun y => χ (g.symm y)) (g z) := by
  have hmem : ∀ (A : Set S) (w : S), g w ∈ g '' A ↔ w ∈ A := fun A w =>
    g.injective.mem_set_image
  have hgz : Tendsto g (𝓝 z) (𝓝 (g z)) := g.continuous.continuousAt
  have hgs : Tendsto g.symm (𝓝 (g z)) (𝓝 z) := by
    have := g.symm.continuous.continuousAt (x := g z)
    rwa [ContinuousAt, g.symm_apply_apply] at this
  refine ⟨fun hzK => ?_, fun hzK => ?_, fun hzK hzM => ?_⟩
  · change χ (g.symm (g z)) = 0
    rw [g.symm_apply_apply]
    exact h.1 ((hmem K z).1 hzK)
  · have h1 := h.2.1 fun h' => hzK ((hmem K z).2 h')
    filter_upwards [hgs.eventually h1] with y hy
    rw [hy, g.symm_apply_apply]
  · rcases h.2.2 ((hmem K z).1 hzK) (fun h' => hzM ((hmem M z).2 h')) with ⟨hl, hn⟩ | ⟨hx, hv⟩
    · refine Or.inl ⟨hl.image g, ?_⟩
      rintro ⟨c, hc⟩
      refine hn ⟨c, ?_⟩
      filter_upwards [hgz.eventually hc] with w hw hwK
      have := hw fun h' => hwK ((hmem K w).1 h')
      rwa [g.symm_apply_apply] at this
    · refine Or.inr ⟨hx.image g, fun v => ?_⟩
      refine hgz.frequently ((hv v).mono ?_)
      rintro w ⟨hwK, hw⟩
      refine ⟨fun h' => hwK ((hmem K w).1 h'), ?_⟩
      change χ (g.symm (g w)) = v
      rw [g.symm_apply_apply, hw]

end IsNumberingAt

/-- A numbering is constant on a preconnected set that does not meet `K`. -/
theorem eq_of_isNumberingAt {P : Set S} (hP : IsPreconnected P) (hPK : ∀ w ∈ P, w ∉ K)
    (h : ∀ w ∈ P, IsNumberingAt M K χ w) {x y : S} (hx : x ∈ P) (hy : y ∈ P) : χ x = χ y :=
  eq_of_forall_eventually_eq hP (fun w hw => (h w hw).2.1 (hPK w hw)) hx hy

end MarkedSurface
