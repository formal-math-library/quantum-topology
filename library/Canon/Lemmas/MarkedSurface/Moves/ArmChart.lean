/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.Moves.LineChart
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.MarkedSurface.Parallel.EndChart

/-!
# Line charts along the arms of a simple diagram

Every point `v` of a simple diagram `L` has a neighbourhood in which every connected part of the
diagram, not through `v` if `v` is marked, lies in the domain of one line chart.

At an unmarked point the diagram is the real axis in a planar chart, and the chart restricted
to the complement of the marked points is a line chart.  At a marked point the diagram is a
star of rays in a planar or half-planar chart; a connected part of the diagram off the centre
lies on one open ray, and the chart restricted to a half plane round this ray, without the
other rays, and rotated so that the ray becomes the positive real axis, is a line chart.

## Main statements

* `MarkedSurface.isLineChart_restrOpen`: a planar chart in which the set is the real axis is a
  line chart on every open set on which it has no marked point.
* `MarkedSurface.exists_isLineChart_of_star`: a connected part of the set off the centre of a
  star chart lies in the domain of a line chart.
* `MarkedSurface.IsSimpleDiagram.exists_nhds_forall_isLineChart`: the neighbourhoods.
-/

open scoped Topology

open Set

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M L : Set S}

/-- A planar chart in which `L` is the real axis, restricted to an open set in which its domain
has no marked point, is a line chart. -/
theorem isLineChart_restrOpen {e : OpenPartialHomeomorph S ℂ}
    (he : e '' (L ∩ e.source) = {z : ℂ | z.im = 0} ∩ e.target) {W : Set S} (hW : IsOpen W)
    (hWM : e.source ∩ W ∩ M = ∅) : IsLineChart M L (e.restrOpen W hW) := by
  refine ⟨by rw [OpenPartialHomeomorph.restrOpen_source]; exact hWM,
    (image_inter_source_eq_iff _).2 fun x hx => ?_⟩
  rw [OpenPartialHomeomorph.restrOpen_source] at hx
  exact (image_inter_source_eq_iff e).1 he x hx.1

/-- **The line chart of a ray of a star chart.**  Let `L` be a star of rays in unit directions
in the planar chart `e`, and let `W` be an open set such that the only marked points of the
domain of `e` in `W` go to the origin.  Then every connected part of `L` in the domain of `e`
and in `W` which avoids the origin of the chart lies in the domain of a line chart: it lies on
one open ray, and the chart is `e` on the part of `W` over an open half plane round this ray
without the other rays, followed by the rotation which carries the ray to the positive real
axis. -/
theorem exists_isLineChart_of_star {e : OpenPartialHomeomorph S ℂ} {dirs : Finset ℂ}
    (hdirs : ∀ u ∈ dirs, ‖u‖ = 1) (he : ∀ x ∈ e.source, (x ∈ L ↔ e x ∈ star dirs))
    {W : Set S} (hW : IsOpen W) (hWM : ∀ x ∈ e.source ∩ W ∩ M, e x = 0) {C : Set S}
    (hCL : C ⊆ L) (hCe : C ⊆ e.source ∩ W) (hC0 : ∀ x ∈ C, e x ≠ 0) (hC : IsPreconnected C) :
    ∃ ψ : OpenPartialHomeomorph S ℂ, IsLineChart M L ψ ∧ C ⊆ ψ.source := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨e.restrOpen ∅ isOpen_empty, ⟨?_, (image_inter_source_eq_iff _).2 fun x hx => ?_⟩,
      empty_subset _⟩
    · rw [OpenPartialHomeomorph.restrOpen_source, inter_empty, empty_inter]
    · rw [OpenPartialHomeomorph.restrOpen_source, inter_empty] at hx
      exact absurd hx (notMem_empty x)
  have hdirs0 : ∀ u ∈ dirs, u ≠ 0 := fun u hu h => by
    have := hdirs u hu
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hrot : ∀ (w : ℂ), w ≠ 0 → ∀ s : ℝ, w⁻¹ * ((s : ℂ) * w) = (s : ℂ) := fun w hw s => by
    rw [mul_comm (s : ℂ) w, inv_mul_cancel_left₀ hw]
  -- the open half plane round the ray of `w`, without the other rays
  set V : ℂ → Set ℂ := fun w => {z : ℂ | 0 < (w⁻¹ * z).re} \ star (dirs.erase w) with hV
  have hVo : ∀ w, IsOpen (V w) := fun w =>
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_const.mul continuous_id))).sdiff
      (isClosed_star_of_ne_zero fun v hv => hdirs0 v (Finset.mem_of_mem_erase hv))
  have hrayV : ∀ w ∈ dirs, ∀ s : ℝ, 0 < s → (s : ℂ) * w ∈ V w := fun w hw s hs =>
    ⟨by
      change 0 < (w⁻¹ * ((s : ℂ) * w)).re
      rw [hrot w (hdirs0 w hw), Complex.ofReal_re]
      exact hs, notMem_star_erase hdirs hw hs⟩
  have hVstar : ∀ w ∈ dirs, ∀ z ∈ V w, z ∈ star dirs → ∃ s : ℝ, 0 < s ∧ z = (s : ℂ) * w := by
    rintro w hw z ⟨hz1, hz2⟩ ⟨u, hu, s, hs, rfl⟩
    have huw : u = w := by
      by_contra huw
      exact hz2 ⟨u, Finset.mem_erase.2 ⟨huw, hu⟩, s, hs, rfl⟩
    subst huw
    have hz1' : 0 < (u⁻¹ * ((s : ℂ) * u)).re := hz1
    rw [hrot u (hdirs0 u hu), Complex.ofReal_re] at hz1'
    exact ⟨s, hz1', rfl⟩
  -- the points of `C` are on the open rays
  have hCray : ∀ x ∈ C, ∃ w ∈ dirs, ∃ s : ℝ, 0 < s ∧ e x = (s : ℂ) * w := by
    intro x hx
    obtain ⟨w, hw, s, hs, hsw⟩ := (he x (hCe hx).1).1 (hCL hx)
    refine ⟨w, hw, s, lt_of_le_of_ne hs fun h => hC0 x hx ?_, hsw⟩
    rw [hsw, ← h, Complex.ofReal_zero, zero_mul]
  obtain ⟨u, hu, t₀, ht₀, hxu⟩ := hCray x₀ hx₀
  have hu0 : u ≠ 0 := hdirs0 u hu
  -- the image of `C` lies on the ray of `u`
  have hA : IsPreconnected (e '' C) :=
    hC.image e (e.continuousOn.mono fun x hx => (hCe hx).1)
  have hAV : e '' C ⊆ V u := by
    set V' : Set ℂ := ⋃ w ∈ dirs.erase u, V w with hV'
    have hV'o : IsOpen V' := isOpen_biUnion fun w _ => hVo w
    have hsub : e '' C ⊆ V u ∪ V' := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, s, hs, hsw⟩ := hCray x hx
      by_cases hwu : w = u
      · exact Or.inl (hsw ▸ hwu ▸ hrayV w hw s hs)
      · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨hwu, hw⟩) (hsw ▸ hrayV w hw s hs))
    have hne : ¬ (e '' C ∩ V').Nonempty := by
      intro hne
      obtain ⟨z, ⟨x, hx, rfl⟩, hzu, hzV'⟩ :=
        hA (V u) V' (hVo u) hV'o hsub ⟨e x₀, mem_image_of_mem e hx₀, hxu ▸ hrayV u hu t₀ ht₀⟩ hne
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hzV'
      obtain ⟨s, hs, hsu⟩ := hVstar u hu _ hzu ((he x (hCe hx).1).1 (hCL hx))
      refine hzw.2 ⟨u, Finset.mem_erase.2 ⟨fun h => (Finset.ne_of_mem_erase hw) h.symm, hu⟩,
        s, hs.le, hsu⟩
    intro z hz
    rcases hsub hz with h | h
    · exact h
    · exact absurd ⟨z, hz, h⟩ hne
  -- the chart
  let φ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu0)
  let ψ : OpenPartialHomeomorph S ℂ :=
    ((e.restrOpen W hW).trans (OpenPartialHomeomorph.ofSet (V u) (hVo u))).transHomeomorph φ
  have hsrc : ∀ q, q ∈ ψ.source ↔ (q ∈ e.source ∧ q ∈ W) ∧ e q ∈ V u := fun q => Iff.rfl
  have happ : ∀ q, ψ q = u⁻¹ * e q := fun q => rfl
  refine ⟨ψ, ⟨?_, (image_inter_source_eq_iff ψ).2 fun q hq => ?_⟩, fun x hx =>
    (hsrc x).2 ⟨hCe hx, hAV (mem_image_of_mem e hx)⟩⟩
  · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨hqs, hqV⟩ := (hsrc q).1 hq.1
    have h0 : 0 < (u⁻¹ * e q).re := hqV.1
    rw [hWM q ⟨hqs, hq.2⟩, mul_zero, Complex.zero_re] at h0
    exact lt_irrefl _ h0
  · obtain ⟨hqs, hqV⟩ := (hsrc q).1 hq
    rw [he q hqs.1]
    constructor
    · intro h
      obtain ⟨s, -, hsu⟩ := hVstar u hu _ hqV h
      change (ψ q).im = 0
      rw [happ, hsu, hrot u hu0, Complex.ofReal_im]
    · intro h
      have him : (u⁻¹ * e q).im = 0 := h
      refine ⟨u, hu, (u⁻¹ * e q).re, le_of_lt hqV.1, ?_⟩
      have h1 : (((u⁻¹ * e q).re : ℝ) : ℂ) = u⁻¹ * e q := Complex.ext (by simp) (by simp [him])
      rw [h1, mul_comm, mul_inv_cancel_left₀ hu0]

/-- **Line charts along the arms.**  Every point `v` of a simple diagram has a neighbourhood `U`
such that every connected part of the diagram in `U`, which does not contain `v` if `v` is
marked, lies in the domain of one line chart. -/
theorem IsSimpleDiagram.exists_nhds_forall_isLineChart [T2Space S] (hM : M.Finite)
    (hL : IsSimpleDiagram M L) {v : S} (hv : v ∈ L) :
    ∃ U ∈ 𝓝 v, ∀ C : Set S, C ⊆ L ∩ U → (v ∈ M → v ∉ C) → IsPreconnected C →
      ∃ ψ : OpenPartialHomeomorph S ℂ, IsLineChart M L ψ ∧ C ⊆ ψ.source := by
  by_cases hvM : v ∈ M
  · -- a marked point: a star chart, without the other marked points
    obtain ⟨dirs, -, hdirs, hcase⟩ := hL.1.marked v hv hvM
    have hW : IsOpen (M \ {v})ᶜ := (hM.subset sdiff_subset).isClosed.isOpen_compl
    have hvW : v ∈ (M \ {v})ᶜ := fun h => h.2 rfl
    have hWv : ∀ x ∈ (M \ {v})ᶜ, x ∈ M → x = v := fun x hxW hxM => by
      by_contra hne
      exact hxW ⟨hxM, hne⟩
    rcases hcase with ⟨e, hve, hv0, hK⟩ | ⟨him, e, hve, hv0, hK⟩
    · have hK' := (image_inter_source_eq_iff e).1 hK
      refine ⟨e.source ∩ (M \ {v})ᶜ, (e.open_source.inter hW).mem_nhds ⟨hve, hvW⟩,
        fun C hC hvC hCc => ?_⟩
      refine exists_isLineChart_of_star hdirs hK' hW ?_ (fun x hx => (hC hx).1)
        (fun x hx => (hC hx).2) ?_ hCc
      · rintro x ⟨⟨-, hxW⟩, hxM⟩
        rw [hWv x hxW hxM, hv0]
      · intro x hx h0
        exact hvC hvM (e.injOn (hC hx).2.1 hve (h0.trans hv0.symm) ▸ hx)
    · have hK' := (image_inter_source_eq_iff e).1 hK
      refine ⟨e.source ∩ (M \ {v})ᶜ, (e.open_source.inter hW).mem_nhds ⟨hve, hvW⟩,
        fun C hC hvC hCc => ?_⟩
      have hpos : ∀ x ∈ C, 0 < ((e x : halfPlane) : ℂ).im := by
        intro x hx
        obtain ⟨u, hu, s, hs, hsu⟩ := exists_pos_mul_of_mem_star_chart e hve hv0 hK'
          (hC hx).1 (hC hx).2.1 fun h => hvC hvM (h ▸ hx)
        rw [hsu, Complex.im_ofReal_mul]
        exact mul_pos hs (him u hu)
      refine exists_isLineChart_of_star (e := e.trans upperChart) hdirs
        (fun x hx => hK' x hx.1) hW ?_ (fun x hx => (hC hx).1)
        (fun x hx => ⟨⟨(hC hx).2.1, hpos x hx⟩, (hC hx).2.2⟩) ?_ hCc
      · rintro x ⟨⟨hxs, hxW⟩, hxM⟩
        exfalso
        have h1 : 0 < ((e x : halfPlane) : ℂ).im := hxs.2
        rw [hWv x hxW hxM, hv0, Complex.zero_im] at h1
        exact lt_irrefl _ h1
      · intro x hx h0
        have h1 := hpos x hx
        have h2 : ((e x : halfPlane) : ℂ) = 0 := h0
        rw [h2, Complex.zero_im] at h1
        exact lt_irrefl _ h1
  · -- an unmarked point: the diagram is a line in a chart
    rcases hL.1.unmarked v hv hvM with ⟨e, hve, -, hK⟩ | hcross
    · have hW : IsOpen Mᶜ := hM.isClosed.isOpen_compl
      exact ⟨e.source ∩ Mᶜ, (e.open_source.inter hW).mem_nhds ⟨hve, hvM⟩, fun C hC _ _ =>
        ⟨e.restrOpen Mᶜ hW, isLineChart_restrOpen hK hW
          (eq_empty_iff_forall_notMem.2 fun x hx => hx.1.2 hx.2), fun x hx => (hC hx).2⟩⟩
    · exact absurd ⟨hv, hvM, hcross⟩ (hL.2 v)

end MarkedSurface
