import Canon.Lemmas.Links2.PlaneTopology.Crosscut
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnDisc
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Arcs of a strip that return to an edge

The proofs about the isotopy of vertical tori use arcs in the strip `-1 ≤ re ≤ 1` of the complex
plane that start and end on the same edge.  They are the crosscuts of the open strip with their ends
on this edge, parametrised from `-1` to `1`.

## Main result

* `Published3.Links.ReturnArc.isReturnArc_iff`
-/

open Published2.PlaneTopology Set

namespace Published3.Links.ReturnArc

/-- **Arcs that return to an edge.** The arcs from the height `a` to the height `b > a` of the edge
`re = e` are the simple arcs with these ends that are crosscuts of the open strip. -/
theorem isReturnArc_iff {e a b : ℝ} {β : ℝ → ℂ} :
    Manifold3.SeifertIsotopy.Thin.IsReturnArc e a b β ↔
      (e = 1 ∨ e = -1) ∧ a < b ∧ β (-1) = ⟨e, a⟩ ∧ β 1 = ⟨e, b⟩ ∧ ContinuousOn β (Icc (-1) 1) ∧
        InjOn β (Icc (-1) 1) ∧ IsCrosscut (Complex.re ⁻¹' Ioo (-1) 1) (β '' Icc (-1) 1) := by
  have himage : (fun s : ℝ => 2 * s - 1) '' Icc 0 1 = Icc (-1) 1 := by
    ext t
    exact ⟨by rintro ⟨s, hs, rfl⟩; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      fun ht => ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩
  have hmap : MapsTo (fun s : ℝ => 2 * s - 1) (Icc 0 1) (Icc (-1) 1) := mapsTo_iff_image_subset.2
    himage.le
  have hopen : IsOpen (Complex.re ⁻¹' Ioo (-1) 1) := isOpen_Ioo.preimage Complex.continuous_re
  have hiff (hc : ContinuousOn β (Icc (-1) 1)) (hi : InjOn β (Icc (-1) 1)) :
      IsCrosscut (Complex.re ⁻¹' Ioo (-1) 1) (β '' Icc (-1) 1) ↔
        β (-1) ∈ frontier (Complex.re ⁻¹' Ioo (-1) 1) ∧ β 1 ∈ frontier (Complex.re ⁻¹' Ioo (-1) 1) ∧
          ∀ s ∈ Ioo (0 : ℝ) 1, (β (2 * s - 1)).re ∈ Ioo (-1 : ℝ) 1 := by
    have h := isCrosscut_image_iff (D := Complex.re ⁻¹' Ioo (-1) 1) (γ := fun s => β (2 * s - 1))
      (hc.comp (by fun_prop) hmap) fun s hs t ht hst => by linarith [hi (hmap hs) (hmap ht) hst]
    rw [← image_image β, himage, hopen.interior_eq] at h
    norm_num at h
    exact h
  have hfr (z : ℂ) (hz : z.re = 1 ∨ z.re = -1) : z ∈ frontier (Complex.re ⁻¹' Ioo (-1) 1) := by
    rw [Complex.frontier_preimage_re, frontier_Ioo (by norm_num)]
    exact hz.symm
  constructor
  · intro h
    refine ⟨h.edge, h.lt, h.left, h.right, h.continuousOn, h.injOn,
      (hiff h.continuousOn h.injOn).2 ⟨hfr _ ?_, hfr _ ?_, fun s hs => h.interior_mem _ ?_⟩⟩
    · rw [h.left]
      exact h.edge
    · rw [h.right]
      exact h.edge
    · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨he, hab, hl, hr, hc, hi, h⟩
    refine ⟨he, hab, hc, hi, hl, hr, fun s hs => ?_⟩
    have h1 := ((hiff hc hi).1 h).2.2 ((s + 1) / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [show 2 * ((s + 1) / 2) - 1 = s by ring] at h1

end Published3.Links.ReturnArc
