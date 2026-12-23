import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Parallel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Wall

/-!
# The lines through filled sutures and parallel circles

The sutures of a thin cut that are filled lie over the lines of the band through filled sutures
and over the lines of the window through circles parallel to filled ones. These lines do not meet
the other lines of window or band that cross.

## Main definitions

* `Canon.Sutured.CutCollar.filledLines`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured

namespace CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The lines of the band through filled sutures and of the window through parallel circles. -/
def filledLines : Set P.edge :=
  {x | (∃ p s, p.1 ∈ P.filled ∧ C.band (p, s) = x) ∨
    ∃ l s, P.IsParallelToFilled φ l.1 ∧ C.window (l, s) = x}

/-- A line of the band in the window is at one parameter of the window. -/
theorem exists_window_eq_band {p : P.sutures} {s : Ioo (-1 : ℝ) 1} {l : P.rim φ}
    {u : Ioo (-1 : ℝ) 1} (h : C.band (p, s) = C.window (l, u)) (s' : Ioo (-1 : ℝ) 1) :
    ∃ l', C.band (p, s') = C.window (l', u) := by
  have hw : C.band (p, s) ∈ range C.window := ⟨_, h.symm⟩
  have he := C.apply_band_eq (s' := s') hw
  have hw' : C.band (p, s') ∈ range C.window := by
    rw [C.mem_range_window_iff] at hw ⊢
    rwa [he]
  obtain ⟨⟨l', u'⟩, e⟩ := hw'
  refine ⟨l', ?_⟩
  have hu : (φ (C.window (l', u')).1).im = (φ (C.window (l, u)).1).im := by rw [e, he, h]
  rw [C.im_window, C.im_window] at hu
  rw [← e, show u' = u from Subtype.ext (mul_left_cancel₀ C.width_pos.ne' hu)]

/-- The window over a parallel circle misses the band. -/
theorem window_notMem_range_band {l : P.rim φ} (hl : P.IsParallelToFilled φ l.1)
    (u : Ioo (-1 : ℝ) 1) : C.window (l, u) ∉ range C.band := by
  rintro ⟨⟨p, s⟩, he⟩
  choose g hg using fun s' => C.exists_window_eq_band he s'
  have hgc : Continuous g := by
    have : Continuous fun s' => C.window (g s', u) :=
      (C.isOpenEmbedding_band.continuous.comp (continuous_const.prodMk continuous_id)).congr hg
    exact (C.isOpenEmbedding_window.isEmbedding.continuous_iff.2 this).fst
  have hs : g s = l :=
    congrArg Prod.fst (C.isOpenEmbedding_window.injective ((hg s).symm.trans he))
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  set g' : Ioo (-1 : ℝ) 1 → N := fun s' => (g s').1
  have hsub := (isPreconnected_range (f := g')
    (continuous_subtype_val.comp hgc)).subset_connectedComponentIn
      (x := l.1) ⟨s, congrArg Subtype.val hs⟩ (F := P.rim φ) fun y ⟨v, hv⟩ => hv ▸ (g v).2
  refine (hl.of_mem_component (hsub ⟨⟨0, by norm_num⟩, rfl⟩)).sign_ne_zero ?_
  rw [← C.sign_window_eq_zero_iff _ u, ← hg, C.band_zero]
  exact p.2.2

/-- A parallel circle has suture function of size the margin. -/
theorem margin_le_abs_sign {l : P.rim φ} (hl : P.IsParallelToFilled φ l.1) :
    C.margin ≤ |P.sign l.1| := by
  by_contra h
  refine C.window_notMem_range_band hl ⟨0, by norm_num⟩ (C.mem_range_band _ ?_)
  rw [C.window_zero]
  exact not_le.1 h

/-- A line of the band through a filled suture misses the window. -/
theorem band_notMem_range_window (hφ : P.IsSheet φ) {p : P.sutures} (hp : p.1 ∈ P.filled)
    (s : Ioo (-1 : ℝ) 1) : C.band (p, s) ∉ range C.window := by
  rintro ⟨⟨l, u⟩, he⟩
  obtain ⟨l', hl'⟩ := C.exists_window_eq_band he.symm ⟨0, by norm_num⟩
  refine C.window_notMem_filled hφ (l', u) ?_
  rw [← hl', C.band_zero]
  exact hp

/-- A point of the window is on the filled lines exactly when its circle is parallel. -/
theorem window_mem_filledLines_iff (hφ : P.IsSheet φ) {l : P.rim φ} {u : Ioo (-1 : ℝ) 1} :
    C.window (l, u) ∈ C.filledLines ↔ P.IsParallelToFilled φ l.1 := by
  refine ⟨?_, fun h => Or.inr ⟨l, u, h, rfl⟩⟩
  rintro (⟨p, s, hp, he⟩ | ⟨l', u', hl, he⟩)
  · exact absurd ⟨_, he.symm⟩ (C.band_notMem_range_window hφ hp s)
  · obtain rfl : l' = l := congrArg Prod.fst (C.isOpenEmbedding_window.injective he)
    exact hl

/-- A point of the band is on the filled lines exactly when its suture is filled. -/
theorem band_mem_filledLines_iff {p : P.sutures} {s : Ioo (-1 : ℝ) 1} :
    C.band (p, s) ∈ C.filledLines ↔ p.1 ∈ P.filled := by
  refine ⟨?_, fun h => Or.inl ⟨p, s, h, rfl⟩⟩
  rintro (⟨p', s', hp, he⟩ | ⟨l, u, hl, he⟩)
  · obtain rfl : p' = p := congrArg Prod.fst (C.isOpenEmbedding_band.injective he)
    exact hp
  · exact absurd ⟨_, he.symm⟩ (C.window_notMem_range_band hl u)

end CutCollar

end Canon.Sutured

end
