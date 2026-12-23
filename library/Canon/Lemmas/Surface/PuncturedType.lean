/-
The type of a punctured surface.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.Puncture
import Canon.Surface.Punctured

/-!
# The type of a punctured surface

A punctured surface in the sense of `Surface.IsPuncturedSurface`, a closed surface of genus `g`
with `p` points removed, has type `(g, 0, p)` in the sense of `Surface.IsOfType`, and the
presentation may be composed with a homeomorphism onto the punctured surface.

## Main results

* `Surface.IsPuncturedSurface.isOfType`: a punctured surface of genus `g` with `p` punctures has
  type `(g, 0, p)`.
* `Surface.IsPuncturedSurface.comp_homeomorph`: a space homeomorphic to a punctured surface is
  presented by the composition.
-/

open Set

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- A punctured surface of genus `g` with `p` punctures has type `(g, 0, p)`: it is homeomorphic
to the complement of the `p` punctures in the closed surface. -/
theorem IsPuncturedSurface.isOfType {ι : S → Sbar} {g p : ℕ} (h : IsPuncturedSurface ι g p) :
    IsOfType S g 0 p := by
  classical
  obtain ⟨hbar, hι, hfin, hcard⟩ := h
  have h1 := hbar.compl_finset_of_closed hfin.toFinset
  rw [← ncard_eq_toFinset_card _ hfin, hcard] at h1
  have hset : {x : Sbar | x ∉ hfin.toFinset} = range ι := by
    ext x
    simp
  exact h1.of_homeomorph ((Homeomorph.setCongr hset).trans hι.toHomeomorph.symm)

/-- A presentation of a punctured surface, composed with a homeomorphism onto the punctured
surface, presents the source of the homeomorphism, with the same punctures. -/
theorem IsPuncturedSurface.comp_homeomorph {T : Type*} [TopologicalSpace T] {ι : S → Sbar}
    {g p : ℕ} (h : IsPuncturedSurface ι g p) (e : T ≃ₜ S) : IsPuncturedSurface (ι ∘ e) g p := by
  have hr : range (ι ∘ e) = range ι := e.surjective.range_comp ι
  unfold IsPuncturedSurface
  rw [hr]
  exact ⟨h.1, h.2.1.comp e.isOpenEmbedding, h.2.2⟩

end Surface
