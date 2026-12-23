/-
Crossings of a set by a curve, in an open subset and in the whole space.
-/
import Canon.Lemmas.Skein.Cut.StraightDefs

/-!
# Crossings in an open subset

A curve of an open subset `U` of a space `S` which crosses a subset `c` of `U` at a parameter
(`Skein.IsCrossingAtB`) crosses the image of `c` in `S` there, as a curve of `S`
(`Skein.IsCrossingAtB.image_val`): the notion is local, and a local equation on a neighbourhood
in `U` is a local equation on its image, which is a neighbourhood in `S`.
-/

open scoped Topology
open Set Function

namespace Skein

variable {S : Type*} [TopologicalSpace S] {U : TopologicalSpace.Opens S}

/-- A curve of an open subset which crosses a subset of it crosses the image of that subset in
the whole space. -/
theorem IsCrossingAtB.image_val {c : Set U} {γ : ℝ → U} {t : ℝ} (h : IsCrossingAtB c γ t) :
    IsCrossingAtB (Subtype.val '' c : Set S) (fun s => (γ s : S)) t := by
  classical
  obtain ⟨N, hN, φ, hφ, hc, hsign⟩ := h
  have hemb : Topology.IsOpenEmbedding (Subtype.val : U → S) :=
    U.isOpen.isOpenEmbedding_subtypeVal
  have hval : ∀ x : U, (fun z : S => if hz : z ∈ U then φ ⟨z, hz⟩ else 0) x = φ x := fun x => by
    simp
  refine ⟨Subtype.val '' N, hemb.isOpenMap.image_mem_nhds hN,
    fun z => if hz : z ∈ U then φ ⟨z, hz⟩ else 0, ?_, ?_, ?_⟩
  · rw [hemb.isInducing.continuousOn_image_iff]
    exact hφ.congr fun x _ => hval x
  · rw [← image_inter Subtype.val_injective, hc]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hval x).trans hx0⟩
    · rintro ⟨⟨x, hx, rfl⟩, hx0⟩
      exact ⟨x, ⟨hx, (hval x).symm.trans hx0⟩, rfl⟩
  · simpa only [hval] using hsign

end Skein
