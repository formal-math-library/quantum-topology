/-
A closed curve of a triangulated surface which meets no edge is null-homotopic.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.NormalCurvePieces.Lift
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Closed curves in an open face

Let `lam` be an ideal triangulation of a space `S`.  The complement of the edges is the disjoint
union of the *open faces*, the images of the interior of the triangle under the characteristic
maps of the faces; each of them is an open subset of `S`, and on the interior of the triangle a
characteristic map is an embedding.  So a continuous closed curve which meets no edge lies in one
open face, lifts to a continuous closed curve of the open triangle, and the straight-line
contraction of the lift onto one of its points gives a free homotopy to a constant curve.

## Main statement

* `Surface.IdealTriangulation.exists_nullHomotopy_of_forall_notMem_edgeSet`: a continuous closed
  curve which meets no edge is freely homotopic to a constant curve.
-/

open Set Topology

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **A closed curve which meets no edge is null-homotopic.**  A continuous closed curve of
period `1` in a triangulated surface which meets no edge lies in one open face, the image of the
open triangle, and is contracted there along straight lines: it is freely homotopic to a
constant curve. -/
theorem exists_nullHomotopy_of_forall_notMem_edgeSet {γ : ℝ → S} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (hm : ∀ t e, γ t ∉ lam.edgeSet e) :
    ∃ x : S, LoopHomotopic γ fun _ => x := by
  -- every point of the curve is a point of an open face
  have hface : ∀ t, ∃ (f : F) (x : idealTriangle), (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧
      lam.faceMap f x = γ t := fun t =>
    (lam.exists_mem_edgeSet_or_exists_mem_image (γ t)).elim
      (fun ⟨e, he⟩ => absurd he (hm t e)) fun ⟨f, x, hx, hxt⟩ => ⟨f, x, hx, hxt⟩
  choose f y hy hfy using hface
  -- the face does not change along the curve
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro t
    have he : f ⁻¹' {f t} =
        γ ⁻¹' (lam.faceMap (f t) '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}) := by
      ext t'
      constructor
      · intro h
        have h' : f t' = f t := h
        exact ⟨y t', hy t', by rw [← h', hfy t']⟩
      · rintro ⟨x, hx, hxt⟩
        exact ((lam.eq_of_faceMap_eq_of_pos hx (hxt.trans (hfy t').symm)).1).symm
    rw [he]
    exact (lam.isOpen_image_faceMap_setOf_forall_pos (f t)).preimage hγ
  have hf : ∀ t, f t = f 0 := fun t => hloc.apply_eq_of_preconnectedSpace t 0
  -- the lift of the curve to the open triangle is continuous and closed
  set Y : ℝ → {x : idealTriangle // ∀ i, 0 < (x : Fin 3 → ℝ) i} := fun t => ⟨y t, hy t⟩ with hY
  have hYγ : ∀ t, lam.faceMap (f 0) (Y t) = γ t := fun t => by rw [← hf t]; exact hfy t
  have hemb := lam.isEmbedding_faceMap_interior (f 0)
  have hYc : Continuous Y := by
    rw [hemb.continuous_iff]
    exact hγ.congr fun t => (hYγ t).symm
  have hYp : ∀ t, Y (t + 1) = Y t := fun t => hemb.injective ((hYγ (t + 1)).trans
    ((hp t).trans (hYγ t).symm))
  have hyc : Continuous fun t => ((Y t : idealTriangle) : Fin 3 → ℝ) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hYc)
  -- the straight-line contraction, at the parameter clamped to `[0, 1]`
  set c : ℝ × ℝ → Fin 3 → ℝ := fun p => (1 - max 0 (min p.1 1)) • ((Y p.2 : idealTriangle) :
    Fin 3 → ℝ) + max 0 (min p.1 1) • ((Y 0 : idealTriangle) : Fin 3 → ℝ) with hc
  have hcmem : ∀ p, c p ∈ idealTriangle := fun p =>
    convex_idealTriangle (Y p.2).1.2 (Y 0).1.2 (by simp) (le_max_left _ _) (by ring)
  have hcc : Continuous c := by
    have hu : Continuous fun p : ℝ × ℝ => max 0 (min p.1 1) :=
      continuous_const.max (continuous_fst.min continuous_const)
    exact ((continuous_const.sub hu).smul (hyc.comp continuous_snd)).add (hu.smul continuous_const)
  refine ⟨lam.faceMap (f 0) (Y 0), fun p => lam.faceMap (f 0) ⟨c p, hcmem p⟩,
    (lam.continuous_faceMap (f 0)).comp (hcc.subtype_mk hcmem), fun t => ?_, fun t => ?_,
    fun u t => ?_⟩
  · rw [← hYγ t]
    exact congrArg _ (Subtype.ext (by simp [hc]))
  · exact congrArg _ (Subtype.ext (by simp [hc]))
  · exact congrArg _ (Subtype.ext (by simp only [hc, hYp t]))

end IdealTriangulation

end Surface
