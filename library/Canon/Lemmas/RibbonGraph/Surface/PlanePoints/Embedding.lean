/-
Smooth, orientation-preserving embeddings of the whole plane into a surface.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.CentreShrink
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Frame

/-!
# Embedded planes

An embedded plane of a surface is a smooth injective map of the plane with positive determinant.
Its framed centre is the image of the centre of the unit square with the first coordinate
direction. Shrinking towards the centre keeps it and makes the range as small as one wishes.

## Main definitions

* `RibbonGraphB.PlaneEmbedding`: the embedded planes.
* `RibbonGraphB.PlaneEmbedding.framed`: the framed centre.
* `RibbonGraphB.PlaneEmbedding.comp`, `frame`, `shrink`, `push`: composites.

## Main statements

* `RibbonGraphB.PlaneEmbedding.exists_shrink`: shrinking into an open set around the centre.
-/

open Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable (N : Type*) [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- A smooth injective map of the plane with positive determinant. -/
structure PlaneEmbedding where
  /-- The map. -/
  toFun : ℝ × ℝ → N
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ toFun
  injective : Function.Injective toFun
  det_pos : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toFun p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det

namespace PlaneEmbedding

variable {N} (φ : PlaneEmbedding N)

/-- The framed centre. -/
def framed : TangentBundle 𝓘(ℝ, ℝ × ℝ) N :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ.toFun
    (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))

theorem framed_snd_ne_zero : (φ.framed.snd : ℝ × ℝ) ≠ 0 := fun h =>
  (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp)
    (injective_of_det_pos (φ.det_pos (1 / 2, 1 / 2)) (h.trans (map_zero _).symm))

/-- After an embedding of the plane in itself. -/
def comp (g : ℝ × ℝ → ℝ × ℝ) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g)
    (hi : Function.Injective g)
    (hd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    PlaneEmbedding N where
  toFun := φ.toFun ∘ g
  contMDiff := φ.contMDiff.comp hg
  injective := φ.injective.comp hi
  det_pos p := by
    rw [det_mfderiv_comp (φ.contMDiff.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact mul_pos (φ.det_pos _) (hd p)

/-- After an affine frame. -/
def frame {u : (ℝ × ℝ) × (ℝ × ℝ)} (hu : u.2 ≠ 0) : PlaneEmbedding N :=
  φ.comp (planeFrame u) (contMDiff_planeFrame u) (injective_planeFrame hu)
    (det_mfderiv_planeFrame_pos hu)

theorem framed_frame {u : (ℝ × ℝ) × (ℝ × ℝ)} (hu : u.2 ≠ 0) :
    (φ.frame hu).framed = tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ.toFun
      (⟨u.1, u.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
  (tangentMap_comp_at _ (φ.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_planeFrame u).mdifferentiableAt (by simp))).trans
      (congrArg _ (tangentMap_planeFrame u))

/-- Shrunk towards the centre. -/
def shrink (c : ℝ) : PlaneEmbedding N :=
  φ.comp (centreShrink c) (contMDiff_centreShrink c) (injective_centreShrink c)
    (det_mfderiv_centreShrink_pos c)

theorem framed_shrink (c : ℝ) : (φ.shrink c).framed = φ.framed :=
  (tangentMap_comp_at _ (φ.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_centreShrink c).mdifferentiableAt (by simp))).trans
      (congrArg _ (TotalSpace.ext (centreShrink_centre c) (heq_of_eq
        (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) (mfderiv_centreShrink_centre c)))))

section Push

variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace (ℝ × ℝ) N'] (f : N → N')
  (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hi : Function.Injective f)
  (hd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

/-- Followed by an embedding of surfaces. -/
def push : PlaneEmbedding N' where
  toFun := f ∘ φ.toFun
  contMDiff := hf.comp φ.contMDiff
  injective := hi.comp φ.injective
  det_pos p := by
    rw [det_mfderiv_comp (hf.mdifferentiableAt (by simp)) (φ.contMDiff.mdifferentiableAt (by simp))]
    exact mul_pos (hd _) (φ.det_pos p)

theorem framed_push : (φ.push f hf hi hd).framed =
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f φ.framed :=
  tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
    (φ.contMDiff.mdifferentiableAt (by simp))

end Push

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]

theorem isOpen_range : IsOpen (range φ.toFun) :=
  IsLocalDiffeomorph.isOpen_range fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => φ.contMDiff y)
    ⟨injective_of_det_pos (φ.det_pos p),
      (fun (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (h : Function.Injective L) =>
        LinearMap.injective_iff_surjective.1 (show Function.Injective L.toLinearMap from h))
        _ (injective_of_det_pos (φ.det_pos p))⟩

/-- The range, as an open set. -/
def range : Opens N :=
  ⟨Set.range φ.toFun, φ.isOpen_range⟩

theorem mem_range (p : ℝ × ℝ) : φ.toFun p ∈ φ.range :=
  ⟨p, rfl⟩

theorem range_shrink_le (c : ℝ) : (φ.shrink c).range ≤ φ.range :=
  range_comp_subset_range (centreShrink c) φ.toFun

/-- An open set around the centre contains the range of every strong enough shrinking. -/
theorem exists_shrink {O : Set N} (hO : IsOpen O) (h : φ.framed.proj ∈ O) :
    ∃ c₀, ∀ c ≥ c₀, ((φ.shrink c).range : Set N) ⊆ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.preimage φ.contMDiff.continuous) _
    (show ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ φ.toFun ⁻¹' O from h)
  exact ⟨ε⁻¹, fun c hc => range_subset_iff.2 fun p =>
    hb (Metric.mem_ball.2 (dist_centreShrink_lt hε hc p))⟩

end PlaneEmbedding

end RibbonGraphB

end
