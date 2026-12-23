/-
The maps of the plane that retract it in the second coordinate, as the two halves of the
stacking embedding of Cooke, Excision of skein categories and factorisation homology,
Remark 1.7.
-/
import Canon.Lemmas.RibbonGraph.Surface.BoundaryMap

/-!
# The halves of the stacking embedding

For a 1-manifold `C` the stacking embedding of two copies of `C × [0, 1]` into `C × [0, 1]`
retracts both copies in the second coordinate. Over the plane its two halves are the maps
`(x, y) ↦ (x, y / 2)` and `(x, y) ↦ (x, y / 2 + 1 / 2)`; here are the facts on the maps
`(x, y) ↦ (x, c * y + d)` with `0 < c` that make them orientation-preserving embeddings, and
the image of a framed point.

## Main results

* `RibbonGraphB.det_mfderiv_mul_snd_add_plane`: the differential has determinant `c`.
* `RibbonGraphB.SurfaceBoundary.map_single_mul_snd_add`: the image of the point at `p` framed
  by `v` is the point at `(p.1, c * p.2 + d)` framed by `(v.1, c * v.2)`.
* `RibbonGraphB.mul_snd_add_ne_of_mem_openSquare`: the images of the open square under two
  such maps are disjoint when the first ends below the height where the second begins.
-/

open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

universe u

namespace RibbonGraphB

/-- The map `(x, y) ↦ (x, c * y + d)` of the plane is smooth. -/
theorem contMDiff_mul_snd_add_plane (c d : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) :=
  contMDiff_iff_contDiff.2
    (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const))

/-- The differential of the map `(x, y) ↦ (x, c * y + d)` of the plane has determinant `c`. -/
theorem det_mfderiv_mul_snd_add_plane (c d : ℝ) (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det = c := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => (q.1, c * q.2 + d))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_smul c).add_const d)
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    mfderiv_eq_fderiv.trans h.fderiv
  have hdet : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)).det =
      c := by
    rw [det_plane]
    simp
  exact (congrArg ContinuousLinearMap.det e).trans hdet

/-- The differential of the map `(x, y) ↦ (x, c * y + d)` of the plane, with `0 < c`, has a
positive determinant. -/
theorem det_mfderiv_mul_snd_add_plane_pos {c : ℝ} (hc : 0 < c) (d : ℝ) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
  hc.trans_eq (det_mfderiv_mul_snd_add_plane c d p).symm

/-- The map `(x, y) ↦ (x, c * y + d)` of the plane moves the tangent vector `v` at `p` to the
vector `(v.1, c * v.2)` at `(p.1, c * p.2 + d)`. -/
theorem tangentMap_mul_snd_add_plane (c d : ℝ) (p v : ℝ × ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2 + d))
      (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = ⟨(p.1, c * p.2 + d), (v.1, c * v.2)⟩ :=
  congrArg (fun w : ℝ × ℝ =>
    (⟨(p.1, c * p.2 + d), w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
    (mfderiv_mul_snd_add_plane_apply c d p v)

/-- The vector `(v.1, c * v.2)` is not zero when `v` is not zero and `c` is not zero. -/
theorem mul_snd_ne_zero {c : ℝ} (hc : c ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) :
    ((v.1, c * v.2) : ℝ × ℝ) ≠ 0 := by
  intro h
  have h1 : v.1 = 0 := (Prod.mk.inj h).1
  have h2 : v.2 = 0 := (mul_eq_zero.1 (Prod.mk.inj h).2).resolve_left hc
  exact hv (Prod.ext h1 h2)

/-- The images of the open square under `(x, y) ↦ (x, c * y + d)` and under
`(x, y) ↦ (x, c' * y + d')` have no common point when `0 < c`, `0 < c'` and `c + d ≤ d'`: the
first lies below the height `c + d` and the second above the height `d'`. -/
theorem mul_snd_add_ne_of_mem_openSquare {c d c' d' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hcd : c + d ≤ d') {q q' : ℝ × ℝ} (hq : q ∈ openSquareOpens) (hq' : q' ∈ openSquareOpens) :
    ((q.1, c * q.2 + d) : ℝ × ℝ) ≠ (q'.1, c' * q'.2 + d') := by
  intro h
  have h2 : c * q.2 + d = c' * q'.2 + d' := (Prod.mk.inj h).2
  have h3 : c * q.2 < c := by
    have := mul_lt_mul_of_pos_left hq.2.2 hc
    linarith
  have h4 : 0 < c' * q'.2 := mul_pos hc' hq'.2.1
  linarith

namespace SurfaceBoundary

variable {C : Type u}

/-- The image under the map `(x, y) ↦ (x, c * y + d)` of the plane of the point at `p` framed
by `v` is the point at `(p.1, c * p.2 + d)` framed by `(v.1, c * v.2)`. -/
theorem map_single_mul_snd_add (c d : ℝ) (p v : ℝ × ℝ) (hv : v ≠ 0)
    (hcv : ((v.1, c * v.2) : ℝ × ℝ) ≠ 0) (X : C) (ε : Bool) (U V : Opens (ℝ × ℝ)) (hp : p ∈ U)
    (hV : ∀ q ∈ U, ((q.1, c * q.2 + d) : ℝ × ℝ) ∈ V)
    (hinj : InjOn (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) U)
    (hd : ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) p)) :
    (single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε).map
        (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) V hV hinj hd =
      single V (⟨(p.1, c * p.2 + d), (v.1, c * v.2)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (hV p hp) hcv X ε :=
  (map_single _ hp hv X ε _ V hV hinj hd).trans
    (single_congr (tangentMap_mul_snd_add_plane c d p v) _ _ _ _ X ε)

end SurfaceBoundary

end RibbonGraphB
