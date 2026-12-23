import Canon.Bridge.Proofs.Skein.Marked.LoopReparam
import Canon.Knot.Basic
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Restrict

/-!
# Parts of a tangle and sublinks

`Canon.Skein.Tangle.restrict` picks out some loops and some arcs of a tangle of the thickened
surface `F × ℝ`; `Knot.Link.sublink` picks out some components of a link. The loops of a tangle
form a link, and under this correspondence the one is the other.

## Main definition and results

* `Published3.Links.loopLink`: the link formed by the loops of a tangle.
* `Published3.Links.loopLink_restrict`: the loops of a part of a tangle form a sublink.
* `Published3.Links.eq_restrict_iff`: for tangles without arcs, parts are the same as sublinks
  with the given framing.
-/

noncomputable section

open Set Canon.Skein
open scoped Manifold ContDiff

namespace Published3.Links

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- The link of `F × ℝ` formed by the loops of a tangle, without their framing. The loops have
period one; the components of the link have period `2π`. -/
def loopLink (T : Canon.Skein.Tangle F) : Knot.Link thickeningModel (F × ℝ) T.numLoops where
  isManifold := inferInstance
  t2Space := inferInstance
  toFun i t := (T.loop i ((2 * Real.pi)⁻¹ * t)).proj
  contMDiff' i := (Bundle.contMDiff_proj _).comp ((T.isTangleBand.loops.smooth i).comp
    (contDiff_const.mul contDiff_id).contMDiff)
  periodic' i t := by
    have h : (2 * Real.pi)⁻¹ * (t + 2 * Real.pi) = (2 * Real.pi)⁻¹ * t + 1 := by
      rw [mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne']
    simp only [h, T.isTangleBand.loops.periodic i _]
  mfderiv_ne_zero' i t h := by
    have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (2 * Real.pi)⁻¹ * t) t
        ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).const_mul (2 * Real.pi)⁻¹).hasMFDerivAt
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) thickeningModel (fun u => (T.loop i u).proj)
        ((2 * Real.pi)⁻¹ * t) :=
      ((Bundle.contMDiff_proj _).comp (T.isTangleBand.loops.smooth i)).mdifferentiableAt (by simp)
    have h1 := (hc.hasMFDerivAt.comp t hs).mfderiv.symm.trans h
    have h2 := DFunLike.congr_fun h1 (2 * Real.pi)
    have h3 : ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (2 * Real.pi) = (1 : ℝ) :=
      inv_mul_cancel₀ Real.two_pi_pos.ne'
    refine (T.isTangleBand.loops.independent i ((2 * Real.pi)⁻¹ * t)).ne_zero 0 ?_
    exact Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) thickeningModel (fun u => (T.loop i u).proj)
      ((2 * Real.pi)⁻¹ * t)) h3.symm) h2
  injective' i j s t h := by
    obtain ⟨hij, k, hk⟩ := T.isTangleBand.loops.injective i j _ _ h
    refine ⟨hij, -k, ?_⟩
    have hpi := Real.two_pi_pos.ne'
    field_simp at hk
    push_cast
    linarith

/-- The components of the link of a tangle are the loops, run through in the time `2π`. -/
theorem loopLink_apply (T : Canon.Skein.Tangle F) (i : Fin T.numLoops) (t : ℝ) :
    loopLink T i (2 * Real.pi * t) = (T.loop i t).proj := by
  show (T.loop i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))).proj = _
  rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- **Parts of a tangle.** The loops of the part of the tangle `T` that consists of the loops picked
out by `f` and the arcs picked out by `g` form the sublink, picked out by `f`, of the link formed by
the loops of `T`. -/
theorem loopLink_restrict (T : Canon.Skein.Tangle F) {n m : ℕ} (f : Fin n ↪ Fin T.numLoops)
    (g : Fin m ↪ Fin T.numArcs) :
    loopLink (T.restrict f g f.injective g.injective) = (loopLink T).sublink f := rfl

/-- **Parts without arcs are framed sublinks.** A tangle `S` with `n` loops and no arcs is the part
of `T` that consists of the loops picked out by `f` exactly when its loops form the sublink picked
out by `f` of the link formed by the loops of `T`, with the framing vectors that they have in
`T`. -/
theorem eq_restrict_iff (T S : Canon.Skein.Tangle F) (hS : S.numArcs = 0)
    (f : Fin S.numLoops ↪ Fin T.numLoops) :
    S = T.restrict f (Fin.elim0 : Fin 0 → Fin T.numArcs) f.injective (fun a => a.elim0) ↔
      loopLink S = (loopLink T).sublink f ∧
        ∀ i t, (S.loop i t).vector = (T.loop (f i) t).vector := by
  have key : S = T.restrict f (Fin.elim0 : Fin 0 → Fin T.numArcs) f.injective
      (fun a => a.elim0) ↔ ∀ i t, S.loop i t = T.loop (f i) t := by
    obtain ⟨n, m, l, a, h⟩ := S
    obtain rfl : m = 0 := hS
    simp only [Tangle.mk.injEq, heq_eq_eq, true_and, funext_iff]
    exact and_iff_left fun i => i.elim0
  rw [key]
  constructor
  · intro h
    exact ⟨Knot.Link.ext fun i t => congrArg Bundle.TotalSpace.proj (h i _),
      fun i t => congrArg FramedPoint.vector (h i t)⟩
  · rintro ⟨h, h'⟩ i t
    have h1 : (S.loop i t).proj = (T.loop (f i) t).proj := by
      rw [← loopLink_apply, ← loopLink_apply, h]
      rfl
    exact Skein.MarkedBridge.framedPoint_ext h1 (h' i t)

end Published3.Links

end
