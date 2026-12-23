/-
The handlebody of the unknot with framing `1` inside the complex projective plane.
-/
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Models.Published5.OpenHandlebody.Attaching
import Canon.Models.Published5.OpenHandlebody.Examples

/-!
# The unknot with framing `±1` in the projective plane

* `Published5.StandardDiagram.isHandlebodyEmbedding_projectivePlane`: the maps
  `(z, w) ↦ [1 : z : w]` of the ball and `(a, b) ↦ [√(1 + |b|²) ā : 1 : b]` of the 2-handle exhibit the
  interior of the handlebody of the unknot with framing `1` in the complex projective plane.
* `Published5.StandardDiagram.not_isOpenHandlebodyEmbedding_projectivePlane`: they do not do so for
  another framing.
-/

open Metric Set Topology Kirby
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

open DottedProjectivePlane ProjectivePlane

/-- The ball and the 2-handle of the projective plane exhibit the handlebody of the unknot with
framing `1`, and with the opposite orientation that of the unknot with framing `-1`. -/
theorem isHandlebodyEmbedding_projectivePlane (s : Bool) :
    (framedUnknot (sgn s)).IsHandlebodyEmbedding (sideOrientation s) (ballMap s)
      fun _ => handleMap s := by
  let X := framedUnknot (sgn s)
  let φ : X.handlebody → ProjectivePlane := fun x => traceMap s x.1
  have hcompl : range φ \ φ '' {x | x.1 ∈ X.handlebodyBoundary} =
      (chartInv 2 '' {y | gauge y ≤ 1})ᶜ := by
    ext p
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩ ⟨y, hy, he⟩
      refine hx ⟨x, ⟨x.2, Or.inl (mem_boundary_of_traceMap_eq s hy he.symm).1⟩, rfl⟩
    · intro hp
      obtain ⟨v, rfl⟩ := surjective_mk p
      have hv : ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ≤ ‖v.1 0‖ ^ 2 ∨
          (‖v.1 0‖ ^ 2 ≤ ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ∧ ‖v.1 2‖ ≤ ‖v.1 1‖) := by
        by_contra h
        push Not at h
        exact hp (exists_gauge_le_one v h.1.le (h.2 h.1.le).le)
      obtain ⟨x, hx⟩ := exists_traceMap_eq s v hv
      have hxX : x ∈ X.handlebody := fun p _ => ⟨mem_closedBall_zero_iff.1 p.2, fun a ha => by
        obtain ⟨i, -⟩ := ha
        exact i.2.elim⟩
      refine ⟨⟨⟨x, hxX⟩, hx⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      have hy' : y.1 ∈ Trace.surgeredSphere (att s) := by
        rcases hy.2 with h | ⟨q, ⟨a, ha, -⟩, -⟩
        · exact h
        · obtain ⟨i, -⟩ := ha
          exact i.2.elim
      obtain ⟨z, hz, hzy⟩ := exists_gauge_of_mem_boundary s hy'
      exact hp ⟨z, hz, hzy.trans hyx⟩
  have hcl : IsClosed (chartInv 2 '' {y | gauge y ≤ 1}) := by
    refine (IsCompact.image ?_ (continuous_chartInv 2)).isClosed
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2).of_isClosed_subset
      (isClosed_le continuous_gauge continuous_const) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    have := norm_le_two_mul_gauge y
    have hy' : gauge y ≤ 1 := hy
    linarith
  have : CompactSpace X.handlebody := isCompact_iff_compactSpace.1
    (Trace.isCompact_hollow _ _ _ fun i p => X.attachingMap_mem_hollowBall i p)
  have hint : ∀ x : ProjectivePlane, (𝓡 4).IsInteriorPoint x := fun x =>
    BoundarylessManifold.isInteriorPoint
  refine (X.isHandlebodyEmbedding_of_isEmbedding (φ := φ) ?_ ?_ (fun x _ => hint x) ?_ ?_
    (fun p _ _ => ((contMDiff_chartInv 0).comp (reflect s).contDiff.contMDiff) p)
    (fun p _ _ => preservesAt_ballMap s p) (fun _ q _ _ => contMDiff_handleMap s q)
    fun _ q _ _ => bijective_mfderiv_handleMap s q).1
  · have h1 : Continuous φ := (continuous_traceMap s).comp continuous_subtype_val
    have h2 : Function.Injective φ := (traceMap_injective s).comp Subtype.val_injective
    exact (h1.isClosedEmbedding h2).isEmbedding
  · rw [hcompl]
    exact hcl.isOpen_compl
  · intro p x hx
    show ballMap s p = traceMap s x.1
    rw [hx]
    rfl
  · intro j q x hx
    show handleMap s _ = traceMap s x.1
    rw [hx]
    rfl

/-- The ball and the 2-handle of the projective plane do not exhibit the handlebody of the unknot
with another framing. -/
theorem not_isOpenHandlebodyEmbedding_projectivePlane {k : ℤ} (hk : k ≠ 1) :
    ¬ (framedUnknot k).IsOpenHandlebodyEmbedding (ballMap true) fun _ => handleMap true := by
  intro h
  have h1 := (isHandlebodyEmbedding_projectivePlane true).isOpenHandlebodyEmbedding
  have hb : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  let b : closedBall (0 : ℂ) 1 := ⟨1 / 2, mem_closedBall_zero_iff.2 hb.le⟩
  let t : ℝ := Real.pi / ((k - 1 : ℤ) : ℝ)
  have e := ballMap_injective true ((h.apply_attachingMap (0 : Fin 1) (Circle.exp t) (b := b) hb).trans
    (h1.apply_attachingMap (0 : Fin 1) (Circle.exp t) (b := b) hb).symm)
  have e' (m : ℤ) := congrArg Subtype.val ((framedUnknot m).attachingMap_exp (0 : Fin 1) t b)
  have e2 : Knot.SphereTube.tubeFun k (t, b) = Knot.SphereTube.tubeFun 1 (t, b) :=
    (e' k).symm.trans (e.trans (e' 1))
  have e3 := congrArg Knot.SphereTube.wCoord e2
  rw [Knot.SphereTube.wCoord_tubeFun, Knot.SphereTube.wCoord_tubeFun] at e3
  have e4 := mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (Knot.SphereTube.rho_pos _).ne')) e3
  have e5 := mul_right_cancel₀ (show (b : ℂ) ≠ 0 by norm_num [b]) e4
  have hk' : ((k - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hk)
  have e6 : (k : ℂ) * t * Complex.I = ((1 : ℤ) : ℂ) * t * Complex.I + Real.pi * Complex.I := by
    have : (t : ℂ) = Real.pi / ((k - 1 : ℤ) : ℂ) := by push_cast [t]; rfl
    rw [this]
    push_cast at hk' ⊢
    field_simp
    ring
  rw [e6, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one] at e5
  exact Complex.exp_ne_zero _ (self_eq_neg.1 e5.symm)

end Published5.StandardDiagram

end
