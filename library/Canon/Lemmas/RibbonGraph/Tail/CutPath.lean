/-
The ribbons of a cut diagram: parameters, smoothness and velocities.
-/
import Canon.Lemmas.RibbonGraph.Tail.Fine

/-!
# The ribbons of a cut diagram

The ribbon of a cut diagram is the ribbon of the diagram prolonged by the continuations of its
legs and run at constant rate over `[0, 1]`. This file relates its parameter to the times of the
spliced curves, and its velocity and framing to theirs.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem)

/-- The rate at which the parameter of the ribbon of the diagram runs along the ribbon of the
cut diagram. -/
def cutScale (r : Fin D.graph.ribbons) : ℝ :=
  1 + τ.endLead (r, false) + τ.endLead (r, true)

theorem cutScale_pos (r : Fin D.graph.ribbons) : 0 < τ.cutScale r := by
  have h0 := τ.endLead_nonneg (r, false)
  have h1 := τ.endLead_nonneg (r, true)
  unfold cutScale
  linarith

theorem cutParam_eq (r : Fin D.graph.ribbons) (e : Bool) (s : ℝ) :
    τ.cutParam r s = level e + outward e * τ.endLead (r, e) + τ.cutScale r * (s - level e) := by
  cases e
  · simp only [cutParam, cutScale, level, outward, Bool.false_eq_true, if_false]
    ring
  · simp only [cutParam, cutScale, level, outward, if_true]
    ring

theorem cutParam_level (r : Fin D.graph.ribbons) (e : Bool) :
    τ.cutParam r (level e) = level e + outward e * τ.endLead (r, e) := by
  rw [τ.cutParam_eq r e, sub_self, mul_zero, add_zero]

theorem cutParam_injective (r : Fin D.graph.ribbons) : Function.Injective (τ.cutParam r) := by
  intro s s' h
  rw [τ.cutParam_eq r false s, τ.cutParam_eq r false s'] at h
  have := mul_left_cancel₀ (τ.cutScale_pos r).ne' (add_left_cancel h)
  linarith

theorem cutParam_mem (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    τ.cutParam r s ∈ Icc (-τ.endLead (r, false)) (1 + τ.endLead (r, true)) := by
  have hk := τ.cutScale_pos r
  constructor
  · rw [τ.cutParam_eq r false s]
    simp only [level, outward, Bool.false_eq_true, if_false]
    nlinarith [hs.1]
  · rw [τ.cutParam_eq r true s]
    simp only [level, outward, if_true]
    nlinarith [hs.2]

theorem hasDerivAt_cutParam (r : Fin D.graph.ribbons) (s : ℝ) :
    HasDerivAt (τ.cutParam r) (τ.cutScale r) s := by
  have h : HasDerivAt (fun s : ℝ => -τ.endLead (r, false) + s * τ.cutScale r)
      (τ.cutScale r) s := by
    simpa using ((hasDerivAt_id s).mul_const (τ.cutScale r)).const_add (-τ.endLead (r, false))
  exact h

theorem contDiff_cutParam (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (τ.cutParam r) := by
  unfold cutParam
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

theorem contDiff_endCont (b : Fin D.graph.ribbons × Bool) : ContDiff ℝ ∞ (τ.endCont b) := by
  unfold endCont
  cases h : D.graph.legOf b with
  | none => exact contDiff_const
  | some ℓ => exact τ.contDiff_cont ℓ

theorem contDiff_endFrame (b : Fin D.graph.ribbons × Bool) : ContDiff ℝ ∞ (τ.endFrame b) := by
  unfold endFrame
  cases h : D.graph.legOf b with
  | none => exact contDiff_const
  | some ℓ => exact τ.contDiff_contFrame ℓ

theorem contDiff_cutPath (δ : ℝ) (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (τ.cutPath δ r) := by
  unfold cutPath
  refine ((D.strand_contDiff r).add ?_).add ?_
  · exact (contDiff_const.mul ((contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const))).smul
      (((τ.contDiff_endCont _).comp (contDiff_id.sub contDiff_const)).sub (D.strand_contDiff r))
  · exact (contDiff_const.mul ((contDiff_smoothStep _ _).comp contDiff_neg)).smul
      (((τ.contDiff_endCont _).comp contDiff_neg).sub (D.strand_contDiff r))

theorem contDiff_cutFramePath (δ : ℝ) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (τ.cutFramePath δ r) := by
  unfold cutFramePath
  refine ((D.framing_contDiff r).add ?_).add ?_
  · exact (contDiff_const.mul ((contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const))).smul
      (((τ.contDiff_endFrame _).comp (contDiff_id.sub contDiff_const)).sub (D.framing_contDiff r))
  · exact (contDiff_const.mul ((contDiff_smoothStep _ _).comp contDiff_neg)).smul
      (((τ.contDiff_endFrame _).comp contDiff_neg).sub (D.framing_contDiff r))

theorem contDiff_cutStrand (δ : ℝ) (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (τ.cutStrand δ r) :=
  (τ.contDiff_cutPath δ r).comp (τ.contDiff_cutParam r)

theorem contDiff_cutFraming (δ : ℝ) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (τ.cutFraming δ r) :=
  (τ.contDiff_cutFramePath δ r).comp (τ.contDiff_cutParam r)

/-- The velocity of a ribbon of the cut diagram, through the velocity in the parameter of the
ribbon of the diagram. -/
theorem deriv_cutStrand (δ : ℝ) (r : Fin D.graph.ribbons) (s : ℝ) :
    deriv (τ.cutStrand δ r) s = τ.cutScale r • deriv (τ.cutPath δ r) (τ.cutParam r s) := by
  have h1 : HasDerivAt (τ.cutPath δ r) (deriv (τ.cutPath δ r) (τ.cutParam r s))
      (τ.cutParam r s) :=
    ((τ.contDiff_cutPath δ r).differentiable (by simp) _).hasDerivAt
  exact (h1.scomp s (τ.hasDerivAt_cutParam r s)).deriv

variable {δ : ℝ}

/-- On `[0, 1]` the velocity of a ribbon of the cut diagram is that of the ribbon of the
diagram. -/
theorem deriv_cutPath_of_mem (hδ : 0 < δ) (r : Fin D.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : deriv (τ.cutPath δ r) u = deriv (D.strand r) u := by
  have : τ.cutPath δ r =ᶠ[𝓝 u] D.strand r := by
    filter_upwards [Ioo_mem_nhds (show -δ < u by linarith [hu.1]) (show u < 1 + δ by linarith [hu.2])]
      with u' hu'
    exact τ.cutPath_eq_strand hδ r hu'.1.le hu'.2.le
  exact this.deriv_eq

/-- Near a base attached at a leg, the velocity of a ribbon of the cut diagram is that of the
spliced curve of the leg, up to the sign of the base. -/
theorem deriv_cutPath_leg (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : -1 < t) :
    deriv (τ.cutPath δ (D.graph.legEnd ℓ).1)
      (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) =
        outward (D.graph.legEnd ℓ).2 • deriv (τ.splice δ ℓ) t := by
  have hsp := fun {t : ℝ} => τ.cutPath_eq_splice hδ ℓ (t := t)
  generalize (D.graph.legEnd ℓ).1 = r at hsp ⊢
  generalize (D.graph.legEnd ℓ).2 = e at hsp ⊢
  have ho := outward_mul_self e
  have hg : outward e * (level e + outward e * t - level e) = t := by
    rw [add_sub_cancel_left, ← mul_assoc, ho, one_mul]
  have hpar : ∀ u : ℝ, level e + outward e * (outward e * (u - level e)) = u := by
    intro u
    rw [← mul_assoc, ho]
    ring
  have h3 : HasDerivAt (fun u : ℝ => outward e * (u - level e)) (outward e)
      (level e + outward e * t) := by
    simpa using ((hasDerivAt_id (level e + outward e * t)).sub_const (level e)).const_mul
      (outward e)
  have hev : τ.cutPath δ r =ᶠ[𝓝 (level e + outward e * t)]
      τ.splice δ ℓ ∘ fun u => outward e * (u - level e) := by
    have h1 : ∀ᶠ u in 𝓝 (level e + outward e * t), -1 < outward e * (u - level e) :=
      h3.continuousAt.tendsto.eventually_const_lt (by rw [hg]; exact ht)
    filter_upwards [h1] with u hu
    rw [Function.comp_apply, ← hsp hu.le, hpar]
  rw [hev.deriv_eq]
  have h2 : HasDerivAt (τ.splice δ ℓ) (deriv (τ.splice δ ℓ) t)
      (outward e * (level e + outward e * t - level e)) := by
    rw [hg]
    exact ((τ.contDiff_splice δ ℓ).differentiable (by simp) t).hasDerivAt
  exact (HasDerivAt.scomp (h := fun u : ℝ => outward e * (u - level e)) _ h2 h3).deriv

end TailSystem

end Diagram

end RibbonGraphB

end
