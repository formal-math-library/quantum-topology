/-
Spin structures of a bordism that differ by a flip at one end.
-/
import Canon.Bordism.SpinBordism
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.SpinTQFT.Rigid.Relative

/-!
# Flips at an end

On a connected bordism with two ends the restrictions to the ends do not determine a spin structure
up to isomorphism relative to the ends: the marks of the frames of one end may be changed.

## Main results

* `BordismB.exists_isSpinRestriction_not_isPullback_id`: the flip at the incoming end.
-/

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **The flip at the incoming end**: a spin structure of a connected bordism with two ends is
isomorphic to one with the same restrictions to the ends, but not relative to the ends. -/
theorem exists_isSpinRestriction_not_isPullback_id (W : BordismB M N) [ConnectedSpace W.carrier]
    {q : RigidSpinStructure W.orientation} {σ : RigidSpinStructure M.orientation}
    {τ : RigidSpinStructure N.orientation} (h₀ : W.IsSpinRestriction W.inCollar 1 q σ)
    (h₁ : W.IsSpinRestriction W.outCollar (-1) q τ) (p : OrientedFrameBundle M.orientation)
    (p' : OrientedFrameBundle N.orientation) :
    ∃ q' : RigidSpinStructure W.orientation, q.IsPullback id q' ∅ ∧
      W.IsSpinRestriction W.inCollar 1 q' σ ∧ W.IsSpinRestriction W.outCollar (-1) q' τ ∧
        ¬ q.IsPullback id q' W.endFrames := by
  classical
  let k : OrientedFrameBundle W.orientation → ℤˣ := fun a =>
    if ∃ p, W.IsEndFrame W.inCollar 1 p a then -1 else 1
  have k₀ : ∀ {p a}, W.IsEndFrame W.inCollar 1 p a → k a = -1 := fun ha => if_pos ⟨_, ha⟩
  have k₁ : ∀ {p a}, W.IsEndFrame W.outCollar (-1) p a → k a = 1 := fun ha => if_neg fun ⟨_, hb⟩ =>
    Set.disjoint_left.1 W.disjoint_range ⟨_, hb.1.symm⟩ ⟨_, ha.1.symm⟩
  have hk : ((q.gauge k).gauge k) = q := RigidSpinStructure.transport_injective
    ((PathTransport.gauge_gauge _ _ _).trans (by
      simp only [Int.units_mul_self]
      exact PathTransport.gauge_one _))
  refine ⟨q.gauge k, RigidSpinStructure.isPullback_id_iff.2 ⟨k, fun _ h => h.elim, hk.symm⟩,
    fun p₁ p₂ γ => ?_, fun p₁ p₂ γ => ?_, fun h => ?_⟩
  · obtain ⟨a, b, γ', hγ', hv⟩ := h₀ p₁ p₂ γ
    refine ⟨a, b, γ', hγ', ?_⟩
    show (k a)⁻¹ * q.toFun γ' * k b = _
    rw [k₀ (p := p₁) (by simpa using hγ' 0), k₀ (p := p₂) (by simpa using hγ' 1),
      Int.units_inv_eq_self, ← hv]
    simp
  · obtain ⟨a, b, γ', hγ', hv⟩ := h₁ p₁ p₂ γ
    refine ⟨a, b, γ', hγ', ?_⟩
    show (k a)⁻¹ * q.toFun γ' * k b = _
    rw [k₁ (p := p₁) (by simpa using hγ' 0), k₁ (p := p₂) (by simpa using hγ' 1), inv_one,
      one_mul, mul_one]
    exact hv
  · obtain ⟨u, hu, e⟩ := RigidSpinStructure.isPullback_id_iff.1 h
    obtain ⟨a, _, γ₀, hγ₀, -⟩ := h₀ p p (Path.refl p)
    obtain ⟨b, _, γ₁, hγ₁, -⟩ := h₁ p' p' (Path.refl p')
    have ha : W.IsEndFrame W.inCollar 1 p a := by simpa using hγ₀ 0
    have hb : W.IsEndFrame W.outCollar (-1) p' b := by simpa using hγ₁ 0
    let γ := (OrientedFrameBundle.joined a b).somePath
    have e' : q.toFun γ = (u a)⁻¹ * ((k a)⁻¹ * q.toFun γ * k b) * u b :=
      congrArg (fun r : RigidSpinStructure W.orientation => r.toFun γ) e
    rw [k₀ ha, k₁ hb, hu _ (Or.inl ⟨p, ha⟩), hu _ (Or.inr ⟨p', hb⟩), Int.units_inv_eq_self,
      Int.units_inv_eq_self, one_mul, mul_one, mul_one, neg_one_mul] at e'
    rcases Int.units_eq_one_or (q.toFun γ) with h2 | h2 <;> rw [h2] at e' <;>
      exact absurd e' (by decide)

end BordismB
