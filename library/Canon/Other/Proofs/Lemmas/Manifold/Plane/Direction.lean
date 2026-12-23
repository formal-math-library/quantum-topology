import Canon.Other.Proofs.Lemmas.Topology.CircleParity
import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The direction of a tangent vector of an open set of the plane

The nonzero tangent vectors of an open set of the plane map to the circle by their direction. The
parity of a loop in the circle then gives signs to loops of tangent vectors, and the sign is `-1`
when the direction is opposite half a period later.
-/

noncomputable section

open scoped Manifold ContDiff Real

namespace Canon.PlaneDirection

/-- The direction of a nonzero complex number. -/
def normalise (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 hz)⟩

theorem normalise_neg {z w : ℂ} {hz : z ≠ 0} {hw : w ≠ 0} (h : w = -z) :
    normalise w hw = -normalise z hz := by
  subst h
  refine Circle.ext ?_
  rw [Circle.coe_neg]
  simp [normalise, neg_div]

theorem cos_sin_add_half (t : ℝ) :
    Real.cos (2 * π * (t + 1 / 2)) = -Real.cos (2 * π * t) ∧
      Real.sin (2 * π * (t + 1 / 2)) = -Real.sin (2 * π * t) := by
  rw [show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, Real.cos_add_pi, Real.sin_add_pi]
  exact ⟨rfl, rfl⟩

theorem hasMFDerivAt_val {U : TopologicalSpace.Opens ℂ} (x : U) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) x (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [mfld_simps]
  refine (hasFDerivAt_id (x : ℂ)).hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
    exact (U.chartAt_subtype_val_symm_eventuallyEq (H := ℂ) (x := x)).symm
  · exact (U.chartAt_subtype_val_symm_eventuallyEq (H := ℂ) (x := x)).self_of_nhds.symm

/-- The direction of a tangent vector of an open set of the plane, as a vector of the plane. -/
def direction (U : TopologicalSpace.Opens ℂ) :
    C({v : TangentBundle 𝓘(ℝ, ℂ) U // v.2 ≠ 0}, Circle) :=
  ⟨fun v => normalise v.1.2 v.2, by
    have h : Continuous fun v : {v : TangentBundle 𝓘(ℝ, ℂ) U // v.2 ≠ 0} => (v.1.2 : ℂ) := by
      have : Continuous fun v : {v : TangentBundle 𝓘(ℝ, ℂ) U // v.2 ≠ 0} =>
          ((tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) v.1).2 : ℂ) :=
        (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).comp
          (((contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (U := U) (n := ∞)).continuous_tangentMap
            (by simp)).comp continuous_subtype_val)
      refine this.congr fun v => ?_
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) v.1.proj v.1.2 = v.1.2
      rw [(hasMFDerivAt_val _).mfderiv]; rfl
    refine Continuous.subtype_mk (h.div (Complex.continuous_ofReal.comp h.norm) fun v => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 v.2)⟩

theorem direction_neg {U : TopologicalSpace.Opens ℂ}
    {v w : {v : TangentBundle 𝓘(ℝ, ℂ) U // v.2 ≠ 0}} (h : (w.1.2 : ℂ) = -(v.1.2 : ℂ)) :
    direction U w = -direction U v :=
  normalise_neg (hz := v.2) (hw := w.2) h

/-- The sign that a map to the circle gives to a loop on which that map is antipodal half a
period later. -/
theorem parity_map_eq {X : Type*} [TopologicalSpace X] {x₀ : X} (Φ : C(X, Circle)) {γ : ℝ → X}
    {g : FundamentalGroup X x₀} (hg : LoopRepresents γ g)
    (h : ∀ t, Φ (γ (t + 1 / 2)) = -Φ (γ t)) :
    Circle.parity (Φ x₀) (FundamentalGroup.map Φ x₀ g) = -1 := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := hg
  have hmap : FundamentalGroup.map Φ x₀ (FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm)))
      = FundamentalGroup.fromPath (.mk (((p.map Φ.continuous).trans (ℓ.map Φ.continuous)).trans
        (p.map Φ.continuous).symm)) := by
    rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]; rfl
  rw [hmap]
  refine Circle.parity_conj_of_antipodal _ _ fun s t hst => ?_
  show Φ (ℓ t) = -Φ (ℓ s)
  rw [hℓ, hℓ, hst, h]

end Canon.PlaneDirection
