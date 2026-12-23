import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianSense
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase

/-!
# The value of a class on the new cores of a surgery

A new core, pushed to the parallel of radius one of its solid torus, is the meridian of the old
component, run forwards or backwards. So a class takes on the cores, oriented as the positive
meridians, the values whose lifts are the numbers of a meridian lift.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.exists_apply_core`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Each new core, run in the direction of the positive meridian, that is in the sense of the sign
of the tube, has the value of that meridian. -/
theorem SpatialFramedLink.IsMeridianLift.exists_apply_core {a : Fin L.numComponents → ℂ}
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (ha : L.IsMeridianLift ψ c a) (g : L.toLink.IsSurgeryGluing o τ ψ σ)
    (i : Fin L.numComponents) :
    ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = tubeSign (τ i) ∧ ∀ δ : C(Circle, M),
      (∀ t : ℝ, δ (Circle.exp (2 * Real.pi * t)) = σ i (((ε : ℤ) : ℝ) * t, 0)) →
        c (loopHomologyClass δ) = QuotientAddGroup.mk (a i) := by
  obtain ⟨e, he, hdet⟩ := g.tubes.exists_det_pos i
  obtain ⟨γ, hmer, hγ⟩ := g.tubes.isMeridianLoop_tube i
    (show e ≠ 0 by rcases he with rfl | rfl <;> norm_num) hdet
  have hsense := tubeSign_eq_of_det_pos ((g.tubes.smooth i).differentiable (by simp) _) he hdet
  obtain ⟨ε, rfl⟩ : ∃ ε : ℤˣ, e = ((ε : ℤ) : ℝ) := by
    rcases he with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  refine ⟨ε, hsense.symm, fun δ hδ => ?_⟩
  have hσc : Continuous (σ i) := continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  let S : C(Circle × ℂ, M) := ⟨Link.onSolidTorus (σ i),
    Link.continuous_onSolidTorus (g.solid_periodic i) hσc⟩
  let r : C(Circle, Circle) :=
    if ε = 1 then ContinuousMap.id Circle else ⟨fun w => w⁻¹, continuous_inv⟩
  have hr : ∀ t : ℝ, r (Circle.exp (2 * Real.pi * t)) =
      Circle.exp (2 * Real.pi * (((ε : ℤ) : ℝ) * t)) := fun t => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [r, ← Circle.exp_neg]
  have hS : ∀ (t : ℝ) (z : ℂ), S (r (Circle.exp (2 * Real.pi * t)), z) =
      σ i (((ε : ℤ) : ℝ) * t, z) := fun t z => by
    rw [hr]
    exact Link.onSolidTorus_tubeCover (g.solid_periodic i) (((ε : ℤ) : ℝ) * t, z)
  let push : ℂ → C(Circle, M) := fun z => S.comp (r.prodMk (ContinuousMap.const _ z))
  have hcircle : ∀ w : Circle, ∃ t : ℝ, w = Circle.exp (2 * Real.pi * t) := fun w =>
    ⟨Complex.arg w / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_arg]⟩
  have h0 : δ = push 0 := ContinuousMap.ext fun w => by
    obtain ⟨t, rfl⟩ := hcircle w
    exact (hδ t).trans (hS t 0).symm
  have h1 : ∀ w, push 1 w = ψ (toSphereThree (γ w)) := fun w => by
    obtain ⟨t, rfl⟩ := hcircle w
    refine (hS t 1).trans ?_
    have h := g.gluing i (((ε : ℤ) : ℝ) * t) 0 1 one_pos
    rw [show ((1 : ℝ) : ℂ) * unitPoint 0 = 1 by simp [unitPoint]] at h
    rw [h, hγ]
    congr 3
    rw [Complex.ofReal_one, one_mul]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;>
      simp [unitPoint, Circle.coe_exp, Complex.exp_re, Complex.exp_im, Complex.normSq_eq_norm_sq,
        Complex.norm_exp]
  refine (congrArg c (loopHomologyClass_eq_of_homotopic ?_)).trans (ha i γ (push 1) hmer h1).symm
  rw [h0]
  exact ⟨{
    toFun := fun p => S (r p.2, ((p.1 : ℝ) : ℂ))
    continuous_toFun := S.continuous.comp ((r.continuous.comp continuous_snd).prodMk
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))
    map_zero_left := fun w => by simp [push]
    map_one_left := fun w => by simp [push] }⟩

end Canon

end
