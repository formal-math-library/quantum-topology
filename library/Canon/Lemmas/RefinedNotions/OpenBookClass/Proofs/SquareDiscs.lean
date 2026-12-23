/-
Discs in the tubes of a link with tunnels, before and after surgery.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LinkCurves
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WideTubes
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TubeSystems

/-!
# Discs before and after surgery

A meridian of a knot bounds a disc of the tube, a parallel does so after surgery on the knot, and
the middle circle of a tunnel bounds a disc of the tunnel. Discs off the knot are discs of the
surgered manifold.

## Main results

* `RefinedNotions.boundsIn_of_meridian`: the disc of a meridian.
* `RefinedNotions.boundsIn_of_parallel`: the disc of a parallel after surgery.
* `RefinedNotions.boundsIn_preimage`: discs off the knot.
* `RefinedNotions.boundsIn_tunnel`: the disc of a tunnel.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace RefinedNotions

open Canon FurtherTheory.FloerNaturality FloerAnalysis FloerAnalysis.Link GaugeAnalysis.KnotExterior
open Manifold3 Manifold3.TunnelFilling FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FloerAnalysis.Surgery (exists_tunnelDisc sidePoint)
open FurtherProofs.OpenBook (levelFn_eq_of_norm_eq)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The surface of a Heegaard splitting has the genus of the splitting. -/
theorem isOfType_of_isSmoothHeegaardSplitting {M : Canon.ClosedOrientedManifold 3} {g : ℕ}
    {H₁ H₂ : Set M.carrier} (h : IsSmoothHeegaardSplitting g H₁ H₂) {F : Type*} [TopologicalSpace F]
    {i : F → M.carrier} (hi : Topology.IsEmbedding i) (hr : range i = frontier H₁) :
    Surface.IsOfType F g 0 0 := by
  obtain ⟨e₁⟩ := (Bridge.isHeegaardSplitting_of_smooth h).nonempty_homeomorph_inter
  obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
  exact Surface.isOfType_of_homeomorph_standard ((hi.toHomeomorph.trans
    (Homeomorph.setCongr (hr.trans h.inter_eq_frontier_fst.symm))).trans (e₁.trans e₂))

/-- A disc in a set is one in every larger set. -/
theorem boundsIn_mono {F : BasedSurface} {M : Type*} [TopologicalSpace M] {i : C(F, M)}
    {b : SimpleClosedCurve (𝓡 2) F} {A B : Set M} (h : BoundsIn i b A) (hAB : A ⊆ B) :
    BoundsIn i b B :=
  let ⟨D, h1, h2, h3⟩ := h
  ⟨D, h1, fun _ hz => hAB (h2 hz), h3⟩

section Tube

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {F : BasedSurface} {i : C(F, X.carrier)} {b : SimpleClosedCurve (𝓡 2) F} {c : ℝ}

/-- **A meridian bounds a disc of the tube.** -/
theorem boundsIn_of_meridian (hc : c ∈ Ioo (-1) 1) {t d : ℝ}
    (hb : ∀ s, i (b s) = T 0 (t, √(1 + c) • (Circle.exp (2 * π * s + d) : ℂ))) :
    BoundsIn i b {x | levelFn T x ≤ c} := by
  refine ⟨fun z => T 0 (t, √(1 + c) • (Circle.exp d * z)), ?_, fun z hz => ?_, fun s => ?_⟩
  · exact ((T.continuous 0).comp (by fun_prop)).continuousOn
  · rw [mem_ofPred_eq, levelFn_apply, profile_le_iff hc.2, norm_smul, norm_mul, Circle.norm_coe,
      one_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith [hc.1]), sub_le_iff_le_add, add_comm c]
    have h1 : ‖z‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg z)).2 (mem_closedBall_zero_iff.1 hz)
    nlinarith [hc.1]
  · rw [hb, Circle.exp_add]
    push_cast
    rw [mul_comm]

variable (E : DualTube X X₀ T) {i₀ : C(F, X₀.carrier)} (hi₀ : ∀ x, E.toBase (i₀ x) = i x)
include hi₀

/-- **Discs off the knot** are discs of the surgered manifold. -/
theorem boundsIn_preimage {A : Set X.carrier} (h : BoundsIn i b A) (hA : Disjoint A (range (K 0))) :
    BoundsIn i₀ b (E.toBase ⁻¹' A) := by
  obtain ⟨D, hD, hDA, hDb⟩ := h
  refine ⟨E.toBase.symm ∘ D, fun z hz => ?_, fun z hz => ?_, fun t => ?_⟩
  · have h1 := (DualTube.contMDiffAt_symm E (disjoint_left.1 hA (hDA hz))).continuousAt
    exact h1.comp_continuousWithinAt (hD z hz)
  · rw [mem_preimage, comp_apply, E.toBase.apply_symm_apply]
    exact hDA hz
  · exact E.toBase.injective (by rw [comp_apply, E.toBase.apply_symm_apply, hDb, hi₀])

/-- **A parallel bounds a disc after surgery.** -/
theorem boundsIn_of_parallel (hc : c ∈ Ioo (-1) 1) {θ d : ℝ}
    (hb : ∀ s, i (b s) = T 0 (2 * π * s + d, √(1 + c) • (Circle.exp θ : ℂ))) :
    BoundsIn i₀ b (E.toBase ⁻¹' {x | levelFn T x ≤ c}) := by
  have hlev : E.toBase ⁻¹' {x | levelFn T x ≤ c} = {y | levelFn E.tube y ≤ c} := Set.ext fun y => by
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq,
      levelFn_eq_of_norm_eq fun r => E.exists_norm_eq_iff y r]
  have hr : 0 < √(1 + c) := Real.sqrt_pos.2 (by linarith [hc.1])
  rw [hlev]
  refine boundsIn_of_meridian hc (t := -θ) (d := d - θ) fun s => E.toBase.injective ?_
  have e (y : ℝ) : √(1 + c) • (Circle.exp y : ℂ) = Complex.exp ⟨Real.log √(1 + c), y⟩ := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos, ← Complex.exp_mul_I, ← Complex.ofReal_exp,
      Real.exp_log hr, Circle.coe_exp, Complex.real_smul]
  have h := E.toBase_dualPolarMap (-θ, ⟨Real.log √(1 + c), 2 * π * s + (d - θ)⟩)
  rw [hi₀, hb, e, e]
  refine Eq.trans ?_ h.symm
  rw [Knot.Tube.dualTurn_apply, Knot.Tube.dualPolarMap]
  simp [add_assoc]

end Tube

section Tunnel

variable {M : Canon.ClosedOrientedManifold 3} {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}
  {T : Knot.Tube L} {φ : Fin t → E3 → M.carrier} {F : BasedSurface} {i : C(F, M.carrier)}

/-- **The middle circle of a tunnel bounds a disc** off the closed tube. -/
theorem boundsIn_tunnel (hφ : IsTunnelCharts T.closedTube φ) {b : Circle → F}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b) {j : Fin t}
    (hbj : ∀ u, i (b u) = φ j (sidePoint 0 u)) :
    BoundsIn i (.ofCircle b hb) (linkBody T φ \ T.closedTube) := by
  obtain ⟨D, hD, -, hDm, -, hDu⟩ := exists_tunnelDisc (f := fun _ => 0) continuous_const (by simp)
  refine boundsIn_ofCircle hb ⟨⟨φ j ∘ D, (isOpenEmbedding_tunnel hφ j).continuous.comp hD⟩, ?_,
    fun ζ u h => ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨(preimage_linkBody hφ j).symm.subset (hDm z).2, fun h => ?_⟩
    exact ((hφ.2.2 j).subset h).not_gt (hDm z).1
  · exact (congrArg (φ j) (hDu ζ u h)).trans (hbj u).symm

end Tunnel

end RefinedNotions

end
