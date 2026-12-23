/-
Families of Lorentz maps act on space by homeomorphisms, smooth off the origin.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LorentzRays
import Canon.Lemmas.WebFoams.Seams.Chart

/-!
# Families of Lorentz maps

The Lorentz maps that preserve the future are closed under inverses.  The radial extensions of a
continuous family of them form a homeomorphism of the parameters times space, and for a smooth
family a diffeomorphism off the origins.

## Main definition

* `WebFoams.radialHomeomorph`: the radial extensions of a family.

## Main results

* `WebFoams.IsFutureLorentz.inverse`.
* `WebFoams.isLocalDiffeomorphAt_radialHomeomorph`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

namespace IsFutureLorentz

variable {L : (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)}

/-- Future null vectors go to future null vectors. -/
theorem null (h : IsFutureLorentz L) (x : Coord 3) (hx : x ≠ 0) :
    0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1 := by
  have h0 := h.2 x hx
  refine ⟨h0, (sq_eq_sq₀ (norm_nonneg _) h0.le).1 ?_⟩
  have := h.1 (‖x‖, x) (‖x‖, x)
  rw [lorentz_null (a := (‖x‖, x)) (by simp), lorentz_apply, real_inner_self_eq_norm_sq] at this
  linarith

theorem isInvertible (h : IsFutureLorentz L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap (injective_of_lorentz h.1)).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- The inverse of a Lorentz map that preserves the future is one. -/
theorem inverse (h : IsFutureLorentz L) : IsFutureLorentz L.inverse := by
  have hi := h.isInvertible
  have hL : ∀ a b, lorentz (L.inverse a) (L.inverse b) = lorentz a b := fun a b => by
    rw [← h.1, hi.self_apply_inverse, hi.self_apply_inverse]
  refine ⟨hL, fun x hx => ?_⟩
  set a := L.inverse (‖x‖, x)
  have hn : ‖a.2‖ ^ 2 = a.1 ^ 2 := by
    have := hL (‖x‖, x) (‖x‖, x)
    rw [lorentz_null (a := (‖x‖, x)) (by simp), lorentz_apply, real_inner_self_eq_norm_sq] at this
    linarith
  have hLa : L a = (‖x‖, x) := hi.self_apply_inverse _
  have ha2 : a.2 ≠ 0 := fun h0 => hx <| by
    have h1 : a = 0 := Prod.ext (by simpa [h0] using hn.symm) h0
    exact congrArg Prod.snd (hLa.symm.trans (by rw [h1, map_zero]))
  by_contra hneg
  have h1 := h.2 (-a.2) (neg_ne_zero.2 ha2)
  have h2 : ‖-a.2‖ = -a.1 := by
    rw [norm_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (neg_nonneg.2 (not_lt.1 hneg))).1 (by rw [hn, neg_sq])
  rw [h2, show (-a.1, -a.2) = -a from rfl, map_neg, hLa] at h1
  simp only [Prod.fst_neg, Left.neg_pos_iff] at h1
  exact h1.not_ge (norm_nonneg x)

theorem radial_inverse_radial (h : IsFutureLorentz L) (x : Coord 3) :
    radial L.inverse (radial L x) = x :=
  radial_left_inverse h.isInvertible.inverse_apply_self h.null x

theorem radial_radial_inverse (h : IsFutureLorentz L) (x : Coord 3) :
    radial L (radial L.inverse x) = x :=
  radial_left_inverse h.isInvertible.self_apply_inverse h.inverse.null x

end IsFutureLorentz

section

variable {P : Type*} {L : P → (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)} {p : P × Coord 3}

/-- The radial extensions depend continuously on the Lorentz maps. -/
theorem continuousAt_radial [TopologicalSpace P] (hL : ContinuousAt L p.1)
    (h : ∀ᶠ s in 𝓝 p.1, IsFutureLorentz (L s)) :
    ContinuousAt (fun q : P × Coord 3 => radial (L q.1) q.2) p := by
  obtain ⟨s, x⟩ := p
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : radial (L s) (0 : Coord 3) = 0 := by simp [radial]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm' ?_
      (by simpa using (continuous_snd.norm.tendsto (s, (0 : Coord 3))) :
        Tendsto (fun q : P × Coord 3 => ‖q.2‖) (𝓝 (s, 0)) (𝓝 0))
    filter_upwards [continuousAt_fst.eventually h] with q hq using (norm_radial hq.null q.2).le
  · have hc : ContinuousAt (fun q : P × Coord 3 => L q.1 (‖q.2‖, q.2)) (s, x) :=
      (hL.comp continuousAt_fst).clm_apply (by fun_prop)
    exact (continuousAt_snd.norm.div hc.fst (h.self_of_nhds.null x hx).1.ne').smul hc.snd

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Off the origin the radial extensions depend smoothly on the Lorentz maps. -/
theorem contDiffAt_radial {n : WithTop ℕ∞} (hL : ContDiffAt ℝ n L p.1)
    (h : IsFutureLorentz (L p.1)) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ n (fun q : P × Coord 3 => radial (L q.1) q.2) p := by
  have hn : ContDiffAt ℝ n (fun q : P × Coord 3 => ‖q.2‖) p := contDiffAt_snd.norm ℝ hp
  have hc : ContDiffAt ℝ n (fun q : P × Coord 3 => L q.1 (‖q.2‖, q.2)) p :=
    (hL.comp p contDiffAt_fst).clm_apply (hn.prodMk contDiffAt_snd)
  exact (hn.div hc.fst (h.null _ hp).1.ne').smul hc.snd

end

variable {P : Type*} {L : P → (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)}

/-- The radial extensions of a family of Lorentz maps, with its parameters. -/
def radialHomeomorph [TopologicalSpace P] (hL : Continuous L) (h : ∀ s, IsFutureLorentz (L s)) :
    P × Coord 3 ≃ₜ P × Coord 3 where
  toFun p := (p.1, radial (L p.1) p.2)
  invFun p := (p.1, radial (L p.1).inverse p.2)
  left_inv p := Prod.ext rfl ((h p.1).radial_inverse_radial p.2)
  right_inv p := Prod.ext rfl ((h p.1).radial_radial_inverse p.2)
  continuous_toFun := continuous_fst.prodMk <| continuous_iff_continuousAt.2 fun _ =>
    continuousAt_radial hL.continuousAt (.of_forall h)
  continuous_invFun := continuous_fst.prodMk <| continuous_iff_continuousAt.2 fun p =>
    continuousAt_radial (L := fun s => (L s).inverse) (ContinuousAt.comp
      ((h p.1).isInvertible.contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)).continuousAt
      hL.continuousAt) (.of_forall fun s => (h s).inverse)

/-- For a smooth family they form a diffeomorphism off the origins. -/
theorem isLocalDiffeomorphAt_radialHomeomorph [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hL : ContDiff ℝ ∞ L) (h : ∀ s, IsFutureLorentz (L s)) {p : P × Coord 3} (hp : p.2 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × Coord 3) 𝓘(ℝ, P × Coord 3) ∞
      (radialHomeomorph hL.continuous h) p := by
  have ho : IsOpen {q : P × Coord 3 | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have h0 : ∀ {L} (_ : IsFutureLorentz L) {x}, x ≠ 0 → radial L x ≠ 0 := fun hL x hx => by
    rwa [← norm_ne_zero_iff, norm_radial hL.null, norm_ne_zero_iff]
  refine ⟨{ (radialHomeomorph hL.continuous h).toEquiv.toPartialEquiv with
    source := {q | q.2 ≠ 0}
    target := {q | q.2 ≠ 0}
    map_source' := fun q hq => h0 (h q.1) hq
    map_target' := fun q hq => h0 (h q.1).inverse hq
    left_inv' := fun q _ => (radialHomeomorph hL.continuous h).left_inv q
    right_inv' := fun q _ => (radialHomeomorph hL.continuous h).right_inv q
    open_source := ho
    open_target := ho
    contMDiffOn_toFun := ContDiffOn.contMDiffOn fun q hq =>
      (contDiffAt_fst.prodMk (contDiffAt_radial hL.contDiffAt (h q.1) hq)).contDiffWithinAt
    contMDiffOn_invFun := ContDiffOn.contMDiffOn fun q hq =>
      (contDiffAt_fst.prodMk (contDiffAt_radial (L := fun s => (L s).inverse)
        ((h q.1).isInvertible.contDiffAt_map_inverse.comp q.1 hL.contDiffAt)
        (h q.1).inverse hq)).contDiffWithinAt }, hp, fun _ _ => rfl⟩

end WebFoams
