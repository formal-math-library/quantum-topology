import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.Word
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow

/-!
# The axis along a closed word

The axis of the coordinates along a point of a single cycle is the link of the strand system,
started at that point. For a closed word it is a knot in general position whose blackboard field
links it as often as the writhe of the closure diagram.

## Main results

* `Canon.StrandSystem.isShadowImmersed_frameAlong`: the axis has an immersed shadow.
* `Canon.BraidWord.hasPushOffLinking_frameAlong`: its blackboard field links by the writhe.
* `Canon.BraidWord.exists_simple_parameter_frameAlong`: its shadow has a simple point.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Real Topology

namespace Canon

namespace StrandSystem

variable {n : ℕ} (P : StrandSystem n) {i : Fin n} (hi : minimalPeriod P.perm i = n)

include hi

/-- The axis along a point of a single cycle is the only curve of the link, started at that
point. -/
theorem exists_curve_eq_frameAlong :
    P.toLink.IsKnot ∧ ∃ (j : Fin P.toLink.numComponents) (δ : ℝ),
      ∀ x, P.frameAlong i x 0 = P.toLink.curve j (x + δ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hone : ∀ c : P.Component, c = Quotient.mk _ i := fun c => by
    obtain ⟨k, hk⟩ := P.exists_pow_apply_eq hi c.out
    rw [← Quotient.out_eq c]
    exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨k, by rw [zpow_natCast, hk]⟩)
  have : Unique P.Component := ⟨⟨Quotient.mk _ i⟩, hone⟩
  refine ⟨Nat.card_unique, P.componentEquiv default, ?_⟩
  obtain ⟨m, hm⟩ := P.exists_pow_apply_eq hi (default : P.Component).out
  have hturn : P.turnCount default = n := by
    rw [turnCount, ← hm, ← Equiv.Perm.iterate_eq_pow,
      minimalPeriod_apply_iterate (P.perm.injective.mem_periodicPts i), hi]
  refine ⟨((-m : ℤ) : ℝ) / n, fun x => ?_⟩
  rw [P.curve_componentEquiv, sweptCurve, hturn, mul_add, mul_div_cancel₀ _ hn.ne', sweep_add_int,
    P.point_add_intCast, frameAlong, map_zero, add_zero, zpow_neg, zpow_natCast,
    show (P.perm ^ m)⁻¹ (default : P.Component).out = i from
      Equiv.Perm.inv_eq_iff_eq.2 hm.symm]

/-- The axis along a point of a single cycle has an immersed shadow. -/
theorem isShadowImmersed_frameAlong : IsShadowImmersed fun x => P.frameAlong i x 0 := by
  have hG := P.isFrameMap_frameAlong hi
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hc : ContDiff ℝ ∞ fun x => P.frameAlong i x 0 :=
    (P.contDiff_frameAlong i).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hc, fun x => hG.periodic x 0, fun t => ?_⟩
  set d := deriv (fun x => P.frameAlong i x 0) t
  have hk : ∀ k : Fin 3, HasDerivAt (fun u => P.frameAlong i u 0 k) (d k) t := fun k => by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt
  have hd : Differentiable ℝ fun u => P.point i ((n : ℝ) * u) :=
    ((P.contDiff i).differentiable (by simp)).comp (differentiable_id.const_mul _)
  have hcross := planeCross_deriv_sweep hd n t
  have hfun : (fun u => (P.frameAlong i u 0 0, P.frameAlong i u 0 1)) = fun u : ℝ =>
      (sweep (n * u) (P.point i (n * u)) 0, sweep (n * u) (P.point i (n * u)) 1) := by
    simp [frameAlong, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  rw [← hfun, ((hk 0).prodMk (hk 1)).deriv] at hcross
  by_contra hle
  have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have hpos : 0 < Real.exp (-(P.point i (n * t)).1) ^ 2 * (2 * π * n) := by positivity
  simp only [Link.planeCross, h0, h1, mul_zero, sub_self] at hcross
  linarith

end StrandSystem

/-- Where a knot in general position is started does not change the linking of its blackboard
field. -/
theorem LinkDiagram.IsProjectionOf.hasPushOffLinking_shift {D : LinkDiagram} {L : Link}
    (hD : D.IsProjectionOf L) (hL : L.IsKnot) (j : Fin L.numComponents) (δ : ℝ) {γ : ℝ → _}
    (hγ : γ = fun x => L.curve j (x + δ)) :
    HasPushOffLinking γ (blackboardField γ) D.writhe := by
  subst hγ
  set B := L.blackboard hD.1.immersed
  have h : HasPushOffLinking (L.curve j) (blackboardField (L.curve j)) (B.framingNumber j) :=
    B.hasPushOffLinking_framingNumber j
  rw [hD.framingNumber_blackboard_eq_writhe hL j] at h
  have hframe : IsFraming (L.curve j) (blackboardField (L.curve j)) := B.isFraming j
  have hfr : ∀ u : ℝ, IsFraming (fun x => L.curve j (x + u * δ))
      (fun x => blackboardField (L.curve j) (x + u * δ)) := fun u => by
    refine ⟨hframe.smooth.comp (contDiff_id.add contDiff_const), fun x => ?_, fun t c hc => ?_⟩
    · show blackboardField (L.curve j) (x + 1 + u * δ) = _
      rw [add_right_comm]
      exact hframe.periodic _
    · rw [deriv_comp_add_const] at hc
      exact hframe.ne_smul_deriv (t + u * δ) c hc
  have hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + p.1 * δ :=
    contDiff_snd.add (contDiff_fst.mul contDiff_const)
  have h' := HasPushOffLinking.of_family (Γ := fun u x => L.curve j (x + u * δ))
    (W := fun u x => blackboardField (L.curve j) (x + u * δ))
    ((L.smooth j).comp hΓ) (hframe.smooth.comp hΓ)
    (fun u x => by
      show L.curve j (x + 1 + u * δ) = L.curve j (x + u * δ)
      rw [add_right_comm]
      exact L.periodic j _)
    (fun u s t e => by
      obtain ⟨k, hk⟩ := (L.eq_imp j j _ _ e).2
      exact ⟨k, by linarith⟩)
    (fun u t => by
      rw [deriv_comp_add_const]
      exact L.deriv_ne_zero j _)
    hfr (by simpa using h)
  simp only [one_mul] at h'
  convert h' using 2 with x
  simp only [blackboardField, deriv_comp_add_const]

namespace BraidWord

open StrandSystem

variable {n : ℕ} (w : BraidWord n) (hw : w.closureDiagram.IsKnotDiagram) (hn : 0 < n)

include hw

/-- The axis along a closed word is linked by its blackboard field as often as the writhe of the
closure diagram. -/
theorem hasPushOffLinking_frameAlong :
    HasPushOffLinking (fun x => (closedSystem w).frameAlong ⟨0, hn⟩ x 0)
      (blackboardField fun x => (closedSystem w).frameAlong ⟨0, hn⟩ x 0)
      w.closureDiagram.writhe := by
  obtain ⟨hknot, j, δ, hδ⟩ :=
    exists_curve_eq_frameAlong (closedSystem w) (i := ⟨0, hn⟩) (minimalPeriod_track_perm hw _)
  exact w.isProjectionOf_closedLink.hasPushOffLinking_shift hknot j δ (funext hδ)

/-- The shadow of the axis along a closed word passes once through some point. -/
theorem exists_simple_parameter_frameAlong :
    ∃ t₀ : ℝ, ∀ s, (closedSystem w).frameAlong ⟨0, hn⟩ s 0 0 =
        (closedSystem w).frameAlong ⟨0, hn⟩ t₀ 0 0 →
      (closedSystem w).frameAlong ⟨0, hn⟩ s 0 1 = (closedSystem w).frameAlong ⟨0, hn⟩ t₀ 0 1 →
      ∃ k : ℤ, s = t₀ + k := by
  obtain ⟨-, j, δ, hδ⟩ :=
    exists_curve_eq_frameAlong (closedSystem w) (i := ⟨0, hn⟩) (minimalPeriod_track_perm hw _)
  have hp : w.closureDiagram.IsProjectionOf (closedSystem w).toLink := w.isProjectionOf_closedLink
  obtain ⟨t₀, ht₀⟩ := hp.1.exists_simple_parameter j
  refine ⟨t₀ - δ, fun s h0 h1 => ?_⟩
  simp only [hδ, sub_add_cancel] at h0 h1
  obtain ⟨k, hk⟩ := ht₀ (s + δ) (by simp [Link.shadow, h0, h1])
  exact ⟨k, by linarith⟩

end BraidWord

end Canon

end
