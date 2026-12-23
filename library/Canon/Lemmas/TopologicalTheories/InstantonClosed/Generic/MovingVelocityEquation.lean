/-
The equation of a start point and a weighted velocity with a moving principal part as one map.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The equation of a velocity with a moving principal part

When the principal part of the equation of the velocity moves with the time there is no Green
operator: the unknown is a start point `x` and a member `w` of a space, as the graph of the weak
equation, which gives the velocity `vel w`, the value `rhs w` of the principal part on it and the
primitive `pri w`, which may lie in a space `Y` of more regularity.  The points are `x + pri w`.
For a field `Θ t (q, (y, v))` of the parameter, the point and the velocity, with derivatives
bounded on bounded sets uniformly in the time, the equation `rhs w = Θ` and the equation of the
start point form one smooth map of `(q, (x, w))`.

## Main results

* `FarTopology.InstantonClosed.timeMap_members`: fields from maps of the time and the position.
* `FarTopology.InstantonClosed.exists_movingVelocityEquation`: the map and its derivative.
-/

open Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

universe v

variable {E Y H : Type v} {W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W] {Θ : ℝ → E × (Y × H) → H}
  {N : E × Y → H}

omit [CompleteSpace H] in
/-- The members of a map smooth in the time and the position with derivatives bounded while the
position is bounded: smooth, with derivatives jointly continuous and bounded uniformly in the
time. -/
theorem timeMap_members {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ξ : ℝ × Z → H}
    (hΞ : ContDiff ℝ ∞ Ξ)
    (hb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Z, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Ξ z‖ ≤ C) :
    (∀ t, ContDiff ℝ ∞ fun z => Ξ (t, z)) ∧
      (∀ n, Continuous fun p : ℝ × Z => iteratedFDeriv ℝ n (fun z => Ξ (p.1, z)) p.2) ∧
      ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ t z, ‖z‖ ≤ R →
        ‖iteratedFDeriv ℝ n (fun z => Ξ (t, z)) z‖ ≤ C := by
  have heq : ∀ n t z, iteratedFDeriv ℝ n (fun z => Ξ (t, z)) z =
      (iteratedFDeriv ℝ n Ξ (t, z)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ ℝ Z := fun n t z => by
    rw [show (fun z => Ξ (t, z)) = (fun p => Ξ ((t, 0) + p)) ∘ ContinuousLinearMap.inr ℝ ℝ Z from
        funext fun y => by simp,
      (ContinuousLinearMap.inr ℝ ℝ Z).iteratedFDeriv_comp_right
        (f := fun p => Ξ ((t, 0) + p)) (hΞ.comp (contDiff_const.add contDiff_id)) z (i := n)
        (WithTop.coe_le_coe.2 le_top),
      iteratedFDeriv_comp_add_left n]
    simp
  refine ⟨fun t => hΞ.comp (contDiff_prodMk_right t), fun n => ?_, fun n R => ?_⟩
  · simp only [heq]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := H)
      fun _ : Fin n => ContinuousLinearMap.inr ℝ ℝ Z).continuous.comp
      (hΞ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
  · obtain ⟨C, hC⟩ := hb n R
    refine ⟨C, fun t z hz => ?_⟩
    rw [heq]
    exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ Z))).trans (hC (t, z) hz)

/-- **The map.**  It is smooth; its values and its derivatives are given time by time. -/
theorem exists_movingVelocityEquation (hΘ : ∀ t, ContDiff ℝ ∞ (Θ t))
    (hΘc : ∀ n, Continuous fun p : ℝ × (E × (Y × H)) => iteratedFDeriv ℝ n (Θ p.1) p.2)
    (hΘb : ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ t z, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ n (Θ t) z‖ ≤ C)
    (hN : ContDiff ℝ ∞ N) (R : H →L[ℝ] Y) (B₀ : Y →L[ℝ] H) (pri : W →L[ℝ] (ℝ →ᵇ Y))
    (vel rhs : W →L[ℝ] (ℝ →ᵇ H)) :
    ∃ F : E × (Y × W) → (ℝ →ᵇ H) × Y, ContDiff ℝ ∞ F ∧
      (∀ q x w t, (F (q, (x, w))).1 t = rhs w t - Θ t (q, (x + pri w t, vel w t))) ∧
      (∀ q x w, (F (q, (x, w))).2 = x + R (B₀ x + N (q, x))) ∧
      (∀ q x w dq dx dw t, (fderiv ℝ F (q, (x, w)) (dq, (dx, dw))).1 t = rhs dw t -
        fderiv ℝ (Θ t) (q, (x + pri w t, vel w t)) (dq, (dx + pri dw t, vel dw t))) ∧
      ∀ q x w dq dx dw, (fderiv ℝ F (q, (x, w)) (dq, (dx, dw))).2 =
        dx + R (B₀ dx + fderiv ℝ N (q, x) (dq, dx)) := by
  set fstY : E × (Y × W) →L[ℝ] Y :=
    ContinuousLinearMap.fst ℝ Y W ∘L ContinuousLinearMap.snd ℝ E _
  set sndW : E × (Y × W) →L[ℝ] W :=
    ContinuousLinearMap.snd ℝ Y W ∘L ContinuousLinearMap.snd ℝ E _
  set velP : E × (Y × W) →L[ℝ] (ℝ →ᵇ H) := vel ∘L sndW
  set priP : E × (Y × W) →L[ℝ] (ℝ →ᵇ Y) := pri ∘L sndW
  let ev : ℝ → E × (Y × W) →L[ℝ] E × (Y × H) := fun t =>
    (ContinuousLinearMap.fst ℝ E _).prod
      ((fstY + BoundedContinuousFunction.evalCLM ℝ t ∘L priP).prod
        (BoundedContinuousFunction.evalCLM ℝ t ∘L velP))
  have hev : ∀ t (p : E × (Y × W)), ev t p = (p.1, (fstY p + priP p t, velP p t)) :=
    fun t p => rfl
  set c := 1 + (‖fstY‖ + ‖priP‖) + ‖velP‖
  have hevb : ∀ t p, ‖ev t p‖ ≤ c * ‖p‖ := fun t p => by
    have h1 := fstY.le_opNorm p
    have h2 := ((velP p).norm_coe_le_norm t).trans (velP.le_opNorm p)
    have h3 := ((priP p).norm_coe_le_norm t).trans (priP.le_opNorm p)
    have h4 := norm_add_le (fstY p) (priP p t)
    rw [hev, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_) <;>
      nlinarith [norm_fst_le p, norm_nonneg fstY, norm_nonneg velP, norm_nonneg p,
        norm_nonneg priP]
  have hevc : ∀ p, Continuous fun t => ev t p := fun p => by
    simp only [hev]
    exact continuous_const.prodMk
      ((continuous_const.add (priP p).continuous).prodMk (velP p).continuous)
  obtain ⟨F₁, hF₁, hF₁v, hF₁d, -⟩ := exists_contDiff_pathMap (ev := ev) hevb hevc hΘ hΘc hΘb
  set P : E × (Y × W) →L[ℝ] E × Y := (ContinuousLinearMap.fst ℝ E _).prod fstY
  set lin : E × (Y × W) →L[ℝ] (ℝ →ᵇ H) := rhs ∘L sndW
  set F : E × (Y × W) → (ℝ →ᵇ H) × Y :=
    fun p => (lin p - F₁ p, fstY p + R (B₀ (fstY p) + N (P p))) with hFdef
  have hd : ∀ p v, fderiv ℝ F p v = (lin v - fderiv ℝ F₁ p v,
      fstY v + R (B₀ (fstY v) + fderiv ℝ N (P p) (P v))) := fun p v => by
    have h1 := (lin.hasFDerivAt (x := p)).sub (hF₁.differentiable (by simp) p).hasFDerivAt
    have h2 := (fstY.hasFDerivAt (x := p)).add (R.hasFDerivAt.comp p
      (((B₀ ∘L fstY).hasFDerivAt (x := p)).add
        ((hN.differentiable (by simp) (P p)).hasFDerivAt.comp p P.hasFDerivAt)))
    rw [show fderiv ℝ F p = _ from (h1.prodMk h2).fderiv]
    rfl
  refine ⟨F, (ContDiff.sub (n := ∞) lin.contDiff hF₁).prodMk (fstY.contDiff.add
      (R.contDiff.comp ((B₀.contDiff.comp fstY.contDiff).add (hN.comp P.contDiff)))),
    fun q x w t => ?_, fun q x w => rfl, fun q x w dq dx dw t => ?_,
    fun q x w dq dx dw => by rw [hd]; rfl⟩
  · simp only [hFdef, BoundedContinuousFunction.coe_sub, Pi.sub_apply, hF₁v, hev]
    rfl
  · rw [hd]
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hF₁d, hev]
    rfl

end FarTopology.InstantonClosed

end
