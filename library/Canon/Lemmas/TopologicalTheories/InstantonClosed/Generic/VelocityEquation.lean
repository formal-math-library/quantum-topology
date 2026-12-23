/-
The equation of a weighted velocity and a start point as one smooth map.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ApplyBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathMap
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The equation of a start point and a weighted velocity

A path is given by its start point `x` and a right hand side `z`: its weighted velocity is `G z`
and its points are `x + J (G z)`.  For a smooth field `N (q, y)` of a parameter and a point with
derivatives bounded on bounded sets and a bilinear map `Λ`, the derivative of `y' = N (q, y)`
in the time, weighted, and the equation of the start point form one smooth map of `(q, (x, z))`
with values in the paths and the points.  Its derivative in the unknown is triangular.

## Main results

* `FarTopology.InstantonClosed.exists_velocityEquation`: the map and its derivative.
* `FarTopology.InstantonClosed.isFredholm_of_triangular`: triangular operators.
-/

open Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

section Triangular

variable {X W L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L] {D : X × W →L[ℝ] L × X}
  {D₁ : W →L[ℝ] L} {D₂ : X →L[ℝ] X}
  (h₁ : ∀ z, D (0, z) = (D₁ z, 0)) (h₂ : ∀ x z, (D (x, z)).2 = D₂ x)

include h₁ h₂

/-- A triangular operator is onto exactly if its diagonal is, the second entry being bijective. -/
theorem surjective_of_triangular (hD₂ : Function.Bijective D₂) :
    Function.Surjective D ↔ Function.Surjective D₁ := by
  refine ⟨fun h f => ?_, fun h y => ?_⟩
  · obtain ⟨⟨x, z⟩, hxz⟩ := h (f, 0)
    have hx : x = 0 := hD₂.1 ((h₂ x z).symm.trans (by rw [hxz, map_zero]))
    rw [hx, h₁] at hxz
    exact ⟨z, congrArg Prod.fst hxz⟩
  · obtain ⟨x, hx⟩ := hD₂.2 y.2
    obtain ⟨z, hz⟩ := h (y.1 - (D (x, 0)).1)
    refine ⟨(x, z), ?_⟩
    rw [show (x, z) = (x, 0) + ((0, z) : X × W) by simp, map_add, h₁, hz]
    exact Prod.ext (by simp) (by simp [h₂, hx])

/-- **A triangular operator** with a Fredholm first and a bijective second entry is Fredholm. -/
theorem isFredholm_of_triangular [CompleteSpace X] [CompleteSpace W] [CompleteSpace L]
    (hD₁ : D₁.IsFredholm)
    (hD₂ : Function.Bijective D₂) : D.IsFredholm := by
  refine isFredholm_of_finite_ker_coker ?_ ?_
  · have := hD₁.finite_ker
    have hx : ∀ p : D.ker, p.1.1 = 0 := fun ⟨(x, z), hp⟩ =>
      hD₂.1 ((h₂ x z).symm.trans (by rw [show D (x, z) = 0 from hp, map_zero]; rfl))
    let f : D.ker →ₗ[ℝ] D₁.ker :=
      { toFun := fun p => ⟨p.1.2, by
          have h : D p.1 = 0 := p.2
          rw [show p.1 = (0, p.1.2) from Prod.ext (hx p) rfl, h₁] at h
          exact congrArg Prod.fst h⟩
        map_add' := fun p q => rfl
        map_smul' := fun c p => rfl }
    exact Module.Finite.of_injective f fun p q hpq =>
      Subtype.ext (Prod.ext ((hx p).trans (hx q).symm) (congrArg Subtype.val hpq))
  · have : FiniteDimensional ℝ (L ⧸ D₁.range) := hD₁.finite_coker
    refine Module.Finite.of_surjective (Submodule.liftQ D₁.range
      (D.range.mkQ ∘ₗ LinearMap.inl ℝ L X) ?_) fun c => ?_
    · rintro _ ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨(0, z), h₁ z⟩
    · obtain ⟨⟨f, y⟩, rfl⟩ := D.range.mkQ_surjective c
      obtain ⟨x, hx⟩ := hD₂.2 y
      refine ⟨Submodule.Quotient.mk (f - (D (x, 0)).1), ?_⟩
      refine (Submodule.Quotient.eq _).2 ⟨(-x, 0), ?_⟩
      rw [show ((-x, 0) : X × W) = -(x, 0) by simp, map_neg]
      exact Prod.ext (by simp) (by simp [h₂, hx])

end Triangular

universe v

variable {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {N : E × H → H} (hN : ContDiff ℝ ∞ N)
  (hNb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k N x‖ ≤ C)
  (Λ : H →L[ℝ] H →L[ℝ] H) (R B₀ : H →L[ℝ] H) (M₀ : ℝ →ᵇ (H →L[ℝ] H))
  (J G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))

include hN hNb

/-- **The map.**  It is smooth; its values and its derivatives are given time by time. -/
theorem exists_velocityEquation :
    ∃ F : E × (H × (ℝ →ᵇ H)) → (ℝ →ᵇ H) × H, ContDiff ℝ ∞ F ∧
      (∀ q x z t, (F (q, (x, z))).1 t = z t + M₀ t (G z t) -
        fderiv ℝ N (q, x + J (G z) t) (0, G z t) - Λ (x + J (G z) t) (G z t)) ∧
      (∀ q x z, (F (q, (x, z))).2 = x + R (B₀ x + N (q, x))) ∧
      (∀ q x z dq dx dz t, (fderiv ℝ F (q, (x, z)) (dq, (dx, dz))).1 t =
        dz t + M₀ t (G dz t) -
          (fderiv ℝ (fderiv ℝ N) (q, x + J (G z) t) (dq, dx + J (G dz) t) (0, G z t) +
            fderiv ℝ N (q, x + J (G z) t) (0, G dz t)) -
          (Λ (dx + J (G dz) t) (G z t) + Λ (x + J (G z) t) (G dz t))) ∧
      ∀ q x z dq dx dz, (fderiv ℝ F (q, (x, z)) (dq, (dx, dz))).2 =
        dx + R (B₀ dx + fderiv ℝ N (q, x) (dq, dx)) := by
  set W := E × (H × (ℝ →ᵇ H))
  set fstH : W →L[ℝ] H :=
    ContinuousLinearMap.fst ℝ H (ℝ →ᵇ H) ∘L ContinuousLinearMap.snd ℝ E _
  set vel : W →L[ℝ] (ℝ →ᵇ H) :=
    G ∘L ContinuousLinearMap.snd ℝ H (ℝ →ᵇ H) ∘L ContinuousLinearMap.snd ℝ E _
  set lin : W →L[ℝ] (ℝ →ᵇ H) :=
    (ContinuousLinearMap.id ℝ _ + mulOp M₀ ∘L G) ∘L
      ContinuousLinearMap.snd ℝ H (ℝ →ᵇ H) ∘L ContinuousLinearMap.snd ℝ E _
  let ev : ℝ → W →L[ℝ] (E × H) × H := fun t =>
    ((ContinuousLinearMap.fst ℝ E _).prod
      (fstH + BoundedContinuousFunction.evalCLM ℝ t ∘L J ∘L vel)).prod
      (BoundedContinuousFunction.evalCLM ℝ t ∘L vel)
  have hev : ∀ t (w : W), ev t w = ((w.1, fstH w + J (vel w) t), vel w t) := fun t w => rfl
  set c := 1 + (‖fstH‖ + ‖J‖ * ‖vel‖) + ‖vel‖
  have hevb : ∀ t w, ‖ev t w‖ ≤ c * ‖w‖ := fun t w => by
    have h1 := fstH.le_opNorm w
    have h2 := ((vel w).norm_coe_le_norm t).trans (vel.le_opNorm w)
    have h3 : ‖J (vel w) t‖ ≤ ‖J‖ * ‖vel‖ * ‖w‖ := by
      rw [mul_assoc]
      exact ((J (vel w)).norm_coe_le_norm t).trans (J.le_opNorm_of_le (vel.le_opNorm w))
    have h4 := (norm_add_le (fstH w) (J (vel w) t))
    rw [hev, Prod.norm_def, Prod.norm_def]
    refine max_le (max_le ?_ ?_) ?_ <;>
      nlinarith [norm_fst_le w, norm_nonneg fstH, norm_nonneg vel, norm_nonneg w,
        mul_nonneg (norm_nonneg J) (norm_nonneg vel)]
  have hevc : ∀ w, Continuous fun t => ev t w := fun w => by
    simp only [hev]
    exact (continuous_const.prodMk (continuous_const.add (J (vel w)).continuous)).prodMk
      (vel w).continuous
  -- the two terms at one time
  obtain ⟨hf₁, hf₁d, hf₁b⟩ := contDiff_clmApply_bound
    (f := fun p : (E × H) × H => fderiv ℝ N p.1)
    (g := (ContinuousLinearMap.inr ℝ E H ∘L ContinuousLinearMap.snd ℝ (E × H) H))
    ((hN.fderiv_right (by simp)).comp contDiff_fst) (ContinuousLinearMap.contDiff _)
    (fun k r => by
      obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_fderiv hNb k r
      refine ⟨C, fun p hp => ?_⟩
      rw [show (fun p : (E × H) × H => fderiv ℝ N p.1) =
        fderiv ℝ N ∘ ContinuousLinearMap.fst ℝ (E × H) H from rfl,
        (ContinuousLinearMap.fst ℝ (E × H) H).iteratedFDeriv_comp_right
          (hN.fderiv_right (m := ∞) (by simp)) p (by exact_mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
          fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _)).trans ?_)
      exact hC _ ((norm_fst_le p).trans hp))
    (exists_bound_iteratedFDeriv_clm _)
  obtain ⟨hf₂, hf₂d, hf₂b⟩ := contDiff_clmApply_bound
    (f := (Λ ∘L ContinuousLinearMap.snd ℝ E H ∘L ContinuousLinearMap.fst ℝ (E × H) H))
    (g := ContinuousLinearMap.snd ℝ (E × H) H) (ContinuousLinearMap.contDiff _)
    (ContinuousLinearMap.contDiff _) (exists_bound_iteratedFDeriv_clm _)
    (exists_bound_iteratedFDeriv_clm _)
  obtain ⟨F₁, hF₁, hF₁v, hF₁d, -⟩ := exists_contDiff_pathMap (ev := ev) hevb hevc
    (fun _ => hf₁) (fun n => (hf₁.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      continuous_snd) fun n r => (hf₁b n r).imp fun C hC _ => hC
  obtain ⟨F₂, hF₂, hF₂v, hF₂d, -⟩ := exists_contDiff_pathMap (ev := ev) hevb hevc
    (fun _ => hf₂) (fun n => (hf₂.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      continuous_snd) fun n r => (hf₂b n r).imp fun C hC _ => hC
  set P : W →L[ℝ] E × H := (ContinuousLinearMap.fst ℝ E _).prod fstH
  set F : W → (ℝ →ᵇ H) × H := fun w => (lin w - F₁ w - F₂ w,
    fstH w + R (B₀ (fstH w) + N (P w))) with hFdef
  have hs : ContDiff ℝ ∞ fun w : W => fstH w + R (B₀ (fstH w) + N (P w)) :=
    fstH.contDiff.add (R.contDiff.comp ((B₀.contDiff.comp fstH.contDiff).add
      (hN.comp P.contDiff)))
  have hd : ∀ w v : W, fderiv ℝ F w v = (lin v - fderiv ℝ F₁ w v - fderiv ℝ F₂ w v,
      fstH v + R (B₀ (fstH v) + fderiv ℝ N (P w) (P v))) := fun w v => by
    have h1 := ((lin.hasFDerivAt (x := w)).sub
      (hF₁.differentiable (by simp) w).hasFDerivAt).sub
        (hF₂.differentiable (by simp) w).hasFDerivAt
    have h2 := (fstH.hasFDerivAt (x := w)).add ((R.hasFDerivAt).comp w
      (((B₀ ∘L fstH).hasFDerivAt (x := w)).add
        (((hN.differentiable (by simp) (P w)).hasFDerivAt).comp w P.hasFDerivAt)))
    rw [show fderiv ℝ F w = _ from (h1.prodMk h2).fderiv]
    rfl
  refine ⟨F, ((lin.contDiff.sub hF₁).sub hF₂).prodMk hs, fun q x z t => ?_, fun q x z => rfl,
    fun q x z dq dx dz t => ?_, fun q x z dq dx dz => ?_⟩
  · simp only [hFdef, BoundedContinuousFunction.coe_sub, Pi.sub_apply, hF₁v, hF₂v, hev]
    rfl
  · rw [hd]
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hF₁d, hF₂d, hf₁d, hf₂d, hev]
    rw [fderiv_fun_comp, fderiv_fst, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.fderiv]
    · rfl
    · exact (hN.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
    · exact differentiableAt_fst
  · rw [hd]
    rfl

end FarTopology.InstantonClosed

end
