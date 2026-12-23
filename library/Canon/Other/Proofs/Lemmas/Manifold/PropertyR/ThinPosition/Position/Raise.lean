import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.Flow
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Nudge
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Raising a height on the three-sphere by a small function

Near a compact set of regular points of a function on the three-sphere a small function supported
in the set is added to it by an orientation preserving diffeomorphism of the sphere, which fixes
the points where the small function vanishes.

## Main results

* `Canon.exists_forall_small_raise`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace Canon

/-- A small function supported in a compact set of regular points of `h` is added to `h` by an
orientation preserving diffeomorphism, which fixes its zeros and keeps the set in a given
neighbourhood and moves no point as far as a given distance. -/
theorem exists_forall_small_raise {h : SphereThree → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {C W : Set SphereThree} (hC : IsCompact C)
    (hW : IsOpen W) (hCW : C ⊆ W) (hreg : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : (x : SphereThree) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x ↦ (⟨x, v x⟩ : TangentBundle (𝓡 3) SphereThree)) ∧
      ∃ η > 0, ∀ δ : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ → (∀ x ∉ C, δ x = 0) →
        (∀ x, |δ x| < η ∧ |fieldDeriv δ v x| < η) →
        ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
          IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
          (∀ x, δ x = 0 → D x = x) ∧ (∀ x ∈ C, D x ∈ W) ∧ (∀ x, dist (D x) x < ε) ∧
            ∀ x, h (D x) = h x + δ x := by
  obtain ⟨v, -, V, hv, -, -, hVo, hCV, hVW, hV1⟩ :=
    exists_field_mfderiv_eq_one hW hh.contMDiffOn hC hCW hreg
  obtain ⟨ψ, hψ, hψ0, hψadd, hψint⟩ := exists_flow hv
  obtain ⟨η₀, hη₀, hηV⟩ : ∃ η > 0, ∀ t : ℝ, |t| < η → ∀ p ∈ C, ψ t p ∈ V := by
    have h := hC.eventually_forall_of_forall_eventually
      (P := fun t p => ψ t p ∈ V) (x₀ := (0 : ℝ)) fun p hp =>
        hψ.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by
          show ψ 0 p ∈ V
          rw [hψ0]; exact hCV hp))
    obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨η, hη, fun t ht p hp => hh (by rwa [Real.dist_eq, sub_zero]) p hp⟩
  obtain ⟨η₁, hη₁, hηε⟩ : ∃ η > 0, ∀ t : ℝ, |t| < η → ∀ p, dist (ψ t p) p < ε := by
    have hc : Continuous fun q : ℝ × SphereThree => dist (ψ q.1 q.2) q.2 :=
      hψ.continuous.dist continuous_snd
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t p => dist (ψ t p) p < ε) (x₀ := (0 : ℝ)) fun p _ =>
        (hc.tendsto (0, p)).eventually (eventually_lt_nhds (by
          show dist (ψ 0 p) p < ε
          rw [hψ0, dist_self]; exact hε))
    obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨η, hη, fun t ht p => hh (by rwa [Real.dist_eq, sub_zero]) p (mem_univ p)⟩
  refine ⟨v, hv, min (min η₀ η₁) (1 / 2), lt_min (lt_min hη₀ hη₁) one_half_pos,
    fun d hd hdC hdη => ?_⟩
  replace hdη : ∀ p, (|d p| < min η₀ (1 / 2) ∧ |fieldDeriv d v p| < min η₀ (1 / 2)) ∧ |d p| < η₁ :=
    fun p => ⟨⟨(hdη p).1.trans_le (min_le_min_right _ (min_le_left _ _)),
      (hdη p).2.trans_le (min_le_min_right _ (min_le_left _ _))⟩,
      (hdη p).1.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  let κ : ℝ → ℝ := Real.smoothTransition
  have hκ : ∀ a : ℝ, ∃ Θ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      ∀ p, Θ p = ψ (κ a * d p) p := fun a => by
    have hk0 : 0 ≤ κ a := Real.smoothTransition.nonneg a
    have hk1 : κ a ≤ 1 := Real.smoothTransition.le_one a
    refine exists_diffeomorph_nudge hψ hψ0 hψadd hψint (δ := fun p => κ a * d p)
      (contMDiff_const.mul hd) (B := η₀) (fun p => ?_) fun p => ?_
    · rw [abs_mul, abs_of_nonneg hk0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans
        ((hdη p).1.1.trans_le (min_le_left _ _)).le
    · have h1 : fieldDeriv (fun q => κ a * d q) v p = κ a * fieldDeriv d v p :=
        DFunLike.congr_fun (((hd.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt.const_smul
          (κ a)).mfderiv) (v p)
      rw [h1, abs_mul, abs_of_nonneg hk0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans_lt
        ((hdη p).1.2.trans_le ((min_le_right _ _).trans (by norm_num)))
  choose Θ hΘ using hκ
  have hκ0 : κ 0 = 0 := Real.smoothTransition.zero
  have hκ1 : κ 1 = 1 := Real.smoothTransition.one
  have hfam : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × SphereThree => Θ p.1 p.2 := by
    refine (hψ.comp ((((Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst).mul
      (hd.comp contMDiff_snd)).prodMk contMDiff_snd)).congr fun p => ?_
    exact hΘ p.1 p.2
  have hΘ0 : (fun p => Θ 0 p) = id := funext fun p => by rw [hΘ, hκ0, zero_mul, hψ0]; rfl
  refine ⟨Θ 1, fun p => ?_, fun p hp => by rw [hΘ, hp, mul_zero, hψ0], fun p hp => ?_,
    fun p => by rw [hΘ, hκ1, one_mul]; exact hηε _ (hdη p).2 p, fun p => ?_⟩
  · refine preservesOrientation_family (f := fun q : ℝ × SphereThree => Θ q.1 q.2)
      (fun t => (hfam.of_le (by simp)).contMDiffAt)
      (fun t => ((Θ t).mfderivToContinuousLinearEquiv (by simp) p).bijective) _
      (ManifoldOrientation.sphere 3) ?_
    rw [hΘ0, show Θ 0 p = p from congrFun hΘ0 p]
    exact isOrientationPreserving_id _ p
  · rw [hΘ, hκ1, one_mul]
    exact hVW (hηV _ ((hdη p).1.1.trans_le (min_le_left _ _)) p hp)
  rw [hΘ, hκ1, one_mul]
  by_cases hdp : d p = 0
  · rw [hdp, hψ0, add_zero]
  have hp : p ∈ C := by_contra fun h => hdp (hdC p h)
  have hder : ∀ t ∈ Ioo (-η₀) η₀, HasDerivAt (fun s => h (ψ s p)) 1 t := fun t ht => by
    have hint := hψint p t
    refine (hasDerivAt_mfderiv_curve (f := h) (hh.mdifferentiableAt (x := ψ t p) (by simp))
      hint.mdifferentiableAt).congr_deriv ?_
    rw [hint.mfderiv]
    refine (congrArg _ (one_smul ℝ (v (ψ t p)))).trans ?_
    exact hV1 _ (hηV t (abs_lt.2 ht) p hp)
  have hcst : ∀ t ∈ Ioo (-η₀) η₀, h (ψ t p) - t = h (ψ 0 p) - 0 := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => ((hder s hs).sub (hasDerivAt_id s)).differentiableAt.differentiableWithinAt)
      (fun s hs => by simpa using ((hder s hs).sub (hasDerivAt_id s)).deriv) ht
      ⟨by linarith, hη₀⟩
  have := hcst (d p) (abs_lt.1 ((hdη p).1.1.trans_le (min_le_left _ _)))
  rw [hψ0] at this
  linarith

end Canon

end
