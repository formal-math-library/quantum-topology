/-
Finitely many constants near a line bundle.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscChart

/-!
# Constants near a line bundle

The unit sections of the line bundle `v s = s n` that come from constants exist near every point,
where the constant is near the line. Finitely many constants are enough.

## Main result

* `SeibergWitten.VortexSurface.exists_lineConstants`: finitely many constants, with a partition of
  unity whose derivatives are bounded.
-/

open Manifold Set SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- **Finitely many constants** are near a line bundle, with a partition of unity that has bounded
derivatives. -/
theorem exists_lineConstants (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) :
    ∃ (n : ℕ) (c : Fin n → ℍ[ℝ]) (γ : Fin n → ℝ → Y → ℝ), (∀ a, ‖c a‖ = 1) ∧
      (∀ a, HasBoundedDerivs e (γ a)) ∧ (∀ a t y, 0 ≤ γ a t y) ∧ (∀ t y, ∑ a, γ a t y = 1) ∧
      ∀ a t y, γ a t y ≠ 0 → ‖alphaPart (v t y) (direction he u y) (c a) - c a‖ ≤ 1 / 5 := by
  obtain ⟨T, hT, hTf, hcov⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1 / 10)
  let ε := hTf.toFinset.equivFin
  let c (a : Fin hTf.toFinset.card) : ℍ[ℝ] := ε.symm a
  let g (a : Fin hTf.toFinset.card) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
    Real.smoothTransition (2 - 50 * ‖alphaMap q.1 q.2 (c a) - c a‖ ^ 2)
  have hg (a) : ContDiff ℝ ∞ (g a) := Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (((contDiff_alphaMap.clm_apply contDiff_const).sub
      contDiff_const).norm_sq ℝ)))
  have h0 (a q) : 0 ≤ g a q := Real.smoothTransition.nonneg _
  have h1 (a q) : 0 ≤ 1 - g a q := sub_nonneg.2 (Real.smoothTransition.le_one _)
  let γ (a : Fin hTf.toFinset.card) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
    g a q * ∏ b with b < a, (1 - g b q)
  have hq := hv.prodMk he (hasBoundedDerivs_const he hn)
  refine ⟨_, c, fun a t y => γ a (v t y, direction he u y), fun a => ?_, fun a => hq.comp he
    (Φ := γ a) ((hg a).mul (contDiff_prod fun b _ => contDiff_const.sub (hg b))),
      fun a t y => mul_nonneg (h0 a _) (Finset.prod_nonneg fun b _ => h1 b _), fun t y => ?_,
        fun a t y ha => ?_⟩
  · exact mem_sphere_zero_iff_norm.1 (hT (hTf.mem_toFinset.1 (ε.symm a).2))
  · have h2 := Finset.prod_one_sub_ordered Finset.univ fun a => g a (v t y, direction he u y)
    obtain ⟨s, hs1, hs⟩ := exists_norm_eq_one_and_imQ_mul_eq (hv1 t y) (hn1 y)
    obtain ⟨x, hx, hxs⟩ := mem_iUnion₂.1 (hcov (mem_sphere_zero_iff_norm.2 hs1))
    have h3 : g (ε ⟨x, hTf.mem_toFinset.2 hx⟩) (v t y, direction he u y) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h3 : alphaMap (v t y) (direction he u y) s = s :=
        (isProj_alphaMap (hv1 t y) (hn1 y)).map_id s hs
      have h4 : alphaMap (v t y) (direction he u y) x - x =
          -betaPart (v t y) (direction he u y) (x - s) := by
        have h5 := alphaPart_add_betaPart (v t y) (direction he u y) (x - s)
        rw [show alphaPart (v t y) (direction he u y) (x - s) = _ from
          map_sub (alphaMap (v t y) (direction he u y)) x s, h3] at h5
        rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 h5]
        abel
      have h5 : ‖x - s‖ < 1 / 10 := by rwa [← dist_eq_norm, dist_comm]
      have h6 := norm_sq_eq (φ := x - s) (hv1 t y) (hn1 y)
      have h7 : c (ε ⟨x, hTf.mem_toFinset.2 hx⟩) = x := by simp [c]
      simp only [h7, h4, norm_neg]
      nlinarith [sq_nonneg ‖alphaPart (v t y) (direction he u y) (x - s)‖, norm_nonneg (x - s)]
    rw [Finset.prod_eq_zero (Finset.mem_univ _) (by rw [h3, sub_self])] at h2
    exact (sub_eq_zero.1 h2.symm).symm
  · by_contra h2
    refine ha (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _)
    have h3 : 1 / 5 < ‖alphaPart (v t y) (direction he u y) (c a) - c a‖ := not_le.1 h2
    show 2 - 50 * ‖alphaPart (v t y) (direction he u y) (c a) - c a‖ ^ 2 ≤ 0
    nlinarith

end SeibergWitten.VortexSurface
