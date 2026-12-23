/-
The time of existence of a Ricci flow with positive scalar curvature.
-/
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars

/-!
# The time of existence

* `Riemannian.time_le_of_le_scal`: a Ricci flow on a closed three-manifold on `[0, T)` whose
  scalar curvature is initially at least `ρ > 0` has `T ≤ 3 / (2 ρ)`.
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Riemannian

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ρ : ℝ}

/-- The scalar curvature blows up by the time `3 / (2 ρ)` if it is initially at least `ρ > 0`. -/
theorem time_le_of_le_scal [Nonempty M] (hg : IsRicciFlowOn g (Ico 0 T)) (hρ : 0 < ρ)
    (h0 : ∀ x, ρ ≤ Global.scal (g 0) x) : T ≤ 3 / (2 * ρ) := by
  by_contra! h
  have hb : 0 < 3 / (2 * ρ) := by positivity
  have hsub : Icc 0 (3 / (2 * ρ)) ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt h⟩
  have key := MaximumPrinciple.mul_sub_lt_one_of_riccati (c := 2 / 3) (m := ρ)
    (u := fun s x => Global.scal (g s) x)
    (u' := fun s x => Global.lap (g s) (Global.scal (g s)) x + 2 * Global.ricNormSq (g s) x)
    (by norm_num) hρ (hg.continuousOn_scal.mono (prod_mono hsub subset_rfl))
    (fun s hs x => (hg.hasDerivWithinAt_scal (hsub ⟨hs.1.le, hs.2⟩) x).mono
      fun r hr => hsub ⟨hr.1, hr.2.trans hs.2⟩)
    (fun s _ x hx => by
      have := Global.le_deriv_scal_of_isMin (g s) (n := 3) (by norm_num)
        ((Global.contMDiff_scal (g s) x).of_le (WithTop.coe_le_coe.2 le_top)) hx
      norm_num at this ⊢
      exact this)
    h0
  field_simp at key
  norm_num at key

end Riemannian
