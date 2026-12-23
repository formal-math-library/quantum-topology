/-
Lambda lengths of the decorations of one metric, with a single puncture.
-/
import Canon.Lemmas.Teichmuller.HorocycleScaling
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates

/-!
# Lambda lengths over one point of Teichmüller space

## Main results

* `Teichmuller.exists_point_lambdaLength`: every positive vector is one of lambda lengths.
* `Teichmuller.exists_smul_lambdaLength`: with a single puncture, the decorations of one metric
  have proportional lambda lengths.
-/

open Topology Set

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E : Type*}

/-- Every vector with positive entries consists of the lambda lengths of a decorated point. -/
theorem exists_point_lambdaLength (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    ∃ x : DecoratedSpace ι,
      (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = y := by
  obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength hS T
  refine ⟨Φ.symm fun e => ⟨y e, hy e⟩, funext fun e => ?_⟩
  rw [← hΦ, Φ.apply_symm_apply]

/-- With a single puncture, two decorated points over one point have proportional lambda
lengths. -/
theorem exists_smul_lambdaLength (hS : Surface.IsPuncturedSurface ι g 1)
    (T : Surface.IdealTriangulation S F E) {x x' : DecoratedSpace ι}
    (h : x'.forget = x.forget) :
    ∃ c : ℝ, ∀ e, Real.exp (DecoratedSpace.signedLength x' (T.edgeSet e) / 2) =
      c * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) := by
  obtain ⟨a, ha⟩ := ncard_eq_one.1 hS.2.2.2
  let q : Puncture ι := ⟨a, by rw [← mem_compl_iff, ha]; exact mem_singleton a⟩
  have huniq : ∀ v : Puncture ι, v = q := fun v => Subtype.ext (by
    have := v.2
    rwa [← mem_compl_iff, ha] at this)
  obtain ⟨-, hlen, -⟩ := exists_homeomorph_lambdaLength hS T
  refine ⟨(x.horocycleLength q : ℝ) / x'.horocycleLength q, fun e => ?_⟩
  obtain ⟨b, q₀, q₁, -, -, -, -, hch⟩ := (hlen x e).1.exists_change
  rw [← (hlen x' e).2 _ (hch x' h), huniq q₀, huniq q₁]
  set h₀ := (x.horocycleLength q : ℝ) with hh₀
  set k₀ := (x'.horocycleLength q : ℝ) with hk₀
  rw [show ∀ δ : ℝ, (δ + Real.log h₀ + Real.log h₀ - Real.log k₀ - Real.log k₀) / 2 =
      (Real.log h₀ - Real.log k₀) + δ / 2 from fun δ => by ring, Real.exp_add, Real.exp_sub,
    Real.exp_log (x.horocycleLength q).2, Real.exp_log (x'.horocycleLength q).2]

end Teichmuller

end
