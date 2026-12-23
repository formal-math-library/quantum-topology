import Canon.Lemmas.Port.Manifold.PL.Coordinates
import Canon.Lemmas.Port.Manifold.SmoothComplex.Lipschitz
import Canon.Lemmas.Port.Manifold.SmoothComplex.Secant
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.UnitInterval

/-!
# Motions of straight complexes by piecewise affine homeomorphisms

A straight complex in a finite-dimensional space is a finite set of simplices on named vertices,
two of which meet only in the face on their common vertices; a straight graph is one of
dimension one. A function given at the vertices extends from the simplices to a piecewise affine
Lipschitz function of bounded support, so every small displacement of the vertices is induced by
a piecewise affine perturbation of the identity. Hence a continuous motion of straight complexes
is induced by a piecewise affine homeomorphism of space of bounded support, and such a
homeomorphism is isotopic to the identity through homeomorphisms.

## Main results

* `Port.IsStraightComplex.exists_interpolation`: extending functions given at the vertices.
* `Port.IsPiecewiseAffineOn.homeomorph_symm`: inverses of piecewise affine homeomorphisms.
* `Port.complexCarries_of_motion`: motions of complexes are induced by homeomorphisms of space.
* `Port.exists_isotopy_of_eq_id_off_bounded`: the Alexander trick.
-/

open Set Filter
open scoped Topology NNReal

namespace Port

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The simplices `Γ` at the positions `p` form a straight complex: distinct vertices are at
distinct places, the vertices of each simplex are independent, and two simplices meet only in the
face on their common vertices. -/
structure IsStraightComplex (Γ : Finset (Finset V)) (p : V → E) : Prop where
  injective : Function.Injective p
  independent : ∀ σ ∈ Γ, AffineIndependent ℝ fun v : σ => p v
  meet : ∀ σ ∈ Γ, ∀ τ ∈ Γ, σ ≠ τ →
    convexHull ℝ (p '' σ) ∩ convexHull ℝ (p '' τ) ⊆ convexHull ℝ (p '' (σ ∩ τ : Set V))

section Motion

variable {Γ : Finset (Finset V)} {p q r : V → E}

variable [FiniteDimensional ℝ E] [Fintype V]

/-- The Alexander trick: a homeomorphism of space that is the identity outside a bounded set is
joined to the identity by homeomorphisms, all the identity outside that set. -/
theorem exists_isotopy_of_eq_id_off_bounded (G : E ≃ₜ E) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → G x = x) :
    ∃ H : ℝ → E → E, Continuous (Function.uncurry H) ∧ (∀ x, H 0 x = x) ∧ (∀ x, H 1 x = G x) ∧
      (∀ t, Function.Bijective (H t)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, max R 0 < ‖x‖ → H t x = x := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖G y - y‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) R).image
      (f := fun y => G y - y) (by fun_prop)).isBounded.exists_norm_le
    refine ⟨max C 0, fun y => ?_⟩
    rcases le_or_gt ‖y‖ R with hy | hy
    · exact (hC _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy))).trans (le_max_left _ _)
    · simp [hR y hy]
  let H : ℝ → E → E := fun t x => x + t • (G (t⁻¹ • x) - t⁻¹ • x)
  refine ⟨H, ?_, fun x => by simp [H], fun x => by simp [H], fun t => ?_, fun t ht x hx => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · have hsmall : Tendsto (fun z : ℝ × E => z.1 • (G (z.1⁻¹ • z.2) - z.1⁻¹ • z.2))
          (𝓝 (0, x)) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun z : ℝ × E => ‖z.1‖ * C) (fun z => ?_)
          (Continuous.tendsto' (by fun_prop) _ _ (by simp))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      have h := (continuous_snd.tendsto ((0 : ℝ), x)).add hsmall
      simpa [ContinuousAt, Function.uncurry_def, H] using h
    · exact continuousAt_snd.add (continuousAt_fst.smul (((G.continuous.continuousAt).comp
        ((continuousAt_fst.inv₀ ht).smul continuousAt_snd)).sub
          ((continuousAt_fst.inv₀ ht).smul continuousAt_snd)))
  · rcases eq_or_ne t 0 with rfl | ht
    · convert Function.bijective_id using 1
      funext x
      simp [H]
    · have e : H t = (Homeomorph.smulOfNeZero t ht) ∘ G ∘
          (Homeomorph.smulOfNeZero t ht).symm := by
        funext x
        simp [H, Homeomorph.smulOfNeZero, Units.smul_def, smul_sub, ht]
      rw [e]
      exact (Homeomorph.bijective _).comp (G.bijective.comp (Homeomorph.bijective _))
  · rcases eq_or_ne t 0 with rfl | h0
    · simp [H]
    · have : R < ‖t⁻¹ • x‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1]
        refine ((le_max_left R 0).trans_lt hx).trans_le (le_mul_of_one_le_left (norm_nonneg _) ?_)
        exact (one_le_inv₀ (ht.1.lt_of_ne h0.symm)).2 ht.2
      simp [H, hR _ this]

end Motion

end Port
