/-
A smooth family of knots is carried by an isotopy of the manifold.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move

/-!
# A moving knot

A smooth family of embedded immersed closed curves in a closed three-manifold is carried from its
first curve to its last by a diffeomorphism isotopic to the identity.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_of_movingKnot`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **A moving knot is carried by an isotopy.** The curves of a smooth family, embedded modulo the
period and immersed for the times in `[0, 1]`, are images of the first under an isotopy. -/
theorem exists_isotopic_of_movingKnot {R : ℝ → ℝ → M}
    (hR : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => R p.1 p.2)
    (hper : ∀ s, Periodic (R s) 1)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', R s r = R s r' → ∃ k : ℤ, r' = r + k)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, curveVelocity (R s) r ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      ∀ r, f (R 0 r) = R 1 r := by
  set S : ℝ → ℝ → M := fun t r => R (Real.smoothTransition t) r with hS
  have hmem : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set F : Unit → ℝ → Circle → M := fun _ t x => S t (Complex.arg (x : ℂ) / (2 * Real.pi))
  have hFS : ∀ t θ, F () t (Circle.exp θ) = S t (θ / (2 * Real.pi)) := fun t θ => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    simp only [F, hk, add_div, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
    simpa using (hper _).int_mul k (θ / (2 * Real.pi))
  have hsheet : FloerAnalysis.BP.sheet (F ()) = fun p => S p.1 (p.2 / (2 * Real.pi)) :=
    funext fun p => hFS p.1 p.2
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (FloerAnalysis.BP.sheet (F ())) := by
    rw [hsheet]
    exact hR.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_snd.div_const _)).contMDiff
  have hslice : ∀ s, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (R s) := fun s =>
    hR.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hne : ∀ (i : Unit) t θ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun θ' => FloerAnalysis.BP.sheet (F i) (t, θ')) θ (1 : ℝ) ≠ 0 := by
    intro i t θ
    show curveVelocity (fun θ' => FloerAnalysis.BP.sheet (F ()) (t, θ')) θ ≠ 0
    rw [hsheet]
    have h1 := curveVelocity_comp (Φ := S t) (k := fun r => r / (2 * Real.pi)) (u := θ)
      ((hslice _).mdifferentiableAt (by simp)) ((hasDerivAt_id θ).div_const (2 * Real.pi))
    refine ne_of_eq_of_ne (h1.trans ((congrArg _ (show (1 : ℝ) / (2 * Real.pi) =
      (1 / (2 * Real.pi)) • (1 : ℝ) by simp)).trans (map_smul _ _ _))) ?_
    exact smul_ne_zero (by positivity) (himm _ (hmem t) _)
  have hFi : ∀ (t : ℝ) (i j : Unit) (x y : Circle), F i t x = F j t y → i = j ∧ x = y := by
    intro t i j x y he
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective y
    simp only [hFS] at he
    obtain ⟨k, hk⟩ := hinj _ (hmem t) _ _ he
    refine ⟨rfl, Circle.exp_eq_exp.2 ⟨-k, ?_⟩⟩
    have h2 := congrArg (· * (2 * Real.pi)) hk
    simp only [add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2
    push_cast
    linarith
  obtain ⟨D, hD, -, hD0, -, hDF⟩ := FloerAnalysis.BP.exists_diffeotopy_of_movingCircles
    (F := F) (A := (∅ : Set M)) (L := univ) isClosed_empty isCompact_univ (subset_univ _)
    (fun _ => hFs) hne hFi fun _ _ _ => notMem_empty _
  refine ⟨D 1, Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => D p.1 p.2, hD.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd)⟩, fun x => hD0 x, fun x => rfl,
      fun t => ⟨(D t).toHomeomorph, trivial, fun x => rfl⟩⟩), fun r => ?_⟩
  have h1 := hDF () 1 (Circle.exp (r * (2 * Real.pi)))
  simpa [hFS, hS, Real.smoothTransition.one_of_one_le le_rfl,
    Real.smoothTransition.zero_of_nonpos le_rfl, mul_div_assoc] using h1

end Manifold3.SeifertIsotopy.Thin
