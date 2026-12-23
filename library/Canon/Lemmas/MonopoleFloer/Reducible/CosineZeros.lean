/-
The reducible zeros of a perturbation which is a cosine on the circle of flat connections.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.CosineForms

/-!
# Two flat connections

If a perturbation is the cosine on the circle of flat connections of a torsion class, the reducible
zeros of the gradient are the flat connections where the cosine is one or minus one.  So there are
two of them at most up to gauge.

## Main results

* `MonopoleFloer.IsCosineAt.sin_eq_zero`: the reducible zeros.
* `MonopoleFloer.IsCosineAt.exists_gaugeField_eq`: those with the same cosine are gauge equivalent.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold Manifold.FrameHodge MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {h a b : Y → Fin 3 → ℝ}

/-- **The reducible zeros** are flat, and the cosine is critical there. -/
theorem IsCosineAt.sin_eq_zero (hh : IsCosineAt he q h) (hf : HasFlatConnection he u)
    (ha : IsReducibleZero he u q a) : starCurvature he u a = 0 ∧
      Real.sin (2 * π * torusCoordinates e ![h] a 0) = 0 := by
  have h1 := congrArg Prod.fst ((hh.gradient_eq ha.1).symm.trans ha.2)
  obtain ⟨B, hB, h2⟩ := hf.exists_frameCurl_eq ha.1
  have h3 : starCurvature he u a = 0 := eq_zero_of_frameCurl_eq hB (by
    rw [eq_neg_of_add_eq_zero_left h1]
    exact neg_mem (Submodule.smul_mem _ _ hh.mem_harmonicForms)) h2
  rw [h3, zero_add] at h1
  exact ⟨h3, by simpa [Real.pi_ne_zero] using (smul_eq_zero.1 h1).resolve_right hh.ne_zero⟩

/-- **The reducible zeros with the same cosine** are gauge equivalent. -/
theorem IsCosineAt.exists_gaugeField_eq
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hh : IsCosineAt he q h) (hf : HasFlatConnection he u) (ha : IsReducibleZero he u q a)
    (hb : IsReducibleZero he u q b) (hab : Real.cos (2 * π * torusCoordinates e ![h] a 0) =
      Real.cos (2 * π * torusCoordinates e ![h] b 0)) :
    ∃ g ∈ gaugeGroup Y, gaugeField he u g (b, 0) = (a, 0) := by
  have hs : Submodule.span ℝ (range ![h]) = harmonicForms he := by simpa using hh.span_eq
  have hhs := (contMDiff_and_signature_eq_zero (hs ▸ Submodule.subset_span (mem_range_self 0))).1
  obtain ⟨ha1, ha2⟩ := hh.sin_eq_zero hf ha
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m * (2 * π) =
      2 * π * torusCoordinates e ![h] a 0 - 2 * π * torusCoordinates e ![h] b 0 := by
    rw [← Real.cos_eq_one_iff, Real.cos_sub, ← hab, ha2, zero_mul, add_zero, ← sq]
    simpa [ha2] using Real.sin_sq_add_cos_sq (2 * π * torusCoordinates e ![h] a 0)
  obtain ⟨g, hg, hgm⟩ := hh.exists_gauge m
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hbs : IsSmoothField (b, (0 : Y → ℍ[ℝ])) := ⟨hb.1, contMDiff_const⟩
  have h1 : gaugeField he u g (b, 0) = ((gaugeField he u g (b, 0)).1, 0) :=
    Prod.ext rfl (funext fun y => by simp [gaugeField, SeibergWitten.spinorSMul])
  have h2 : IsReducibleZero he u q (gaugeField he u g (b, 0)).1 :=
    ⟨(isSmoothField_gaugeField hn hg hbs).1, by
      rw [← h1, gradient_gaugeField hq hu0 hn hg hbs, hb.2]
      exact Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul])⟩
  obtain ⟨g', hg', hgg⟩ := MonopoleFloer.exists_gaugeField_eq hs ha.1 h2.1
    (ha1.trans (hh.sin_eq_zero hf h2).1.symm) (funext fun i => by
      obtain rfl := Subsingleton.elim i 0
      rw [torusCoordinates_gaugeField he (fun j => by simpa using hhs) hg hbs]
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      simp only [Matrix.cons_val_fin_one, hgm]
      linarith)
  exact ⟨_, mul_mem_gaugeGroup hg hg', by rw [← gaugeField_gaugeField hu0 hg' hg, h1, hgg]⟩

end MonopoleFloer
