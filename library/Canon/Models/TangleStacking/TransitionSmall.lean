import Canon.Models.TangleStacking.IsotopyInverse
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.ContDiff.Comp

open Set

noncomputable section

namespace TangleStacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The move of an isotopy `φ` from time `a` to time `b`, through a joint inverse `χ` of its time
slices: `(a, b, x) ↦ φ (b, χ (a, x))`. -/
def transition (φ χ : ℝ × E → E) (q : ℝ × ℝ × E) : E := φ (q.2.1, χ (q.1, q.2.2))

/-- The move of an isotopy is smooth in `(a, b, x)` when `φ` and `χ` are smooth. -/
theorem contDiff_transition {φ χ : ℝ × E → E} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (transition φ χ) :=
  hφ.comp (contDiff_snd.fst.prodMk (hχ.comp (contDiff_fst.prodMk contDiff_snd.snd)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The move of an isotopy from a time to itself is the identity, when `χ` inverts `φ` on the
right. -/
theorem transition_diag {φ χ : ℝ × E → E} (hχ : ∀ t x, φ (t, χ (t, x)) = x) (a : ℝ) (x : E) :
    transition φ χ (a, a, x) = x :=
  hχ a x

/-- A smooth map `F (a, b, x)` that is the identity in `x` when `a = b` is, uniformly for times in
`[0, 1]` and `x` in a compact set, as close as one likes to the identity together with its
differential in `x`, once `b` is close enough to `a`. -/
theorem exists_uniform_small {F : ℝ × ℝ × E → E} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hdiag : ∀ a x, F (a, a, x) = x) {K : Set E} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, |b - a| < δ →
      ‖F (a, b, x) - x‖ < η ∧
      ‖fderiv ℝ (fun y => F (a, b, y)) x - ContinuousLinearMap.id ℝ E‖ < η := by
  set g : ℝ × ℝ × E → E × (E →L[ℝ] E) := fun q =>
    (F q - q.2.2, fderiv ℝ (fun y => F (q.1, q.2.1, y)) q.2.2 - ContinuousLinearMap.id ℝ E)
    with hg_def
  have hD : Continuous fun q : ℝ × ℝ × E => fderiv ℝ (fun y => F (q.1, q.2.1, y)) q.2.2 := by
    have h := ContDiff.fderiv (𝕜 := ℝ) (f := fun (q : ℝ × ℝ × E) (y : E) => F (q.1, q.2.1, y))
      (g := fun q => q.2.2) (n := 0) (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)))
      contDiff_snd.snd (by simp)
    exact h.continuous
  have hg : Continuous g :=
    (hF.continuous.sub continuous_snd.snd).prodMk (hD.sub continuous_const)
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ K)) :=
    isCompact_Icc.prod (isCompact_Icc.prod hK)
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  refine ⟨δ, hδ, fun a ha b hb x hx hab => ?_⟩
  have hdist : dist (a, b, x) (a, a, x) < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using hab
  have hlt := h _ ⟨ha, hb, hx⟩ _ ⟨ha, ha, hx⟩ hdist
  have hg0 : g (a, a, x) = 0 := by
    simp [hg_def, hdiag]
  rw [hg0, dist_zero_right, Prod.norm_def] at hlt
  exact ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩

end TangleStacking
