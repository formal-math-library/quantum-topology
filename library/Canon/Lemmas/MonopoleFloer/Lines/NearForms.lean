/-
Perturbations of monopole Floer theory that tend to one-forms, and short steps between them.
-/
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.MonopoleFloer.Lines.LabelsExist
import Canon.Lemmas.MonopoleFloer.Lines.NearChanges
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps

/-!
# Perturbations near a path of one-forms

Short steps along a path of exact one-forms are slow.  If perturbations tend to one-forms of the
path, then they are near changes of the datum.  If the labels of pairs do not rise along the
trajectories of the one-forms, they do not rise for blends of the perturbations near both ends of a
short step.

## Main results

* `FurtherProofs.MonopoleKnot.TimeLine.isSlow_step`: short steps are slow.
* `FurtherProofs.MonopoleKnot.SliceDatum.TendsToForm.eventually_isNearChange`: near changes.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_eventually_keepsLabels`: labels.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Steps between near times are slow. -/
theorem TimeLine.isSlow_step {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s s' t : V}
    {ρ : ℝ} (hs : ‖s - t‖ ≤ ρ / 4) (hs' : ‖s' - t‖ ≤ ρ / 4) :
    (TimeLine.step s s').IsSlow t ρ 1 := by
  have h0 (τ : ℝ) : |deriv Real.smoothTransition τ| ≤ 2 := by
    rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
    exact Real.deriv_smoothTransition_le_two τ
  have h1 : ‖s' - s‖ ≤ ρ / 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub s' t s
    rw [norm_sub_rev t s] at this
    linarith
  have hρ : 0 ≤ ρ := by linarith [norm_nonneg (s - t)]
  refine ⟨fun τ => ?_, fun τ => ?_, ⟨fun _ => 0, fun a b h τ hτ => ?_⟩⟩
  · have h2 := mul_le_mul (Real.smoothTransition.le_one τ) h1 (norm_nonneg _) zero_le_one
    have h3 := norm_add_le (s - t) (Real.smoothTransition τ • (s' - s))
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg τ)] at h3
    rw [step, add_sub_right_comm]
    linarith
  · rw [step, deriv_const_add, deriv_smul_const
      Real.smoothTransition.contDiffAt.differentiableAt_one, norm_smul]
    exact (mul_le_mul (h0 τ) h1 (norm_nonneg _) zero_le_two).trans_eq (by ring)
  · refine congrArg (fun r : ℝ => s + r • (s' - s)) ?_
    obtain h | h := h 0
    · rw [zero_add] at h
      rw [Real.smoothTransition.one_of_one_le h.le,
        Real.smoothTransition.one_of_one_le (h.le.trans hτ.1)]
    · rw [Real.smoothTransition.zero_of_nonpos (hτ.2.trans h.le),
        Real.smoothTransition.zero_of_nonpos (hτ.1.trans (hτ.2.trans h.le))]

namespace SliceDatum

section

variable {D : SliceDatum}

/-- Perturbations that tend to a one-form are tame in one family, and their values converge. -/
theorem TendsToForm.isTameFamily {q w} (h : D.TendsToForm q w)
    (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)) :
    IsTameFamily D.isLocalFrameOn D.field ⊤ (fun n _ => q n) ∧ ∀ x, IsSmoothField x →
      Tendsto (fun n => fieldNorm D.frame 0 (q n x - (w, 0))) atTop (𝓝 0) := by
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 : q = fun n => (fun _ => (w, 0)) + Q.map (ε n) := funext fun n => funext (hq n)
  subst h1
  refine ⟨(isTameFamily_const _ D.contMDiff_field D.field_ne_zero hw).add D.contMDiff_field
    D.field_ne_zero (Q.isTameFamily D.contMDiff_field D.field_ne_zero hε), fun x hx => ?_⟩
  have h1 := (hε.norm.const_mul C).mul_const (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)
  rw [norm_zero, mul_zero, zero_mul] at h1
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) h1
  exact (congrArg (fieldNorm D.frame 0) (add_sub_cancel_left _ _)).trans_le (hC _ x hx)

/-- **Labels do not rise** along the trajectories for blends of perturbations near both ends of a
short step. -/
theorem exists_forall_eventually_keepsLabels {ξ ξ' : D.Slice → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ')
    {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field D.Slice)}
    (hlab : IsLabelling D.isLocalFrameOn D.field lab) {B : ℕ → ℝ} (hB : 1 ≤ B 0) {N : ℕ} {E : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, KeepsLabels D.isLocalFrameOn D.field lab
      (fun _ : Unit => exactPerturbation D.isLocalFrameOn (ξ + t • ξ')) B N 0 E) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u' - u| ≤ δ →
      ∀ {q q'}, D.TendsToForm q (exactForm D.isLocalFrameOn (ξ + u • ξ')) →
        D.TendsToForm q' (exactForm D.isLocalFrameOn (ξ + u' • ξ')) → ∃ ρ > 0, ∀ᶠ n in atTop,
          KeepsLabels D.isLocalFrameOn D.field lab
            ![exactPerturbation D.isLocalFrameOn (ξ + u • ξ'),
              exactPerturbation D.isLocalFrameOn (ξ + u' • ξ'), q n, q' n] B N ρ E := by
  have h0 : ξ + ξ' - ξ = ξ' := add_sub_cancel_left ξ ξ'
  have ht (t : ℝ) : IsTame D.isLocalFrameOn D.field
      (exactPerturbation D.isLocalFrameOn (ξ + t • ξ')) := isTame_exactPerturbation
    (hξ.add ((t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hξ'))
  obtain ⟨δ, hδ, h1⟩ := hlab.exists_forall_keepsLabels D.contMDiff_field D.field_ne_zero hξ
    (hξ.add hξ') hB (N := N) (E := E) (by rwa [h0])
  rw [h0] at h1
  refine ⟨δ, hδ, fun u hu u' hu' huu q q' hq hq' => ?_⟩
  have h2 := hq.isTameFamily (ht u)
  have h2' := hq'.isTameFamily (ht u')
  have h3 (t : ℝ) := isTameFamily_const (m := ⊤) D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (ht t)
  refine (h1 u hu u' hu' huu).exists_eventually D.contMDiff_field D.field_ne_zero
    (q := fun n => ![exactPerturbation D.isLocalFrameOn (ξ + u • ξ'),
      exactPerturbation D.isLocalFrameOn (ξ + u' • ξ'), q n, q' n]) ?_ ?_ ?_ hlab
  all_goals simp only [Fin.forall_fin_succ]
  · exact ⟨h3 u, h3 u', h2.1, h2'.1, nofun⟩
  · exact ⟨ht u, ht u', ht u, ht u', nofun⟩
  · exact ⟨fun x _ => by simp [fieldNorm_zero_right], fun x _ => by simp [fieldNorm_zero_right],
      h2.2, h2'.2, nofun⟩

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {ξ ξ' : Y → Fin 3 → ℝ} {hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ}
  {hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ'}

/-- **Perturbations that tend to a one-form** are near it. -/
theorem TendsToForm.eventually_isNearChange {u : ℝ} {q}
    (h : (P.datum s).TendsToForm q ((P.exactLine s hξ hξ').form u)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ c : (P.datum s).Change, c.perturbation = q n →
      (P.exactLine s hξ hξ').IsNearChange ρ (P.onLine hξ hξ' u c) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 : Tendsto (fun n => C * ‖ε n‖) atTop (𝓝 0) := by simpa using hε.norm.const_mul C
  filter_upwards [h1.eventually_le_const hρ] with n hn c hc x hx
  have h2 (x : MonopoleFloer.Field (P.datum s).Slice) : c.perturbation x -
      (((P.exactLine s hξ hξ').form u, 0) : MonopoleFloer.Field (P.datum s).Slice) =
        Q.map (ε n) x := by
    rw [hc, hq, add_sub_cancel_left]
  have h3 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1 := by positivity
  exact (congrArg (fieldNorm (P.frame s) 0) (h2 x)).trans_le ((hC _ x hx).trans
    (mul_le_mul_of_nonneg_right hn h3))

end SliceDatum

end FurtherProofs.MonopoleKnot
