/-
Tubes of half the width in the level of a four-manifold.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.Normals
import Canon.Lemmas.Links5.Proofs.Cerf.ProofIsotopies
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Tubes of half the width

The plane is embedded in its unit disc so that the unit disc is halved.  The tubes of a node of the
proof read through this embedding lie inside the closed tubes of the radius one; they are isotopic
to the given ones.

## Main results

* `Links5.Cerf.exists_halving`: the embedding.
* `Links5.Cerf.isProofIsotopy_halving`: the isotopy.
-/

open Set Filter Function Metric HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

/-- The plane embeds in its unit disc so that the unit disc is halved. -/
theorem exists_halving : ∃ η : ℂ → ℂ, ContDiff ℝ ∞ η ∧ Injective η ∧
    (∀ w, Injective (fderiv ℝ η w)) ∧ (∀ w, ‖η w‖ ≤ 1) ∧ ∀ w, ‖w‖ ≤ 1 → η w = (1 / 2 : ℝ) • w := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one one_lt_two
  have hd : ∀ w, Injective (fderiv ℝ ψ w) := fun w => injective_fderiv_of_leftInverse
    ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
      (by simp)) (hψ.differentiable (by simp) w) (Eventually.of_forall hσψ)
  have h2 : Injective fun w : ℂ => (1 / 2 : ℝ) • w := smul_right_injective ℂ (by norm_num)
  refine ⟨fun w => (1 / 2 : ℝ) • ψ w, hψ.const_smul _, h2.comp (LeftInverse.injective hσψ),
    fun w => ?_, fun w => ?_, fun w hw => congrArg _ (hψ1 w hw)⟩
  · rw [fderiv_fun_const_smul (hψ.differentiable (by simp) w)]
    exact h2.comp (hd w)
  · rw [norm_smul]
    norm_num
    linarith [hψb w]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {A : Node M}
  {η : ℂ → ℂ}

/-- The tubes read through an embedding of the plane are tubes. -/
theorem isTubeSystem_comp {S : Set M} {m : ℕ} {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem S T)
    (h1 : ContDiff ℝ ∞ η) (h2 : Injective η) (h3 : ∀ w, Injective (fderiv ℝ η w)) :
    IsTubeSystem S fun i p => T i (p.1, η p.2) := by
  simpa only [zero_add, one_mul] using hT.comp_normals (fun _ => 0) (ε := fun _ => 1)
    (fun _ => .inl rfl) (g := fun _ => η) (fun _ => h1) (fun _ => h2) fun _ => h3

/-- **The tubes of half the width are isotopic to the given ones.** -/
theorem isProofIsotopy_halving (hA : A.IsRegular) (h1 : ContDiff ℝ ∞ η) (h2 : Injective η)
    (h3 : ∀ w, Injective (fderiv ℝ η w)) (h4 : ∀ w, ‖w‖ ≤ 1 → η w = (1 / 2 : ℝ) • w) :
    IsProofIsotopy A ⟨A.cut, A.count, fun i p => A.tube i (p.1, η p.2)⟩ := by
  have hinj : Injective fun w : ℂ => (1 / 2 : ℝ) • w := smul_right_injective ℂ (by norm_num)
  have h5 := areIsotopicTubes_comp_smul hA.isTubeSystem (k := fun _ => 1 / 2) contDiff_const
    (by norm_num) hinj fun w => by
      have h : HasFDerivAt (fun w : ℂ => (1 / 2 : ℝ) • w) ((1 / 2 : ℝ) • .id ℝ ℂ) w :=
        (hasFDerivAt_id w).const_smul (1 / 2 : ℝ)
      rw [h.fderiv]
      exact hinj
  have h6 := h5.trans (areIsotopicTubes_of_eq h5.right (isTubeSystem_comp hA.isTubeSystem h1 h2 h3)
    fun i t w hw => by rw [h4 w hw])
  exact ⟨hA, ⟨hA.contMDiff_cut, hA.mfderiv_ne_zero, h6.right⟩, .inr (.inl
    (isTubeIsotopy_of_areIsotopicTubes rfl rfl (Equiv.refl _) (Equiv.refl _) h6))⟩

end Links5.Cerf
