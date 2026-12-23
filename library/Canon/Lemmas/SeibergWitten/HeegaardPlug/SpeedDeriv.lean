/-
Derivatives of the fields of a line that slides slowly.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldDeriv

/-!
# Derivatives of fields at small speeds

If a line moves slowly, its fields change slowly, too, and their covariant derivatives are nearly
those of the fields at rest.

## Main result

* `SeibergWitten.HeegaardPlug.IsSpeedFamily.exists_norm_fieldDeriv_le`
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : ℝ → ExactField o}
  {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {a b η : ℝ}
  {Γ : ℝ → ℝ → ExactField o}

/-- **Small speeds**: the covariant derivatives of the moving field are nearly those of the field at
rest, and it changes slowly in the time. -/
theorem IsSpeedFamily.exists_norm_fieldDeriv_le [CompactSpace M]
    (h : IsSpeedFamily K Θ Z n a b η Γ) {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, ∀ {c : ℝ → ℝ} {t : ℝ},
      ContDiff ℝ ∞ c → c t ∈ Icc 0 1 → |deriv c t| ≤ κ → |deriv (deriv c) t| ≤ κ → ∀ y,
        (∀ i, ‖imQ (fieldDeriv (K 0).isFrame (Γ (c t) (deriv c t)).field y i)‖ ≤
          ‖imQ (fieldDeriv (K 0).isFrame (K (c t)).field y i)‖ + ε) ∧
        ‖imQ (deriv (fun t => (Γ (c t) (deriv c t)).field y) t)‖ ≤ ε := by
  have hE : IsFrameFamily fun _ : ℝ × ℝ => (K 0).frame := isFrameFamily_const (K 0).isFrame
  have h1 : IsSmoothFunctionFamily fun q : ℝ × ℝ => (Γ q.1 q.2).field :=
    (hE.frameCurl (he := fun _ => (K 0).isFrame)
      (c := fun q => formField (K 0).frame (Γ q.1 q.2).form) h.contMDiff_form).congr fun q =>
        funext fun k => (frameCurl_eq_of_extDeriv_apply (he := (K 0).isFrame)
          (Γ q.1.1 q.1.2).isSmoothForm (h.frame_eq q.1.1 q.1.2 ▸ (Γ q.1.1 q.1.2).extDeriv_apply)
            k q.2).symm
  have h2 (i : Fin 3) : Continuous fun q : (ℝ × ℝ) × M =>
      fieldDeriv (K 0).isFrame (Γ q.1.1 q.1.2).field q.2 i := by
    have h2 (i j k : Fin 3) : Continuous (frameLeviCivitaCoeff (K 0).isFrame i j k) := by
      have h2 (i j k : Fin 3) := (contMDiff_structureFunction (K 0).isFrame i j k).continuous
      exact (((h2 i j k).sub (h2 j k i)).add (h2 k i j)).div_const 2
    exact (hE.frameDeriv h1 i).continuous.add (continuous_pi fun k => continuous_finsetSum _
      fun j _ => ((h2 i j k).comp continuous_snd).mul ((continuous_apply j).comp h1.continuous))
  have h3 : Continuous fun q : (ℝ × ℝ) × M =>
      fderiv ℝ (fun z : ℝ × ℝ => (Γ z.1 z.2).field q.2) q.1 := by
    have h3 := ParametricManifoldIntegral.contMDiffOn_fderiv
      (f := fun p : (ℝ × ℝ) × M => (Γ p.1.1 p.1.2).field p.2) isOpen_univ h1.contMDiffOn
    rw [univ_prod_univ, contMDiffOn_univ] at h3
    exact h3.continuous
  have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set M),
      (∀ i, ‖imQ (fieldDeriv (K 0).isFrame (Γ q.1 p.1).field q.2 i)‖ <
        ‖imQ (fieldDeriv (K 0).isFrame (K q.1).field q.2 i)‖ + ε) ∧
      ‖imQ (fderiv ℝ (fun z : ℝ × ℝ => (Γ z.1 z.2).field q.2) (q.1, p.1) p)‖ < ε := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually fun q hq => ?_
    refine (eventually_all.2 fun i => ?_).and ?_
    · have h4 : Continuous fun z : (ℝ × ℝ) × ℝ × M =>
          ‖imQ (fieldDeriv (K 0).isFrame (Γ z.2.1 z.1.1).field z.2.2 i)‖ -
            ‖imQ (fieldDeriv (K 0).isFrame (Γ z.2.1 0).field z.2.2 i)‖ :=
        (imQCLM.continuous.comp ((h2 i).comp (by fun_prop :
          Continuous fun z : (ℝ × ℝ) × ℝ × M => ((z.2.1, z.1.1), z.2.2)))).norm.sub
            (imQCLM.continuous.comp ((h2 i).comp (by fun_prop :
              Continuous fun z : (ℝ × ℝ) × ℝ × M => ((z.2.1, (0 : ℝ)), z.2.2)))).norm
      filter_upwards [h4.continuousAt.eventually_lt_const (by simpa)] with z hz
      rw [h.eq_static] at hz
      linarith
    · have h4 : Continuous fun z : (ℝ × ℝ) × ℝ × M =>
          ‖imQ (fderiv ℝ (fun w : ℝ × ℝ => (Γ w.1 w.2).field z.2.2) (z.2.1, z.1.1) z.1)‖ :=
        (imQCLM.continuous.comp ((h3.comp (by fun_prop :
          Continuous fun z : (ℝ × ℝ) × ℝ × M => ((z.2.1, z.1.1), z.2.2))).clm_apply
            continuous_fst)).norm
      refine h4.continuousAt.eventually_lt_const ?_
      simpa [← imQCLM_apply] using hε
  obtain ⟨κ, hκ, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨κ / 2, half_pos hκ, fun {c t} hc ht h6 h7 y => ?_⟩
  obtain ⟨h8, h9⟩ := h5 (y := (deriv c t, deriv (deriv c) t)) (by
    rw [dist_zero_right]
    exact (norm_prod_le_iff.2 ⟨h6, h7⟩).trans_lt (half_lt_self hκ)) (c t, y) ⟨ht, mem_univ y⟩
  refine ⟨fun i => (h8 i).le, ?_⟩
  have h10 := ((h1.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff.differentiable
    (by simp) (c t, deriv c t)).hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiable (by simp) t).hasDerivAt.prodMk
        (((contDiff_infty_iff_deriv.1 hc).2).differentiable (by simp) t).hasDerivAt)
  exact (congrArg (fun a => ‖imQ a‖) h10.deriv).trans_le h9.le

end SeibergWitten.HeegaardPlug
