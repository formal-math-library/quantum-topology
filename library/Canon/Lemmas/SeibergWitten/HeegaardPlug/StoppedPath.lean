/-
Solutions for a stopped field solve the equations of the plug where the field does not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.MovingPath.Zeros

/-!
# Solutions for a stopped field

Let the field of a plug move in a closed set `A`. Solutions for large multiples of this moving field
solve the equations of the plug off `A`. There the spinor is bounded, and so is the energy.

## Main result

* `SeibergWitten.HeegaardPlug.IsMovingField.eventually_isPathOn`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.MovingPath (derivSize scaledPath)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A A' : Set M} {G : ℝ → ExactField o} {G₁ G₂ : ExactField o}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Solutions for a moving field** solve the equations of the plug where the field does not
move. -/
theorem IsMovingField.eventually_isPathOn (hG : IsMovingField G A' G₁ G₂) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (heG : e = G₁.frame) (h : ∀ x ∉ A, (∀ t, (G t).field x = F.field x) ∧ ∀ k, e k x = F.frame k x)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) (D : ℝ) :
    ∀ᶠ r in atTop, ∀ R ≥ 0, ∀ z : ℝ → MonopoleFloer.Field M,
      IsFlowOn he u (fun t _ => (r • stoppedField G G₁ G₂ R t, 0)) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ D * r) → ∀ S,
        LargeField.IsPathOn F.isFrame (fun x => F.vector (direction he u x) x) F.field 0 r D S Aᶜ
          (scaledPath r z) := by
  subst heG
  obtain ⟨κ, hκ⟩ := hG.exists_derivSize_stoppedField_le 2
  obtain ⟨K, hK⟩ := MovingPath.exists_norm_sq_spinor_le_sqrt_of_moving hu hu1 κ
  have hr3 : Tendsto (fun r : ℝ => K * r ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K
  filter_upwards [eventually_ge_atTop 1, hr3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3))]
    with r hr hKr R hR z hz hE S
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 (t : ℝ) (y : M) : MovingPath.IsPathAt he u (fun _ _ => 1) (stoppedField G G₁ G₂ R) r
      (scaledPath r z) t y :=
    MovingPath.isPathAt_of_timeDeriv_eq (w := fun t => r • stoppedField G G₁ G₂ R t) hr0 hz.1
      (fun t => hz.2 t trivial) (.of_forall fun p => by simp)
  have h2 := hK r hr _ (hκ R).1 (hκ R).2 _ h1
  have h3 (t : ℝ) {y : M} (hy : y ∉ A) : stoppedField G G₁ G₂ R t y = F.field y :=
    hG.stoppedField_mem (convex_singleton _) isClosed_singleton (h y hy).1 hR t
  have hF : direction F.isFrame (fun y => F.vector (direction he u y) y) = direction he u :=
    funext fun x => direction_sum_smul F.isFrame (by simpa only [dotProduct, ← sq] using hu1 x)
  have h4 : LargeField.IsSameOn he F.isFrame u (fun y => F.vector (direction he u y) y) F.field
      F.field Aᶜ :=
    ⟨hA.isOpen_compl, fun y hy => (h y hy).2, fun y _ => by rw [hF], fun _ _ => rfl⟩
  refine ⟨fun t _ y hy => h4.isPathAt hy ⟨(h1 t y).smooth, ?_, (h1 t y).deriv_spinor⟩,
    fun t _ y hy => ?_, ?_⟩
  · filter_upwards [(h1 t y).deriv_form, (continuous_snd.tendsto (t, y)).eventually
      (hA.isOpen_compl.mem_nhds hy)] with p hp hpA k
    simp [hp, h3 _ hpA]
  · have h7 := h2 t y
    rw [h3 t hy, F.dotProduct_self y fun h => hy (hFA h), Real.sqrt_one] at h7
    exact abs_le_of_sq_le_sq' (by linarith) two_pos.le |>.2
  · have hzd := contDiff_of_isSmoothFamily hz.1
    have h5 (t : ℝ) (y : M) : ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (√r)⁻¹ • (z s).2 y) t‖ ^ 2 =
          ‖(timeDeriv 1 z t).2 y‖ ^ 2 + ∑ i, (timeDeriv 1 z t).1 y i ^ 2 := by
      have h6 (k : Fin 3) : deriv (fun s => (z s).1 y k) t = (timeDeriv 1 z t).1 y k := by
        rw [timeDeriv_one]
        exact (hasDerivAt_pi.1 (((hzd y).1.differentiable (by simp)) t).hasDerivAt k).deriv
      rw [deriv_fun_const_smul _ (((hzd y).2.differentiable (by simp)) t), timeDeriv_one]
      simp only [h6, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hr0.le, mul_inv_cancel_left₀ hr0.ne', norm_sq_imQ, timeDeriv_one]
      ring
    let J (t : ℝ) : ℝ := ∫ y in Aᶜ,
      (‖(timeDeriv 1 z t).2 y‖ ^ 2 + ∑ i, (timeDeriv 1 z t).1 y i ^ 2) ∂frameVolume G₁.frame
    have h6 (t : ℝ) : 0 ≤ J t := integral_nonneg fun y => by positivity
    have h7 (t : ℝ) : J t ≤ fieldNorm G₁.frame 0 (timeDeriv 1 z t) ^ 2 := by
      have h8 := isSmoothField_slice (isSmoothFamily_timeDeriv hz.1 1) t
      rw [fieldNorm_zero_sq]
      exact setIntegral_le_integral (integrable_frameVolume he ((h8.2.continuous.norm.pow 2).add
        (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h8.1.continuous).pow 2)))
          (.of_forall fun y => by positivity)
    simp only [Pi.smul_apply, h5, ← h4.restrict_eq subset_rfl]
    change ∫ t in (-S)..S, J t ≤ _
    rcases le_total 0 S with h8 | h8
    · have h9 : -S ≤ S := by linarith
      refine le_trans ?_ (hE _ _ h9)
      rw [intervalIntegral.integral_of_le h9, intervalIntegral.integral_of_le h9]
      exact integral_mono_of_nonneg (.of_forall h6) ((continuous_fieldNorm_sq he
        (isSmoothFamily_timeDeriv hz.1 1) 0).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (.of_forall h7)
    · rw [intervalIntegral.integral_symm]
      have h9 : 0 ≤ D * r := by simpa using hE 0 0 le_rfl
      exact (neg_nonpos.2 (intervalIntegral.integral_nonneg (h8.trans (neg_nonneg.2 h8))
        fun t _ => h6 t)).trans h9

end SeibergWitten.HeegaardPlug
