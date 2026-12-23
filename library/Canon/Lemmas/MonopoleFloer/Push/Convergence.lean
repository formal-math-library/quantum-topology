/-
Points of the blow-up converge when the pairs below them and the spinors converge.
-/
import Canon.Lemmas.MonopoleFloer.Push.AlmostEigenspinors
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Canon.Lemmas.MonopoleFloer.Push.NearReducible
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses

/-!
# Convergence of points of the blow-up

If the pairs below points of the blow-up converge to an irreducible pair, the points converge.  If
the limit is reducible, this needs the convergence of the spinors.  It holds for a subsequence where
the gradient is a multiple of the spinor and the factors converge, and then the limit is a critical
point.

## Main results

* `MonopoleFloer.tendsToPair_blowUp`: convergence to points over irreducible pairs.
* `MonopoleFloer.exists_subseq_tendsToPair`: convergence to points over reducible zeros.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {c : ℕ → BlownUp Y}

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
private theorem isSmoothField_below {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    IsSmoothField c.blowDown :=
  ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩

/-- The radius tends to the norm of the spinor of the limit below. -/
theorem tendsto_radius_of_blowDown (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hc : ∀ n, IsConfiguration e (c n)) {y : Field Y} (hy : IsSmoothField y)
    (h : Tendsto (fun n => fieldNorm e 0 ((c n).blowDown - y)) atTop (𝓝 0)) :
    Tendsto (fun n => (c n).radius) atTop (𝓝 (blowUp e y).radius) := by
  set F : FrameFields he ℍ[ℝ] := .mk he y.2 hy.2
  have hx (n : ℕ) : IsSmoothField (c n).blowDown := isSmoothField_below (hc n).1
  set G : ℕ → FrameFields he ℍ[ℝ] := fun n => .mk he _ (hx n).2
  have h1 (F : FrameFields he ℍ[ℝ]) : spinorNorm he 0 F = √(∫ x, ‖F x‖ ^ 2 ∂frameVolume e) := by
    rw [← Real.sqrt_sq (apply_nonneg (spinorNorm he 0) F)]
    exact congrArg _ ((fieldNorm_zero_sq _).trans (by simp))
  have h2 (n : ℕ) : spinorNorm he 0 (G n) = (c n).radius := by
    rw [h1]
    exact sqrt_integral_blowDown (hc n)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) h)
  rw [← h2, show (blowUp e y).radius = spinorNorm he 0 F from (h1 F).symm]
  refine (abs_sub_map_le_sub (spinorNorm he 0) _ _).trans ?_
  exact fieldNorm_snd_le he (x := (c n).blowDown - y) ⟨(hx n).1.sub hy.1, (hx n).2.sub hy.2⟩

/-- **Points of the blow-up converge** if the pairs below, the spinors and the radii do. -/
theorem tendsToPair_of_blowDown (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hc : ∀ n, IsSmoothField ((c n).form, (c n).spinor)) {y : Field Y} {c₀ : BlownUp Y}
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) (hy : IsSmoothField y) (h0 : y.1 = c₀.form)
    (h : ∀ m, Tendsto (fun n => fieldNorm e m ((c n).blowDown - y)) atTop (𝓝 0))
    (h1 : ∀ m, Tendsto (fun n => fieldNorm e m (0, (c n).spinor - c₀.spinor)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (c n).radius) atTop (𝓝 c₀.radius)) : TendsToPair e c c₀ := by
  refine ⟨fun m => squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_)
    (by simpa using ((h m).add (h m)).add (h1 m)), h2⟩
  have h3 : IsSmoothField ((c n).blowDown - y) :=
    ⟨(hc n).1.sub hy.1, (isSmoothField_below (hc n)).2.sub hy.2⟩
  have h4 : IsSmoothField ((0, ((c n).blowDown - y).2) : Field Y) := ⟨contMDiff_const, h3.2⟩
  have h5 : IsSmoothField ((0, (c n).spinor - c₀.spinor) : Field Y) :=
    ⟨contMDiff_const, (hc n).2.sub hc₀.2⟩
  have h6 : ((c n).form - c₀.form, (c n).spinor - c₀.spinor) =
      (c n).blowDown - y - (0, ((c n).blowDown - y).2) + (0, (c n).spinor - c₀.spinor) :=
    Prod.ext (by simp [BlownUp.blowDown, h0]) (by simp)
  rw [h6]
  refine (fieldNorm_add_le he m ⟨h3.1.sub h4.1, h3.2.sub h4.2⟩ h5).trans (add_le_add_left ?_ _)
  have h7 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h8 := fieldNorm_sub_le he h3 h7 h4 m
  rw [sub_zero, fieldNorm_sub_comm he h7 h4, sub_zero] at h8
  exact h8.trans (add_le_add_right (fieldNorm_snd_le he h3) _)

/-- **Points over pairs that converge to an irreducible pair** converge. -/
theorem tendsToPair_blowUp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hc : ∀ n, IsConfiguration e (c n)) (hr : ∀ n, (c n).radius ≠ 0) {y : Field Y}
    (hy : IsSmoothField y) (hy0 : y.2 ≠ 0)
    (h : ∀ m, Tendsto (fun n => fieldNorm e m ((c n).blowDown - y)) atTop (𝓝 0)) :
    TendsToPair e c (blowUp e y) := by
  have h1 := isConfiguration_blowUp he hy hy0
  have h2 := tendsto_radius_of_blowDown he hc hy (h 0)
  refine tendsToPair_of_blowDown he (fun n => (hc n).1) h1.1.1 hy rfl h (fun m => ?_) h2
  set r := (blowUp e y).radius
  have h3 := h2.inv₀ h1.2.ne'
  have h4 : IsSmoothField ((0, y.2) : Field Y) := ⟨contMDiff_const, hy.2⟩
  refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) (by
    simpa using (h3.abs.mul (h m)).add ((h3.sub_const r⁻¹).abs.mul_const (fieldNorm e m (0, y.2))))
  have h5 : IsSmoothField ((c n).blowDown - y) :=
    ⟨(hc n).1.1.sub hy.1, (isSmoothField_below (hc n).1).2.sub hy.2⟩
  have h6 : IsSmoothField ((0, ((c n).blowDown - y).2) : Field Y) := ⟨contMDiff_const, h5.2⟩
  have h7 : ((0, (c n).spinor - (blowUp e y).spinor) : Field Y) =
      (c n).radius⁻¹ • (0, ((c n).blowDown - y).2) + ((c n).radius⁻¹ - r⁻¹) • (0, y.2) := by
    refine Prod.ext (by simp) ?_
    simp [BlownUp.blowDown, blowUp, smul_sub, smul_smul, hr n, sub_smul, r]
  rw [h7]
  refine (fieldNorm_add_le he m (isSmoothField_smul h6 _) (isSmoothField_smul h4 _)).trans
    (add_le_add ?_ (fieldNorm_smul he m h4 _).le)
  rw [fieldNorm_smul he m h6, abs_inv]
  exact mul_le_mul_of_nonneg_left (fieldNorm_snd_le he h5) (inv_nonneg.2 (abs_nonneg _))

variable [T2Space Y] [ConnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq in
/-- **Points that tend to a reducible zero** subconverge to a critical point over it, if there the
gradient is a multiple of the spinor and the factor converges. -/
theorem exists_subseq_tendsToPair {a : Y → Fin 3 → ℝ}
    (ha : IsMorseAt he u q (a, 0)) {c : ℕ → BlownUp Y} (hc : ∀ n, IsConfiguration e (c n))
    (hr : ∀ n, 0 < (c n).radius)
    (h : ∀ m, Tendsto (fun n => fieldNorm e m ((c n).blowDown - (a, 0))) atTop (𝓝 0)) {μ : ℕ → ℝ}
    {μ₀ : ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (h1 : ∀ n, (gradient he u q (c n).blowDown).2 = μ n • (c n).blowDown.2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w, IsCriticalPoint he u q ⟨a, 0, w⟩ ∧
      rate he u q ⟨a, 0, w⟩ = μ₀ ∧ TendsToPair e (fun n => c (ψ n)) ⟨a, 0, w⟩ := by
  have ha' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := ha.smooth.1
  set φ : ℕ → FrameFields he ℍ[ℝ] := fun n => .mk he _ (hc n).1.2
  have hN (F : FrameFields he ℍ[ℝ]) : ‖F‖ ^ 2 = ∫ y, ‖F y‖ ^ 2 ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hφ (n : ℕ) : ‖φ n‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ((hN _).trans ((hc n).2.2.trans (one_pow 2).symm))
  obtain ⟨ψ, hψ, w, hw, hlim⟩ := exists_subseq_tendsto_eigenspinor hu hu0 hq ha hφ hμ
    fun k hk => Asymptotics.isLittleO_iff.2 fun η hη => by
      obtain ⟨ε, hε, H⟩ := exists_fieldNorm_sub_reducibleDirac_le (he := he) hu hu0 hq ha' hk hη
      filter_upwards [(h k).eventually_le_const hε] with n hn
      have h3 : IsSmoothField ((0, (c n).spinor) : Field Y) := ⟨contMDiff_const, (hc n).1.2⟩
      set T := reducibleOperator hu hu0 hq ha'
      have h4 : IsSmoothField ((0, ⇑(T (φ n) - μ n • φ n)) : Field Y) :=
        ⟨contMDiff_const, (T (φ n) - μ n • φ n).contMDiff⟩
      have h5 : ((0, (gradient he u q (c n).blowDown).2 -
          reducibleDirac he u q a (c n).blowDown.2) : Field Y) =
            (-(c n).radius) • (0, ⇑(T (φ n) - μ n • φ n)) := by
        rw [h1]
        simp only [BlownUp.blowDown, reducibleDirac_smul hu hu0 hq ha' (hc n).1.2]
        refine Prod.ext (by simp) (funext fun y => ?_)
        change μ n • (c n).radius • (c n).spinor y -
          (c n).radius • reducibleDirac he u q a (c n).spinor y =
            -(c n).radius • (reducibleDirac he u q a (c n).spinor y - μ n • (c n).spinor y)
        module
      have h6 := H _ (isSmoothField_below (hc n).1) hn
      rw [h5, fieldNorm_smul he k h4, abs_neg, abs_of_pos (hr n),
        show ((0, (c n).blowDown.2) : Field Y) = (c n).radius • (0, (c n).spinor) from
          Prod.ext (by simp) rfl, fieldNorm_smul he k h3, abs_of_pos (hr n), mul_left_comm] at h6
      rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (apply_nonneg _ _)]
      exact le_of_mul_le_mul_left h6 (hr n)
  have h2 : ∫ y, ‖w y‖ ^ 2 ∂frameVolume e = 1 := by
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.2 (by
      simpa only [spinorNorm_zero] using hlim 0)).norm
    simp only [hφ] at h3
    rw [← hN, tendsto_nhds_unique h3 tendsto_const_nhds, one_pow]
  obtain ⟨h3, h4⟩ := isCriticalPoint_reducible ha' w.contMDiff ha.gradient_eq_zero h2 hw
  refine ⟨ψ, hψ, w, h3, h4, tendsToPair_of_blowDown he (fun n => (hc _).1) h3.1.1 ha.smooth rfl
    (fun m => (h m).comp hψ.tendsto_atTop) hlim ?_⟩
  have h5 := (tendsto_radius_of_blowDown he hc ha.smooth (h 0)).comp hψ.tendsto_atTop
  simpa [blowUp, Function.comp_def] using h5

end MonopoleFloer
