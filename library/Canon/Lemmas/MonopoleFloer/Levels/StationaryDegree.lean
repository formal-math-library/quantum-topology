/-
The functional and the degree of stationary pairs at the times of a compact set.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Levels.SolutionValue
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.SeibergWitten.LargeField.FormEnergy

/-!
# The functional and the degree of stationary pairs

Along a path of data the spinors and the curvatures of the stationary pairs are bounded, for the
times in a compact set.  So their degrees differ from the values of the functional, in the unit of a
gauge transformation, by a bounded amount.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_spinor_le`: the spinors and the curvatures.
* `FurtherProofs.MonopoleKnot.DataPath.exists_abs_chernSimonsDirac_add_le_of_isCompact`: the
  functional and the degree.
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer MeasureTheory SeibergWitten SeibergWitten.FlowAsymptotics
open SeibergWitten.LargeField FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)
  {M : Set ℝ}

/-- The spinors and the curvatures of the stationary pairs are bounded. -/
theorem exists_norm_spinor_le (hM : IsCompact M) : ∃ K, 0 ≤ K ∧ ∀ s ∈ M, ∀ x,
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (P.datum s).perturbation x →
      ∀ y, ‖x.2 y‖ ≤ K ∧
        ∀ k, |frameCurl (P.isLocalFrameOn s) (fun k y => x.1 y k) k y| ≤ K := by
  borelize Y
  have hE : IsFrameFamily P.frame := ⟨_, P.isLocalFrameOn 0, P.contMDiff_frame⟩
  have hn (t : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn1 (t : ℝ) (y : Y) := dotProduct_direction_self (P.isLocalFrameOn t) (P.datum t).field
    ((P.datum t).field_ne_zero y)
  have hn' : IsSmoothFunctionFamily fun t =>
      SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field := by
    have h0 := hn 0
    simp_rw [funext (direction_datum (P := P) _)] at h0 ⊢
    exact isSmoothFunctionFamily_const h0
  obtain ⟨κ, hκ, h1⟩ := exists_norm_sq_spinor_le_family hE hn hn1 hM hn' hn1
    (hn'.sub P.contMDiff_form)
  have hf (k : Fin 3) : IsSmoothFunctionFamily fun t y => P.form t y k :=
    contMDiff_pi_space.1 P.contMDiff_form k
  have hd (k : Fin 3) : IsSmoothFunctionFamily fun t y =>
      SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field y k :=
    contMDiff_pi_space.1 hn' k
  obtain ⟨F, hF0, hF⟩ := exists_norm_le_of_isCompact hM hf
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_isCompact hM fun p : Fin 3 × Fin 3 =>
    hE.frameDeriv (hd p.2) p.1
  refine ⟨3 + κ + F + 6 * C ^ 2, by positivity, fun s hs x hx y => ?_⟩
  set v := SeibergWitten.direction (P.isLocalFrameOn s) (P.datum s).field
  have hv : LargeField.perturbation v (v - P.form s) 1 = (P.datum s).perturbation :=
    funext fun _ => Prod.ext (funext fun y => funext fun k => by
      change 1 * v y k - (v y k - P.form s y k) = P.form s y k
      ring) rfl
  have hx' := isPath_of_isStationary one_pos (hv ▸ hx)
  rw [Real.sqrt_one, inv_one, one_smul] at hx'
  obtain ⟨B, hB, -⟩ := exists_slice_le (hn s) hx'
  have h2 : ‖x.2 y‖ ^ 2 ≤ 1 + κ := (h1 s hs 1 one_pos _ B hx' (fun _ => hB) 0 y).trans_eq (by simp)
  have hC2 := sq_nonneg C
  refine ⟨by linarith [sq_nonneg (‖x.2 y‖ - 1)], fun k => ?_⟩
  have h3 := (congrArg (fun a => frameCurl (P.isLocalFrameOn s) (fun k (y : Y) => a y k) k y)
    (sub_zero x.1)).symm.trans (frameCurl_sub (he := P.isLocalFrameOn s) (u := (P.datum s).field)
      hx.smooth.1 (b := 0) contMDiff_const y k)
  refine (congrArg abs (h3.trans (congrArg (· - _) ((isPath_const_iff.1 hx').2.1 y k)))).trans_le ?_
  have h4 := abs_le.1 (abs_starCurvature_zero_le (hn s) (hn1 s) (fun i k => hC (i, k) s hs y) k)
  have h5 := abs_le.1 ((abs_spinorVector_le (hn1 s y) (x.2 y) k).trans h2)
  have h6 := abs_le.1 (hF k s hs y)
  change |1 * (spinorVector (v y) (x.2 y) k - v y k) + (v y k - P.form s y k) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- **The functional and the degree** of stationary pairs differ by a bounded amount. -/
theorem exists_abs_chernSimonsDirac_add_le_of_isCompact (hM : IsCompact M) (L : ℝ) :
    ∃ C, ∀ s ∈ M, ∀ x, IsStationary (P.datum s).isLocalFrameOn (P.datum s).field
      (P.datum s).perturbation x → ∀ T ∈ symmOps _, ‖T - (P.datum s).zeroPart x‖ ≤ L →
        ∀ m, (P.datum s).HasFlow T m → |chernSimonsDirac (P.datum s).isLocalFrameOn
          (P.datum s).field x + 2 * Real.pi ^ 2 * m| ≤ C := by
  borelize Y
  have hdir (t : ℝ) := funext (direction_datum (P := P) t)
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field) :=
    SeibergWitten.contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  obtain ⟨K₁, hK₁, h₁⟩ := P.exists_norm_spinor_le hM
  obtain ⟨K₂, h₂⟩ := P.exists_isComparable hM
  obtain ⟨V, hV0, hV⟩ := LargeField.IsFrameFamily.exists_frameVolume_le
    ⟨P.frame 0, P.isLocalFrameOn 0, P.contMDiff_frame⟩ P.isLocalFrameOn hM
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn 0)
  obtain ⟨E, hE, hpos⟩ := e
  obtain rfl : E = P.frame 0 := he
  set K := 1 + K₁ + |K₂| + (|L| + (1 + ‖imQCLM‖) * K₁)
  have hK : 0 ≤ (1 + ‖imQCLM‖) * K₁ := by positivity
  obtain ⟨C, hC⟩ := exists_abs_chernSimonsDirac_add_le ⟨_, hE, hpos⟩ hn K
  refine ⟨|C| * (√|C| * (|C| * V + 1)), fun s hs x hx T hT hTx m hm => ?_⟩
  have hC0 := abs_nonneg C
  have hK1 : 1 + K₁ ≤ K := by linarith [abs_nonneg K₂, abs_nonneg L]
  have hx' : IsSmoothField ((x.1, 0) : MonopoleFloer.Field Y) := ⟨hx.smooth.1, contMDiff_const⟩
  have h3 : IsVacuumDensity (P.isLocalFrameOn s) (P.datum s).field K |C|
      ((x.1, fun _ => 0) : MonopoleFloer.Field Y) fun _ => 1 :=
    { contMDiff := contMDiff_const
      nonneg := fun _ => zero_le_one
      le := fun _ => by linarith
      abs_frameDeriv_le := fun k y => by
        rw [frameDeriv_fun_const, abs_zero]
        exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      abs_frameCurl_le := fun k y => ((h₁ s hs x hx y).2 k).trans (by
        rw [mul_one]
        nlinarith)
      abs_sub_norm_sq_le := fun y => by simp
      norm_twistedDeriv_sq_le := fun k y => by
        have h : 0 ≤ K * |C| * (|C| * 1 + 1) :=
          mul_nonneg (mul_nonneg (by linarith) hC0) (by linarith)
        simpa [twistedDeriv, frameDeriv_fun_const] using h }
  have h4 : ‖T - (P.datum s).zeroPart (x.1, 0)‖ ≤ K := by
    have h5 := SliceDatum.norm_zeroPart_sub_le (D := P.datum s) (c := (P.form s, 0)) rfl hx.smooth
      hx' hK₁ fun y => ⟨(congrArg norm (sub_self (x.1 y))).trans_le (norm_zero.trans_le hK₁),
        (congrArg norm (sub_zero (x.2 y))).trans_le (h₁ s hs x hx y).1⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((P.datum s).zeroPart x) _).trans
      ((add_le_add hTx h5).trans (by linarith [le_abs_self L, abs_nonneg K₂]))
  have h5 := hC P s ⟨_, P.isLocalFrameOn s, fun y => (orientation_eq_of_det_frameMatrix_pos _ hE _
    (P.det_frameMatrix_pos s 0 y)).trans (hpos y)⟩ rfl
      ((h₂ s hs).mono (by linarith [le_abs_self K₂, abs_nonneg L])) ((hdir s).trans (hdir 0).symm)
        |C| (le_abs_self C) (x.1, 0) hx' _ h3 T hT h4 m hm
  have h6 := chernSimonsDirac_eq_of_diracOperator_eq_zero (he := P.isLocalFrameOn s)
    (u := (P.datum s).field) hx.smooth (funext fun y => (add_zero _).symm.trans
      (congrFun (congrArg Prod.snd hx.gradient_eq_zero) y))
  have h7 : ∫ _ : Y, (1 : ℝ) ∂frameVolume (P.frame s) ≤ V := by simpa using hV s hs
  refine (congrArg (fun a => |a + 2 * Real.pi ^ 2 * m|) h6).trans_le (h5.trans ?_)
  have h8 : 0 ≤ ∫ _ : Y, (1 : ℝ) ∂frameVolume (P.frame s) := integral_nonneg fun _ => zero_le_one
  gcongr
  exact le_abs_self C

end FurtherProofs.MonopoleKnot.DataPath
