/-
Square mean limits of sequences of smooth fields that are Cauchy in every order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Limits in every order

By parts, the derivative along a field of the frame is continuous in square mean in the weak sense.
So a sequence of smooth fields that is Cauchy in every order and tends to a smooth field in square
mean tends to it in every order, and bounds in a jet norm pass to the limit.

## Main results

* `FarTopology.InstantonClosed.jetNorm_const_smul`: homogeneity.
* `FarTopology.InstantonClosed.FrameFields.inner_deriv`: integration by parts.
* `FarTopology.InstantonClosed.tendsto_jetNorm_sub_of_cauchy`: convergence in every order.
* `FarTopology.InstantonClosed.jetNorm_le_of_tendsto`: bounds pass to the limit.
-/

open Set Module MeasureTheory Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

namespace FrameFields

/-- The derivative of a field along a field of the frame. -/
def deriv (i : ι) (u : FrameFields he P) : FrameFields he P :=
  mk he (Manifold.frameDeriv e i ⇑u) (contMDiff_frameDeriv' he i u.contMDiff)

/-- The transpose of the derivative along a field of the frame. -/
def derivTranspose (i : ι) (v : FrameFields he P) : FrameFields he P :=
  -(deriv i v + mk he (fun x => Manifold.frameDivergence he i x • v x)
    ((contMDiff_finsetSum fun j _ => Manifold.contMDiff_structureFunction he j i j).smul
      v.contMDiff))

/-- **Integration by parts.** -/
theorem inner_deriv (i : ι) (u v : FrameFields he P) :
    ⟪deriv i u, v⟫ = ⟪u, derivTranspose i v⟫ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  have hd : ∀ x, Manifold.frameDeriv e i (fun y => ⟪u y, v y⟫) x =
      ⟪Manifold.frameDeriv e i ⇑u x, v x⟫ + ⟪u x, Manifold.frameDeriv e i ⇑v x⟫ := fun x =>
    Manifold.frameDeriv_fun_bilin e i (innerSL ℝ) (u.contMDiff.mdifferentiableAt (by simp))
      (v.contMDiff.mdifferentiableAt (by simp))
  have h0 := Manifold.integral_frameDeriv_add_frameDivergence_smul he i
    (h := fun y => ⟪u y, v y⟫)
    ((Manifold.contMDiff_bilin (innerSL ℝ) u.contMDiff v.contMDiff).of_le (by simp))
    (HasCompactSupport.of_compactSpace _)
  rw [← sub_eq_zero, inner_def, inner_def,
    ← integral_sub (integrable_inner _ _) (integrable_inner _ _), ← h0]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [derivTranspose, deriv, hd]
  change ⟪Manifold.frameDeriv e i ⇑u x, v x⟫ -
    ⟪u x, -(Manifold.frameDeriv e i ⇑v x + Manifold.frameDivergence he i x • v x)⟫ = _
  rw [inner_neg_right, inner_add_right, real_inner_smul_right, sub_neg_eq_add, smul_eq_mul]
  ring

end FrameFields

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A jet norm is absolutely homogeneous on smooth functions. -/
theorem jetNorm_const_smul (c : ℝ) (m : ℕ) {u : M → P} (hu : ContMDiff I 𝓘(ℝ, P) ∞ u)
    (he : IsLocalFrameOn I E ∞ e univ) : jetNorm e m (c • u) = |c| * jetNorm e m u := by
  have hmean : ∀ v : M → P, meanNorm e (c • v) = |c| * meanNorm e v := fun v => by
    simp [meanNorm, eLpNorm_const_smul]
  induction m generalizing u with
  | zero => exact hmean u
  | succ m ih =>
    have hd : ∀ i, Manifold.frameDeriv e i (c • u) = c • Manifold.frameDeriv e i u := fun i =>
      funext fun x => Manifold.frameDeriv_clm_apply e i (c • ContinuousLinearMap.id ℝ P)
        (hu.mdifferentiableAt (by simp))
    simp only [jetNorm, hmean, hd, fun i => ih (contMDiff_frameDeriv' he i hu), mul_add,
      Finset.mul_sum]

variable [FiniteDimensional ℝ P]

/-- **A sequence that is Cauchy in every order tends to its limit in every order.** -/
theorem tendsto_jetNorm_sub_of_cauchy {u : ℕ → FrameFields he P}
    (hC : ∀ m, ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → jetNorm e m (⇑(u i) - ⇑(u j)) < ε)
    {v : FrameFields he P} (hv : Tendsto u atTop (𝓝 v)) (m : ℕ) :
    Tendsto (fun n => jetNorm e m (⇑(u n) - ⇑v)) atTop (𝓝 0) := by
  induction m generalizing u v with
  | zero =>
    simpa [jetNorm, FrameFields.norm_eq, ← FrameFields.coe_sub] using
      tendsto_iff_norm_sub_tendsto_zero.mp hv
  | succ m ih =>
    have hsub : ∀ (i : ι) (a b : FrameFields he P),
        Manifold.frameDeriv e i (⇑a - ⇑b) = ⇑(a.deriv i) - ⇑(b.deriv i) := fun i a b => by
      have hab : ContMDiff I 𝓘(ℝ, P) ∞ (⇑a - ⇑b) := a.contMDiff.sub b.contMDiff
      show _ = Manifold.frameDeriv e i ⇑a - Manifold.frameDeriv e i ⇑b
      conv_rhs => rw [← sub_add_cancel ⇑a ⇑b, frameDeriv_add' i hab b.contMDiff]
      rw [add_sub_cancel_right]
    have hCd : ∀ i, ∀ k, ∀ ε > 0, ∃ N, ∀ a, N ≤ a → ∀ b, N ≤ b →
        jetNorm e k (⇑((u a).deriv i) - ⇑((u b).deriv i)) < ε := fun i k ε hε => by
      obtain ⟨N, hN⟩ := hC (k + 1) ε hε
      exact ⟨N, fun a ha b hb =>
        (hsub i (u a) (u b) ▸ jetNorm_frameDeriv_le k _ i).trans_lt (hN a ha b hb)⟩
    have hlim : ∀ i, Tendsto (fun n => (u n).deriv i) atTop (𝓝 (v.deriv i)) := fun i => by
      obtain ⟨g, hg, hgl⟩ := exists_contMDiff_tendsto_of_cauchy he
        (fun n => ((u n).deriv i).contMDiff) (hCd i)
      have hgt : Tendsto (fun n => (u n).deriv i) atTop (𝓝 (FrameFields.mk he g hg)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (hgl.congr fun n => by rw [FrameFields.norm_eq]; rfl)
      have heq : FrameFields.mk he g hg = v.deriv i := ext_inner_right ℝ fun w => by
        refine tendsto_nhds_unique (hgt.inner tendsto_const_nhds) ?_
        rw [FrameFields.inner_deriv]
        simpa only [FrameFields.inner_deriv] using hv.inner tendsto_const_nhds
      rwa [heq] at hgt
    have h0 : Tendsto (fun n => meanNorm e (⇑(u n) - ⇑v)) atTop (𝓝 0) := by
      simpa [FrameFields.norm_eq, ← FrameFields.coe_sub] using
        tendsto_iff_norm_sub_tendsto_zero.mp hv
    have h1 := tendsto_finsetSum Finset.univ fun i _ => ih (hCd i) (hlim i)
    simpa [jetNorm, hsub] using h0.add h1

/-- **A bound in a jet norm passes to the limit.** -/
theorem jetNorm_le_of_tendsto {u : ℕ → FrameFields he P}
    (hC : ∀ m, ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → jetNorm e m (⇑(u i) - ⇑(u j)) < ε)
    {v : FrameFields he P} (hv : Tendsto u atTop (𝓝 v)) {m : ℕ} {B : ℝ}
    (hB : ∀ n, jetNorm e m ⇑(u n) ≤ B) : jetNorm e m ⇑v ≤ B := by
  obtain ⟨C, -, hC'⟩ := exists_jetNorm_clm_le he m
    (contMDiff_const (I := I) (c := -ContinuousLinearMap.id ℝ P))
  refine ge_of_tendsto' (x := atTop) (f := fun n => B + C * jetNorm e m (⇑(u n) - ⇑v))
    ?_ fun n => ?_
  · simpa using ((tendsto_jetNorm_sub_of_cauchy hC hv m).const_mul C).const_add B
  · have h := jetNorm_add_le he m (u n).contMDiff
      (v := fun x => (-ContinuousLinearMap.id ℝ P) ((⇑(u n) - ⇑v) x))
      ((-ContinuousLinearMap.id ℝ P).contMDiff.comp ((u n).contMDiff.sub v.contMDiff))
    rw [show (⇑(u n) + fun x => (-ContinuousLinearMap.id ℝ P) ((⇑(u n) - ⇑v) x)) = ⇑v by
      funext x; simp] at h
    exact h.trans (add_le_add (hB n) (hC' _ ((u n).contMDiff.sub v.contMDiff)))

end FarTopology.InstantonClosed
