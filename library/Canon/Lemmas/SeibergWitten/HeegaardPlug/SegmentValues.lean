/-
The values of stationary pairs for a path of exact fields, in torsion classes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleValue
import Canon.Lemmas.MonopoleFloer.Levels.TorsionDegree
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLevels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentLevels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentZeroEnergy

/-!
# Values for a path of fields

Let the first Chern class of the spin-c structure be torsion.  For large multiples of the fields of
a path, the stationary pairs of low level have small degrees and small values, but the reducible
pairs have large ones.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildPath.eventually_abs_degree_le`: pairs of low level.
* `SeibergWitten.HeegaardPlug.IsMildPath.eventually_le_value_of_spinor_eq_zero`: the values of
  reducible pairs.
* `SeibergWitten.HeegaardPlug.IsMildPath.eventually_hasHighReducibles`: their degrees.
-/

open FarTopology.InstantonClosed (symmOps)
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {G : ℝ → ExactField o}

omit [CompactSpace M] [T2Space M] in
private theorem integral_opposite_le [MeasurableSpace M] [BorelSpace M] {F : ExactField o}
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hf : f = fun k x => -F.frame k x) {κ : ℝ}
    (h : κ ≤ ∫ y, F.density y ∂frameVolume F.frame) :
    ∫ y, (fun k => -F.form y fun _ => F.frame k y) ⬝ᵥ F.field y ∂frameVolume f ≤ -κ := by
  rw [ExactField.frameVolume_opposite hf]
  refine le_trans (le_of_eq ?_) (neg_le_neg h)
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => (neg_dotProduct _ _).trans
    (congrArg Neg.neg (F.density_eq_dotProduct y).symm))

/-- The data at the time `t` with the one-form of the field `F`. -/
private theorem exists_form_eq {F : ExactField o} {P : DataPath M} {t : ℝ}
    (hP : P.frame t = fun k x => -F.frame k x) (r : ℝ) : ∃ ξ ξ' : M → Fin 3 → ℝ,
    ∃ (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ'),
      (P.exactLine t hξ hξ').form 0 = r • F.field := by
  refine ⟨r • fun (y : M) k => -F.form y fun _ => F.frame k y, 0,
    (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp F.contMDiff_form.neg,
    contMDiff_const, ?_⟩
  change exactForm _ (_ + (0 : ℝ) • 0) = _
  rw [smul_zero, add_zero]
  exact ExactField.exactForm_opposite (P.isLocalFrameOn t) hP r

private theorem sub_le_mul_sq {B ε k r v : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hr' : |B| / ε + 2 * Real.pi ^ 2 ≤ r) (hv : v ≤ B * r) (hk : -(ε * r) ≤ k) :
    v - 2 * Real.pi ^ 2 * k ≤ ε * r ^ 2 := by
  have h1 : -(2 * Real.pi ^ 2 * k) ≤ 2 * Real.pi ^ 2 * (ε * r) := by nlinarith [sq_nonneg Real.pi]
  have h2 : B * r ≤ |B| * r := mul_le_mul_of_nonneg_right (le_abs_self B) hr.le
  have h3 : |B| + 2 * Real.pi ^ 2 * ε ≤ ε * r := by
    have h3 := mul_le_mul_of_nonneg_left hr' hε.le
    rwa [mul_add, mul_div_cancel₀ _ hε.ne', mul_comm ε (2 * Real.pi ^ 2)] at h3
  nlinarith [mul_le_mul_of_nonneg_right h3 hr.le]

private theorem mul_add_le {B β β₀ r v : ℝ} (hr : 0 < r) (hv : v ≤ B * r) (hβ : |β| ≤ β₀) :
    (Real.pi * r)⁻¹ * v + β ≤ |B| + β₀ := by
  refine add_le_add ?_ ((le_abs_self β).trans hβ)
  rw [inv_mul_le_iff₀ (by positivity)]
  have h1 : B * r ≤ |B| * r := mul_le_mul_of_nonneg_right (le_abs_self B) hr.le
  nlinarith [mul_nonneg (abs_nonneg B) hr.le, Real.pi_gt_three]

namespace IsMildPath

variable (hG : IsMildPath G) {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)

include hG

omit [T2Space M] in
/-- The integrals of the one-forms along the fields. -/
theorem exists_le_integral_density [Nonempty M] [MeasurableSpace M] [BorelSpace M] :
    ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, κ ≤ ∫ y, (G s).density y ∂frameVolume (G s).frame := by
  obtain ⟨ρ, -, -, -, hρ, -, -, hint⟩ := hG.exists_density
  have := isFiniteMeasure_frameVolume (G 0).isFrame
  have h1 : Continuous fun s => ∫ y, (G s).density y ∂frameVolume (G s).frame := by
    simp only [fun s => hint s (G s).density]
    have h1 := continuous_parametric_integral_of_continuous (μ := frameVolume (G 0).frame)
      (f := fun s y => ρ s y * (G s).density y) (by
        simp only [Function.uncurry_def, ExactField.density_eq_dotProduct]
        exact hρ.mul (hG.isSmoothFunctionFamily_form.continuous.dotProduct
          hG.isSmoothFunctionFamily_field.continuous)) isCompact_univ
    simpa only [Measure.restrict_univ] using h1
  obtain ⟨s₀, hs₀, h2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    h1.continuousOn (s := Icc (0 : ℝ) 1)
  exact ⟨_, (hG.hasMildZeros s₀ hs₀).integral_density_pos, fun s hs => h2 hs⟩

variable [ConnectedSpace M]

include hn

/-- **Reducible pairs have large values**, for large multiples of the fields of a path, if the
integrals of the densities have a positive lower bound. -/
theorem eventually_le_value_of_spinor_eq_zero [MeasurableSpace M] [BorelSpace M]
    (hn0 : ∀ x, n x ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hκs : ∀ s ∈ Icc (0 : ℝ) 1, κ ≤ ∫ y, (G s).density y ∂frameVolume (G s).frame) :
    ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = n →
      HasFlatConnection (P.isLocalFrameOn t) (P.datum t).field →
      ∀ h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • (G s).field, 0),
      ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (fun _ => (r • (G s).field, 0)) x → x.2 = 0 →
          κ / 16 * r ^ 2 ≤ ((P.datum t).perturb h).value x 0 := by
  obtain ⟨Q, hQ, hQd, -⟩ := ExactField.exists_dataPath hG.isFrameFamily
    hG.isSmoothFunctionFamily_field hn hn0 1
  by_cases hf : HasFlatConnection (Q.isLocalFrameOn 0) (Q.datum 0).field
  · obtain ⟨C, hC⟩ := Q.exists_le_value_of_spinor_eq_zero hf hG.isSmoothFunctionFamily_field
      (l := fun s y k => -(G s).form y fun _ => (G s).frame k y) hG.isSmoothFunctionFamily_form.neg
      (fun s k y => ExactField.frameCurl_opposite (Q.isLocalFrameOn s) (hQ s) k y) isCompact_Icc hκ
      fun s hs => integral_opposite_le (hQ s) (hκs s hs)
    filter_upwards [eventually_ge_atTop C] with r hr s hs P t hP hPn _ h x hx hx0
    obtain ⟨ξ, ξ', hξ, hξ', h1⟩ := exists_form_eq hP r
    set P' := P.exactLine t hξ hξ'
    have h2 : (P'.datum 0).IsSmallChange 1 fun _ => (r • (G s).field, 0) := by
      rw [← h1]
      exact SliceDatum.isSmallChange_perturbation one_pos
    exact hC s hs r hr P' 0 (hP.trans (hQ s).symm) (hPn.trans hQd.symm) h1 h h2 x hx hx0
  · exact .of_forall fun r s hs P t hP hPn h => absurd
      (DataPath.hasFlatConnection_of_eq (P' := P) (s := t) (hPn.trans hQd.symm) h) hf

/-- **Reducible pairs have large values**, for large multiples of the fields of a path. -/
theorem exists_le_value_of_spinor_eq_zero (hn0 : ∀ x, n x ≠ 0) :
    ∃ ε > 0, ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = n →
      HasFlatConnection (P.isLocalFrameOn t) (P.datum t).field →
      ∀ h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • (G s).field, 0),
      ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (fun _ => (r • (G s).field, 0)) x → x.2 = 0 →
          ε * r ^ 2 ≤ ((P.datum t).perturb h).value x 0 := by
  borelize M
  obtain ⟨κ, hκ, hκs⟩ := hG.exists_le_integral_density
  exact ⟨κ / 16, div_pos hκ (by norm_num),
    hG.eventually_le_value_of_spinor_eq_zero hn hn0 hκ hκs⟩

/-- **Reducible pairs have large degrees**, for large multiples of the fields of a path. -/
theorem eventually_hasHighReducibles (hn0 : ∀ x, n x ≠ 0) :
    ∀ᶠ r : ℝ in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = n →
      ∀ h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • (G s).field, 0),
        ((P.datum t).perturb h).HasHighReducibles ⌊r⌋ := by
  borelize M
  obtain ⟨κ, hκ, hκs⟩ := hG.exists_le_integral_density
  obtain ⟨V, hV⟩ := hG.exists_volume_le_sq
  obtain ⟨Q, hQ, hQd, -⟩ := ExactField.exists_dataPath hG.isFrameFamily
    hG.isSmoothFunctionFamily_field hn hn0 1
  obtain ⟨C, hC⟩ := Q.exists_hasHighReducibles_of_zeros hG.isSmoothFunctionFamily_field
    (l := fun s y k => -(G s).form y fun _ => (G s).frame k y) hG.isSmoothFunctionFamily_form.neg
    (fun s k y => ExactField.frameCurl_opposite (Q.isLocalFrameOn s) (hQ s) k y) isCompact_Icc
    ⟨V, fun s hs ε hε => (ExactField.frameVolume_opposite (hQ s)).symm ▸ hV s hs ε hε⟩ hκ
    fun s hs => integral_opposite_le (hQ s) (hκs s hs)
  filter_upwards [eventually_ge_atTop C] with r hr s hs P t hP hPn h
  obtain ⟨ξ, ξ', hξ, hξ', h1⟩ := exists_form_eq hP r
  have h2 := hC s hs r hr (P.exactLine t hξ hξ') 0 (hP.trans (hQ s).symm) (hPn.trans hQd.symm) h1
  have h3 : (P.datum t).perturb h = (P.exactLine t hξ hξ').datum 0 := by
    unfold DataPath.datum
    simp only [SliceDatum.perturb, h1]
    rfl
  exact h3 ▸ h2

/-- **Pairs of low level have small degrees and values**, for large multiples of the fields of a
path. -/
theorem eventually_abs_degree_le (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = n →
      HasFlatConnection (P.isLocalFrameOn t) (P.datum t).field →
      ∀ h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • (G s).field, 0),
      ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (fun _ => (r • (G s).field, 0)) x →
      ∀ T ∈ symmOps _, ‖T - (P.datum t).zeroPart x‖ ≤ 1 → ∀ k, (P.datum t).HasFlow T k →
        ((P.datum t).perturb h).value x k ≤ B * r →
          |(k : ℝ)| ≤ ε * r ∧ ((P.datum t).perturb h).value x 0 ≤ ε * r ^ 2 := by
  borelize M
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  have hv := hG.isSmoothFunctionFamily_field
  have hdf : IsSmoothFunctionFamily fun s =>
      direction (G s).isFrame fun y => (G s).vector (n y) y := by
    simpa only [hdir] using LargeField.isSmoothFunctionFamily_const hn
  obtain ⟨W, τ, hW, -⟩ := exists_isVacuumData hG.isFrameFamily hdf (fun s y => by rw [hdir, hn1]) hv
    fun s => (G s).codifferential_eq_zero
  obtain ⟨b, hb, hbE⟩ := hG.exists_isZeroEnergy hn hn1
  obtain ⟨b₀, hb₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨J, hJ⟩ := hG.exists_integral_le hn hn1 hW (|B| + b₀ + 1)
  obtain ⟨V, hV⟩ := hG.exists_volume_le_sq
  obtain ⟨Q, hQ, hQd, -⟩ := ExactField.exists_dataPath hG.isFrameFamily
    hG.isSmoothFunctionFamily_field hn (fun y h => by simpa [h] using hn1 y) 1
  by_cases hf : HasFlatConnection (Q.isLocalFrameOn 0) (Q.datum 0).field
  swap
  · exact .of_forall fun r s hs P t hP hPn h => absurd
      (DataPath.hasFlatConnection_of_eq (P' := P) (s := t) (hPn.trans hQd.symm) h) hf
  obtain ⟨C, hC, h2⟩ := Q.exists_abs_degree_le hf hv (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ⟨V, fun s hs ε hε => (ExactField.frameVolume_opposite (hQ s)).symm ▸ hV s hs ε hε⟩ J hε
  filter_upwards [hG.exists_abs_level_sub_le hn hn1 hW hbE (|B| + b₀) one_pos,
    eventually_ge_atTop C, eventually_ge_atTop 1,
    eventually_ge_atTop (|B| / ε + 2 * Real.pi ^ 2)] with r h3 hrC hr hr₃ s hs P t hP hPn _ h x hx T
      hT hTx k hk hvB
  subst hPn
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h5 := mul_add_le (β := b s) hr0 hvB (hb₀ s hs)
  have h4 := h3 s hs P t hP rfl h x hx T hT hTx k hk (.inl h5)
  have h6 := hJ s hs r hr _ (ExactField.isPath_of_isStationary (P.isLocalFrameOn t) hP hr0 hx)
    ((neg_le_sub_iff_le_add.1 (abs_le.1 h4).1).trans (add_le_add_left h5 1))
  have h7 (y : M) : direction (M := M) (P.isLocalFrameOn t) (P.datum t).field y =
      P.direction y := by
    refine (P.direction_datum t y).trans ?_
    have h8 : ∑ j, P.direction y j ^ 2 = 1 := by simpa only [sq, dotProduct] using hn1 y
    change (√(∑ j, P.direction y j ^ 2))⁻¹ • P.direction y = _
    rw [h8, Real.sqrt_one, inv_one, one_smul]
  have h8 := h2 s hs r hrC P t (hP.trans (hQ s).symm) hQd.symm x hx.smooth
    (LargeField.isPath_of_isStationary hr0 (by
      rwa [show LargeField.perturbation (G s).field 0 r = fun _ => (r • (G s).field, 0) from
        funext fun _ => Prod.ext (funext₂ fun y k => sub_zero _) rfl]))
    (by
      simp only [h7, ExactField.frameVolume_opposite hP]
      exact h6) T hT hTx k hk
  refine ⟨h8, ?_⟩
  have h9 : ((P.datum t).perturb h).value x 0 =
      ((P.datum t).perturb h).value x k - 2 * Real.pi ^ 2 * k := by
    simp only [SliceDatum.value]
    push_cast
    ring
  exact h9.trans_le (sub_le_mul_sq hε hr0 hr₃ hvB (abs_le.1 h8).1)

end IsMildPath

end SeibergWitten.HeegaardPlug
