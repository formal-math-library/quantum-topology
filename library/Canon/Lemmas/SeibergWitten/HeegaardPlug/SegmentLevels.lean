/-
The levels of stationary pairs for a path of exact fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ZerosValue
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentCurrent
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Levels for a path of fields

The stationary pairs for the data in the opposite frames are solutions for the fields of the path.
For large multiples of the fields their levels are nearly their energies, as long as one of both is
bounded.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.areOpposite`: the opposite data.
* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros.isMildSegment`: segments of one field.
* `SeibergWitten.HeegaardPlug.IsMildSegment.frame_opposite`: the opposite frame of a segment.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_abs_level_sub_le`: the levels.
-/

open FarTopology.InstantonClosed (symmOps)
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

/-- The data of a path, read in the opposite frame. -/
theorem FurtherProofs.MonopoleKnot.DataPath.areOpposite {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] (Q : DataPath Y) {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {r : ℝ}
    (h : Q.frame r = e) (c : Y → Fin 3 → ℝ) :
    let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, Q.direction y k • e k y
    AreOpposite (Q.opposite.datum r).frame e (Q.opposite.datum r).field u (fun _ => (c, 0))
      fun _ => (c, 0) := by
  subst h
  refine ⟨funext₂ fun k (y : Y) => (neg_neg _).symm, funext fun (y : Y) => ?_,
    fun _ => Prod.ext (neg_neg _).symm neg_zero.symm⟩
  change ∑ k, _ • Q.frame r k y = -∑ k, Q.direction y k • -Q.frame r k y
  simp only [smul_neg, Finset.sum_neg_distrib, neg_neg]

namespace SeibergWitten.HeegaardPlug

/-- An exact field with mild zeros that does not change. -/
theorem ExactField.HasMildZeros.isMildSegment {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} (h : G.HasMildZeros) :
    IsMildSegment fun _ => G where
  isFrameFamily := isFrameFamily_const G.isFrame
  isSmoothFunctionFamily_form := LargeField.isSmoothFunctionFamily_const G.contMDiff_form
  isSmoothFunctionFamily_field := LargeField.isSmoothFunctionFamily_const G.contMDiff
  frame_eq _ := rfl
  form_eq s x := by rw [← add_smul, sub_add_cancel, one_smul]
  hasMildZeros _ _ := h
  exists_volume_le := by
    obtain ⟨C, p, hp, h⟩ := h.exists_volume_le
    exact ⟨C, p, hp, fun _ _ => h⟩
  exists_energy := by
    obtain ⟨K, k, hk, h⟩ := h.exists_energy
    exact ⟨K, k, hk, fun _ _ => h⟩

/-- If `w` is near `E`, up to a small multiple of a mass `J` that grows at most linearly with `E`,
and one of them is bounded, then the difference is small. -/
private theorem exists_abs_sub_le {p : ℝ} (hp : 0 ≤ p) (q a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ w E J : ℝ, J ≤ p * E + q → |w - E| ≤ δ * (J + 1) → w ≤ a ∨ E ≤ a →
      |w - E| ≤ η := by
  set B := 2 * |a| + |q| + 1
  have hB0 : 0 ≤ B := by positivity
  have hN : 0 < p * B + |q| + 1 := by positivity
  refine ⟨min (1 / (2 * (p + 1))) (η / (p * B + |q| + 1)), by positivity,
    fun w E J hJ h hwE => ?_⟩
  set δ := min (1 / (2 * (p + 1))) (η / (p * B + |q| + 1))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (p + 1) ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _ : δ ≤ 1 / (2 * (p + 1)))
    linarith
  have hδ2 : δ * (p * B + |q| + 1) ≤ η := (le_div_iff₀ hN).1 (min_le_right _ _)
  have ha := le_abs_self a
  have hq := le_abs_self q
  have hE : E ≤ B := by
    rcases hwE with h1 | h1
    · by_contra! h2
      have h3 := (abs_le.1 h).1
      have h4 := mul_le_mul_of_nonneg_left (by linarith : J + 1 ≤ p * E + (|q| + 1)) hδ0.le
      have h5 : δ * (p * E + (|q| + 1)) ≤ 1 / 2 * (E + (|q| + 1)) := by
        have h6 : 0 ≤ E + (|q| + 1) := by linarith [abs_nonneg q]
        have h7 := mul_le_mul_of_nonneg_right hδ1 h6
        nlinarith [mul_nonneg hδ0.le hp, abs_nonneg q, mul_nonneg hδ0.le (hB0.trans h2.le)]
      linarith
    · linarith [abs_nonneg a, abs_nonneg q]
  refine h.trans ((mul_le_mul_of_nonneg_left ?_ hδ0.le).trans hδ2)
  linarith [mul_le_mul_of_nonneg_left hE hp]

/-- The perturbation `r v`. -/
private theorem perturbation_eq {Y : Type} (v : Y → Fin 3 → ℝ) (r : ℝ) :
    (fun _ => (r • v, 0)) = LargeField.perturbation v 0 r :=
  funext fun _ => Prod.ext (funext₂ fun y k => (sub_zero (r * v y k)).symm) rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  [ConnectedSpace M]

section Field

variable {F : ExactField o} {P : DataPath M} {t : ℝ} (hP : P.frame t = fun k x => -F.frame k x)

include hP

/-- The value at a pair with a harmonic spinor, by the curvature in the frame of the field. -/
private theorem value_eq [MeasurableSpace M] [BorelSpace M] {r : ℝ}
    (h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • F.field, 0))
    {x : MonopoleFloer.Field M} (hx : IsSmoothField x)
    (hD : diracOperator (P.isLocalFrameOn t) (P.datum t).field x.1 x.2 = 0) (k : ℤ) :
    let K := starCurvature F.isFrame fun y => F.vector (P.direction y) y
    ((P.datum t).perturb h).value x k =
      chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (x.1, 0) + 2 * Real.pi ^ 2 * k +
        1 / 4 * (r * ∫ y, (fun k => F.form y fun _ => F.frame k y) ⬝ᵥ
          (K 0 y - K (-x.1) y) ∂frameVolume F.frame) := by
  borelize M
  intro K
  have ho := ExactField.areOpposite_smul hP P.direction r
  set l : M → Fin 3 → ℝ := fun y k => F.form y fun _ => F.frame k y
  refine (SliceDatum.value_eq_integral (D := (P.datum t).perturb h) (c := r • F.field)
    (l := r • fun (y : M) k => -F.form y fun _ => F.frame k y) rfl
    ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp F.contMDiff_form.neg)
    (fun y k => congrFun₂ (ExactField.exactForm_opposite (P.isLocalFrameOn t) hP r) y k) hx hD
    k).trans (congrArg₂ (· + ·) rfl (congrArg (1 / 4 * ·) ?_))
  set K' : (M → Fin 3 → ℝ) → M → Fin 3 → ℝ := starCurvature (P.isLocalFrameOn t) (P.datum t).field
  have hK (c : M → Fin 3 → ℝ) : K' c = K (-c) :=
    (ho.starCurvature (P.isLocalFrameOn t) F.isFrame c).symm
  change ∫ y : M, (r • -l y) ⬝ᵥ (K' x.1 y - K' 0 y) ∂frameVolume (P.frame t) = _
  rw [hK, hK, neg_zero, ExactField.frameVolume_opposite hP, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (r • -l y) ⬝ᵥ (K (-x.1) y - K 0 y) = r * (l y ⬝ᵥ (K 0 y - K (-x.1) y))
  rw [smul_dotProduct, neg_dotProduct, ← dotProduct_neg, neg_sub, smul_eq_mul]

/-- The level less the energy. -/
private theorem level_sub_energy [MeasurableSpace M] [BorelSpace M] (hF : F.HasMildZeros)
    {r b : ℝ} (hr : 0 < r) (hd : ∀ y, P.direction y ⬝ᵥ P.direction y = 1) {W : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ} (hW : IsVacuumData F.isFrame
      (fun y => F.vector (P.direction y) y) F.field W τ)
    (hWi : Integrable W (frameVolume F.frame)) (hb : F.IsZeroEnergy P.direction b)
    (h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • F.field, 0))
    {x : MonopoleFloer.Field M} (hx : IsSmoothField x)
    (hD : diracOperator (P.isLocalFrameOn t) (P.datum t).field x.1 x.2 = 0) (k : ℤ) (φ : M → ℍ[ℝ]) :
    (Real.pi * r)⁻¹ * ((P.datum t).perturb h).value x k + b -
      VortexLine.energy F.isFrame (fun y => F.vector (P.direction y) y)
        (fun y k => F.form y fun _ => F.frame k y) W (-x.1, φ) =
      (Real.pi * r)⁻¹ * (chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (x.1, 0) +
        2 * Real.pi ^ 2 * k) := by
  have hdir := ExactField.direction_eq (G := F) hd
  have hn := P.contMDiff_direction
  have h1 : b = VortexLine.energy F.isFrame (fun y => F.vector (P.direction y) y)
      (fun y k => F.form y fun _ => F.frame k y) W 0 := by
    borelize M
    exact hb.eq hF hn P.direction_ne_zero ⟨W, τ, hW, hWi, rfl⟩
  have h2 := value_eq hP h hx hD k
  set K := starCurvature F.isFrame fun y => F.vector (P.direction y) y
  set l : M → Fin 3 → ℝ := fun y k => F.form y fun _ => F.frame k y
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l := F.contMDiff_form
  have hK {c : M → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) :
      Integrable (K c) (frameVolume F.frame) := .of_eval fun k =>
    integrable_frameVolume F.isFrame (continuous_starCurvature (hdir.symm ▸ hn) hc k)
  have h3 : ∫ y, l y ⬝ᵥ (K 0 y - K (-x.1) y) ∂frameVolume F.frame =
      ∫ y, l y ⬝ᵥ (W y - K (-x.1) y) ∂frameVolume F.frame -
        ∫ y, l y ⬝ᵥ (W y - K 0 y) ∂frameVolume F.frame := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (integral_sub
      (integrable_dotProduct hl.continuous (hWi.sub (hK hx.1.neg)))
      (integrable_dotProduct hl.continuous (hWi.sub (hK contMDiff_const))))
    exact ((dotProduct_sub _ _ _).symm.trans (congrArg _ (sub_sub_sub_cancel_left _ _ _))).symm
  rw [h2, h3, h1]
  change _ + (4 * Real.pi)⁻¹ * ∫ y, l y ⬝ᵥ (W y - K 0 y) ∂frameVolume F.frame -
    (4 * Real.pi)⁻¹ * ∫ y, l y ⬝ᵥ (W y - K (-x.1) y) ∂frameVolume F.frame = _
  have := Real.pi_pos
  field_simp
  ring

end Field

variable {G : ℝ → ExactField o}

omit [ConnectedSpace M] in
/-- The opposite frame of a segment. -/
theorem IsMildSegment.frame_opposite (hG : IsMildSegment G) {Q : DataPath M}
    (hQ : IsFieldPath Q (G 0)) (r s : ℝ) : Q.opposite.frame r = fun k x => -(G s).frame k x :=
  congrArg (fun f k x => -f k x) ((hQ.frame_eq r).trans (hG.frame_eq s).symm)

/-- **The levels of stationary pairs are nearly their energies**, if one of both is bounded, with
one bound for all fields of a path. -/
theorem IsMildPath.exists_abs_level_sub_le (hG : IsMildPath G) [MeasurableSpace M] [BorelSpace M]
    {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field (W s) (τ s))
    {b : ℝ → ℝ} (hb : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsZeroEnergy n (b s)) (a : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = n →
      ∀ h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • (G s).field, 0),
      ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (fun _ => (r • (G s).field, 0)) x →
      ∀ T ∈ symmOps _, ‖T - (P.datum t).zeroPart x‖ ≤ 1 → ∀ k, (P.datum t).HasFlow T k →
        let w := (Real.pi * r)⁻¹ * ((P.datum t).perturb h).value x k + b s
        let E := VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
          (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) (-x.1, (√r)⁻¹ • x.2)
        w ≤ a ∨ E ≤ a → |w - E| ≤ η := by
  borelize M
  obtain ⟨p, q, hp, hJ⟩ := hG.exists_integral_le_mul_energy_add hn hn1 hW
  obtain ⟨B, hB⟩ := hG.exists_integral_norm_le hn hn1 hW
  obtain ⟨V, hV⟩ := hG.exists_volume_le_sq
  obtain ⟨Q, hQ, hQd, -⟩ := ExactField.exists_dataPath hG.isFrameFamily
    hG.isSmoothFunctionFamily_field hn (fun y h => by simpa [h] using hn1 y) 1
  obtain ⟨C, hC0, hC⟩ := Q.exists_abs_chernSimonsDirac_add_le_of_zeros
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hG.isSmoothFunctionFamily_field (b := fun _ _ => 0)
    contMDiff_const ⟨V, fun s hs ε hε =>
      (ExactField.frameVolume_opposite (hQ s)).symm ▸ hV s hs ε hε⟩
  obtain ⟨δ, hδ, halg⟩ := exists_abs_sub_le hp q a hη
  have h1 : Tendsto (fun r : ℝ => C * r ^ (-(1 / 24) : ℝ)) atTop (𝓝 (C * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num)).const_mul C
  filter_upwards [eventually_ge_atTop (C + 1), h1.eventually_le_const (u := δ) (by simpa)]
    with r hr h1 s hs P t hP hPn
  subst hPn
  intro h x hx T hT hTZ k hk w E hwE
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have ho := ExactField.areOpposite_smul hP P.direction r
  have hx1 := ExactField.isPath_of_isStationary (n := P.direction) (P.isLocalFrameOn t) hP hr0 hx
  refine halg w E _ (hJ s hs r hr1 _ hx1) ?_ hwE
  have h2 := hC s hs r (by linarith) P t (hP.trans (hQ s).symm) (by rw [hQd]) x hx.smooth
    (LargeField.isPath_of_isStationary hr0 (perturbation_eq (G s).field r ▸ hx)) T hT hTZ k hk
  have hdir : direction (M := M) (P.isLocalFrameOn t) (P.datum t).field = P.direction :=
    (ho.direction (P.isLocalFrameOn t) (G s).isFrame).symm.trans (ExactField.direction_eq hn1)
  rw [hdir, ExactField.frameVolume_opposite hP] at h2
  have h3 : w - E = _ := level_sub_energy hP (hG.hasMildZeros s hs) hr0 hn1 (hW s) (hB s hs).1
    (hb s hs) h hx.smooth (funext fun y => (add_zero _).symm.trans
      (congrFun (congrArg Prod.snd hx.gradient_eq_zero) y)) k _
  have hJ0 : 0 ≤ ∫ y, r * ‖spinorVector (P.direction y) (((√r)⁻¹ • x.2) y) - (G s).field y‖
      ∂frameVolume (G s).frame + 1 :=
    add_nonneg (integral_nonneg fun y => by positivity) zero_le_one
  rw [h3, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine h2.trans ?_
  have h4 : r ^ (23 / 24 : ℝ) = r * r ^ (-(1 / 24) : ℝ) := by
    nth_rw 2 [← Real.rpow_one r]
    rw [← Real.rpow_add hr0]
    norm_num
  have h5 : C * r ^ (23 / 24 : ℝ) ≤ Real.pi * r * δ := by
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr0.le, Real.pi_gt_three, mul_pos hr0 hδ]
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 hJ0

end SeibergWitten.HeegaardPlug
