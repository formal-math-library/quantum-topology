/-
The levels of the complexes of a contact form are nearly the energies.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Levels.Slope
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFramePath
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Levels and energies

The complexes of a contact form have levels that are nearly the energies of the monopoles, for large
perturbations.  The levels change slowly as the perturbation grows.

## Main results

* `SeibergWitten.VortexSurface.IsReebPath.exists_slope_le`: the slopes of the levels.
* `SeibergWitten.VortexSurface.IsReebPath.exists_abs_sub_reebEnergy_le`: levels and energies.
-/

open FarTopology.InstantonClosed Filter Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

open Real in
/-- The level is near the energy `E`, by the value `Q` and the energy `I` of an exact solution. -/
private theorem abs_sub_energy_le {a B c η r I N E Q : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hr : B + 1 + (8 * B) ^ 2 + (2 * (1 + |N| + B * (8 * π * (|a| + |c| + 1) + 2 * B +
      8 * (1 + |N|))) / η) ^ 2 ≤ r)
    (h1 : 1 ≤ I + B) (hQ : |Q + r / 4 * I| ≤ 1 + N + B * (√r * (I + B)))
    (hE : |E - ((4 * π)⁻¹ * I + c)| ≤ min 1 (η / 2)) (h : (π * r)⁻¹ * -Q + c ≤ a ∨ E ≤ a) :
    |(π * r)⁻¹ * -Q + c - E| ≤ η := by
  have hπ := pi_gt_three
  set M := 8 * π * (|a| + |c| + 1) + 2 * B + 8 * (1 + |N|) with hM
  have hN := abs_nonneg N
  have ha := abs_nonneg a
  have hc := abs_nonneg c
  have hM0 : 0 ≤ M := by positivity
  have h0 : 0 ≤ (8 * B) ^ 2 := by positivity
  have h2 : 0 ≤ (2 * (1 + |N| + B * M) / η) ^ 2 := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hs1 : 1 ≤ √r := one_le_sqrt.2 hr1
  have hs2 : 8 * B ≤ √r := le_sqrt_of_sq_le (by linarith)
  have hs3 : 2 * (1 + |N| + B * M) / η ≤ √r := le_sqrt_of_sq_le (by linarith)
  have hst : √r * √r = r := mul_self_sqrt hr0.le
  have hpr : 0 < π * r := by positivity
  set w := (π * r)⁻¹ * -Q with hw
  have hQw : Q = -(r * (π * w)) := by rw [hw]; field_simp
  -- the energy is bounded
  have h3 : I + B ≤ M := by
    rcases h with h | h
    · have h4 : B * (√r * (I + B)) ≤ r / 8 * (I + B) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (sqrt_nonneg r))
          (by linarith : 0 ≤ I + B)
        rw [hst] at this
        linarith
      have h5 := (abs_le.1 hQ).2
      rw [hQw] at h5
      have h6 : r * (I - B) ≤ r * (8 * (π * w) + 8 * (1 + |N|)) := by
        have h7 : 1 + |N| ≤ r * (1 + |N|) := le_mul_of_one_le_left (by positivity) hr1
        linarith [le_abs_self N]
      have h7 := le_of_mul_le_mul_left h6 hr0
      have h8 : π * w ≤ π * (|a| + |c|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith [le_abs_self a, neg_abs_le c]
      linarith
    · have h4 := (abs_le.1 (hE.trans (min_le_left _ _))).1
      have h5 : (4 * π)⁻¹ * I ≤ |a| + |c| + 1 := by linarith [le_abs_self a, neg_abs_le c]
      rw [inv_mul_le_iff₀ (by positivity)] at h5
      have h6 : 0 ≤ π * (|a| + |c| + 1) := by positivity
      linarith
  have h4 : |w - (4 * π)⁻¹ * I| ≤ η / 2 := by
    have h5 : w - (4 * π)⁻¹ * I = -((π * r)⁻¹ * (Q + r / 4 * I)) := by
      rw [hw]
      field_simp
      ring
    rw [h5, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hpr), inv_mul_le_iff₀ hpr]
    have h6 : 1 + N + B * (√r * (I + B)) ≤ √r * (1 + |N| + B * M) := by
      have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ B * √r)
      have h8 : 1 + |N| ≤ √r * (1 + |N|) := le_mul_of_one_le_left (by positivity) hs1
      linarith [le_abs_self N]
    rw [div_le_iff₀ hη] at hs3
    have h7 := mul_le_mul_of_nonneg_left hs3 (sqrt_nonneg r)
    rw [← mul_assoc √r √r, hst] at h7
    have h8 : r * η ≤ π * (r * η) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have h5 := hE.trans (min_le_right _ _)
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {P : DataPath Y}

/-- The energies of two connections that are near each other, up to a gauge transformation. -/
private theorem abs_energy_sub_le [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (h : IsReebFrame o he α v)
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u)) (hu0 : ∀ y, u y ≠ 0)
    {x x₀ : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx₀ : IsSmoothField x₀) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {κ : ℝ} (hκ : ∀ y, ‖(gaugeField he u g x - x₀).1 y‖ ≤ κ) :
    |VortexLine.energy he u (fun y k => α y fun _ => e k y) (starCurvature he u 0) x -
      (4 * Real.pi)⁻¹ * ∫ y, (fun k => -α y fun _ => e k y) ⬝ᵥ (starCurvature he u x₀.1 y -
        starCurvature he u 0 y) ∂frameVolume e| ≤
      (4 * Real.pi)⁻¹ * (3 * (frameVolume e).real univ) * κ := by
  have hα := contMDiff_pi_space.2 h.contMDiff_apply
  have := isFiniteMeasure_frameVolume he
  have hgx := isSmoothField_gaugeField hu hg hx
  have hn (y : Y) := dotProduct_direction_self he u (hu0 y)
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
  have h1 (y : Y) (k : Fin 3) : frameCurl he (fun k y => α y fun _ => e k y) k y = v y k :=
    h.frameCurl_eq k y
  have h2 := integral_dotProduct_starCurvature_sub (u := u) hα h1 h0 hgx.1
  have h3 := integral_dotProduct_starCurvature_sub (u := u) hα h1 h0 hx₀.1
  have h4 (y : Y) : (fun k => -α y fun _ => e k y) ⬝ᵥ (starCurvature he u x₀.1 y -
      starCurvature he u 0 y) = (fun k => α y fun _ => e k y) ⬝ᵥ (starCurvature he u 0 y -
        starCurvature he u x₀.1 y) :=
    Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
  have hi {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      Integrable (fun y => (0 - a) y ⬝ᵥ v y) (frameVolume e) :=
    integrable_frameVolume he (Continuous.dotProduct (h0.sub ha).continuous h.contMDiff.continuous)
  simp only [VortexLine.energy, h4]
  rw [← LargeField.starCurvature_gaugeField hu hn hg hx, h2, h3, ← mul_sub, ← integral_sub
    (hi hgx.1) (hi hx₀.1), abs_mul, abs_of_pos (by positivity), mul_assoc, mul_right_comm 3,
    ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_))
    (by positivity)
  rw [← sub_dotProduct]
  refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq (b := ∑ _ : Fin 3, κ) (by simp)
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (LargeField.abs_apply_le_one
    (h.dotProduct_self y) k)).trans ((norm_le_pi_norm _ k).trans (Eq.trans_le ?_ (hκ y)))
  rw [← norm_neg]
  congr 1
  simp [neg_add_eq_sub]

variable [ConnectedSpace Y]

omit [ConnectedSpace Y] in
/-- The frames of opposite paths. -/
private theorem areOpposite_frame [MeasurableSpace Y] [BorelSpace Y] (P : DataPath Y) (t : ℝ) :
    AreOpposite (P.frame t) (P.opposite.frame t) (fun y => ∑ k, P.direction y k • P.frame t k y)
      (fun y => ∑ k, P.direction y k • P.opposite.frame t k y) (fun _ => 0) fun _ => 0 :=
  ⟨rfl, funext fun y => by simp [DataPath.opposite], fun x => by simp [oppositeField]; rfl⟩

omit [ConnectedSpace Y] in
/-- The Reeb field is the exterior derivative of the form `-α` in the opposite frames. -/
theorem IsReebPath.frameCurl_opposite (hP : IsReebPath P o α v) (t : ℝ) (k : Fin 3) (y : Y) :
    frameCurl (P.opposite.isLocalFrameOn t) (fun k y => -α y fun _ => P.frame 0 k y) k y =
      v y k := by
  borelize Y
  refine Eq.trans ?_ (hP.isReebFrame.frameCurl_eq k y)
  have hQ := areOpposite_frame P t
  have h1 (i j : Fin 3) : frameDeriv (P.opposite.frame t) i (fun y => -α y fun _ => P.frame 0 j y)
      y = frameDeriv (P.frame t) i (fun y => α y fun _ => P.frame 0 j y) y := by
    rw [hQ.frameDeriv, ← Pi.neg_def, frameDeriv, mfderiv_neg]
    exact neg_neg _
  simp only [frameCurl, h1, hQ.structureFunction (P.isLocalFrameOn t), neg_mul_neg]
  simp only [structureFunction, hP.frame_eq t]

/-- **The slopes of the levels** of the complexes of a contact form. -/
theorem IsReebPath.exists_slope_le (hP : IsReebPath P o α v) {S : Set ℤ} (hS : S.Finite) (c₀ : ℝ) :
    ∃ C : ℝ, ∀ t ≥ C, ∀ x, IsStationary (P.opposite.datum t).isLocalFrameOn
        (P.opposite.datum t).field (P.opposite.datum t).perturbation x → ∀ T ∈ symmOps _,
      ‖T - (P.opposite.datum t).zeroPart x‖ ≤ 1 → ∀ m, (P.opposite.datum t).HasFlow T m → ∀ k ∈ S,
        let w := P.opposite.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) t x (m - k)
        |w t| ≤ C * t ∧ |deriv w t| ≤ C * (max (w t) 0 + 1) / t ^ (3 / 2 : ℝ) := by
  borelize Y
  have h := hP.isReebFrame
  refine P.opposite.exists_slope_le (l := fun y k => -α y fun _ => P.frame 0 k y) (v := v)
    (fun t => ?_) (fun t => funext (hP.form_eq t)) ?_ (contMDiff_pi_space.2 h.contMDiff_apply).neg
    (fun y => ?_) (hP.frameCurl_opposite 0) hS c₀
  · change (fun i y => -P.frame t i y) = fun i y => -P.frame 0 i y
    rw [hP.frame_eq t]
  · have hv : LargeField.IsStableField (P.isLocalFrameOn 0) v :=
      ⟨h.contMDiff, h.dotProduct_self, h.codifferential_eq_zero⟩
    obtain ⟨K, hK⟩ := (hv.eventually_hasFrameBounds (u := (P.datum 0).field)
      (SeibergWitten.contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero)
      fun y => dotProduct_direction_self _ _ ((P.datum 0).field_ne_zero y)).exists
    exact (hK.of_areOpposite (areOpposite_frame P 0)).toIsStableField
  · rw [← h.dotProduct_eq_one y]
    exact neg_dotProduct _ _

/-- **The levels are nearly the energies**, if one of them is bounded. -/
theorem IsReebPath.exists_abs_sub_reebEnergy_le (hP : IsReebPath P o α v) (c : ℝ) {S : Set ℤ}
    (hS : S.Finite) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, ∃ δ > 0, ∀ (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
      (hq : IsTame (P.datum r).isLocalFrameOn (P.datum r).field q), (P.datum r).IsSmallChange δ q →
      ∀ x k, FurtherProofs.MonopoleKnot.IsMonopole (P.datum r).isLocalFrameOn (P.datum r).field q
        x → ((P.datum r).perturb hq).HasDegree x k → ∀ l ∈ S,
          let w := (Real.pi * r)⁻¹ * -((P.datum r).perturb hq).value x (k + l) + c
          (w ≤ a ∨ reebEnergy P α c x ≤ a) → |w - reebEnergy P α c x| ≤ η := by
  borelize Y
  have h := hP.isReebFrame
  have hα := contMDiff_pi_space.2 h.contMDiff_apply
  obtain ⟨B, hB0, hB⟩ := P.exists_abs_chernSimonsDirac_add_le_of_isStationary
    ⟨h.contMDiff, h.dotProduct_self, h.codifferential_eq_zero⟩
    (l := fun y k => -α y fun _ => P.frame 0 k y) hα.neg fun y => by
      rw [← h.dotProduct_eq_one y]
      exact neg_dotProduct _ _
  obtain ⟨N, hN⟩ := (hS.image fun k : ℤ => 2 * Real.pi ^ 2 * |(k : ℝ)|).bddAbove
  set V := (frameVolume (P.frame 0)).real univ
  obtain ⟨κ, ⟨hκ, hκ1⟩, hκ2⟩ : ∃ κ : ℝ, κ ∈ Ioc 0 1 ∧ (4 * Real.pi)⁻¹ * (3 * V) * κ ≤
      min 1 (η / 2) := by
    have h1 : Tendsto (fun κ => (4 * Real.pi)⁻¹ * (3 * V) * κ) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact ((eventually_mem_set.2 (Ioc_mem_nhdsGT one_pos)).and
      (h1.eventually_le_const (by positivity))).exists
  filter_upwards [eventually_ge_atTop (B + 1 + (8 * B) ^ 2 + (2 * (1 + |N| + B * (8 * Real.pi *
    (|a| + |c| + 1) + 2 * B + 8 * (1 + |N|))) / η) ^ 2), eventually_ge_atTop B] with r hr hBr
  obtain ⟨δ, hδ, hD⟩ :=
    SliceDatum.exists_forall_isSmallChange (D := P.datum r) (c := P.form r) rfl hκ
  refine ⟨δ, hδ, fun q hq hch x k hx hk l hl hw => ?_⟩
  obtain ⟨(x₀ : MonopoleFloer.Field Y), hx₀, ⟨(g : Y → ℂ), hg, hgx⟩, T, hT, hTZ, m, hm, hval⟩ :=
    hD q hq hch x hx.toIsStationary k hk
  have hform : P.form r = r • v := funext fun y => hP.form_eq r y
  have hpert : (P.datum r).perturbation = fun _ => (r • v, 0) := funext fun _ => by
    change (P.form r, (0 : Y → ℍ[ℝ])) = _
    rw [hform]
    rfl
  obtain ⟨h1, -, h3⟩ := hB r hBr r (hP.frame_eq r) x₀ (hpert ▸ hx₀)
  have h4 := h3 T hT (hTZ.trans hκ1) m hm
  have h5 (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (u' : (y : Y) → TangentSpace (𝓡 3) y) (h6 : e' = P.frame 0) (h7 : u' = (P.datum 0).field)
      (h8 : ∀ y, ‖(gaugeField he' u' g x - x₀).1 y‖ ≤ κ) :
      |reebEnergy P α c x - ((4 * Real.pi)⁻¹ * (∫ y, (fun k => -α y fun _ => P.frame 0 k y) ⬝ᵥ
        (starCurvature he' u' x₀.1 y - starCurvature he' u' 0 y) ∂frameVolume e') + c)| ≤
          min 1 (η / 2) := by
    subst h6 h7
    exact (congrArg abs (add_sub_add_right_eq_sub _ _ c)).trans_le ((abs_energy_sub_le h
      (SeibergWitten.contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero)
      (P.datum 0).field_ne_zero hx.smooth hx₀.smooth hg h8).trans hκ2)
  refine abs_sub_energy_le (N := N) hB0 hη hr h1 ?_ (h5 _ _ _ (hP.frame_eq r) (by
    change (fun y => ∑ k, P.direction y k • P.frame r k y) = _
    rw [hP.frame_eq r]
    rfl) hgx) hw
  have h7 := P.value_eq_of_isStationary (hP.frame_eq r) hform hα h.frameCurl_eq hx₀ m
  have h8 : ∫ y, (fun k => α y fun _ => P.frame 0 k y) ⬝ᵥ (starCurvature (P.isLocalFrameOn r)
      (P.datum r).field x₀.1 y - starCurvature (P.isLocalFrameOn r) (P.datum r).field 0 y)
        ∂frameVolume (P.frame r) = -∫ y, (fun k => -α y fun _ => P.frame 0 k y) ⬝ᵥ (starCurvature
          (P.isLocalFrameOn r) (P.datum r).field x₀.1 y - starCurvature (P.isLocalFrameOn r)
            (P.datum r).field 0 y) ∂frameVolume (P.frame r) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y => (neg_eq_iff_eq_neg.2 (neg_dotProduct _ _)).symm)
  rw [h8] at h7
  set I := ∫ y, (fun k => -α y fun _ => P.frame 0 k y) ⬝ᵥ (starCurvature (P.isLocalFrameOn r)
    (P.datum r).field x₀.1 y - starCurvature (P.isLocalFrameOn r) (P.datum r).field 0 y)
      ∂frameVolume (P.frame r)
  set Z := chernSimonsDirac (P.isLocalFrameOn r) (P.datum r).field (x₀.1, 0)
  have h9 : |2 * Real.pi ^ 2 * (l : ℝ)| ≤ N := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact hN ⟨l, hl, rfl⟩
  have h10 : ((P.datum r).perturb hq).value x (k + l) + r / 4 * I =
      ((P.datum r).perturb hq).value x k - (P.datum r).value x₀ m + 2 * Real.pi ^ 2 * l +
        (Z + 2 * Real.pi ^ 2 * m) := by
    rw [h7, SliceDatum.value, SliceDatum.value]
    push_cast
    ring
  rw [h10]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hval.trans hκ1) h9))
    h4)

end SeibergWitten.VortexSurface
