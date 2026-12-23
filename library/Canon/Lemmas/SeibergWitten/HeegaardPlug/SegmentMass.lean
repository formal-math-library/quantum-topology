/-
The masses of stationary solutions for a path of exact fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitField
import Canon.Lemmas.SeibergWitten.LargeField.VacuumIntegral

/-!
# Masses for a path of fields

If the zeros of a path of exact fields are mild, then the masses of stationary solutions are bounded
by their energies, with one bound for all fields of the path.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildPath.exists_norm_sq_spinor_le`: the spinors.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_integral_norm_le`: the curvature of the vacua is
  integrable.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_integral_le_mul_energy_add`: the masses, by the
  energies.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_integral_le`: the masses for bounded energies.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The sum of the one-form and a differential, in components. -/
private theorem ExactField.norm_le_and_le {F : ExactField o} {f : M → ℝ} {x : M} {K a : ℝ}
    (h : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
      let l (v : Fin 3 → ℝ) : ℝ := F.form x (fun _ => F.vector v x) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (F.vector v x))
      |l v| ≤ K ∧ a ≤ l (F.field x)) :
    let l : Fin 3 → ℝ := (fun k => F.form x fun _ => F.frame k x) +
      fun k => frameDeriv F.frame k f x
    ‖l‖ ≤ K ∧ a ≤ l ⬝ᵥ F.field x := by
  intro l
  have h1 (v : Fin 3 → ℝ) : F.form x (fun _ => F.vector v x) +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (F.vector v x)) = l ⬝ᵥ v := by
    have h2 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (F.vector v x)) =
        ∑ k, v k * frameDeriv F.frame k f x :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
    rw [h2, add_dotProduct, dotProduct_comm _ v, dotProduct_comm _ v]
    exact congrArg (· + _)
      (form_sum (E := EuclideanSpace ℝ (Fin 3)) (F.form x) v fun k => F.frame k x)
  simp only [h1] at h
  refine ⟨(pi_norm_le_iff_of_nonempty _).2 fun k => ?_, (h 0 (by simp)).2⟩
  have h2 := (h (Pi.single k 1) (by simp)).1
  rwa [dotProduct_single_one] at h2

namespace IsMildPath

variable {G : ℝ → ExactField o} (hG : IsMildPath G)

include hG

section Solutions

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {n : M → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : ℝ → M → Fin 3 → ℝ}
  {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}

include hn hn1

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The spinors of stationary solutions are hardly larger than those of the vacua, with one bound
for all fields of the path. -/
theorem exists_norm_sq_spinor_le {δ : ℝ} (hδ : 0 < δ) : ∃ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
    IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      ∀ y, ‖x.2 y‖ ^ 2 ≤ √((G s).field y ⬝ᵥ (G s).field y) + δ := by
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  obtain ⟨κ, -, hκ⟩ := exists_norm_sq_spinor_le_sqrt_family (Λ := ℝ) (Ω := Icc 0 1)
    (he := fun s => (G s).isFrame) (u := fun s y => (G s).vector (n y) y) (b := 0)
    hG.isFrameFamily (fun s => by rwa [hdir]) (fun s y => by rw [hdir, hn1]) isCompact_Icc
    hG.isSmoothFunctionFamily_field (isSmoothFunctionFamily_const contMDiff_const)
  have h1 : Tendsto (fun r : ℝ => κ * r ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul κ
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually_lt_const hδ)
  refine ⟨max R 1, fun s hs r hr x hx y => ?_⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isPath_const_iff.1 hx).1.2.continuous.continuousOn
  exact (hκ s hs r ((le_max_right _ _).trans hr) _ B hx (fun _ y => hB y trivial) 0 y).trans
    (add_le_add_right (hR r ((le_max_left _ _).trans hr)).le _)

variable
  (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))

include hW

/-- The curvature of the vacua is integrable, with one bound for all fields of the path. -/
theorem exists_integral_norm_le : ∃ B, ∀ s ∈ Icc (0 : ℝ) 1,
    Integrable (W s) (frameVolume (G s).frame) ∧ ∫ y, ‖W s y‖ ∂frameVolume (G s).frame ≤ B := by
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  obtain ⟨B, hB⟩ := exists_integral_norm_le_of_isVacuumData (he := fun s => (G s).isFrame)
    (u := fun s y => (G s).vector (n y) y) (M := Icc (0 : ℝ) 1) hG.isFrameFamily
    (by simpa only [hdir] using isSmoothFunctionFamily_const hn) (fun s y => by rw [hdir, hn1])
    hG.isSmoothFunctionFamily_field (fun s => (G s).codifferential_eq_zero) isCompact_Icc (by
      borelize M
      exact hG.exists_volume_le)
  exact ⟨B, fun s hs => hB s hs _ _ (hW s)⟩

/-- The masses of stationary solutions grow at most linearly with their energies, with one bound for
all fields of the path. -/
theorem exists_integral_le_mul_energy_add : ∃ a b : ℝ, 0 ≤ a ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ 1, ∀ x,
    IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      ∫ y, r * ‖spinorVector (n y) (x.2 y) - (G s).field y‖ ∂frameVolume (G s).frame ≤
        a * VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
          (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x + b := by
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  obtain ⟨B, hB⟩ := hG.exists_integral_norm_le hn hn1 hW
  obtain ⟨K, c, hc, hg⟩ := hG.exists_energy
  have hl := hG.isSmoothFunctionFamily_form
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) hl.continuous.continuousOn
  have hvol : ∃ C k : ℝ, 2 < k ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0, (frameVolume (G s).frame).real
      {y | √((G s).field y ⬝ᵥ (G s).field y) ≤ ε} ≤ C * ε ^ k := by
    borelize M
    exact hG.exists_volume_le
  obtain ⟨κ, hκ, h⟩ := exists_integral_norm_spinorVector_sub_le_family (Λ := ℝ) (Ω := Icc 0 1)
    (he := fun s => (G s).isFrame) (u := fun s y => (G s).vector (n y) y) (b := 0)
    hG.isFrameFamily (fun s => by rwa [hdir]) (fun s y => by rw [hdir, hn1])
    isCompact_Icc hG.isSmoothFunctionFamily_field (isSmoothFunctionFamily_const contMDiff_const)
    hl hc (fun s hs ε hε => (hg s hs ε hε).imp fun f hf =>
      ⟨hf.1, fun y => ExactField.norm_le_and_le (hf.2 y)⟩) hvol
  simp only [hdir] at h
  refine ⟨8 / c * (4 * π), 8 / c * (3 * |L| * B) + κ, by positivity,
    fun s hs r hr x hx => (h s hs r hr x hx).trans ?_⟩
  have h3 : |∫ y, (fun k => (G s).form y fun _ => (G s).frame k y) ⬝ᵥ W s y
      ∂frameVolume (G s).frame| ≤ 3 * |L| * B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hB s hs).1.norm.const_mul (3 * |L|))
      (ae_of_all _ fun y => (abs_dotProduct_le _ _).trans ?_)).trans ?_
    · rw [← mul_assoc]
      have h4 := (hL (s, y) ⟨hs, trivial⟩).trans (le_abs_self L)
      gcongr
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB s hs).2 (by positivity)
  rw [mul_assoc, ExactField.four_pi_mul_energy hn hn1 (hB s hs).1 (hl.contMDiff s).continuous hx,
    ← add_assoc, ← mul_add]
  gcongr
  linarith [neg_le_of_abs_le h3]

/-- **The masses** of stationary solutions of bounded energy, for a path of fields. -/
theorem exists_integral_le (E : ℝ) : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ 1, ∀ x,
    IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ E →
          ∫ y, r * ‖spinorVector (n y) (x.2 y) - (G s).field y‖ ∂frameVolume (G s).frame ≤ C := by
  obtain ⟨a, b, ha, h⟩ := hG.exists_integral_le_mul_energy_add hn hn1 hW
  exact ⟨a * E + b, fun s hs r hr x hx hE =>
    (h s hs r hr x hx).trans (add_le_add_left (mul_le_mul_of_nonneg_left hE ha) b)⟩

end Solutions

end IsMildPath
end SeibergWitten.HeegaardPlug
