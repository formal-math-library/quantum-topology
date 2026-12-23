import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.CircleBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward

/-!
# Displacements in band coordinates

A periodic displacement along a fixed direction of the band coordinates, with slope above minus
one in that direction and vanishing away from a strip, is the end of an isotopy of the surface
which moves only points where it does not vanish.

## Main results

* `Canon.IsAnnularBand.exists_isotopy_along_band`: the isotopy of a displacement;
* `Canon.IsAnnularBand.exists_isotopy_displace`: its end.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]

/-- A periodic displacement of a band along one direction, with slope above minus one along it and
vanishing outside a strip, is the end of an isotopy which moves every point of the band along
that direction only, by multiples of the displacement, and fixes all points outside the band. -/
theorem IsAnnularBand.exists_isotopy_along_band {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hper : ∀ q, w (q + (1, 0)) = w q) {r : ℝ}
    (hr : ∀ q : ℝ × ℝ, r ≤ |q.2| → w q = 0) (v : ℝ × ℝ)
    (hpos : ∀ q, 0 < 1 + fderiv ℝ w q v) :
    ∃ (H G : ℝ × F → F) (T : ℝ → ℝ × ℝ → ℝ × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ H ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ G ∧
      (∀ τ x, G (τ, H (τ, x)) = x) ∧ (∀ τ x, H (τ, G (τ, x)) = x) ∧
      (∀ x, H (0, x) = x) ∧ ContDiff ℝ ∞ (uncurry T) ∧ (∀ q, T 0 q = q) ∧
      (∀ q, T 1 q = q + w q • v) ∧ (∀ τ q, ∃ c : ℝ, T τ q = q + c • (w q • v)) ∧
      (∀ τ q, H (τ, e q) = e (T τ q)) ∧ ∀ τ, ∀ x ∉ range e, H (τ, x) = x := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ q, |w q| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -|r|) (b := |r|)) |>.exists_bound_of_continuousOn
        hw.continuous.continuousOn
    refine ⟨max B 0, fun q => ?_⟩
    by_cases hq : |q.2| ≤ |r|
    · have hp : w q = w (Int.fract q.1, q.2) := by
        have h := (show Periodic w ((1 : ℝ), (0 : ℝ)) from hper).zsmul ⌊q.1⌋ (Int.fract q.1, q.2)
        conv_lhs => rw [show q = (Int.fract q.1, q.2) + ⌊q.1⌋ • ((1 : ℝ), (0 : ℝ)) from
          Prod.ext (by simp [Int.fract_add_floor]) (by simp)]
        exact h
      rw [hp]
      exact (hB (Int.fract q.1, q.2)
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hq⟩).trans
        (le_max_left _ _)
    · rw [hr q ((le_abs_self r).trans (not_le.1 hq).le), abs_zero]
      exact le_max_right _ _
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hTc⟩ := exists_isotopy_along hw hB v hpos
  have hTp : ∀ τ q, T τ (q + (1, 0)) = T τ q + (1, 0) := fun τ q => by
    obtain ⟨c, hc⟩ := hTc τ
    rw [hc, hc, hper]; abel
  have hUp : ∀ τ q, U τ (q + (1, 0)) = U τ q + (1, 0) := fun τ q => by
    conv_lhs => rw [← hTU τ q, ← hTp]
    rw [hUT]
  have hcompat : ∀ φ : ℝ × ℝ → ℝ × ℝ, (∀ q, φ (q + (1, 0)) = φ q + (1, 0)) →
      ∀ a b, e a = e b → e (φ a) = e (φ b) := fun φ hφ a b h => by
    obtain ⟨h₂, m, h₁⟩ := he.injective_mod a b h
    rw [show b = a + ((m : ℝ), 0) from Prod.ext h₁ (by simp [h₂]), apply_add_int_prod hφ,
      show φ a + ((m : ℝ), 0) = ((φ a).1 + m, (φ a).2) by ext <;> simp, he.apply_add_int]
  set C : Set (ℝ × ℝ) := {q | |q.2| ≤ |r|} with hCdef
  have hC : ∀ τ, ∀ q ∉ C, T τ q = q := fun τ q hq => by
    obtain ⟨c, hc⟩ := hTc τ
    rw [hc, hr q ((le_abs_self r).trans (not_le.1 hq).le), zero_smul, smul_zero, add_zero]
  have hC' : ∀ τ, ∀ q ∉ C, U τ q = q := fun τ q hq => by
    conv_lhs => rw [← hC τ q hq]
    exact hUT τ q
  have hK : IsCompact (e '' C) := by
    have h : e '' C = e '' (Icc 0 1 ×ˢ Icc (-|r|) |r|) := by
      refine Subset.antisymm ?_ (image_mono fun q hq => abs_le.2 hq.2)
      rintro - ⟨q, hq, rfl⟩
      exact ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hq⟩,
        he.apply_fract q.1 q.2⟩
    rw [h]
    exact (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous
  have hcT : ∀ τ, ∀ a b, e a = e b → e (T τ a) = e (T τ b) := fun τ => hcompat _ (hTp τ)
  have hcU : ∀ τ, ∀ a b, e a = e b → e (U τ a) = e (U τ b) := fun τ => hcompat _ (hUp τ)
  refine ⟨fun p => extendById e (T p.1) p.2, fun p => extendById e (U p.1) p.2, T,
    contMDiff_extendById_of_compatible he.isLocalDiffeomorph hK hT hcT hC,
    contMDiff_extendById_of_compatible he.isLocalDiffeomorph hK hU hcU hC',
    fun τ x => ?_, fun τ x => ?_, fun x => ?_, hT, hT0, hT1,
    fun τ q => (hTc τ).imp fun c hc => hc q,
    fun τ q => extendById_apply_of_compatible hcT τ q,
    fun τ x hx => extendById_of_notMem_range hx τ⟩
  all_goals by_cases hr : x ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    simp only [extendById_apply_of_compatible hcT, extendById_apply_of_compatible hcU, hUT]
  · simp only [extendById_of_notMem_range hr]
  · obtain ⟨q, rfl⟩ := hr
    simp only [extendById_apply_of_compatible hcT, extendById_apply_of_compatible hcU, hTU]
  · simp only [extendById_of_notMem_range hr]
  · obtain ⟨q, rfl⟩ := hr
    simp only [extendById_apply_of_compatible hcT, hT0]
  · simp only [extendById_of_notMem_range hr]

/-- A periodic displacement of a band along one direction, with slope above minus one along it and
vanishing outside a strip, is the end of an isotopy fixing all points where it vanishes and all
points outside the band. -/
theorem IsAnnularBand.exists_isotopy_displace {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hper : ∀ q, w (q + (1, 0)) = w q) {r : ℝ}
    (hr : ∀ q : ℝ × ℝ, r ≤ |q.2| → w q = 0) (v : ℝ × ℝ)
    (hpos : ∀ q, 0 < 1 + fderiv ℝ w q v) :
    ∃ g : F → F, (∀ q, g (e q) = e (q + w q • v)) ∧ (∀ x ∉ range e, g x = x) ∧
      ∀ P : Set F, (∀ q, e q ∈ P → w q = 0) → IsSmoothlyIsotopicToId (𝓡 2) P g := by
  obtain ⟨H, G, T, hH, hG, hGH, hHG, h0, -, -, hT1, hTc, hHe, hout⟩ :=
    he.exists_isotopy_along_band hw hper hr v hpos
  refine ⟨fun x => H (1, x), fun q => (hHe 1 q).trans (congrArg e (hT1 q)), hout 1,
    fun P hP => ⟨H, G, hH, hG, hGH, hHG, fun τ x hx => ?_, h0, fun x => rfl⟩⟩
  by_cases hr : x ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    obtain ⟨c, hc⟩ := hTc τ q
    rw [hHe, hc, hP q hx, zero_smul, smul_zero, add_zero]
  · exact hout τ x hr

end Canon

end
