/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.ArcAngle
import Canon.Lemmas.Skein.RelKauffman.BaseArcCanon
import Canon.Lemmas.Skein.RelKauffman.BaseArcCoord
import Canon.Lemmas.Skein.RelKauffman.CoreMove

/-!
# Turning the field of one arc onto the standard band

Along an arc of a gated family with standard cores the field of the band is turned, about the
velocity of the core, onto the field of a standard band with full twists.

## Main results

* `Skein.RelKauffmanCylinder.exists_arc_canonForm`: the family of fields along one arc.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The family of fields along one arc -/

/-- **Turning the field of one arc onto the standard band.**  Along the arc from the
window `j` to the window `j'` of a gated family with standard cores at the heights of a
layering there are an integer `K`, a coordinate `τ`, a positive width factor `R` and a family of
fields `VF u`, smooth jointly in the time and the parameter, such that

* `τ` is the coordinate of the standard band: given by the distance from the lateral surface
  at the two ends of the arc and by the height in between;
* `R ≤ 1` except between the distances `5/16` from the lateral surface at the two ends of the
  arc;
* the standard band `arcBand θ w cW j j' K τ R` has the core of the band along the arc, and
  agrees with the band up to the distance `5/16` from the lateral surface at both ends (the
  window and collar pieces), where the fields `VF u` are the field of the band;
* `VF 0` is the field of the band, `VF 1` the field of the standard band, and every `VF u` with
  `u` in `[0, 1]` is transverse to the velocity of the core. -/
theorem exists_arc_canonForm (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {H : Fin k → ℝ → ℝ} (hH : IsLayering iW tW cW H)
    (hz : ∀ i s, Ψ i (s, 0) 2 = H i s) (hcore : IsCanonCore θ w iW tW cW H Ψ)
    {j j' : Fin n} {m : ℤ} (harc : IsArc iW tW cW j j' m) :
    ∃ (K : ℤ) (τ R : ℝ → ℝ) (VF : ℝ → ℝ → E3),
      ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ R ∧ (ContDiff ℝ ∞ fun q : ℝ × ℝ => VF q.1 q.2) ∧
      (∀ s, 0 < R s) ∧
      (∀ d ∈ Icc (0 : ℝ) (3 / 8), τ (entryAt tW cW j + |cW j| * d) =
        endCoord (entryGate cW j < exitGate cW j') d) ∧
      (∀ d ∈ Icc (0 : ℝ) (3 / 8),
        τ (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) =
          endCoord (exitGate cW j' < entryGate cW j) d) ∧
      (∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
        τ s = (H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n) ∧
      (∀ s ∈ Icc (entryAt tW cW j)
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j),
        arcBand θ w cW j j' K τ R (s, 0) = Ψ (iW j) (s, 0)) ∧
      (∀ s, s ≤ entryAt tW cW j + |cW j| * (5 / 16) ∨
          entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * (5 / 16) ≤ s →
        R s ≤ 1) ∧
      (∀ d ∈ Icc (0 : ℝ) (5 / 16),
        (∀ t, |t| ≤ 1 → arcBand θ w cW j j' K τ R (entryAt tW cW j + |cW j| * d, t) =
          Ψ (iW j) (entryAt tW cW j + |cW j| * d, t)) ∧
        ∀ u, VF u (entryAt tW cW j + |cW j| * d) =
          coreField (Ψ (iW j)) (entryAt tW cW j + |cW j| * d)) ∧
      (∀ d ∈ Icc (0 : ℝ) (5 / 16),
        (∀ t, |t| ≤ 1 → arcBand θ w cW j j' K τ R
            (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d, t) =
          Ψ (iW j)
            (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d, t)) ∧
        ∀ u, VF u (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) =
          coreField (Ψ (iW j))
            (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d)) ∧
      (∀ s ∈ Icc (entryAt tW cW j)
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j),
        VF 0 s = coreField (Ψ (iW j)) s) ∧
      (∀ s ∈ Icc (entryAt tW cW j)
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j),
        HasDerivAt (fun t => arcBand θ w cW j j' K τ R (s, t)) (VF 1 s) 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (entryAt tW cW j)
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j),
        ∀ x y : ℝ, x • coreVel (Ψ (iW j)) s + y • VF u s = 0 → x = 0 ∧ y = 0 := by
  obtain ⟨τ, hτ⟩ := exists_arcCoord hθ hσ hg hH harc
  obtain ⟨hτsm, hτ1, hτ2, hτ3⟩ := id hτ
  have hband := hg.band
  have hΨsm : ContDiff ℝ ∞ (Ψ (iW j)) := contMDiff_iff_contDiff.1 (hband.1 _)
  have hΨimm : ∀ s, Function.Injective (fderiv ℝ (Ψ (iW j)) (s, 0)) := by
    intro s
    have h1 := hband.2.2.1 (iW j) s 0 (by simp)
    rwa [mfderiv_eq_fderiv] at h1
  have hc₁ : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
  have hc₂ : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
  have hin := hg.innerStart_lt_innerEnd hθ hσ harc
  rw [innerStart, innerEnd] at hin
  set a := entryAt tW cW j with ha
  set ℓ := arcLen iW (entryAt tW cW) (exitAt tW cW) j with hℓ
  set c₁ := |cW j| with hc₁def
  set c₂ := |cW j'| with hc₂def
  -- the three fields
  have hT : ContDiff ℝ ∞ (coreVel (Ψ (iW j))) := contDiff_coreVel hΨsm
  have hV : ContDiff ℝ ∞ (coreField (Ψ (iW j))) := contDiff_coreField hΨsm
  have hW : ContDiff ℝ ∞ (arcField θ w cW j j' τ) := contDiff_arcField θ w cW j j' hτsm
  have hT0 : ∀ s, coreVel (Ψ (iW j)) s ≠ 0 := by
    intro s h0
    have h1 : fderiv ℝ (Ψ (iW j)) (s, 0) (1, 0) = fderiv ℝ (Ψ (iW j)) (s, 0) 0 := by
      rw [map_zero]; exact h0
    have h2 := congrArg Prod.fst (hΨimm s h1)
    simp at h2
  have hW0 : ∀ s, arcField θ w cW j j' τ s ≠ 0 := arcField_ne_zero θ hθ.pos cW j j' τ
  have hVT : ∀ s, ∀ c : ℝ, coreField (Ψ (iW j)) s ≠ c • coreVel (Ψ (iW j)) s := by
    intro s c h0
    have h1 : fderiv ℝ (Ψ (iW j)) (s, 0) (0, 1) = fderiv ℝ (Ψ (iW j)) (s, 0) (c • (1, 0)) := by
      rw [map_smul]; exact h0
    have h2 := congrArg Prod.snd (hΨimm s h1)
    simp at h2
  -- the two end zones in the coordinate `d`
  have hzone1 : ∀ s ∈ Icc a (a + c₁ * (5 / 16)), ∃ d ∈ Icc (0 : ℝ) (5 / 16),
      s = a + c₁ * d := by
    intro s hs
    refine ⟨(s - a) / c₁, ⟨div_nonneg (by linarith [hs.1]) hc₁.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hc₁]; linarith [hs.2]
    · field_simp; ring
  have hzone2 : ∀ s ∈ Icc (a + ℓ - c₂ * (5 / 16)) (a + ℓ), ∃ d ∈ Icc (0 : ℝ) (5 / 16),
      s = a + ℓ - c₂ * d := by
    intro s hs
    refine ⟨(a + ℓ - s) / c₂, ⟨div_nonneg (by linarith [hs.2]) hc₂.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hc₂]; linarith [hs.1]
    · field_simp; ring
  have hsub : ∀ d ∈ Icc (0 : ℝ) (5 / 16), d ∈ Icc (0 : ℝ) (3 / 8) :=
    fun d hd => ⟨hd.1, by linarith [hd.2]⟩
  -- the factor of the field on the two end zones
  have hentry : ∀ d ∈ Icc (0 : ℝ) (5 / 16), ∃ π₀ : ℝ, 0 < π₀ ∧ π₀ ≤ 1 ∧ (d ≤ 1 / 4 → π₀ = 1) ∧
      (∀ (K : ℤ) (R : ℝ → ℝ), R (a + c₁ * d) = π₀ → ∀ t, |t| ≤ 1 →
        arcBand θ w cW j j' K τ R (a + c₁ * d, t) = Ψ (iW j) (a + c₁ * d, t)) ∧
      coreField (Ψ (iW j)) (a + c₁ * d) = π₀ • arcField θ w cW j j' τ (a + c₁ * d) :=
    fun d hd => exists_arcBand_entry (θ := θ) hσ hg harc hτ hd
  have hexit : ∀ d ∈ Icc (0 : ℝ) (5 / 16), ∃ π₀ : ℝ, 0 < π₀ ∧ π₀ ≤ 1 ∧ (d ≤ 1 / 4 → π₀ = 1) ∧
      (∀ (K : ℤ) (R : ℝ → ℝ), R (a + ℓ - c₂ * d) = π₀ → ∀ t, |t| ≤ 1 →
        arcBand θ w cW j j' K τ R (a + ℓ - c₂ * d, t) = Ψ (iW j) (a + ℓ - c₂ * d, t)) ∧
      coreField (Ψ (iW j)) (a + ℓ - c₂ * d) = π₀ • arcField θ w cW j j' τ (a + ℓ - c₂ * d) :=
    fun d hd => exists_arcBand_exit (θ := θ) hσ hg harc hτ hd
  -- the angle lemma
  obtain ⟨K, R, hRsm, hRpos, hRle, hRa, hRb, hfam⟩ :=
    Knot.exists_normalRot_family hT hW hV hT0 hW0 (a := a) (b := a + ℓ) (δ₁ := c₁ * (5 / 16))
      (δ₂ := c₂ * (5 / 16)) (ε₁ := c₁ * (1 / 4)) (ε₂ := c₂ * (1 / 4)) (by positivity)
      (by positivity) (by nlinarith) (by nlinarith) (by linarith)
      (fun s hs => inner_arcField_coreVel hσ hg hH hz hcore harc hτ hs) (fun s _ => hVT s)
      (fun s hs => by
        obtain ⟨d, hd, rfl⟩ := hzone1 s hs
        obtain ⟨p, hp, hp1, -, -, hpV⟩ := hentry d hd
        exact ⟨p, hp, hp1, hpV⟩)
      (fun s hs => by
        obtain ⟨d, hd, rfl⟩ := hzone2 s hs
        obtain ⟨p, hp, hp1, -, -, hpV⟩ := hexit d hd
        exact ⟨p, hp, hp1, hpV⟩)
      (fun s hs => by
        obtain ⟨d, hd, rfl⟩ := hzone1 s ⟨hs.1, by nlinarith [hs.2]⟩
        have hd4 : d ≤ 1 / 4 := by
          by_contra hcon
          rw [not_le] at hcon
          nlinarith [hs.2]
        obtain ⟨p, -, -, hp2, -, hpV⟩ := hentry d hd
        rw [hpV, hp2 hd4, one_smul])
      (fun s hs => by
        obtain ⟨d, hd, rfl⟩ := hzone2 s ⟨by nlinarith [hs.1], hs.2⟩
        have hd4 : d ≤ 1 / 4 := by
          by_contra hcon
          rw [not_le] at hcon
          nlinarith [hs.1]
        obtain ⟨p, -, -, hp2, -, hpV⟩ := hexit d hd
        rw [hpV, hp2 hd4, one_smul])
  obtain ⟨VF, hVFsm, hVF0, hVF1, hVFa, hVFb, hVFind⟩ :=
    hfam (arcAngle cW j j' K τ) (contDiff_arcAngle cW j j' K hτsm)
      (fun s hs => by
        obtain ⟨d, hd, rfl⟩ := hzone1 s hs
        exact arcAngle_entry hτ K (hsub d hd))
      (fun s hs => by
        obtain ⟨d, hd, rfl⟩ := hzone2 s hs
        exact arcAngle_exit hτ K (hsub d hd))
  -- the width factor on the end zones is the factor of the field
  have hsmul : ∀ {p q : ℝ} {s : ℝ}, p • arcField θ w cW j j' τ s = q • arcField θ w cW j j' τ s →
      p = q := by
    intro p q s h
    have h1 : (p - q) • arcField θ w cW j j' τ s = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd h2 (hW0 s)
  have hmem1 : ∀ d ∈ Icc (0 : ℝ) (5 / 16), a + c₁ * d ∈ Icc a (a + c₁ * (5 / 16)) :=
    fun d hd => ⟨by nlinarith [hd.1], by nlinarith [hd.2]⟩
  have hmem2 : ∀ d ∈ Icc (0 : ℝ) (5 / 16),
      a + ℓ - c₂ * d ∈ Icc (a + ℓ - c₂ * (5 / 16)) (a + ℓ) :=
    fun d hd => ⟨by nlinarith [hd.2], by nlinarith [hd.1]⟩
  refine ⟨K, τ, R, VF, hτsm, hRsm, hVFsm, hRpos, hτ1, hτ2, hτ3, ?_, hRle, ?_, ?_, hVF0, ?_, ?_⟩
  · exact fun s hs => arcBand_core hσ hg hH hz hcore harc hτ K R hs
  · intro d hd
    obtain ⟨π₀, -, -, -, hπ2, hπV⟩ := hentry d hd
    exact ⟨hπ2 K R (hsmul ((hRa _ (hmem1 d hd)).symm.trans hπV)),
      fun u => hVFa u _ (hmem1 d hd)⟩
  · intro d hd
    obtain ⟨π₀, -, -, -, hπ2, hπV⟩ := hexit d hd
    exact ⟨hπ2 K R (hsmul ((hRb _ (hmem2 d hd)).symm.trans hπV)),
      fun u => hVFb u _ (hmem2 d hd)⟩
  · intro s hs
    have h1 := hasDerivAt_arcBand hσ hg hH hz hcore harc hτ K R hs
    rwa [hVF1 s]
  · exact fun u _ s hs x y hxy => hVFind u s hs x y hxy

end RelKauffmanCylinder

end Skein
