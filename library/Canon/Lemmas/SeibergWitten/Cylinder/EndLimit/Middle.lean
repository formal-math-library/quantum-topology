/-
Monopoles on the middle of a neck of a capped profile, in the unitary gauge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.NeckChart
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.ChangeField

/-!
# The middle of a neck

In coordinates of a seam the neck of the capped profile of parameter `n` is a slab of half width
`neckLength n`.  A monopole with bounded curvature in square mean on the neck is close to the
constant solution at depths beyond a bound which does not depend on `n`, and there one periodic
field is its reading in the unitary gauge, with energies which fall off geometrically with the
depth.

## Main results

* `SeibergWitten.Cylinder.IsNeckCoordinates.image_slab`: the neck.
* `SeibergWitten.Cylinder.IsNeckCoordinates.exists_middle`: the field in the unitary gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U V : Set M} {τ : M → ℝ}
  {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)} {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

namespace IsNeckCoordinates

variable (hΦ : IsNeckCoordinates he u U τ Φ L A)
include hΦ

/-- The coordinates cover the neck and nothing else. -/
theorem image_slab : Φ '' slab (1 / 4) = {x ∈ U | |τ x| < 1 / 4} := by
  refine Subset.antisymm ?_ fun x hx => hΦ.surjOn x hx.1 hx.2
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨hΦ.mapsTo hy, by rw [hΦ.coord_eq y hy]; exact mem_slab.1 hy⟩

/-- The neck is open. -/
theorem isOpen_neck [FiniteDimensional ℝ E] : IsOpen {x ∈ U | |τ x| < 1 / 4} :=
  hΦ.image_slab ▸ hΦ.toIsTorusCollar.isOpen_image

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [BoundarylessManifold I M] [CompactSpace M]

/-- **The middle of a neck**: constants which do not depend on the neck give the closeness to the
constant solution and one periodic field in the unitary gauge with geometrically small energy. -/
theorem exists_middle (hU : IsCollar he u V τ) (hUV : U ⊆ V)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {r : ℝ} (hr : 0 < r)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' (L : Set (Fin 3 → ℝ))))
    {η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : ∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ E₀ : ℝ, ∃ D : ℝ,
      ∀ (n : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x ∈ U, |τ x| < 1 / 4 → ∀ k, η x
        ![flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u (k + 1) x,
          flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u (k + 2) x] =
          r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ v : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ v →
      (∀ x ∈ U, |τ x| < 1 / 4 →
        seibergWittenAt (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u η x
          (v x, fun i => frameDeriv (stretchFrame V τ (cappedProfile n) e) i v x) = 0) →
      ∫ x in {x ∈ U | |τ x| < 1 / 4},
          ((‖(v x).1‖ ^ 2 - 2 * normalBetaSq (direction he u x) (v x).1) / 4 - r) ^ 2
          ∂frameVolume (stretchFrame V τ (cappedProfile n) e) ≤ E₀ →
      (∀ y : Fin 3 → ℝ, |y 2| ≤ neckLength n - D →
        |alphaSq (flatReading he u v (neckChart Φ n y)).1 - 4 * r| ≤ ε ∧
          betaSq (flatReading he u v (neckChart Φ n y)).1 ≤ ε) ∧
      ∃ W : (Fin 3 → ℝ) → C₇, ContDiff ℝ 2 W ∧
        (∀ i : Fin 3, i ≠ 2 → ∀ y, W (y + A (Pi.single i 1)) = W y) ∧
        (∀ y : Fin 3 → ℝ, |y 2| < neckLength n - D →
          W =ᶠ[𝓝 y] unitaryField r (fun z => (flatReading he u v (neckChart Φ n z)).1)
            (fun z => (flatReading he u v (neckChart Φ n z)).2) ∧
          (W y).1.imI = 0 ∧ pairing (W y) (W y) ≤ (5 + 12 / r) * ε ∧
          (∑ j, (fderiv ℝ W y (Pi.single j 1)).1.re ^ 2) ≤ (5 + 12 / r) * ε ∧
          seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y
            ((((2 * √r : ℝ) : ℍ[ℝ]) + (W y).1, (W y).2),
              fun i => ((fderiv ℝ W y (Pi.single i 1)).1,
                (fderiv ℝ W y (Pi.single i 1)).2)) = 0) ∧
        ∀ (k : ℕ) (T : ℝ), 1 ≤ k → 0 ≤ T → T ≤ neckLength n - D - 2 * k →
          neckEnergy A W (-T) T ≤ B * θ ^ k * ε := by
  obtain ⟨R, hR⟩ := hΦ.toIsTorusCollar.exists_box
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, h⟩ := exists_neckEnergy_le_of_isRotatedFlatRegion (I := I)
    (M := M) hr A hΦ.apply_two (L := (L : Set (Fin 3 → ℝ))) hΦ.horizontal
    (fun i hi => hΦ.single_mem_periods hi) hR hdense
  obtain ⟨ρ, hρ0, hdisc⟩ := hΦ.toIsTorusCollar.exists_pos_discrete
  obtain ⟨N₀, hN₀⟩ := exists_nat_horizontal (L := (L : Set (Fin 3 → ℝ))) hΦ.horizontal hρ0 hdisc
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ E₀ => ?_⟩
  obtain ⟨D, hD⟩ := h ε hε hεδ ((N₀ + 1 : ℝ) ^ 2 * max E₀ 0)
  refine ⟨max D 0 + 3, fun n η hη v hv hsol hE => ?_⟩
  have hρ := isNeckProfile_cappedProfile n
  have hfr := hU.isLocalFrameOn_stretchFrame hρ
  have hdir : direction hfr u = direction he u := hU.direction_stretchFrame hρ
  have hread : flatReading hfr u v = flatReading he u v := funext fun x => by
    simp only [flatReading, hdir]
  set S := {x ∈ U | |τ x| < 1 / 4}
  have hR' : IsRotatedFlatRegion hfr u S :=
    (hU.isRotatedFlatRegion_stretchFrame hρ).mono hΦ.isOpen_neck fun x hx => hUV hx.1
  have hT := hΦ.isTorusCollar_neckChart n
  have hmaps : MapsTo (neckChart Φ n) (slab (neckLength n)) S := fun y hy =>
    ⟨(hΦ.neckChart_mem hy).1, by
      rw [(hΦ.neckChart_mem hy).2, abs_neckTime_lt]
      exact mem_slab.1 hy⟩
  have hvS := hv.contMDiffOn (s := S)
  have hcont : Continuous fun x =>
      ((‖(v x).1‖ ^ 2 - 2 * normalBetaSq (direction hfr u x) (v x).1) / 4 - r) ^ 2 := by
    have hn : Continuous fun w : (Fin 3 → ℝ) × ℍ[ℝ] => normalBetaSq w.1 w.2 := by
      have hI : Continuous fun q : ℍ[ℝ] => q.imI := Quaternion.continuous_imI
      have hJ : Continuous fun q : ℍ[ℝ] => q.imJ := Quaternion.continuous_imJ
      have hK : Continuous fun q : ℍ[ℝ] => q.imK := Quaternion.continuous_imK
      simp only [normalBetaSq]
      fun_prop
    have h1 : Continuous fun x => (v x).1 := continuous_fst.comp hv.continuous
    have h2 : Continuous fun x => normalBetaSq (direction hfr u x) (v x).1 :=
      hn.comp ((contMDiff_direction hfr u hu hu0).continuous.prodMk h1)
    fun_prop
  have := isLocallyFiniteMeasure_frameVolume hfr
  have := isFiniteMeasure_frameVolume hfr
  obtain ⟨hclose, hdec⟩ := hD (stretchFrame V τ (cappedProfile n) e) hfr u S hR' hu hu0
    (neckChart Φ n) (neckLength n) hT.contMDiffOn hmaps
    (fun y hy k => hΦ.mfderiv_neckChart hU hUV hy k) (fun l hl y hy => hT.apply_add hl hy)
    η (fun x hx k => hη x hx.1 hx.2 k) η₀ hη₀ v hvS (fun x hx => hsol x hx.1 hx.2)
    fun z z' h1 h2 h3 => by
      have hB' : Icc ![(0 : ℝ), 0, z] ![0 + 1, 0 + 1, z'] ⊆ slab (neckLength n) := fun y hy => by
        rw [mem_slab, abs_lt]
        have ha := hy.1 2
        have hb := hy.2 2
        simp at ha hb
        exact ⟨by linarith, by linarith⟩
      have := hR'.setIntegral_box_curvature_sq_le (isOpen_slab _) hT.contMDiffOn hmaps
        (fun y hy k => hΦ.mfderiv_neckChart hU hUV hy k) (N := N₀)
        (fun y hy y' hy' he h0 h1 =>
          sub_eq_zero.1 (hN₀ _ ((hT.eq_iff y hy y' hy').1 he) h0 h1)) hB' r
        (v := v) (hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      simp only [zero_add] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simp only [hdir]
      exact hE.trans (le_max_left _ _)
  rw [hread] at hclose hdec
  refine ⟨fun y hy => hclose y (by linarith [le_max_left D 0]), ?_⟩
  rcases lt_or_ge (neckLength n - (max D 0 + 3)) 0 with hneg | hpos
  · refine ⟨0, contDiff_const, fun _ _ _ => rfl,
      fun y hy => absurd hy (by linarith [abs_nonneg (y 2)]), fun k T hk hT0 hT1 => ?_⟩
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set N := ⌊neckLength n - D - 1⌋₊
  have hN1 : (N : ℝ) ≤ neckLength n - D - 1 := Nat.floor_le (by linarith [le_max_left D 0])
  have hN2 : neckLength n - D - 1 < N + 1 := Nat.lt_floor_add_one _
  obtain ⟨W, hW, hper, hloc, hen⟩ := hdec 0 N (by rw [abs_zero]; linarith)
  refine ⟨W, hW, hper, fun y hy => ?_, fun k T hk hT0 hT1 => ?_⟩
  · have := hloc (A.symm y) (by
      rw [sub_zero, ← hΦ.apply_two (A.symm y), A.apply_symm_apply]
      linarith [le_max_left D 0])
    simpa using this
  · have hkN : (2 * k : ℝ) ≤ N := by linarith [le_max_left D 0]
    refine le_trans ?_ (hen k hk (by exact_mod_cast hkN))
    simp only [zero_sub, zero_add]
    exact setIntegral_neckBox_mono ((continuous_energyDensity (hW.of_le (by norm_num))).comp
      A.continuous) (fun y => energyDensity_nonneg _ _) (by linarith [le_max_left D 0])
      (by linarith [le_max_left D 0])

end IsNeckCoordinates

end SeibergWitten.Cylinder

end
