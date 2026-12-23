/-
Square means of jets on bands of necks and energies of their readings.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.PeriodBox
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Reading
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Seam

/-!
# Bands of necks

The square mean of the jet of a configuration on a band of a neck and the energy of its reading on
the corresponding period are bounded by each other, with a constant which depends neither on the
profile nor on the band: the direction is smooth on the closed manifold and the stretched frames
only shorten the derivative along the last field.

## Main results

* `SeibergWitten.Cylinder.IsCollar.exists_setIntegral_band_le`: the two bounds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {V : Set M} {τ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] in
/-- The derivatives of the direction along the coordinates of all necks have one bound. -/
theorem IsCollar.exists_bound_fderiv_direction (hU : IsCollar he u V τ)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set M) (Φ : (Fin 3 → ℝ) → M) (L : AddSubgroup (Fin 3 → ℝ))
      (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), IsNeckCoordinates he u U τ Φ L A → U ⊆ V →
      ∀ (n : ℝ) (y : Fin 3 → ℝ), y ∈ slab (neckLength n) → ∀ k,
        ‖fderiv ℝ (fun z => direction he u (neckChart Φ n z)) y (Pi.single k 1)‖ ≤ K := by
  have hdir := contMDiff_direction he u hu hu0
  have hd : Continuous fun x => (fun i => frameDeriv e i (direction he u) x : Fin 3 → Fin 3 → ℝ) :=
    continuous_pi fun i => continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hdir (by simp)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨3 * |K|, by positivity, fun U Φ L A hΦ hUV n y hy k => ?_⟩
  set x := neckChart Φ n y
  have hρ := isNeckProfile_cappedProfile n
  have hfr := hU.isLocalFrameOn_stretchFrame hρ
  have hdn : direction hfr u = direction he u := hU.direction_stretchFrame hρ
  have hx : x ∈ V := hUV (hΦ.neckChart_mem hy).1
  have hΦd := ((hΦ.isTorusCollar_neckChart n).contMDiffAt hy).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, show (fun z => direction he u (neckChart Φ n z)) =
    direction he u ∘ neckChart Φ n from rfl, mfderiv_comp y (hdir.mdifferentiableAt (by simp)) hΦd]
  refine le_of_eq_of_le (congrArg (‖·‖) ((congrArg (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x)
    (hΦ.mfderiv_neckChart hU hUV hy k)).trans (show _ = ∑ i, axisTurn (direction hfr u x) k i •
      frameDeriv (stretchFrame V τ (cappedProfile n) e) i (direction he u) x by
        simp only [flatField, map_sum, map_smul]; rfl))) ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ _i : Fin 3, |K| = 3 * |K| by simp))
  have hA1 : |axisTurn (direction hfr u x) k i| ≤ 1 := by
    have hn : ∀ j, |direction he u x j| ≤ 1 := fun j => (sq_le_one_iff_abs_le_one _).1
      ((Finset.single_le_sum (f := fun l => direction he u x l ^ 2) (fun l _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (hU.sum_direction_sq x hx).le)
    rw [hdn]
    fin_cases k <;> fin_cases i <;> simp [axisTurn, abs_neg] <;> exact hn _
  have hs : |stretchFactor V τ (cappedProfile n) i x| ≤ 1 := by
    unfold stretchFactor
    split_ifs
    · rw [abs_inv]
      exact inv_le_one_of_one_le₀ ((one_le_neckScale hρ x).trans (le_abs_self _))
    · simp
  rw [norm_smul, frameDeriv_stretchFrame, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) hA1).trans ((mul_le_of_le_one_left
    (norm_nonneg _) hs).trans ((norm_le_pi_norm (fun j => frameDeriv e j (direction he u) x)
      i).trans ((hK x (mem_univ x)).trans (le_abs_self K))))

omit [BoundarylessManifold I M] in
/-- **Bands and periods.** -/
theorem IsCollar.exists_setIntegral_band_le (hU : IsCollar he u V τ)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (Φ : (Fin 3 → ℝ) → M) (L : AddSubgroup (Fin 3 → ℝ))
      (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), IsNeckCoordinates he u U τ Φ L A → U ⊆ V →
      ∀ n a b : ℝ, -neckLength n < a → b < neckLength n →
      ∀ p : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ p →
        ∫ x in {x ∈ U | |τ x| < 1 / 4 ∧ arcLength (cappedProfile n) (τ x) ∈ Icc a b},
            ‖((p x, fun i => frameDeriv (stretchFrame V τ (cappedProfile n) e) i p x) :
              C₇ × (Fin 3 → C₇))‖ ^ 2 ∂frameVolume (stretchFrame V τ (cappedProfile n) e) ≤
          C * ∫ y in A '' neckBox a b,
            energyDensity (fun z => flatReading he u p (neckChart Φ n z)) y ∧
        ∫ y in A '' neckBox a b, energyDensity (fun z => flatReading he u p (neckChart Φ n z)) y ≤
          C * ∫ x in {x ∈ U | |τ x| < 1 / 4 ∧ arcLength (cappedProfile n) (τ x) ∈ Icc a b},
            ‖((p x, fun i => frameDeriv (stretchFrame V τ (cappedProfile n) e) i p x) :
              C₇ × (Fin 3 → C₇))‖ ^ 2 ∂frameVolume (stretchFrame V τ (cappedProfile n) e) := by
  obtain ⟨K, hK0, hK⟩ := hU.exists_bound_fderiv_direction hu hu0
  obtain ⟨C₂, hC₂, hle₂⟩ := exists_energyDensity_flatReading_le I M
  obtain ⟨C₁, hC₁, hle₁⟩ := exists_sq_le_energyDensity I M
  refine ⟨(C₁ + C₂) * (1 + K) ^ 2, by positivity,
    fun U Φ L A hΦ hUV n a b ha hb p hp => ?_⟩
  have hρ := isNeckProfile_cappedProfile n
  have hfr := hU.isLocalFrameOn_stretchFrame hρ
  have hdir : direction hfr u = direction he u := hU.direction_stretchFrame hρ
  have hread : flatReading hfr u p = flatReading he u p := funext fun x => by
    simp only [flatReading, hdir]
  have hR := hU.isRotatedFlatRegion_stretchFrame hρ
  have hT := hΦ.isTorusCollar_neckChart n
  have hmaps : MapsTo (neckChart Φ n) (slab (neckLength n)) V := fun y hy =>
    hUV (hΦ.neckChart_mem hy).1
  have hrc : ContDiffOn ℝ ∞ (fun z => flatReading he u p (neckChart Φ n z))
      (slab (neckLength n)) := by
    rw [← hread]
    exact contMDiffOn_iff_contDiffOn.1 ((hR.contMDiffOn_flatReading hu hu0
      hp.contMDiffOn).comp hT.contMDiffOn hmaps)
  set j : M → C₇ × (Fin 3 → C₇) := fun x =>
    (p x, fun i => frameDeriv (stretchFrame V τ (cappedProfile n) e) i p x)
  have hjc : Continuous j := hp.continuous.prodMk (continuous_pi fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hfr i).continuous hp (by simp))
  set S := A '' neckBox a b
  have hS : IsCompact S := isCompact_Icc.image A.continuous
  have hSs : S ⊆ slab (neckLength n) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_slab, hΦ.apply_two, abs_lt]
    exact ⟨ha.trans_le (mem_neckBox.1 hz).2.2.1, (mem_neckBox.1 hz).2.2.2.trans_lt hb⟩
  have heq : ∫ x in {x ∈ U | |τ x| < 1 / 4 ∧ arcLength (cappedProfile n) (τ x) ∈ Icc a b},
      ‖j x‖ ^ 2 ∂frameVolume (stretchFrame V τ (cappedProfile n) e) =
      ∫ y in S, ‖j (neckChart Φ n y)‖ ^ 2 := by
    rw [hΦ.setIntegral_band_eq hU hUV ha hb (g := fun x => ‖j x‖ ^ 2)
      (hjc.norm.pow 2).aestronglyMeasurable,
      setIntegral_linearImage A (S := neckBox a b) measurableSet_Icc]
  have hij : IntegrableOn (fun y => ‖j (neckChart Φ n y)‖ ^ 2) S :=
    (((hjc.comp_continuousOn hT.contMDiffOn.continuousOn).mono hSs).norm.pow
      2).integrableOn_compact hS
  have hie : IntegrableOn (energyDensity fun z => flatReading he u p (neckChart Φ n z)) S :=
    ((continuous_pairing_self.comp_continuousOn (hrc.continuousOn.mono hSs)).add
      (continuousOn_finsetSum _ fun _ _ => continuous_pairing_self.comp_continuousOn
        (((hrc.continuousOn_fderiv_of_isOpen (isOpen_slab _) (by simp)).mono hSs).clm_apply
          continuousOn_const))).integrableOn_compact hS
  show ∫ x in _, ‖j x‖ ^ 2 ∂_ ≤ _ ∧ _ ≤ _ * ∫ x in _, ‖j x‖ ^ 2 ∂_
  rw [heq]
  have hp' : ∀ y, MDifferentiableAt I 𝓘(ℝ, C₇) p (neckChart Φ n y) := fun y =>
    hp.mdifferentiableAt (by simp)
  have hpt : ∀ y ∈ S, ‖j (neckChart Φ n y)‖ ^ 2 ≤ C₁ * (1 + K) ^ 2 *
        energyDensity (fun z => flatReading he u p (neckChart Φ n z)) y ∧
      energyDensity (fun z => flatReading he u p (neckChart Φ n z)) y ≤
        C₂ * (1 + K) ^ 2 * ‖j (neckChart Φ n y)‖ ^ 2 := fun y hy => by
    have hys := hSs hy
    have hn : ∀ k, ‖fderiv ℝ (fun z => direction hfr u (neckChart Φ n z)) y
        (Pi.single k 1)‖ ≤ K := by
      rw [hdir]
      exact hK U Φ L A hΦ hUV n y hys
    have hd : DifferentiableAt ℝ (fun z => flatReading hfr u p (neckChart Φ n z)) y := by
      rw [hread]
      exact (hrc.differentiableOn (by simp)).differentiableAt ((isOpen_slab _).mem_nhds hys)
    have h1 := hle₁ _ hfr u V K hK0 _ _ (isOpen_slab _) hT.contMDiffOn hR hmaps
      (fun y hy k => hΦ.mfderiv_neckChart hU hUV hy k) p y hys hn (hp' y) hd
    have h2 := hle₂ _ hfr u V hR (neckChart Φ n) y (hmaps hys)
      ((hT.contMDiffAt hys).mdifferentiableAt (by simp))
      (fun k => hΦ.mfderiv_neckChart hU hUV hys k) K hK0 hn p (hp' y)
    rw [hread] at h1 h2
    refine ⟨?_, h2⟩
    obtain ⟨h0, hi⟩ := h1
    have hle : ‖j (neckChart Φ n y)‖ ≤ √(C₁ * (1 + K) ^ 2 *
        energyDensity (fun z => flatReading he u p (neckChart Φ n z)) y) :=
      norm_prod_le_iff.2 ⟨Real.le_sqrt_of_sq_le h0,
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
          Real.le_sqrt_of_sq_le (hi i)⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
      (Real.sq_sqrt (mul_nonneg (by positivity) (energyDensity_nonneg _ _)))
  refine ⟨(setIntegral_mono_on hij (hie.const_mul _) hS.measurableSet fun y hy =>
      (hpt y hy).1).trans_eq (integral_const_mul _ _) |>.trans
        (mul_le_mul_of_nonneg_right (by gcongr; linarith)
          (integral_nonneg fun y => energyDensity_nonneg _ _)),
    (setIntegral_mono_on hie (hij.const_mul _) hS.measurableSet fun y hy =>
      (hpt y hy).2).trans_eq (integral_const_mul _ _) |>.trans
        (mul_le_mul_of_nonneg_right (by gcongr; linarith)
          (integral_nonneg fun y => sq_nonneg _))⟩

end SeibergWitten.Cylinder

end
