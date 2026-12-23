/-
The volume of a frame along a map which carries the coordinate fields to it.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameVolumeParametrisation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The volume of a frame along coordinates

Let `Φ` map an open set `O` of `ι → ℝ` to a manifold and carry the coordinate fields to the
fields of a frame `e` changed by a matrix of determinant one in absolute value, as a collar of a
flat torus does, up to a turn of the frame.  Then the volume of `e` on the image of a set on which `Φ`
is injective is the Lebesgue measure of the set, so the image of Lebesgue measure on a set covered
by `n` such pieces is at most `n` times the volume of `e`.

## Main results

* `Manifold.frameVolume_matrix_smul_of_abs_det_eq_one`: the volume of a changed frame.
* `Manifold.frameVolume_image_of_coordinateMap`: the volume of an injective piece.
* `Manifold.map_restrict_le_nsmul_frameVolume`: the image of Lebesgue measure.
* `Manifold.frameVolume_restrict_image_le_map`: the bound the other way round.
-/

open scoped Manifold ContDiff Topology NNReal
open MeasureTheory Module Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {Φ : (ι → ℝ) → M} {O : Set (ι → ℝ)}

omit [T2Space M] in
/-- A change of the frame by matrices of determinant one in absolute value keeps the volume. -/
theorem frameVolume_matrix_smul_of_abs_det_eq_one (he : IsLocalFrameOn I E ∞ e univ)
    {A : M → Matrix ι ι ℝ} (hA : ∀ x, |(A x).det| = 1) :
    frameVolume (fun i x => ∑ j, A x i j • e j x) = frameVolume e := by
  unfold frameVolume chartVolume
  refine iSup_congr fun x₀ => congrArg _ (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem₀ ((measurableSet_extChartAt_target I x₀).nullMeasurableSet)]
    with y hy
  have h := chartDensity_matrix_smul he (A := A ((extChartAt I x₀).symm y))
    (isUnit_iff_ne_zero.2 fun h0 => one_ne_zero ((hA _).symm.trans (abs_eq_zero.2 h0))) x₀ hy
  simp only [chartDensity, hA, ENNReal.ofReal_one, inv_one, one_mul] at h
  exact h

/-- **The volume of an injective piece**: along a map which carries the coordinate fields to the
frame, the volume of the frame is Lebesgue measure. -/
theorem frameVolume_image_of_coordinateMap (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O)
    (hΦ : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, ι → ℝ) I Φ y) {A : M → Matrix ι ι ℝ}
    (hA : ∀ x, |(A x).det| = 1)
    (hd : ∀ y ∈ O, ∀ i, mfderiv 𝓘(ℝ, ι → ℝ) I Φ y (Pi.single i 1) = ∑ j, A (Φ y) i j • e j (Φ y))
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) (hsO : s ⊆ O) (hinj : InjOn Φ s) :
    frameVolume e (Φ '' s) = volume s := by
  rw [← frameVolume_matrix_smul_of_abs_det_eq_one he hA]
  set e' : ι → (x : M) → TangentSpace I x := fun i x => ∑ j, A x i j • e j x
  replace hd : ∀ y ∈ O, ∀ i, mfderiv 𝓘(ℝ, ι → ℝ) I Φ y (Pi.single i 1) = e' i (Φ y) := hd
  have hli : ∀ x, LinearIndependent ℝ fun i => e' i x := fun x =>
    Fintype.linearIndependent_iff.2 fun g hg => congrFun
      (Matrix.eq_zero_of_vecMul_eq_zero
        (fun h0 => one_ne_zero ((hA x).symm.trans (abs_eq_zero.2 h0))) (funext fun j =>
        Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x))
          (Matrix.vecMul g (A x)) (by
            simp only [e', Finset.smul_sum, smul_smul] at hg
            rw [Finset.sum_comm] at hg
            simpa only [Matrix.vecMul, dotProduct, Finset.sum_smul] using hg) j))
  rcases s.eq_empty_or_nonempty with rfl | ⟨y₁, hy₁⟩
  · simp
  have hcont : ContinuousOn Φ O := fun y hy => (hΦ y hy).continuousAt.continuousWithinAt
  -- coordinates of the model space
  let b : Basis ι ℝ E := he.toBasisAt (mem_univ (Φ y₁))
  set T : (ι → ℝ) ≃L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv
  have hTe : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  set v : ι → E := fun i => T (Pi.single i 1)
  set μ : Measure E := volume.map T
  have hμ : μ.IsAddHaarMeasure := T.isAddHaarMeasure_map volume
  have hμv : μ (parallelepiped v) = 1 := by
    have h1 : parallelepiped v =
        T '' parallelepiped fun i => (Pi.single i 1 : ι → ℝ) :=
      (image_parallelepiped (T : (ι → ℝ) →ₗ[ℝ] E) _).symm
    rw [h1, hTe.map_apply, T.injective.preimage_image, parallelepiped_single, uIcc,
      Real.volume_Icc_pi]
    exact Finset.prod_eq_one fun i _ => by simp
  -- countably many pieces, each with image in one chart
  set W : (ι → ℝ) → Set (ι → ℝ) := fun q => O ∩ Φ ⁻¹' (chartAt H (Φ q)).source
  have hW : ∀ q, IsOpen (W q) := fun q =>
    hcont.isOpen_inter_preimage hO (chartAt H (Φ q)).open_source
  obtain ⟨t, ht, htW⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hsub : s ⊆ ⋃ q ∈ t, W q := fun y hy => by
    rw [htW]
    exact mem_iUnion.2 ⟨y, hsO hy, mem_chart_source H (Φ y)⟩
  obtain ⟨q, rfl⟩ := ht.exists_eq_range <| by
    by_contra h
    simp [not_nonempty_iff_eq_empty.1 h] at hsub
    exact notMem_empty y₁ (hsub ▸ hy₁)
  set P := disjointed fun n => s ∩ W (q n)
  have hP : ∀ n, MeasurableSet (P n) :=
    MeasurableSet.disjointed fun n => hs.inter (hW (q n)).measurableSet
  have hPW : ∀ n, P n ⊆ s ∩ W (q n) := disjointed_subset _
  have hPs : ∀ n, P n ⊆ s := fun n => (hPW n).trans inter_subset_left
  have hPu : ⋃ n, P n = s := by
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_left]
    simpa using hsub
  have hmeas : ∀ n, MeasurableSet (Φ '' P n) := fun n =>
    (hP n).image_of_continuousOn_injOn (hcont.mono ((hPs n).trans hsO)) (hinj.mono (hPs n))
  have hpiece : ∀ n, frameVolume e' (Φ '' P n) = volume (P n) := fun n => by
    have himg : Φ '' P n = (Φ ∘ T.symm) '' (T '' P n) := by
      rw [← image_comp]
      simp [Function.comp_def]
    have hO' : ∀ z ∈ T '' P n, T.symm z ∈ O ∧
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) T.symm z := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨by simpa using hsO (hPs n hy),
        T.symm.differentiableAt.mdifferentiableAt⟩
    have hchain : ∀ z ∈ T '' P n, ∀ x : E, mfderiv 𝓘(ℝ, E) I (Φ ∘ T.symm) z x =
        mfderiv 𝓘(ℝ, ι → ℝ) I Φ (T.symm z) (T.symm x) := fun z hz x => by
      rw [mfderiv_comp z (hΦ _ (hO' z hz).1) (hO' z hz).2, mfderiv_eq_fderiv,
        ContinuousLinearEquiv.fderiv]
      rfl
    rw [himg, frameVolume_image_of_mfderiv (I := I) e' v (Φ (q n))
      (hTe.measurableSet_image.2 (hP n)) (himg ▸ hmeas n) ?_ ?_
      (fun z hz => (hΦ _ (hO' z hz).1).comp z (hO' z hz).2) ?_ fun z hz i => ?_,
      frameVolume_vectorSpace_const μ v, hμv, inv_one, one_smul, hTe.map_apply,
      T.injective.preimage_image]
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
      exact congrArg T (hinj (hPs n hy) (hPs n hy') (by simpa using h))
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using (hPW n hy).2.2
    · intro z hz
      refine (injective_iff_map_eq_zero _).2 fun x hx => T.symm.injective ?_
      show T.symm x = T.symm (0 : E)
      rw [map_zero]
      replace hx := (hchain z hz x).symm.trans hx
      have hb := hd _ (hO' z hz).1
      have hli := hli (Φ (T.symm z))
      set D : (ι → ℝ) →L[ℝ] TangentSpace I (Φ (T.symm z)) :=
        mfderiv 𝓘(ℝ, ι → ℝ) I Φ (T.symm z)
      have hx' : D (T.symm x) = 0 := hx
      rw [pi_eq_sum_univ' (T.symm x), map_sum] at hx'
      have hb' : ∀ i, D (Pi.single i 1) = e' i (Φ (T.symm z)) := hb
      simp only [map_smul, hb'] at hx'
      exact funext (Fintype.linearIndependent_iff.1 hli _ hx')
    · refine ((hchain z hz (v i)).trans ?_).symm
      simp only [v, ContinuousLinearEquiv.symm_apply_apply]
      exact hd _ (hO' z hz).1 i
  conv_lhs => rw [← hPu, image_iUnion]
  conv_rhs => rw [← hPu]
  rw [measure_iUnion ?_ hmeas, measure_iUnion (disjoint_disjointed _) hP]
  · exact tsum_congr hpiece
  · exact fun n m hnm => (disjoint_disjointed _ hnm).image hinj (hPs n) (hPs m)

/-- **The image of Lebesgue measure**: on a set covered by `n` pieces on which the map is
injective it is at most `n` times the volume of the frame. -/
theorem map_restrict_le_nsmul_frameVolume (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O)
    (hΦ : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, ι → ℝ) I Φ y) {A : M → Matrix ι ι ℝ}
    (hA : ∀ x, |(A x).det| = 1)
    (hd : ∀ y ∈ O, ∀ i, mfderiv 𝓘(ℝ, ι → ℝ) I Φ y (Pi.single i 1) = ∑ j, A (Φ y) i j • e j (Φ y))
    {U : Set M} (hΦU : MapsTo Φ O U) {B : Set (ι → ℝ)} (hB : MeasurableSet B) (hBO : B ⊆ O)
    {κ : Type*} [Fintype κ] {P : κ → Set (ι → ℝ)} (hP : ∀ j, MeasurableSet (P j))
    (hBP : B ⊆ ⋃ j, P j) (hinj : ∀ j, InjOn Φ (B ∩ P j)) :
    AEMeasurable Φ (volume.restrict B) ∧
      (volume.restrict B).map Φ ≤ (Fintype.card κ : ℝ≥0) • (frameVolume e).restrict U := by
  have hcont : ContinuousOn Φ O := fun y hy => (hΦ y hy).continuousAt.continuousWithinAt
  have hm : AEMeasurable Φ (volume.restrict B) := (hcont.mono hBO).aemeasurable hB
  refine ⟨hm, Measure.le_iff.2 fun t ht => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm ht, Measure.restrict_apply' hB, Measure.smul_apply,
    Measure.restrict_apply ht, ENNReal.smul_def, smul_eq_mul]
  have hu : MeasurableSet (B ∩ Φ ⁻¹' t) := by
    rw [← Subtype.image_preimage_coe]
    exact hB.subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 (hcont.mono hBO)).measurable ht)
  rw [inter_comm]
  calc volume (B ∩ Φ ⁻¹' t) ≤ volume (⋃ j, B ∩ Φ ⁻¹' t ∩ P j) :=
        measure_mono fun y hy => mem_iUnion.2
          ((mem_iUnion.1 (hBP hy.1)).imp fun _ hj => ⟨hy, hj⟩)
    _ ≤ ∑ j, volume (B ∩ Φ ⁻¹' t ∩ P j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : κ, frameVolume e (t ∩ U) := Finset.sum_le_sum fun j _ => by
        rw [← frameVolume_image_of_coordinateMap he hO hΦ hA hd (hu.inter (hP j))
          (fun y hy => hBO hy.1.1)
          ((hinj j).mono (inter_subset_inter_left (P j) inter_subset_left))]
        exact measure_mono (image_subset_iff.2 fun y hy => ⟨hy.1.2, hΦU (hBO hy.1.1)⟩)
    _ = _ := by simp

/-- **The volume on an image**: where a map is injective on finitely many pieces, the volume of
the frame on the image of a set is at most the image of Lebesgue measure on the set. -/
theorem frameVolume_restrict_image_le_map (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O)
    (hΦ : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, ι → ℝ) I Φ y) {A : M → Matrix ι ι ℝ}
    (hA : ∀ x, |(A x).det| = 1)
    (hd : ∀ y ∈ O, ∀ i, mfderiv 𝓘(ℝ, ι → ℝ) I Φ y (Pi.single i 1) = ∑ j, A (Φ y) i j • e j (Φ y))
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) (hBO : B ⊆ O)
    {κ : Type*} [Fintype κ] {P : κ → Set (ι → ℝ)} (hP : ∀ j, MeasurableSet (P j))
    (hBP : B ⊆ ⋃ j, P j) (hinj : ∀ j, InjOn Φ (B ∩ P j)) :
    (frameVolume e).restrict (Φ '' B) ≤ (volume.restrict B).map Φ := by
  have hcont : ContinuousOn Φ O := fun y hy => (hΦ y hy).continuousAt.continuousWithinAt
  have hm : AEMeasurable Φ (volume.restrict B) := (hcont.mono hBO).aemeasurable hB
  refine Measure.le_iff.2 fun t ht => ?_
  rw [Measure.map_apply_of_aemeasurable hm ht, Measure.restrict_apply' hB, Measure.restrict_apply ht]
  have hu : MeasurableSet (B ∩ Φ ⁻¹' t) := by
    rw [← Subtype.image_preimage_coe]
    exact hB.subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 (hcont.mono hBO)).measurable ht)
  set Q : ℕ → Set (ι → ℝ) := fun n =>
    if h : n < Fintype.card κ then P ((Fintype.equivFin κ).symm ⟨n, h⟩) else ∅
  set D := disjointed fun n => B ∩ Φ ⁻¹' t ∩ Q n
  have hQ : ∀ n, MeasurableSet (Q n) := fun n => by
    simp only [Q]
    split
    · exact hP _
    · exact MeasurableSet.empty
  have hQi : ∀ n, InjOn Φ (B ∩ Q n) := fun n => by
    simp only [Q]
    split
    · exact hinj _
    · simp
  have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed fun n => hu.inter (hQ n)
  have hDQ : ∀ n, D n ⊆ B ∩ Φ ⁻¹' t ∩ Q n := disjointed_subset _
  have hsub : t ∩ Φ '' B ⊆ ⋃ n, Φ '' D n := by
    rintro _ ⟨hx, y, hy, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hBP hy)
    have hmem : y ∈ ⋃ n, D n := by
      rw [iUnion_disjointed]
      exact mem_iUnion.2 ⟨Fintype.equivFin κ k, ⟨hy, hx⟩, by simpa [Q] using hk⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
    exact mem_iUnion.2 ⟨n, mem_image_of_mem Φ hn⟩
  calc frameVolume e (t ∩ Φ '' B) ≤ ∑' n, frameVolume e (Φ '' D n) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' n, volume (D n) := tsum_congr fun n =>
        frameVolume_image_of_coordinateMap he hO hΦ hA hd (hD n)
          (fun y hy => hBO (hDQ n hy).1.1)
          ((hQi n).mono (show D n ⊆ B ∩ Q n from fun y hy => ⟨(hDQ n hy).1.1, (hDQ n hy).2⟩))
    _ = volume (⋃ n, D n) := (measure_iUnion (disjoint_disjointed _) hD).symm
    _ ≤ volume (Φ ⁻¹' t ∩ B) := measure_mono (show (⋃ n, D n) ⊆ Φ ⁻¹' t ∩ B from
        iUnion_subset fun n y hy => ⟨(hDQ n hy).1.2, (hDQ n hy).1.1⟩)

end Manifold
