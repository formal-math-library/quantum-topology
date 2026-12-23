/-
Frames of a three-manifold that are standard in tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxDeriv
import Canon.Lemmas.Manifold.UnitExtension
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedTube

/-!
# Standard frames in tubes

Let a closed orbit have linear coordinates for a frame with the same lengths as a given positive
frame.  The rotations between both frames along the orbit form a closed path.  It is contractible
after the last two vectors have been turned a number of times, so these rotations extend to the
manifold, and the given frame may be turned until it belongs to the turned coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_tubeRotation`: a path of rotations.
* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_linearTube`: frames that are standard in tubes.
-/

open Complex Manifold Matrix Module Set Topology SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A path of rotations that makes a frame standard in tubes.**  Disjoint tubes are linear for
frames `f i` that have the lengths and the orientation of a positive frame `e`.  Then rotations of
`e` are linear in smaller tubes, in coordinates that turn a number of times along each orbit. -/
theorem IsPositiveFrame.exists_tubeRotation [T2Space M] (he : IsPositiveFrame o e) {κ : Type*}
    [Finite κ] {f : κ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (R : ∀ i, LinearTube (f i))
    (hd : Pairwise fun i j => Disjoint ((R i).image (R i).radius) ((R j).image (R j).radius))
    {ν : κ → ℝ} (hν : ∀ i t, (R i).rotation t = ν i ∧ (R i).shear t = 0)
    (hf : ∀ i, ∀ x ∈ (R i).image (R i).radius, HasSameLengths e (f i) x ∧
      ∃ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x), (∀ k, v k = f i k x) ∧
        (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ K : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => K p i j) ∧ (∀ p, IsRotation (K p)) ∧
      (∀ x, K (0, x) = 1) ∧ (∀ s x, (∀ i, x ∉ (R i).image (R i).radius) → K (s, x) = 1) ∧
      ∃ (R' : κ → LinearTube fun k x => ∑ j, K (1, x) k j • e j x) (k : κ → ℤ), ∀ i,
        (R' i).period = (R i).period ∧ (R' i).radius ≤ (R i).radius ∧
        (∀ p : ℝ × ℂ, ∃ z : ℂ, ‖z‖ = ‖p.2‖ ∧ R' i p = R i (p.1, z)) ∧
        (∀ p, ‖p.2‖ < (R' i).radius →
          ∑ j, K (1, R' i p) 0 j • e j (R' i p) = f i 0 (R' i p)) ∧
        ∀ t, R' i (t, 0) = R i (t, 0) ∧ (R' i).shear t = 0 ∧
          (R' i).rotation t = ν i + 2 * π * k i / (R i).period := by
  let A (i : κ) (p : ℝ × ℂ) := frameMatrix he.isFrame (f i) (R i p)
  have hbij (i : κ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (R i).radius) :
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (R i) p) := by
    obtain ⟨-, v, hv, -⟩ := hf i (R i p) ⟨p, hp, rfl⟩
    exact bijective_mfderiv_linearTube (R i) hp v hv
  have hA (i : κ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (R i).radius) : IsRotation (A i p) := by
    obtain ⟨h1, v, hv, hvo⟩ := hf i (R i p) ⟨p, hp, rfl⟩
    exact he.isRotation_of_basis one_pos v hvo (fun k => by
      rw [one_smul, hv]
      exact (sum_frameMatrix_smul he.isFrame (f i) k _).symm) fun a =>
        h1 _ _ (sum_smul_eq he.isFrame a).symm
  have hT (i : κ) := (R i).period_pos
  have hρ (i : κ) := (R i).radius_pos
  have h00 (i : κ) : ‖(0 : ℂ)‖ < (R i).radius := by simpa using hρ i
  have hopen (i : κ) : IsOpen {p : ℝ × ℂ | ‖p.2‖ < (R i).radius} :=
    isOpen_lt (by fun_prop) continuous_const
  have hAp (i : κ) (t : ℝ) (z : ℂ) (hz : ‖z‖ < (R i).radius) :
      A i (t + (R i).period, z) = A i (t, z) :=
    congrArg (frameMatrix he.isFrame (f i))
      (((R i).eq_iff (t, z) (t + (R i).period, z) hz hz).2 ⟨rfl, 1, by simp⟩).symm
  have hA1 (i : κ) (k : Fin 3) (w : ℝ × ℂ) (hw : ∀ p : ℝ × ℂ, ‖p.2‖ < (R i).radius →
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (R i) p w = f i k (R i p)) :
      ContDiffOn ℝ ∞ (fun p => A i p k) {p | ‖p.2‖ < (R i).radius} := by
    refine (EmbeddedContact.contDiffOn_frame_coeff he.isFrame (hopen i) (R i).contMDiffOn w).congr
      fun p hp => ?_
    have h1 := (he.isFrame.toBasisAt (mem_univ (R i p))).repr_sum_self (A i p k)
    simp only [IsLocalFrameOn.toBasisAt_coe] at h1
    rw [hw p hp, ← h1, sum_frameMatrix_smul]
    rfl
  have hAs (i : κ) (k j : Fin 3) :
      ContDiffOn ℝ ∞ (fun p => A i p k j) {p | ‖p.2‖ < (R i).radius} := by
    have h1 := contDiffOn_pi.1 (hA1 i 1 (0, 1) (R i).mfderiv_one)
    have h2 := contDiffOn_pi.1 (hA1 i 2 (0, I) (R i).mfderiv_I)
    fin_cases k
    · have h3 (p : ℝ × ℂ) (hp : ‖p.2‖ < (R i).radius) : A i p 0 j = (A i p 1 ⨯₃ A i p 2) j :=
        congrFun (row_eq_cross_of_rotation (hA i p hp).1 (hA i p hp).2 0) j
      refine ContDiffOn.congr ?_ h3
      simp only [cross_apply]
      fin_cases j
      exacts [((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1)),
        ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2)), ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))]
    exacts [h1 j, h2 j]
  choose n r q hr0 hrR hqs hqp hq1 hqA using fun i =>
    exists_unit_of_tube (hT i) (hρ i) (hAs i) (hA i) (hAp i)
  have hsub (i : κ) (p : ℝ × ℂ) (hp : ‖p.2‖ < r i) : ‖p.2‖ < (R i).radius := hp.trans_le (hrR i)
  obtain ⟨K, d, hd0, hK, hK1, hK0, hKq, hKt⟩ := EmbeddedContact.Flat.exists_unit_homotopy hT hr0
    (fun i => (R i).contMDiffOn.mono (hsub i)) (fun i p hp => hbij i p (hsub i p hp))
    (fun i p p' hp hp' => (R i).eq_iff p p' (hsub i p hp) (hsub i p' hp'))
    (fun i j hij => (hd hij).mono (image_mono (hsub i)) (image_mono (hsub j))) hqs hqp hq1
  let K' (p : ℝ × M) : Matrix (Fin 3) (Fin 3) ℝ :=
    of fun k => imVec (K p * imQ (Pi.single k 1) * star (K p))
  have hK' (p : ℝ × M) (hp : K p = 1) : K' p = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K', hp, imVec, imQ_imI, imQ_imJ, imQ_imK]
  have hKB (i : κ) (p : ℝ × ℂ) (hp : ‖p.2‖ < min (r i) d) :
      K' (1, R i p) = axisTurn (2 * π * n i * p.1 / (R i).period) * A i p := by
    refine funext fun k => ?_
    simp only [K', hKq i p (hp.trans_le (min_le_right _ _))]
    exact hqA i p (hp.trans_le (min_le_left _ _)) k
  have he' (i : κ) (p : ℝ × ℂ) (hp : ‖p.2‖ < min (r i) d) :
      ∑ j, K' (1, R i p) 0 j • e j (R i p) = f i 0 (R i p) ∧
        ∑ j, K' (1, R i p) 1 j • e j (R i p) =
          Real.cos (2 * π * n i * p.1 / (R i).period) • f i 1 (R i p) +
            Real.sin (2 * π * n i * p.1 / (R i).period) • f i 2 (R i p) ∧
        ∑ j, K' (1, R i p) 2 j • e j (R i p) =
          Real.cos (2 * π * n i * p.1 / (R i).period) • f i 2 (R i p) -
            Real.sin (2 * π * n i * p.1 / (R i).period) • f i 1 (R i p) := by
    obtain ⟨h3, h4, h5⟩ := axisTurn_mul (2 * π * n i * p.1 / (R i).period) (A i p)
    have h6 (k : Fin 3) := sum_frameMatrix_smul he.isFrame (f i) k (R i p)
    simp only [hKB i p hp, h3, h4, h5, ← h6, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, add_smul,
      sub_smul, smul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
    exact ⟨rfl, rfl, rfl⟩
  choose R' hR'T hR'r hR' hR'0 using fun i => exists_turnedTube
    (e := fun k x => ∑ j, K' (1, x) k j • e j x) (R i) (hν i) (n i)
    (lt_min (hr0 i) hd0) ((min_le_left _ _).trans (hrR i)) (he' i)
  refine ⟨K', fun k j => ?_, fun p => EmbeddedContact.Flat.mul_transpose_of_norm_eq_one (hK1 p),
    fun x => hK' _ (hK0 x), fun s x hx => hK' _ (hKt s x fun i hi => hx i (image_mono (hsub i) hi)),
    R', fun i => -n i, fun i => ⟨hR'T i, ?_, hR' i, fun p hp => ?_, fun t => ?_⟩⟩
  · exact (contDiff_pi.1 (imVecCLM.contDiff.comp ((contDiff_id.mul contDiff_const).mul
      starQuaternionCLM.contDiff)) j).comp_contMDiff hK
  · rw [hR'r]
    exact (min_le_left _ _).trans (hrR i)
  · obtain ⟨z, hz, h3⟩ := hR' i p
    rw [h3]
    exact (he' i (p.1, z) (hz.trans_lt (hp.trans_eq (hR'r i)))).1
  · obtain ⟨h3, h4, h5⟩ := hR'0 i t
    refine ⟨h3, h4, h5.trans ?_⟩
    push_cast
    ring

/-- **Frames that are standard in tubes.**  Disjoint tubes are linear for frames `f i` that have the
lengths and the orientation of a positive frame `e`.  Then a positive frame with these lengths is
linear in smaller tubes, in coordinates that turn a number of times along each orbit. -/
theorem IsPositiveFrame.exists_linearTube [T2Space M] (he : IsPositiveFrame o e) {κ : Type*}
    [Finite κ] {f : κ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (R : ∀ i, LinearTube (f i))
    (hd : Pairwise fun i j => Disjoint ((R i).image (R i).radius) ((R j).image (R j).radius))
    {ν : κ → ℝ} (hν : ∀ i t, (R i).rotation t = ν i ∧ (R i).shear t = 0)
    (hf : ∀ i, ∀ x ∈ (R i).image (R i).radius, HasSameLengths e (f i) x ∧
      ∃ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x), (∀ k, v k = f i k x) ∧
        (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ e', IsPositiveFrame o e' ∧ (∀ x, HasSameLengths e' e x) ∧
      ∃ (R' : κ → LinearTube e') (k : κ → ℤ), ∀ i, (R' i).period = (R i).period ∧
        (R' i).radius ≤ (R i).radius ∧
        (∀ p, ‖p.2‖ < (R' i).radius → e' 0 (R' i p) = f i 0 (R' i p)) ∧
        ∀ t, R' i (t, 0) = R i (t, 0) ∧ (R' i).shear t = 0 ∧
          (R' i).rotation t = ν i + 2 * π * k i / (R i).period := by
  obtain ⟨K, hK, hK1, -, -, R', k, h⟩ := he.exists_tubeRotation R hd hν hf
  obtain ⟨h1, h2⟩ := he.rotate (R := fun x => K (1, x))
    (fun i j => (hK i j).comp (contMDiff_const.prodMk contMDiff_id)) fun x => hK1 _
  exact ⟨_, h1, h2, R', k, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.2⟩⟩

end SeibergWitten.HeegaardPlug
