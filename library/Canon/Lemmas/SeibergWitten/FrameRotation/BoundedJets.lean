/-
Rotations of triples of class `L²_1` between frames with bounded structure functions.
-/
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SeibergWitten.FrameRotation.TripleJets
import Canon.Lemmas.SeibergWitten.FrameRotation.BoundedJets.Core

/-!
# Rotations between frames with bounded structure functions

Let the matrix of a frame `e'` of a sigma compact three-manifold in a frame `e` be a rotation at
every point and let the structure functions of both frames be bounded.  By the formula for the
spin connection of a rotated frame the angular velocity of the rotation is then bounded.  So the
rotation of triples preserves the class `L²_1` and an operator without kernel in `e` has none in
`e'`.

## Main results

* `SeibergWitten.exists_bound_frameAngularVelocity`: the angular velocity.
* `SeibergWitten.exists_frameSobolevJets_rotatedTripleJet_of_bounded`: the jets.
* `SeibergWitten.eq_zero_of_rotated_linearizationSymbol_eq_zero`: the kernel.
-/

open Set Manifold MeasureTheory Matrix Quaternion Filter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

private abbrev J₈ : Type := V₈ × (Fin 3 → V₈)

/-- The rotated jet of a triple in terms of the matrix and the angular velocities. -/
private def turnedJet (p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (J : J₈) : J₈ :=
  ((rotQ (Matrix.of p.1) J.1.1, (fun m => ∑ n, p.1 m n * J.1.2.1 n), J.1.2.2),
    fun i => (∑ k, p.1 i k • rotQ (Matrix.of p.1)
        ((J.2 k).1 + (1 / 2 : ℝ) • (imQ (p.2 k) * J.1.1 - J.1.1 * imQ (p.2 k))),
      (fun j => ∑ l, ((∑ k, p.1 i k * (p.1 j ⨯₃ p.2 k) l) * J.1.2.1 l
        + p.1 j l * ∑ k, p.1 i k * (J.2 k).2.1 l)),
      ∑ k, p.1 i k * (J.2 k).2.2))

private theorem turnedJet_smul (p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (c : ℝ) (J : J₈) :
    turnedJet p (c • J) = c • turnedJet p J := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (funext fun i => Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact rotQ_smul _ c J.1.1
  · funext m
    simp [turnedJet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · rfl
  · simp only [turnedJet, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm c, ← rotQ_smul _ c]
    congr 2
    simp only [smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, smul_comm c (1 / 2 : ℝ)]
  · funext j
    simp [turnedJet, Finset.mul_sum, mul_add]
    exact Finset.sum_congr rfl fun l _ => by
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
  · simp [turnedJet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem continuous_turnedJet :
    Continuous fun q : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) × J₈ =>
      turnedJet q.1 q.2 := by
  have hrot : Continuous fun q : (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] => rotQ (Matrix.of q.1) q.2 := by
    simp only [rotQ_eq_reQL_add_rotImL]
    exact (reQL.continuous.comp continuous_snd).add
      ((rotImL.continuous.comp continuous_fst).clm_apply continuous_snd)
  have hcross : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.1 ⨯₃ q.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [cross_apply] <;> fun_prop
  have hi : Continuous (imQ : (Fin 3 → ℝ) → ℍ[ℝ]) := imQCLM.continuous
  unfold turnedJet
  fun_prop

/-- The rotated jets by bounded parameters are bounded by the jets. -/
private theorem exists_norm_turnedJet_le (B : ℝ) :
    ∃ K : ℝ, ∀ p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ), ‖p‖ ≤ B → ∀ J,
      ‖turnedJet p J‖ ≤ K * ‖J‖ := by
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))
    B).prod (isCompact_closedBall (0 : J₈) 1)).exists_bound_of_continuousOn
      continuous_turnedJet.continuousOn
  refine ⟨K, fun p hp J => ?_⟩
  rcases eq_or_ne J 0 with rfl | hJ
  · simp [show turnedJet p 0 = 0 by simpa using turnedJet_smul p 0 0]
  · have hJ0 : 0 < ‖J‖ := norm_pos_iff.2 hJ
    have h := hK (p, ‖J‖⁻¹ • J) ⟨mem_closedBall_zero_iff.2 hp, mem_closedBall_zero_iff.2
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hJ0.ne'])⟩
    rwa [turnedJet_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hJ0, mul_comm] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] in
/-- **The angular velocity of a rotation between frames with bounded structure functions is
bounded.** -/
theorem exists_bound_frameAngularVelocity (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N') :
    ∃ B : ℝ, ∀ x k q, |frameAngularVelocity he e' k x q| ≤ B := by
  refine ⟨3 / 2 * N + 9 * (3 / 2 * N'), fun x k q => ?_⟩
  set A := frameMatrix he e' x
  have hγ : ∀ (f : Fin 3 → (x : M) → TangentSpace I x) (hf : IsLocalFrameOn I E ∞ f univ) (K : ℝ),
      (∀ i j l, |structureFunction hf i j l x| ≤ K) →
      ∀ i r, |imVec (spinCoeff hf i x) r| ≤ 3 / 2 * K := by
    intro f hf K hK i r
    have hL : ∀ a b c, |frameLeviCivitaCoeff hf a b c x| ≤ 3 / 2 * K := fun a b c => by
      unfold frameLeviCivitaCoeff
      rw [abs_le]
      obtain ⟨h1, h1'⟩ := abs_le.1 (hK a b c)
      obtain ⟨h2, h2'⟩ := abs_le.1 (hK b c a)
      obtain ⟨h3, h3'⟩ := abs_le.1 (hK c a b)
      constructor <;> linarith
    fin_cases r <;> exact hL _ _ _
  -- the sum of the connection of `e'` against a column is that of `e` less the velocity, rotated
  have hsum : ∑ i, A i k • imVec (spinCoeff he' i x) =
      A *ᵥ (imVec (spinCoeff he k x) - frameAngularVelocity he e' k x) := by
    have him : ∀ (c : Fin 3 → ℝ) (f : Fin 3 → ℍ[ℝ]),
        imVec (∑ l, c l • f l) = ∑ l, c l • imVec (f l) := fun c f => by
      funext r
      fin_cases r <;> simp [imVec, Fin.sum_univ_three]
    have hsub : ∀ (f : ℍ[ℝ]) (v : Fin 3 → ℝ), imVec (f - imQ v) = imVec f - v := fun f v => by
      funext r
      fin_cases r <;> simp [imVec, imQ_imI, imQ_imJ, imQ_imK]
    have h1 : ∀ i, imVec (spinCoeff he' i x) =
        ∑ l, A i l • (A *ᵥ (imVec (spinCoeff he l x) - frameAngularVelocity he e' l x)) :=
      fun i => by
        rw [spinCoeff_of_rotation he he' hA hdet i x, him]
        simp only [imVec_rotQ, hsub, A]
    simp only [h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, A, sum_mul_col_of_orthogonal (hA x)]
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [Matrix.one_apply_ne (Ne.symm hl), zero_smul])
      (fun hk => absurd (Finset.mem_univ k) hk), Matrix.one_apply_eq, one_smul]
  have hw : frameAngularVelocity he e' k x =
      imVec (spinCoeff he k x) - Aᵀ *ᵥ ∑ i, A i k • imVec (spinCoeff he' i x) := by
    rw [hsum, Matrix.mulVec_mulVec, mul_eq_one_comm.1 (hA x), Matrix.one_mulVec, sub_sub_cancel]
  rw [hw, Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add (hγ e he N (hN x) k q) ?_)
  have hent := abs_apply_le_one_of_orthogonal (hA x)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  have hterm : ∀ p i, |A p q * (A i k * imVec (spinCoeff he' i x) p)| ≤ 3 / 2 * N' := fun p i => by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (hent p q)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hent i k)).trans (hγ e' he' N' (hN' x) i p))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (3 * (3 / 2 * N'))
    fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hterm p i).trans (le_of_eq ?_))).trans
        (le_of_eq ?_))
  · simp
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The rotated triples are of class `L²_1`** when the structure functions of both frames are
bounded. -/
theorem exists_frameSobolevJets_rotatedTripleJet_of_bounded (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N') (J : ↥(frameSobolevJets V₈ he)) :
    ∃ J' : ↥(frameSobolevJets V₈ he'),
      ∀ᵐ x ∂frameVolume e', J'.1 x = rotatedTripleJet he e' x (J.1 x) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨B, hB⟩ := exists_bound_frameAngularVelocity he he' hA hdet hN hN'
  obtain ⟨K, hK⟩ := exists_norm_turnedJet_le (max 1 B)
  set p : M → (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := fun x =>
    (fun i j => frameMatrix he e' x i j, fun k => frameAngularVelocity he e' k x)
  have hp : Continuous p := by
    refine (contMDiff_frameMatrix_pi he he').continuous.prodMk (continuous_pi fun k => ?_)
    exact (contMDiff_angularVelocity (fun k => contMDiffOn_univ.1 (he.contMDiffOn k))
      (fun i => contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j) k).continuous
  have hpn : ∀ x, ‖p x‖ ≤ max 1 B := fun x => by
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
    · exact (abs_apply_le_one_of_orthogonal (hA x) i j).trans (le_max_left _ _)
    · exact (hB x i j).trans (le_max_right _ _)
  have heq : ∀ x (v : J₈), rotatedTripleJet he e' x v = turnedJet (p x) v := fun x v => by
    simp only [rotatedTripleJet, frameDeriv_frameMatrix_of_rotation he he' hA]
    rfl
  refine exists_frameSobolevJets_rotatedTripleJet_of_memLp he he' hA J ?_
  rw [frameVolume_eq_of_det_eq_one he he' hdet]
  simp only [heq]
  exact (Lp.memLp J.1).of_le_mul (c := K)
    (continuous_turnedJet.comp_aestronglyMeasurable
      (hp.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable J.1)))
    (ae_of_all _ fun x => hK _ (hpn x) _)

/-- **An operator without kernel has none in a rotated frame**: let the structure functions of
both frames be bounded and let the linearised operator at the configuration `c` in `e` have no
kernel in `L²_1`; then that at the rotated configuration in `e'` has none. -/
theorem eq_zero_of_rotated_linearizationSymbol_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N') {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c c' : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hc : ∀ᵐ x ∂frameVolume e', c' x = (rotQ (frameMatrix he e' x) (c x).1,
      fun m => ∑ n, frameMatrix he e' x m n * ((c x).2 n - frameRotationForm he e' u n x)))
    (hker : ∀ J : ↥(frameSobolevJets V₈ he),
      (∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (c x).1 (c x).2 (J.1 x) = 0) → J = 0)
    (J' : ↥(frameSobolevJets V₈ he'))
    (hJ' : ∀ᵐ x ∂frameVolume e',
      linearizationSymbol he' u x (c' x).1 (c' x).2 (J'.1 x) = 0) : J' = 0 := by
  have htr : ∀ x, frameMatrix he' e x = (frameMatrix he e' x)ᵀ := fun x =>
    frameMatrix_eq_transpose he he' (hA x)
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  obtain ⟨J, hJ⟩ := exists_frameSobolevJets_rotatedTripleJet_of_bounded he' he
    (frameMatrix_mul_transpose_symm he he' hA)
    (fun x => by rw [htr, Matrix.det_transpose, hdet]) hN' hN J'
  obtain ⟨J'', hJ''⟩ := exists_frameSobolevJets_rotatedTripleJet_of_bounded he he' hA hdet hN hN' J
  -- rotating back gives the jet, which its values determine
  have hJe : ∀ᵐ x ∂frameVolume e', J.1 x = rotatedTripleJet he' e x (J'.1 x) := hac.ae_le hJ
  have hback : J'' = J' := sub_eq_zero.1 <| frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ (by
    filter_upwards [Lp.coeFn_sub J''.1 J'.1, hJ'', hJe] with x h1 h2 h3
    rw [show (J'' - J').1 x = _ from h1, Pi.sub_apply, Prod.fst_sub, h2, sub_eq_zero]
    show rotTriple (frameMatrix he e' x) (J.1 x).1 = _
    rw [h3]
    show rotTriple (frameMatrix he e' x) (rotTriple (frameMatrix he' e x) (J'.1 x).1) = _
    rw [htr, rotTriple_rotTriple_of_mul_eq_one (hA x)])
  rw [hback] at hJ''
  have hL : ∀ᵐ x ∂frameVolume e',
      linearizationSymbol he u x (c x).1 (c x).2 (J.1 x) = 0 := by
    filter_upwards [hJ'', hc, hJ'] with x h1 h2 h3
    simp only [h1, h2, linearizationSymbol_rotatedTripleJet he he' hA hdet hu hu0] at h3
    have h4 := congrArg (rotTriple (frameMatrix he e' x)ᵀ) h3
    rw [rotTriple_rotTriple_of_mul_eq_one (mul_eq_one_comm.1 (hA x))] at h4
    exact h4.trans (Prod.ext (rotQ_zero _) (Prod.ext (Matrix.mulVec_zero ((frameMatrix he e' x)ᵀ)) rfl))
  have h0 : J = 0 := hker J (hac'.ae_le hL)
  subst h0
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' J' ?_
  have hz : ∀ᵐ x ∂frameVolume e', (0 : Lp J₈ 2 (frameVolume e)) x = 0 :=
    hac.ae_le (Lp.coeFn_zero J₈ 2 (frameVolume e))
  filter_upwards [hJ'', hz] with x h1 h2
  rw [h1, show (0 : ↥(frameSobolevJets V₈ he)).1 x = 0 from h2]
  exact Prod.ext (rotQ_zero _) (Prod.ext (funext fun m => by simp [rotatedTripleJet]) rfl)

end SeibergWitten

end
