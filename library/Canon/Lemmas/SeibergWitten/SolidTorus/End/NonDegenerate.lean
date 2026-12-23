/-
The monopoles of the solid torus with flat end are non-degenerate.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.KernelSmoothness
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothTripleJets
import Canon.Lemmas.SeibergWitten.FrameRotation.TripleJets
import Canon.Lemmas.SeibergWitten.Generic.GaugeKernel
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Classification
import Canon.Lemmas.SeibergWitten.SolidTorus.End.CoverLinearization
import Canon.Lemmas.SeibergWitten.SolidTorus.End.SmallAverage
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.Kernel

/-!
# Non-degeneracy on the solid torus with flat end

A jet of class `L²_1` in the kernel at a monopole of the solid torus is that of a smooth triple.
The monopole is conjugate to a vortex read in the end frame, so the triple, multiplied by the
conjugator, lifted and turned back, solves the linearised equations at the vortex, with the same
pointwise norm.  Being square integrable it has small averages over tori arbitrarily far out, so
it is zero.

## Main results

* `SeibergWitten.SolidTorus.tripleSq_rotTriple`: the norm of a turned triple.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_isConjugate_endMonopole`: the vortex.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.eq_zero_of_linearizationSymbol_eq_zero`: the kernel.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix RealInnerProductSpace
open Set Filter Function Quaternion Manifold Real MeasureTheory SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- The square of the norm of a triple in terms of its parts. -/
theorem tripleSq_eq (v : V₈) : tripleSq v = ‖v.1‖ ^ 2 + v.2.1 ⬝ᵥ v.2.1 + v.2.2 ^ 2 := by
  rw [sq ‖v.1‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [tripleSq, dotProduct, Fin.sum_univ_three]
  ring

/-- The square of the norm of a triple is not negative. -/
theorem tripleSq_nonneg (v : V₈) : 0 ≤ tripleSq v := by
  unfold tripleSq
  positivity

/-- The norm of a triple does not change when it is turned. -/
theorem tripleSq_rotTriple {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (v : V₈) :
    tripleSq (rotTriple A v) = tripleSq v := by
  rw [tripleSq_eq, tripleSq_eq]
  simp only [rotTriple, norm_sq_rotQ hA, dotProduct_mulVec_mulVec (mul_eq_one_comm.1 hA)]

/-- The norm of a triple is bounded by that of the product. -/
theorem tripleSq_le (v : V₈) : tripleSq v ≤ 5 * ‖v‖ ^ 2 := by
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : ∀ k, |v.2.1 k| ≤ ‖v‖ := fun k =>
    (norm_le_pi_norm v.2.1 k).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  have h3 : |v.2.2| ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  rw [tripleSq_eq]
  simp only [dotProduct, Fin.sum_univ_three, ← sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_le_sq.2 ((h2 0).trans (le_abs_self _)),
    sq_le_sq.2 ((h2 1).trans (le_abs_self _)), sq_le_sq.2 ((h2 2).trans (le_abs_self _)),
    sq_le_sq.2 (h3.trans (le_abs_self _))]

namespace IsSolidTorusCover

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {Φ : (Fin 3 → ℝ) → M}

/-- **Every monopole of the solid torus is conjugate to a vortex** read in the end frame. -/
theorem exists_isConjugate_endMonopole (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (hs : Irrational (s * ℓ / (2 * π))) (hr : 0 < r)
    (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
    (z : EndSolution he (pieceField I Φ q s) (fun _ => pieceForm hqs hq s r he)
      (pieceReference Φ hqs hq s r)) :
    ∃ (k : ℕ) (v u : ℝ → ℝ),
      IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) (vortexSpinor r k v)
        (vortexGauge q s k u) ∧
      IsConjugate he z.1 (pieceField I Φ q s, coverMap Φ (endMonopole hqs hq s r k v u)) := by
  obtain ⟨v, u, p, hp, hbij⟩ := hΦ.exists_endZero_equiv hqs hq hs hr hA hK hL hdiv (he := he)
  obtain ⟨k, hk⟩ := hbij.2 (Quot.mk _ z)
  have h := hΦ.isConjugate_endDegree hqs hq (hp k).1 (he := he) (hp k).2.2.2
    (f₀ := coverMap Φ (endMonopole hqs hq s r k (v k) (u k))) (h := fun _ => (1 : ℍ[ℝ]))
    contDiff_const (fun _ => rfl) fun y => ⟨map_one _, by simp, by
      rw [hΦ.coverMap_apply (endMonopole_add hqs hq (hp k).1), mul_one, conjugationForm_one,
        add_zero]⟩
  rw [← (hp k).2.2.1] at h
  exact ⟨k, v k, u k, (hp k).1,
    (IsConjugate.trans h ((endZero_mk_eq_iff (p k) z).1 hk)).symm⟩

/-- **The monopoles of the solid torus are non-degenerate**: the linearised operator has no
kernel of class `L²_1`. -/
theorem eq_zero_of_linearizationSymbol_eq_zero (hΦ : IsSolidTorusCover I ℓ Φ)
    (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (hs : Irrational (s * ℓ / (2 * π))) (hr : 0 < r)
    (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
    (z : EndSolution he (pieceField I Φ q s) (fun _ => pieceForm hqs hq s r he)
      (pieceReference Φ hqs hq s r))
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume (pieceFrame I Φ q s),
      linearizationSymbol he z.1.1 x (z.1.2 x).1 (z.1.2 x).2 (J.1 x) = 0) : J = 0 := by
  have : SigmaCompactSpace M := isSigmaCompact_univ_iff.1
    (hΦ.surjective.range_eq ▸ isSigmaCompact_range hΦ.contMDiff.continuous)
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨k, v, u, hm, g, hg, hg1, hgc, hgf⟩ :=
    hΦ.exists_isConjugate_endMonopole hqs hq hA hs hr hK hL hdiv z
  obtain ⟨⟨w, F⟩, hw, hF⟩ := z
  dsimp only at hgc hgf hJ
  obtain ⟨b, hb, hJb⟩ := exists_contMDiff_of_linearizationSymbol_eq_zero
    ⟨hw.contMDiff, hw.ne_zero⟩ hF.contMDiff J hJ
  set e := pieceFrame I Φ q s
  -- the triple solves the linearised equations everywhere
  have hsym : ∀ x, linearizationSymbol he w x (F x).1 (F x).2
      (b x, fun i => frameDeriv e i b x) = 0 := by
    have hae : linearizedValue he w F b =ᵐ[frameVolume e] fun _ => 0 := by
      filter_upwards [hJ, hJb] with x h1 h2
      rwa [h2] at h1
    exact congrFun (((contMDiff_linearizedValue he ⟨hw.contMDiff, hw.ne_zero⟩
      hF.contMDiff hb).continuous.ae_eq_iff_eq (frameVolume e) continuous_const).1 hae)
  -- multiplied by the conjugator
  set b₁ : M → V₈ := fun x => ((b x).1 * g x, (b x).2) with hb₁def
  set P₁ : V₈ →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  set P₂ : V₈ →L[ℝ] (Fin 3 → ℝ) × ℝ := ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  have hb₁ : ContMDiff I 𝓘(ℝ, V₈) ∞ b₁ :=
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (P₁.contMDiff.comp hb) hg).prodMk_space
      (P₂.contMDiff.comp hb)
  have hjet : ∀ x, tripleMulJet (g x) (fun j => frameDeriv e j g x)
      (b x, fun i => frameDeriv e i b x) = (b₁ x, fun i => frameDeriv e i b₁ x) := fun x => by
    have hbd : MDifferentiableAt I 𝓘(ℝ, V₈) b x := hb.mdifferentiableAt (by simp)
    have hb₁d : MDifferentiableAt I 𝓘(ℝ, V₈) b₁ x := hb₁.mdifferentiableAt (by simp)
    refine Prod.ext rfl (funext fun i => Prod.ext ?_ ?_)
    · show (frameDeriv e i b x).1 * g x + (b x).1 * frameDeriv e i g x =
        P₁ (frameDeriv e i b₁ x)
      rw [← frameDeriv_clm_apply e i P₁ hb₁d]
      show _ = frameDeriv e i (fun y => P₁ (b y) * g y) x
      rw [frameDeriv_fun_mul e i (p := fun y => P₁ (b y))
        ((P₁.contMDiff.comp hb).mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)), frameDeriv_clm_apply e i P₁ hbd]
      simp [P₁, add_comm]
    · show P₂ (frameDeriv e i b x) = P₂ (frameDeriv e i b₁ x)
      rw [← frameDeriv_clm_apply e i P₂ hb₁d, ← frameDeriv_clm_apply e i P₂ hbd]
      rfl
  have hdw := contMDiff_direction he w hw.contMDiff hw.ne_zero
  have hn : ∀ x, direction he w x ⬝ᵥ direction he w x = 1 := fun x =>
    dotProduct_direction_self he w (hw.ne_zero x)
  have hsym₁ : ∀ x, linearizationSymbol he (pieceField I Φ q s) x
      (coverMap Φ (endMonopole hqs hq s r k v u) x).1
      (coverMap Φ (endMonopole hqs hq s r k v u) x).2
      (b₁ x, fun i => frameDeriv e i b₁ x) = 0 := fun x => by
    rw [← hjet x, hgf x]
    dsimp only
    rw [linearizationSymbol_conjugation hdw hn hg hg1 hgc, hsym]
    simp
  -- on three-space in the end frame
  set he₀ := isLocalFrameOn_endFrame (s := s) hqs hq
  set ht := isLocalFrameOn_torusFrame (s := s) hqs hq
  set u₀ := torusFrame q s 0
  set b₂ : (Fin 3 → ℝ) → V₈ := b₁ ∘ Φ
  have hb₂ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, V₈) ∞ b₂ := hb₁.comp hΦ.contMDiff
  have hsym₂ : ∀ y, linearizationSymbol he₀ u₀ y (endMonopole hqs hq s r k v u y).1
      (endMonopole hqs hq s r k v u y).2
      (b₂ y, fun i => frameDeriv (endFrame q s) i b₂ y) = 0 := fun y => by
    have h := hsym₁ (Φ y)
    rw [hΦ.coverMap_apply (endMonopole_add hqs hq hm)] at h
    rw [show (fun i => frameDeriv (endFrame q s) i b₂ y) = fun i => frameDeriv e i b₁ (Φ y) from
      funext fun i => hΦ.frameDeriv_comp periodic_endFrame (hb₁.mdifferentiableAt (by simp)) i]
    exact (hΦ.linearizationSymbol_cover periodic_endFrame (hΦ.pieceField_isSmooth hqs hq)
      (hΦ.direction_pieceField hqs hq (he := he)) y _ _ _).symm.trans h
  -- turned back
  obtain ⟨hRA, hRdet⟩ := endFrameMatrix_isRotation (s := s) hqs hq
  have hT : ∀ y, frameMatrix he₀ (torusFrame q s) y = (endFrameMatrix y)ᵀ := fun y => by
    rw [frameMatrix_eq_transpose ht he₀ (hRA y), frameMatrix_endFrame hqs hq]
  have hA' : ∀ y, frameMatrix he₀ (torusFrame q s) y *
      (frameMatrix he₀ (torusFrame q s) y)ᵀ = 1 := fun y => by
    rw [hT, Matrix.transpose_transpose, mul_eq_one_comm.1 (endFrameMatrix_mul_transpose y)]
  have hdet' : ∀ y, (frameMatrix he₀ (torusFrame q s) y).det = 1 := fun y => by
    rw [hT, Matrix.det_transpose, det_endFrameMatrix]
  set W : (Fin 3 → ℝ) → V₈ := fun y => rotTriple (frameMatrix he₀ (torusFrame q s) y) (b₂ y)
    with hWdef
  have hW : ContDiff ℝ ∞ W := contMDiff_iff_contDiff.1 (contMDiff_rotTriple he₀ ht hb₂)
  have hWcomp : ∀ i y, frameD q s i W y = (frameD q s i (fun z => (W z).1) y,
      frameD q s i (fun z => (W z).2.1) y, frameD q s i (fun z => (W z).2.2) y) := fun i y => by
    have hd := (hW.differentiable (by simp) y).hasFDerivAt
    simp only [frameD, hd.fst.fderiv, hd.snd.fst.fderiv, hd.snd.snd.fderiv]
    rfl
  have heq : ∀ y, linearizationSymbol ht u₀ y (vortexSpinor r k v y) (vortexGauge q s k u y)
      (W y, fun i => frameD q s i W y) = 0 := fun y => by
    have hrot := linearizationSymbol_rotatedTripleJet he₀ ht hA' hdet' (u := u₀)
      (contMDiff_torusFrame_zero hqs hq) torusFrame_zero_ne_zero y
      (endMonopole hqs hq s r k v u y).1 (endMonopole hqs hq s r k v u y).2
      (b₂ y, fun i => frameDeriv (endFrame q s) i b₂ y)
    rw [hsym₂, show rotTriple (frameMatrix he₀ (torusFrame q s) y) 0 = 0 by
      simpa using rotTriple_smul (frameMatrix he₀ (torusFrame q s) y) 0 0] at hrot
    have hback := fst_rotatedJet_rotatedJet ht he₀ hRA hRdet u₀ y
      ((vortexSpinor r k v y, vortexGauge q s k u y), 0)
    have hv := congrArg Prod.fst hback
    have ha := congrArg Prod.snd hback
    change rotQ (frameMatrix he₀ (torusFrame q s) y) (endMonopole hqs hq s r k v u y).1 =
      vortexSpinor r k v y at hv
    change (fun m => ∑ n, frameMatrix he₀ (torusFrame q s) y m n *
      ((endMonopole hqs hq s r k v u y).2 n -
        frameRotationForm he₀ (torusFrame q s) u₀ n y)) = vortexGauge q s k u y at ha
    rw [hv, ha] at hrot
    have hjetW : rotatedTripleJet he₀ (torusFrame q s) y
        (b₂ y, fun i => frameDeriv (endFrame q s) i b₂ y) = (W y, fun i => frameD q s i W y) :=
      Prod.ext rfl (funext fun i => by
        rw [← frameDeriv_rotTriple he₀ ht hA' hb₂ y i, frameDeriv_torusFrame]
        rfl)
    rwa [hjetW] at hrot
  -- the norm is that of the triple on the manifold
  have hnorm : ∀ y, tripleSq (W y) = tripleSq (b (Φ y)) := fun y => by
    simp only [hWdef, tripleSq_rotTriple (hA' y)]
    rw [tripleSq_eq, tripleSq_eq]
    show ‖(b (Φ y)).1 * g (Φ y)‖ ^ 2 + _ + _ = _
    rw [norm_mul, norm_eq_one_of_normSq (hg1 _), mul_one]
    rfl
  have hint : Integrable (fun x => tripleSq (b x)) (frameVolume e) := by
    refine ((Lp.memLp J.1).fst.norm.integrable_sq.const_mul 5).mono'
      (continuous_tripleSq.comp hb.continuous).aestronglyMeasurable ?_
    filter_upwards [hJb] with x hx
    rw [Real.norm_of_nonneg (tripleSq_nonneg _), hx]
    exact tripleSq_le (b x)
  have hper : ∀ y, W (y + Pi.single 0 ℓ) = W y := fun y => by
    simp only [hWdef, hT, endFrameMatrix_add]
    show rotTriple _ (b₁ (Φ _)) = rotTriple _ (b₁ (Φ y))
    rw [show (y + Pi.single 0 ℓ : Fin 3 → ℝ) = y + Pi.single 0 (((1 : ℤ) : ℝ) * ℓ) by simp,
      hΦ.add_single]
  have hW2 : ContDiff ℝ 2 W := hW.of_le (WithTop.coe_le_coe.2 le_top)
  have hlin : IsLinearisedSolution hqs hq s ℓ (vortexSpinor r k v) (vortexGauge q s k u)
      (fun y => (W y).1) (fun y => (W y).2.1) fun y => (W y).2.2 :=
    { contDiff_spinor := hW2.fst
      contDiff_form := hW2.snd.fst
      contDiff_function := hW2.snd.snd
      periodic_spinor := fun y => congrArg Prod.fst (hper y)
      periodic_form := fun y => congrArg (fun v : V₈ => v.2.1) (hper y)
      periodic_function := fun y => congrArg (fun v : V₈ => v.2.2) (hper y)
      equation := fun y => by
        have h := heq y
        simp only [hWcomp] at h
        exact h
      small_average := fun ε hε T => by
        obtain ⟨t, ht, htε⟩ := hΦ.exists_torusAverage_le hqs hq hA he
          (continuous_tripleSq.comp hb.continuous)
          (fun x => tripleSq_nonneg _) hint hε T
        refine ⟨t, ht, le_of_eq_of_le (congrArg (torusAverage ℓ · t) ?_) htε⟩
        funext y
        exact hnorm y }
  have hb0 : ∀ x, b x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    obtain ⟨h1, h2, h3⟩ := hlin.eq_zero hm hK hs hr y
    have h0 : tripleSq (W y) = 0 := by
      rw [tripleSq_eq, h1, h2, h3]
      simp
    rw [hnorm, tripleSq_eq] at h0
    obtain ⟨ha, hb', hc⟩ : ‖(b (Φ y)).1‖ ^ 2 = 0 ∧ (b (Φ y)).2.1 ⬝ᵥ (b (Φ y)).2.1 = 0 ∧
        (b (Φ y)).2.2 ^ 2 = 0 := by
      have := sq_nonneg ‖(b (Φ y)).1‖
      have := sq_nonneg (b (Φ y)).2.2
      have : 0 ≤ (b (Φ y)).2.1 ⬝ᵥ (b (Φ y)).2.1 := Fintype.sum_nonneg fun i => mul_self_nonneg _
      exact ⟨by linarith, by linarith, by linarith⟩
    exact Prod.ext (by simpa using ha)
      (Prod.ext (dotProduct_self_eq_zero.1 hb') (by simpa using hc))
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hJb, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x hx h0
  rw [hx, ZeroMemClass.coe_zero, h0]
  have : b = fun _ => 0 := funext hb0
  simp [this, frameDeriv_fun_const]
  rfl

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
