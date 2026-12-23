/-
Descent of functions and one-forms of class `L²_1` from the three-torus to the half-turn manifold.
-/
import Canon.Lemmas.Manifold.FrameComparison.ExteriorDerivative
import Canon.Lemmas.Manifold.HalfTurnCover
import Canon.Lemmas.Manifold.HalfTurnVolume
import Canon.Lemmas.Manifold.WeakFrameLeibniz

/-!
# Descent from the three-torus to the half-turn manifold

The three-torus is a double cover of the half-turn manifold, and the volume of the twisted frame
of the half-turn manifold is half the image of the Haar measure of the torus.  Averaging over
the fibres therefore takes square integrable functions on the torus to square integrable
functions on the half-turn manifold, and weak derivatives along the lifted fields of the twisted
frame to weak derivatives along the twisted frame.  Applied to the components in the lifted
frame of a one-form of class `L²_1` on the torus, this gives a one-form of class `L²_1` on the
half-turn manifold, and the exterior derivative is carried along.

## Main results

* `Manifold.HalfTurn.integral_fiberAvg`, `Manifold.HalfTurn.memLp_fiberAvg`: the integral and
  the classes `L^p` of averages over the fibres.
* `Manifold.HalfTurn.integral_mul_sum_torusTwist_mul`: integration by parts on the torus along a
  lifted field of the twisted frame.
* `Manifold.HalfTurn.isWeakFrameDeriv_fiberAvg`: weak derivatives descend.
* `Manifold.HalfTurn.torusTwistDeriv_fiberAvg_comp_mk`: the derivatives along the lifted fields
  of the average over the fibres of a smooth function on the torus.
* `Manifold.HalfTurn.twist_exteriorDerivative_identity`: the exterior derivative of a one-form
  in the coordinate frame and in the twisted frame, pointwise.
* `Manifold.HalfTurn.exists_frameSobolevJets_of_torus`: a one-form of class `L²_1` on the torus
  whose exterior derivative is minus the pull-back of a two-form of the half-turn manifold gives a
  one-form of class `L²_1` on the half-turn manifold whose exterior derivative is minus that
  two-form.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace HalfTurn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The half turn of the three-torus is a measurable embedding: it is a homeomorphism. -/
theorem measurableEmbedding_halfTurn : MeasurableEmbedding FlatTorus.halfTurn :=
  (Homeomorph.mk (Function.Involutive.toPerm FlatTorus.halfTurn FlatTorus.halfTurn_halfTurn)
    FlatTorus.continuous_halfTurn FlatTorus.continuous_halfTurn).measurableEmbedding

/-- The integral over the torus is invariant under the half turn. -/
theorem integral_comp_halfTurn (F : FlatTorus 3 → V) :
    ∫ q, F (FlatTorus.halfTurn q) ∂FlatTorus.haar 3 = ∫ q, F q ∂FlatTorus.haar 3 :=
  measurePreserving_halfTurn.integral_comp measurableEmbedding_halfTurn F

/-- The average over the fibres of a function of class `L^p` on the torus is of class `L^p` on
the half-turn manifold. -/
theorem memLp_fiberAvg {F : FlatTorus 3 → V} {p : ENNReal} (hF : MemLp F p (FlatTorus.haar 3)) :
    MemLp (fiberAvg F) p (frameVolume frame) := by
  rw [← memLp_comp_mk_iff]
  have h : fiberAvg F ∘ mk = fun q => (1 / 2 : ℝ) • (F q + F (FlatTorus.halfTurn q)) :=
    funext fun q => fiberAvg_mk F q
  rw [h]
  exact (hF.add (hF.comp_measurePreserving measurePreserving_halfTurn)).const_smul _

/-- The average over the fibres of an integrable function on the torus is integrable on the
half-turn manifold. -/
theorem integrable_fiberAvg {F : FlatTorus 3 → V} (hF : Integrable F (FlatTorus.haar 3)) :
    Integrable (fiberAvg F) (frameVolume frame) :=
  memLp_one_iff_integrable.1 (memLp_fiberAvg (memLp_one_iff_integrable.2 hF))

/-- The integral over the half-turn manifold of the average over the fibres of an integrable
function on the torus is half the integral of the function: the torus has twice the volume. -/
theorem integral_fiberAvg {F : FlatTorus 3 → V} (hF : Integrable F (FlatTorus.haar 3)) :
    ∫ Q, fiberAvg F Q ∂frameVolume frame = (1 / 2 : ℝ) • ∫ q, F q ∂FlatTorus.haar 3 := by
  have h1 := integral_comp_mk (fiberAvg F)
  simp only [fiberAvg_mk] at h1
  have hF' : Integrable (fun q => F (FlatTorus.halfTurn q)) (FlatTorus.haar 3) :=
    (measurePreserving_halfTurn.integrable_comp_emb measurableEmbedding_halfTurn).2 hF
  rw [integral_smul, integral_add hF hF', integral_comp_halfTurn] at h1
  rw [← two_smul ℝ (∫ q, F q ∂FlatTorus.haar 3), smul_smul] at h1
  have h2 : (1 / 2 : ℝ) • ((2 : ℝ) • ∫ Q, fiberAvg F Q ∂frameVolume frame) =
      ∫ Q, fiberAvg F Q ∂frameVolume frame := by
    rw [smul_smul]
    norm_num
  rw [← h2, ← h1, smul_smul]
  norm_num

/-- The average over the fibres of the product of a function on the half-turn manifold, lifted
to the torus, and a function on the torus. -/
theorem fiberAvg_comp_mk_smul (g : HalfTurn → ℝ) (F : FlatTorus 3 → V) :
    fiberAvg (fun q => g (mk q) • F q) = fun Q => g Q • fiberAvg F Q := by
  funext Q
  obtain ⟨q, rfl⟩ := mk_surjective Q
  rw [fiberAvg_mk, fiberAvg_mk, mk_halfTurn, smul_add, smul_add, smul_add, smul_comm (g (mk q)),
    smul_comm (g (mk q))]

/-- The composite of a smooth function on the half-turn manifold with the projection from the
torus is smooth. -/
theorem contMDiff_comp_mk {φ : HalfTurn → V} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (φ ∘ mk) :=
  (FlatTorus.contMDiff_iff_contDiff_comp_proj _).2 ((contMDiff_iff_contDiff_comp_proj φ).1 hφ)

/-- The derivative of a smooth function on the torus along a lifted field of the twisted frame
is continuous. -/
theorem continuous_torusTwistDeriv (i : Fin 3) {Φ : FlatTorus 3 → ℝ}
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Φ) : Continuous (torusTwistDeriv i Φ) := by
  unfold torusTwistDeriv
  exact continuous_finsetSum _ fun m _ => (contMDiff_torusTwist i m).continuous.smul
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (FlatTorus.isLocalFrameOn_torusFrame (d := 3)) m) hΦ).continuous

/-- The sum over the coordinate fields of the derivatives of the coefficients of a row of the
rotation vanishes: the lifted fields of the twisted frame are divergence free. -/
theorem sum_frameDeriv_torusTwist (i : Fin 3) (q : FlatTorus 3) :
    ∑ m, frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' i m) q = 0 := by
  simp only [frameDeriv_torusTwist, Fin.sum_univ_three]
  fin_cases i <;> simp [torusTwist, twistMatrix, twistDeriv]

section Torus

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
  (FlatTorus.torusFrame (d := 3)) univ}

/-- **The Leibniz rule with the rotation.**  On the three-torus, if the functions `a l` have the
weak derivatives `da m l` along the coordinate fields, then the components
`∑ l, R j l * a l` of the one-form `a` in the lifted twisted frame have weak derivatives along
the coordinate fields, given by the product rule. -/
theorem isWeakFrameDeriv_sum_torusTwist_mul {a : Fin 3 → FlatTorus 3 → ℝ}
    {da : Fin 3 → Fin 3 → FlatTorus 3 → ℝ}
    (ha : ∀ l, LocallyIntegrable (a l) (frameVolume (FlatTorus.torusFrame (d := 3))))
    (hda : ∀ m l, IsWeakFrameDeriv he m (a l) (da m l)) (m j : Fin 3) :
    IsWeakFrameDeriv he m (fun q => ∑ l, torusTwist q j l * a l q)
      (fun q => ∑ l, (torusTwist q j l * da m l q +
        frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' j l) q * a l q)) :=
  isWeakFrameDeriv_finsetSum Finset.univ fun l _ =>
    (hda m l).smul_left (contMDiff_torusTwist j l)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he m)
        (contMDiff_torusTwist j l)).continuous (ha l)

/-- **Integration by parts along a lifted field of the twisted frame.**  On the three-torus, let
the functions `a l` have the weak derivatives `da m l` along the coordinate fields.  Then the
components `∑ l, R j l * a l` in the lifted twisted frame have, along the `i`-th lifted field,
the weak derivative obtained by combining the derivatives along the coordinate fields with the
coefficients `R i m`: the lifted fields are divergence free. -/
theorem integral_mul_sum_torusTwist_mul {a : Fin 3 → FlatTorus 3 → ℝ}
    {da : Fin 3 → Fin 3 → FlatTorus 3 → ℝ}
    (ha : ∀ l, LocallyIntegrable (a l) (frameVolume (FlatTorus.torusFrame (d := 3))))
    (hda : ∀ m l, IsWeakFrameDeriv he m (a l) (da m l)) (i j : Fin 3)
    {Φ : FlatTorus 3 → ℝ} (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Φ) :
    ∫ q, Φ q * ∑ m, torusTwist q i m * ∑ l, (torusTwist q j l * da m l q +
        frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' j l) q * a l q)
        ∂FlatTorus.haar 3 =
      -∫ q, torusTwistDeriv i Φ q * ∑ l, torusTwist q j l * a l q ∂FlatTorus.haar 3 := by
  have hw : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q => Φ q * torusTwist q i m :=
    fun m => hΦ.mul (contMDiff_torusTwist i m)
  have key := fun m => isWeakFrameDeriv_sum_torusTwist_mul ha hda m j _ (hw m)
    (HasCompactSupport.of_compactSpace _)
  simp only [FlatTorus.frameVolume_torusFrame_eq_haar, FlatTorus.frameDivergence_torusFrame,
    zero_mul, add_zero, smul_eq_mul] at key
  have e1 : (fun q => Φ q * ∑ m, torusTwist q i m * ∑ l, (torusTwist q j l * da m l q +
      frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' j l) q * a l q)) =
      fun q => ∑ m, Φ q * torusTwist q i m * ∑ l, (torusTwist q j l * da m l q +
        frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' j l) q * a l q) := by
    funext q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
  have e2 : (fun q => torusTwistDeriv i Φ q * ∑ l, torusTwist q j l * a l q) =
      fun q => ∑ m, frameDeriv FlatTorus.torusFrame m (fun q' => Φ q' * torusTwist q' i m) q *
        ∑ l, torusTwist q j l * a l q := by
    funext q
    rw [← Finset.sum_mul]
    congr 1
    simp only [frameDeriv_mul_of_contMDiff hΦ (contMDiff_torusTwist i _), Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_frameDeriv_torusTwist, mul_zero, zero_add, torusTwistDeriv,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [e1, e2, integral_finsetSum _ fun m _ => (key m).1,
    integral_finsetSum _ fun m _ => (key m).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => (key m).2.2

end Torus

/-- **Descent of weak derivatives.**  Let `F₁`, `F₂` be square integrable functions on the
three-torus such that `F₂` is a weak derivative of `F₁` along the `i`-th lifted field of the
twisted frame: the integral of `Φ * F₂` is minus the integral of `(ẽ i Φ) * F₁` for every
smooth `Φ`.  Then on the half-turn manifold the average of `F₂` over the fibres is a weak
derivative of the average of `F₁` along the `i`-th field of the twisted frame. -/
theorem isWeakFrameDeriv_fiberAvg
    {hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ} (i : Fin 3)
    {F₁ F₂ : FlatTorus 3 → ℝ} (h₁ : MemLp F₁ 2 (FlatTorus.haar 3))
    (h₂ : MemLp F₂ 2 (FlatTorus.haar 3))
    (h : ∀ Φ : FlatTorus 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Φ →
      ∫ q, Φ q * F₂ q ∂FlatTorus.haar 3 = -∫ q, torusTwistDeriv i Φ q * F₁ q ∂FlatTorus.haar 3) :
    IsWeakFrameDeriv hframe i (fiberAvg F₁) (fiberAvg F₂) := by
  intro φ hφ _
  have hΦ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (φ ∘ mk) := contMDiff_comp_mk hφ
  have i2 : Integrable (fun q => φ (mk q) • F₂ q) (FlatTorus.haar 3) :=
    (h₂.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hΦ.continuous
      (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun q => frameDeriv frame i φ (mk q) • F₁ q) (FlatTorus.haar 3) := by
    simp only [frameDeriv_frame_mk]
    exact (h₁.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      (continuous_torusTwistDeriv i hΦ) (HasCompactSupport.of_compactSpace _)
  have e1 : (fun Q => (frameDeriv frame i φ Q + frameDivergence hframe i Q * φ Q) •
      fiberAvg F₁ Q) = fiberAvg fun q => frameDeriv frame i φ (mk q) • F₁ q := by
    rw [fiberAvg_comp_mk_smul]
    funext Q
    rw [frameDivergence_frame, zero_mul, add_zero]
  rw [e1, ← fiberAvg_comp_mk_smul]
  refine ⟨integrable_fiberAvg i2, integrable_fiberAvg i1, ?_⟩
  rw [integral_fiberAvg i2, integral_fiberAvg i1, ← smul_neg]
  congr 1
  have h3 := h (φ ∘ mk) hΦ
  simp only [frameDeriv_frame_mk, smul_eq_mul]
  exact h3

/-- The exterior derivative in the twisted frame, pointwise.  Let `R` be the rotation by the
angle `2 π t` about the first axis, let `a` be the components of a one-form in the coordinate
frame and `da m l` the derivative of `a l` along the `m`-th coordinate field, and suppose that
the exterior derivative `da (i + 1) (i + 2) - da (i + 2) (i + 1)` is minus the two-form with
the components `∑ j, R j i * c j`.  Then in the twisted frame, where the one-form has the
components `∑ l, R j l * a l` with derivatives given by the product rule, the exterior
derivative, which involves the structure constants of the frame, is minus the two-form with
components `c`. -/
theorem twist_exteriorDerivative_identity (t : ℝ) (a c : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (h : ∀ i : Fin 3, da (i + 1) (i + 2) - da (i + 2) (i + 1) + ∑ j, twistMatrix t j i * c j = 0)
    (i : Fin 3) :
    (∑ m, twistMatrix t (i + 1) m * ∑ l, (twistMatrix t (i + 2) l * da m l +
        (if m = 0 then 2 * Real.pi * ∑ k, twistDeriv (i + 2) k * twistMatrix t k l else 0) *
          a l)) -
      (∑ m, twistMatrix t (i + 2) m * ∑ l, (twistMatrix t (i + 1) l * da m l +
        (if m = 0 then 2 * Real.pi * ∑ k, twistDeriv (i + 1) k * twistMatrix t k l else 0) *
          a l)) -
      ∑ m, structureConst (i + 1) (i + 2) m * ∑ l, twistMatrix t m l * a l + c i = 0 := by
  have hCS := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.sum_univ_three, twistMatrix, twistDeriv, structureConst] at h0 h1 h2 ⊢
  fin_cases i
  · simp at h0 h1 h2 ⊢
    linear_combination (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) * h0
      - c 0 * hCS
  · simp at h0 h1 h2 ⊢
    linear_combination Real.sin (2 * Real.pi * t) * h2 + Real.cos (2 * Real.pi * t) * h1
      - c 1 * hCS
  · simp at h0 h1 h2 ⊢
    linear_combination Real.cos (2 * Real.pi * t) * h2 - Real.sin (2 * Real.pi * t) * h1
      - c 2 * hCS

/-- The exterior derivative in the lifted twisted frame of the torus, pointwise: the identity
`Manifold.HalfTurn.twist_exteriorDerivative_identity` at a point of the torus, with the
derivatives of the coefficients of the rotation along the coordinate fields. -/
theorem torusTwist_exteriorDerivative_identity (q : FlatTorus 3) (a c : Fin 3 → ℝ)
    (da : Fin 3 → Fin 3 → ℝ)
    (h : ∀ i : Fin 3, da (i + 1) (i + 2) - da (i + 2) (i + 1) + ∑ j, torusTwist q j i * c j = 0)
    (i : Fin 3) :
    (∑ m, torusTwist q (i + 1) m * ∑ l, (torusTwist q (i + 2) l * da m l +
        frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' (i + 2) l) q * a l)) -
      (∑ m, torusTwist q (i + 2) m * ∑ l, (torusTwist q (i + 1) l * da m l +
        frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' (i + 1) l) q * a l)) -
      ∑ m, structureConst (i + 1) (i + 2) m * ∑ l, torusTwist q m l * a l + c i = 0 := by
  simp only [frameDeriv_torusTwist]
  exact twist_exteriorDerivative_identity (FlatTorus.lift q 0) a c da h i

/-- **Descent of one-forms of class `L²_1` from the torus to the half-turn manifold.**  Let `c`
be the components in the twisted frame of a two-form on the half-turn manifold, and let `ã` be
a one-form of class `L²_1` on the three-torus, with its weak derivatives along the coordinate
fields, whose exterior derivative is almost everywhere minus the pull-back of the two-form.
Then there is a one-form of class `L²_1` on the half-turn manifold, with its weak derivatives
along the twisted frame, whose exterior derivative in that frame is almost everywhere minus the
two-form: the components of `ã` in the lifted twisted frame are averaged over the fibres of the
projection. -/
theorem exists_frameSobolevJets_of_torus
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (FlatTorus.torusFrame (d := 3)) univ}
    {hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ}
    (c : HalfTurn → Fin 3 → ℝ) (ã : ↥(frameSobolevJets (Fin 3 → ℝ) he))
    (hã : ∀ᵐ q ∂FlatTorus.haar 3, ∀ i : Fin 3,
      (ã.1 q).2 (i + 1) (i + 2) - (ã.1 q).2 (i + 2) (i + 1) + torusComponents c q i = 0) :
    ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) hframe), ∀ᵐ Q ∂frameVolume frame, ∀ i : Fin 3,
      (a.1 Q).2 (i + 1) (i + 2) - (a.1 Q).2 (i + 2) (i + 1)
        - ∑ m, structureConst (i + 1) (i + 2) m * (a.1 Q).1 m + c Q i = 0 := by
  classical
  have hmem : MemLp (fun q => ã.1 q) 2 (FlatTorus.haar 3) := by
    rw [← FlatTorus.frameVolume_torusFrame_eq_haar]
    exact Lp.memLp ã.1
  have h1 : ∀ l, MemLp (fun q => (ã.1 q).1 l) 2 (FlatTorus.haar 3) :=
    fun l => (memLp_pi_iff.mp hmem.fst) l
  have h2 : ∀ m l, MemLp (fun q => (ã.1 q).2 m l) 2 (FlatTorus.haar 3) :=
    fun m l => (memLp_pi_iff.mp ((memLp_pi_iff.mp hmem.snd) m)) l
  have hloc : ∀ l, LocallyIntegrable (fun q => (ã.1 q).1 l)
      (frameVolume (FlatTorus.torusFrame (d := 3))) := by
    intro l
    have h := (h1 l).locallyIntegrable one_le_two
    rwa [← FlatTorus.frameVolume_torusFrame_eq_haar] at h
  have hda : ∀ m l, IsWeakFrameDeriv he m (fun q => (ã.1 q).1 l) (fun q => (ã.1 q).2 m l) :=
    fun m l => (ã.2 m).clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l)
  -- the components in the lifted twisted frame, and their derivatives
  set K₁ : Fin 3 → FlatTorus 3 → ℝ := fun j q => ∑ l, torusTwist q j l * (ã.1 q).1 l with hK₁
  set K₂ : Fin 3 → Fin 3 → FlatTorus 3 → ℝ := fun i j q =>
    ∑ m, torusTwist q i m * ∑ l, (torusTwist q j l * (ã.1 q).2 m l +
      frameDeriv FlatTorus.torusFrame m (fun q' => torusTwist q' j l) q * (ã.1 q).1 l) with hK₂
  have hbd : ∀ {ρ : FlatTorus 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ → ∀ {f : FlatTorus 3 → ℝ},
      MemLp f 2 (FlatTorus.haar 3) → MemLp (fun q => ρ q * f q) 2 (FlatTorus.haar 3) := by
    intro ρ hρ f hf
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuous.continuousOn
    refine hf.of_le_mul (c := C) (hρ.continuous.aestronglyMeasurable.mul hf.1)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x (mem_univ x)) (norm_nonneg _)
  have hE : ∀ m, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun q => (⟨q, FlatTorus.torusFrame m q⟩ : TangentBundle (𝓡 3) (FlatTorus 3)) :=
    fun m => contMDiff_totalSpace_of_isLocalFrameOn he m
  have hK₁m : ∀ j, MemLp (K₁ j) 2 (FlatTorus.haar 3) := fun j =>
    memLp_finsetSum _ fun l _ => hbd (contMDiff_torusTwist j l) (h1 l)
  have hK₂m : ∀ i j, MemLp (K₂ i j) 2 (FlatTorus.haar 3) := fun i j =>
    memLp_finsetSum _ fun m _ => hbd (contMDiff_torusTwist i m)
      (memLp_finsetSum _ fun l _ => (hbd (contMDiff_torusTwist j l) (h2 m l)).add
        (hbd (contMDiff_frameDeriv (hE m) (contMDiff_torusTwist j l)) (h1 l)))
  -- the jet on the half-turn manifold
  have hJ : MemLp (fun Q => ((fun j => fiberAvg (K₁ j) Q, fun i j => fiberAvg (K₂ i j) Q) :
      (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))) 2 (frameVolume frame) :=
    memLp_prod_iff.mpr ⟨memLp_pi_iff.mpr fun j => memLp_fiberAvg (hK₁m j),
      memLp_pi_iff.mpr fun i => memLp_pi_iff.mpr fun j => memLp_fiberAvg (hK₂m i j)⟩
  have hae := hJ.coeFn_toLp
  have hmemJ : hJ.toLp _ ∈ frameSobolevJets (Fin 3 → ℝ) hframe := by
    intro i
    have e1 : (fun Q => (hJ.toLp _ Q).1) =ᵐ[frameVolume frame]
        fun Q j => fiberAvg (K₁ j) Q := by
      filter_upwards [hae] with Q hQ
      rw [hQ]
    have e2 : (fun Q => (hJ.toLp _ Q).2 i) =ᵐ[frameVolume frame]
        fun Q j => fiberAvg (K₂ i j) Q := by
      filter_upwards [hae] with Q hQ
      rw [hQ]
    exact (isWeakFrameDeriv_pi fun j => isWeakFrameDeriv_fiberAvg i (hK₁m j) (hK₂m i j)
      fun Φ hΦ => integral_mul_sum_torusTwist_mul hloc hda i j hΦ).congr e1.symm e2.symm
  refine ⟨⟨hJ.toLp _, hmemJ⟩, ?_⟩
  have hτ : ∀ᵐ q ∂FlatTorus.haar 3, ∀ i : Fin 3,
      (ã.1 (FlatTorus.halfTurn q)).2 (i + 1) (i + 2)
        - (ã.1 (FlatTorus.halfTurn q)).2 (i + 2) (i + 1)
        + torusComponents c (FlatTorus.halfTurn q) i = 0 :=
    measurePreserving_halfTurn.quasiMeasurePreserving.ae hã
  have key : ∀ᵐ q ∂FlatTorus.haar 3, ∀ i : Fin 3,
      fiberAvg (K₂ (i + 1) (i + 2)) (mk q) - fiberAvg (K₂ (i + 2) (i + 1)) (mk q)
        - ∑ m, structureConst (i + 1) (i + 2) m * fiberAvg (K₁ m) (mk q) + c (mk q) i = 0 := by
    filter_upwards [hã, hτ] with q hq hq' i
    have X := torusTwist_exteriorDerivative_identity q (fun l => (ã.1 q).1 l) (c (mk q))
      (fun m l => (ã.1 q).2 m l) hq i
    have X' := torusTwist_exteriorDerivative_identity (FlatTorus.halfTurn q)
      (fun l => (ã.1 (FlatTorus.halfTurn q)).1 l) (c (mk q))
      (fun m l => (ã.1 (FlatTorus.halfTurn q)).2 m l) (by
        intro i'
        have := hq' i'
        rwa [torusComponents, mk_halfTurn] at this) i
    simp only [fiberAvg_mk, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add,
      mul_left_comm (structureConst _ _ _) (1 / 2 : ℝ)]
    simp only [hK₁, hK₂]
    linear_combination (1 / 2 : ℝ) * X + (1 / 2 : ℝ) * X'
  filter_upwards [hae, (ae_comp_mk_iff (fun Q => ∀ i : Fin 3,
    fiberAvg (K₂ (i + 1) (i + 2)) Q - fiberAvg (K₂ (i + 2) (i + 1)) Q
      - ∑ m, structureConst (i + 1) (i + 2) m * fiberAvg (K₁ m) Q + c Q i = 0)).1 key]
    with Q hQ hkey i
  rw [show ((⟨hJ.toLp _, hmemJ⟩ : ↥(frameSobolevJets (Fin 3 → ℝ) hframe)).1 Q) = _ from hQ]
  exact hkey i

omit [NormedSpace ℝ V] in
/-- Integrability over the three-torus is invariant under the half turn. -/
theorem integrable_comp_halfTurn {g : FlatTorus 3 → V} (hg : Integrable g (FlatTorus.haar 3)) :
    Integrable (fun q => g (FlatTorus.halfTurn q)) (FlatTorus.haar 3) :=
  (measurePreserving_halfTurn.integrable_comp_emb measurableEmbedding_halfTurn).2 hg

/-- The composite of a smooth function on the three-torus with the half turn is smooth. -/
theorem contMDiff_comp_halfTurn {F : FlatTorus 3 → V} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (F ∘ FlatTorus.halfTurn) := by
  rw [FlatTorus.contMDiff_iff_contDiff_comp_proj]
  have hF' : ContDiff ℝ ∞ (F ∘ FlatTorus.proj) :=
    (FlatTorus.contMDiff_iff_contDiff_comp_proj F).1 hF
  have h : (F ∘ FlatTorus.halfTurn) ∘ FlatTorus.proj = fun z =>
      (F ∘ FlatTorus.proj) (rot.toContinuousLinearEquiv z + EuclideanSpace.single 0 (1 / 2 : ℝ))
      := by
    funext z
    simp only [Function.comp_apply, ← proj_screw]
    rfl
  rw [h]
  exact hF'.comp ((rot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3)).contDiff.add contDiff_const)

/-- The derivative along a lifted field of the twisted frame of the composite with the
projection of the average over the fibres of a smooth function `w` on the torus: the mean of
the derivatives of `w` and of its composite with the half turn. -/
theorem torusTwistDeriv_fiberAvg_comp_mk {w : FlatTorus 3 → V}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ w) (i : Fin 3) (q : FlatTorus 3) :
    torusTwistDeriv i (fiberAvg w ∘ mk) q =
      (1 / 2 : ℝ) • (torusTwistDeriv i w q + torusTwistDeriv i w (FlatTorus.halfTurn q)) := by
  have hw' := contMDiff_comp_halfTurn hw
  have h0 : fiberAvg w ∘ mk = fun q => (1 / 2 : ℝ) • (w q + (w ∘ FlatTorus.halfTurn) q) := by
    funext q
    exact fiberAvg_mk w q
  have hd : ∀ m, frameDeriv FlatTorus.torusFrame m (fiberAvg w ∘ mk) q =
      (1 / 2 : ℝ) • (frameDeriv FlatTorus.torusFrame m w q
        + frameDeriv FlatTorus.torusFrame m (w ∘ FlatTorus.halfTurn) q) := by
    intro m
    rw [h0]
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) w q := (hw q).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) (w ∘ FlatTorus.halfTurn) q :=
      (hw' q).mdifferentiableAt (by simp)
    have h3 := ((h1.hasMFDerivAt.add h2.hasMFDerivAt).const_smul (1 / 2 : ℝ)).mfderiv
    exact congrArg (fun L : TangentSpace (𝓡 3) q →L[ℝ] V => L (FlatTorus.torusFrame m q)) h3
  rw [← torusTwistDeriv_comp_halfTurn]
  simp only [torusTwistDeriv, hd, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

end HalfTurn

end Manifold
