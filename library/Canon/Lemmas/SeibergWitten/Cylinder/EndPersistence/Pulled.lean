/-
Persistence of zeros for varying frames on a manifold with cylindrical ends.
-/
import Canon.Lemmas.Analysis.LongNeck.PersistentTransport
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.PulledFamily
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence

/-!
# Persistence under a change of the frame

Let frames `e' n`, bounded against `e` in both directions by one constant, tend uniformly to
`e`, and let the parts of order zero of the linearised operators tend uniformly to that of an
invertible operator in `e`.  Equations with these linear parts, quadratic parts of bounded norm
and right-hand sides tending to zero, each in the jets of its frame, have eventually exactly one
small zero, and the derivative there is bijective.  The embedding of `L²_1` in `Lᵖ` passes to
the frames `e' n`, so quadratic parts given by bounded fields qualify; and along a path the
windows of the limits are windows of the operators carried to `e`.

## Main results

* `SeibergWitten.Cylinder.norm_le_of_fst_ae_eq`: a jet read in a second frame.
* `SeibergWitten.Cylinder.exists_pulledZero_persists`: the zero.
* `SeibergWitten.Cylinder.eLpNorm_le_of_frames`: the embedding in a second frame.
* `SeibergWitten.Cylinder.exists_pulledEndZero_persists`: the zero, for residual functions and
  bounded fields of bilinear maps.
* `SeibergWitten.Cylinder.eventually_forall_hasWindow_pulled`: the windows persist.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Quaternion Manifold MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A jet in a second frame with the same values has norm bounded by that of the jet, with the
constant of the change of frame. -/
theorem norm_le_of_fst_ae_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x i k, |frameMatrix he e' x i k| ≤ R) (hρ : ∀ x, frameRatio he e' x ≤ R)
    {J : ↥(frameSobolevJets V he)} {J' : ↥(frameSobolevJets V he')}
    (h : (fun x => (J'.1 x).1) =ᵐ[frameVolume e'] fun x => (J.1 x).1) :
    ‖J'‖ ≤ √R * (1 + 3 * R) * ‖J‖ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨T, hT, hTn⟩ := exists_jetChange (V := V) he he' hR hA hρ
  have hJ : J' = T J := sub_eq_zero.1 <| frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ (by
    filter_upwards [Lp.coeFn_sub J'.1 (T J).1, hT J, h] with x h1 h2 h3
    rw [show (J' - T J).1 x = _ from h1, Pi.sub_apply, Prod.fst_sub, h3, h2]
    simp [jetMatrix_apply])
  exact hJ ▸ hTn J

/-- **A non-degenerate zero persists under a change of the frame**: for frames tending uniformly
to `e` and parts of order zero tending uniformly to that of an invertible operator, equations
with bounded quadratic parts and small right-hand sides have eventually exactly one small zero,
at which the derivative is bijective. -/
theorem exists_pulledZero_persists {α : Type*} {l : Filter α}
    {e' : α → Fin 3 → (x : M) → TangentSpace I x} {u' : α → (x : M) → TangentSpace I x}
    (he' : ∀ n, IsLocalFrameOn I E ∞ (e' n) univ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ n x i k, |frameMatrix he (e' n) x i k| ≤ R)
    (hρ : ∀ n x, frameRatio he (e' n) x ≤ R)
    (hA' : ∀ n x i k, |frameMatrix (he' n) e x i k| ≤ R)
    (hρ' : ∀ n x, frameRatio (he' n) e x ≤ R) {c : α → M → C₇} {c₀ : M → C₇}
    (hc : ∀ n, MemLp (linearizationField (he' n) (u' n) (c n)) ∞ (frameVolume (e' n)))
    (hc₀ : MemLp (linearizationField he u c₀) ∞ (frameVolume e))
    (hframe : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e, ∀ i k,
      |frameMatrix he (e' n) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε)
    (hclose : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e,
      ‖linearizationField (he' n) (u' n) (c n) x - linearizationField he u c₀ x‖ ≤ ε)
    (hbij : Function.Bijective (boundedLinearization he u c₀ hc₀))
    {a : ∀ n, Lp TripleSpace 2 (frameVolume (e' n))} (ha : Tendsto (fun n => ‖a n‖) l (𝓝 0))
    {B : ∀ n, ↥(frameSobolevJets V₈ (he' n)) →L[ℝ] ↥(frameSobolevJets V₈ (he' n)) →L[ℝ]
      Lp TripleSpace 2 (frameVolume (e' n))} {b : ℝ} (hB : ∀ᶠ n in l, ‖B n‖ ≤ b) :
    ∃ r > 0, ∀ r' > 0, r' ≤ r → ∀ᶠ n in l, ∃ y, ‖y‖ ≤ r' ∧
      a n + boundedLinearization (he' n) (u' n) (c n) (hc n) y + B n y y = 0 ∧
      Function.Bijective
        (boundedLinearization (he' n) (u' n) (c n) (hc n) + B n y + (B n).flip y :
          ↥(frameSobolevJets V₈ (he' n)) →L[ℝ] Lp TripleSpace 2 (frameVolume (e' n))) ∧
      ∀ z, ‖z‖ ≤ r →
        a n + boundedLinearization (he' n) (u' n) (c n) (hc n) z + B n z z = 0 → z = y := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  choose Φ S P hΦ hS hSb hP hPf _ using fun n =>
    exists_pulledOperator (he := he) (he' n) (hc n) hR (hA n) (hρ n) (hA' n) (hρ' n)
  let S' : ∀ n, Lp TripleSpace 2 (frameVolume (e' n)) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
    fun n => ContinuousLinearEquiv.ofBijective (S n) (LinearMap.ker_eq_bot.2 (hSb n).1)
      (LinearMap.range_eq_top.2 (hSb n).2)
  have hS' : ∀ n f, S' n f = S n f := fun n f => rfl
  -- the changes of frame are bounded by one constant in both directions
  have hfst : ∀ n J, (fun x => ((Φ n J).1 x).1) =ᵐ[frameVolume (e' n)] fun x => (J.1 x).1 :=
    fun n J => by
      filter_upwards [hΦ n J] with x hx
      rw [hx]
      simp [jetMatrix_apply]
  have hΦn : ∀ n J, ‖Φ n J‖ ≤ √R * (1 + 3 * R) * ‖J‖ := fun n J =>
    norm_le_of_fst_ae_eq he (he' n) hR (hA n) (hρ n) (hfst n J)
  have hΦn' : ∀ n J, ‖(Φ n).symm J‖ ≤ √R * (1 + 3 * R) * ‖J‖ := fun n J => by
    refine norm_le_of_fst_ae_eq (he' n) he hR (hA' n) (hρ' n) ?_
    have h := (frameVolume_absolutelyContinuous_of_frames (he' n) he).ae_eq
      (hfst n ((Φ n).symm J))
    rw [(Φ n).apply_symm_apply] at h
    exact h.symm
  have hSn : ∀ n f, ‖S' n f‖ ≤ √R * (1 + 3 * R) * ‖f‖ := fun n f => by
    obtain ⟨T, hT, hTn⟩ := exists_lpChange (he' n) he (hρ' n) TripleSpace
    rw [hS', Lp.ext ((hS n f).trans (hT f).symm)]
    exact (hTn f).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)) (norm_nonneg _))
  have hlim : Tendsto (fun n => (S' n : Lp TripleSpace 2 (frameVolume (e' n)) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)).comp
      ((boundedLinearization (he' n) (u' n) (c n) (hc n)).comp
        (Φ n : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ (he' n))))) l
      (𝓝 (boundedLinearization he u c₀ hc₀)) :=
    tendsto_of_pulledField (A := fun n => frameMatrix he (e' n))
      (F := fun n => linearizationField (he' n) (u' n) (c n))
      (fun n J => (by
        rw [show ((S' n : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e)).comp
          ((boundedLinearization (he' n) (u' n) (c n) (hc n)).comp (Φ n : _ →L[ℝ] _))) J = P n J
            from ((hP n J).trans rfl).symm]
        exact hPf n J)) hc₀ hframe hclose
  exact LongNeck.eventually_exists_unique_nondegenerate_zero_of_equiv Φ S'
    (Eventually.of_forall hΦn) (Eventually.of_forall hΦn') (Eventually.of_forall hSn) ha hlim hbij
    hB

/-- **The embedding in `Lᵖ` in a second frame**: from that in the first, for frames bounded
against each other. -/
theorem eLpNorm_le_of_frames {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : 0 ≤ R)
    (hρ : ∀ x, frameRatio he e' x ≤ R) (hA' : ∀ x i k, |frameMatrix he' e x i k| ≤ R)
    (hρ' : ∀ x, frameRatio he' e x ≤ R) {p : ℝ≥0∞} (hp : p ≠ ⊤) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) p (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (J : ↥(frameSobolevJets V₈ he')) :
    eLpNorm (fun x => (J.1 x).1) p (frameVolume e') ≤
      ((R.toNNReal ^ (1 / p.toReal) * S * (√R * (1 + 3 * R)).toNNReal : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal ‖J‖ := by
  obtain ⟨T, hT, hTn⟩ := exists_jetChange (V := V₈) he' he hR hA' hρ'
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hfst : (fun x => (J.1 x).1) =ᵐ[frameVolume e'] fun x => ((T J).1 x).1 := by
    filter_upwards [hac (hT J)] with x hx
    rw [show (T J).1 x = _ from hx]
    simp [jetMatrix_apply]
  rw [eLpNorm_congr_ae hfst]
  refine ((eLpNorm_mono_measure _ (frameVolume_le_smul_of_frameRatio_le he he' hρ)).trans
    (le_of_eq (by rw [eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]))).trans ?_
  refine (mul_le_mul' le_rfl ((hsob (T J)).trans (mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (hTn J))))).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ √R * (1 + 3 * R)),
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  simp only [ENNReal.ofReal, one_div, ENNReal.toReal_inv]
  ring

/-- **The zero persists, in terms of the fields**: right-hand sides given by functions tending to
zero in square mean and quadratic parts given by bounded fields. -/
theorem exists_pulledEndZero_persists {α : Type*} {l : Filter α}
    {e' : α → Fin 3 → (x : M) → TangentSpace I x} {u' : α → (x : M) → TangentSpace I x}
    (he' : ∀ n, IsLocalFrameOn I E ∞ (e' n) univ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ n x i k, |frameMatrix he (e' n) x i k| ≤ R)
    (hρ : ∀ n x, frameRatio he (e' n) x ≤ R)
    (hA' : ∀ n x i k, |frameMatrix (he' n) e x i k| ≤ R)
    (hρ' : ∀ n x, frameRatio (he' n) e x ≤ R) {c : α → M → C₇} {c₀ : M → C₇}
    (hc : ∀ n, MemLp (linearizationField (he' n) (u' n) (c n)) ∞ (frameVolume (e' n)))
    (hc₀ : MemLp (linearizationField he u c₀) ∞ (frameVolume e))
    (hframe : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e, ∀ i k,
      |frameMatrix he (e' n) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε)
    (hclose : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e,
      ‖linearizationField (he' n) (u' n) (c n) x - linearizationField he u c₀ x‖ ≤ ε)
    (hbij : Function.Bijective (boundedLinearization he u c₀ hc₀))
    {f : α → M → TripleSpace} (hf : ∀ n, MemLp (f n) 2 (frameVolume (e' n)))
    (hlim : Tendsto (fun n => eLpNorm (f n) 2 (frameVolume (e' n))) l (𝓝 0)) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {q : α → M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hq : ∀ n, AEStronglyMeasurable (q n) (frameVolume (e' n))) {b : ℝ≥0}
    (hb : ∀ n x v w, ‖q n x v w‖ ≤ b * ‖v‖ * ‖w‖) :
    ∃ (B : ∀ n, ↥(frameSobolevJets V₈ (he' n)) →L[ℝ] ↥(frameSobolevJets V₈ (he' n)) →L[ℝ]
        Lp TripleSpace 2 (frameVolume (e' n))) (r : ℝ),
      (∀ n J K, B n J K =ᵐ[frameVolume (e' n)] fun x => q n x (J.1 x).1 (K.1 x).1) ∧ 0 < r ∧
      ∀ r' > 0, r' ≤ r → ∀ᶠ n in l, ∃ y, ‖y‖ ≤ r' ∧
        (hf n).toLp + boundedLinearization (he' n) (u' n) (c n) (hc n) y + B n y y = 0 ∧
        Function.Bijective
          (boundedLinearization (he' n) (u' n) (c n) (hc n) + B n y + (B n).flip y :
            ↥(frameSobolevJets V₈ (he' n)) →L[ℝ] Lp TripleSpace 2 (frameVolume (e' n))) ∧
        ∀ z, ‖z‖ ≤ r →
          (hf n).toLp + boundedLinearization (he' n) (u' n) (c n) (hc n) z + B n z z = 0 →
            z = y := by
  have hsob' := fun n =>
    eLpNorm_le_of_frames (he := he) (he' n) hR (hρ n) (hA' n) (hρ' n) (by norm_num) hsob
  choose B hB using fun n => exists_endBilin (hq n) (hb n) (hsob' n)
  have ha : Tendsto (fun n => ‖(hf n).toLp‖) l (𝓝 0) := by
    simp only [Lp.norm_toLp]
    exact (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp hlim
  obtain ⟨r, hr, hzero⟩ := exists_pulledZero_persists he' hR hA hρ hA' hρ' hc hc₀ hframe hclose
    hbij ha (Eventually.of_forall fun n => norm_endBilin_le (hsob' n) (hb n) (hB n))
  exact ⟨B, r, hB, hr, hzero⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- An operator carried to `e` is as close to that of `c₀` as the frame and the part of order
zero. -/
theorem norm_sub_boundedLinearization_le {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    {F : M → V₈ →L[ℝ] TripleSpace}
    {P : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hP : ∀ J, P J =ᵐ[frameVolume e]
      fun x => principalCLM (jetMatrix (A x) (J.1 x)) + F x (J.1 x).1)
    {c₀ : M → C₇} (hc₀ : MemLp (linearizationField he u c₀) ∞ (frameVolume e)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ᵐ x ∂frameVolume e, ∀ i k,
      |A x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ δ)
    (hF : ∀ᵐ x ∂frameVolume e, ‖F x - linearizationField he u c₀ x‖ ≤ δ) :
    ‖P - boundedLinearization he u c₀ hc₀‖ ≤
      (3 * ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ + 1) * δ := by
  refine norm_sub_le_of_coeFn_field
    (F := fun x v => principalCLM (jetMatrix (A x) v) + F x v.1) hP
    (G := fun x v => principalCLM v + linearizationField he u c₀ x v.1)
    (fun J => coeFn_boundedLinearization_eq hc₀ J) (by positivity) ?_
  filter_upwards [hA, hF] with x hx hx' v
  rw [add_sub_add_comm, ← map_sub, ← sub_apply]
  calc _ ≤ ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ * (3 * δ * ‖v‖) + δ * ‖v‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            (norm_jetMatrix_sub_apply_le hδ hx v) (ContinuousLinearMap.opNorm_nonneg _)))
          ((ContinuousLinearMap.le_of_opNorm_le _ hx' _).trans
            (mul_le_mul_of_nonneg_left (norm_fst_le v) hδ)))
    _ = _ := by ring

/-- **The windows persist for the carried operators**, with the same spaces, when frames and
parts of order zero converge uniformly along the path. -/
theorem eventually_forall_hasWindow_pulled {τ : M → ℝ} {s : ℝ} (h : IsCylindricalEnd he u τ)
    (hs : s ≠ 0) {σ : Type*} [TopologicalSpace σ] {p : Set σ} (hp : IsCompact p) {c : σ → M → C₇}
    (hc : ∀ t, MemLp (linearizationField he u (c t)) ∞ (frameVolume e))
    (hlim : ∀ t ∈ p, Tendsto (c t) (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcont : ∀ t ∈ p, ∀ ε > 0, ∀ᶠ t' in 𝓝[p] t, ∀ᵐ x ∂frameVolume e, ‖c t' x - c t x‖ ≤ ε)
    {α : Type*} {l : Filter α} {A : α → σ → M → Matrix (Fin 3) (Fin 3) ℝ}
    {F : α → σ → M → V₈ →L[ℝ] TripleSpace}
    {P : α → σ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hP : ∀ n t J, P n t J =ᵐ[frameVolume e]
      fun x => principalCLM (jetMatrix (A n t x) (J.1 x)) + F n t x (J.1 x).1)
    (hA : ∀ ε > 0, ∀ᶠ n in l, ∀ t ∈ p, ∀ᵐ x ∂frameVolume e, ∀ i k,
      |A n t x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε)
    (hF : ∀ ε > 0, ∀ᶠ n in l, ∀ t ∈ p, ∀ᵐ x ∂frameVolume e,
      ‖F n t x - linearizationField he u (c t) x‖ ≤ ε)
    {m r : σ → ℝ} {η η' D : ℝ} (hD : ∀ t ∈ p, |r t| + |m t| ≤ D) (hη : η' < η)
    {W : σ → Submodule ℝ ↥(frameSobolevJets V₈ he)}
    (hW : ∀ t ∈ p, SpectralFlow.HasWindow
      (tripleIncl he : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (boundedLinearization he u (c t) (hc t) : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (m t) (r t) η (W t)) :
    ∀ᶠ n in l, ∀ t ∈ p, SpectralFlow.HasWindow
      (tripleIncl he : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (P n t : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) (m t) (r t) η' (W t) := by
  refine eventually_forall_hasWindow_boundedLinearization h hs hp hc hlim hcont
    (fun ε hε => ?_) hD hη hW
  set K := 3 * ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ + 1
  have hK : 0 < K := by positivity
  filter_upwards [hA (ε / K) (div_pos hε hK), hF (ε / K) (div_pos hε hK)] with n h1 h2 t ht
  exact (norm_sub_boundedLinearization_le (hP n t) (hc t) (div_pos hε hK).le (h1 t ht)
    (h2 t ht)).trans_eq (mul_div_cancel₀ ε hK.ne')

end SeibergWitten.Cylinder
