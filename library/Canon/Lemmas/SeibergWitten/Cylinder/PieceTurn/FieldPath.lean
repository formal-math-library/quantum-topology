/-
The parity of a piece along paths of fields which are constant outside a compact set.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Persistence
import Canon.Lemmas.SeibergWitten.TurnDefect.Family

/-!
# The parity along paths of fields

When the field of a turn moves smoothly inside a compact set and turns one start throughout, the
operators at the start with the defect move continuously.  Against a configuration with injective
operator the parity of a piece persists, so it is one along the whole path.

## Main results

* `SeibergWitten.Cylinder.pieceParity_eq_of_fieldPath`: the parity is one along the path.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory Filter AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A continuous field of maps which is one bounded field outside a compact set is bounded. -/
private theorem memLp_of_eq_off_compact {X W : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup W]
    [SecondCountableTopologyEither X W] {F G : X → W} (hF : Continuous F) (hG : Continuous G)
    (hGm : MemLp G ∞ μ) {K : Set X} (hK : IsCompact K) (h : ∀ x ∉ K, F x = G x) :
    MemLp F ∞ μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.sub hG).continuousOn
  have hd : MemLp (fun x => F x - G x) ∞ μ := by
    refine memLp_top_of_bound (hF.sub hG).aestronglyMeasurable (max C 0) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_left _ _)
    · simp [h x hx]
  exact (memLp_congr_ae (ae_of_all _ fun x => (sub_add_cancel (F x) (G x)).symm)).2 (hd.add hGm)

/-- Families constant outside a compact set tend uniformly to their values. -/
private theorem eventually_forall_norm_sub_le {Y X W : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] [NormedAddCommGroup W] {F : Y → X → W}
    (hF : Continuous fun p : Y × X => F p.1 p.2) {K : Set X} (hK : IsCompact K) {y₀ : Y}
    (h : ∀ y, ∀ x ∉ K, F y x = F y₀ x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ x, ‖F y x - F y₀ x‖ ≤ ε := by
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ K, ‖F y x - F y₀ x‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun p : Y × X => ‖F p.1 p.2 - F y₀ p.2‖ :=
      (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
    exact (hc.tendsto (y₀, x)).eventually_lt_const (by simpa using hε)
  filter_upwards [hev] with y hy x
  by_cases hx : x ∈ K
  · exact (hy x hx).le
  · simp [h y x hx, hε.le]

/-- The members of a continuous family are continuous. -/
private theorem continuous_member {Y X W : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace W] (F : Y → X → W) (hF : Continuous fun p : Y × X => F p.1 p.2) (y : Y) :
    Continuous (F y) :=
  hF.comp (continuous_const.prodMk continuous_id)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {ρ f : M → C₇} {Q : ℝ → M → Fin 3 → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The defects of a smooth family of fields in one frame are continuous. -/
private theorem continuous_defectTerm_family
    (hQ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => Q p.1 p.2) :
    Continuous fun p : ℝ × M => defectTerm he (Q p.1) p.2 := by
  have hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he ((fun _ : ℝ => e) p.1) p.2 i j := fun i j =>
    (contMDiff_frameMatrix he he i j).comp contMDiff_snd
  exact continuous_const.clm_comp (continuous_const.clm_comp
    ((continuous_turnDefect_family he (fun _ => he) hA hQ).clm_comp continuous_const))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
/-- Fields which agree outside a closed set have one defect there. -/
private theorem defectTerm_eq_of_eq_off {q q' : M → Fin 3 → ℝ} {K : Set M} (hK : IsClosed K)
    (h : ∀ x ∉ K, q x = q' x) {x : M} (hx : x ∉ K) :
    (∀ i, frameDeriv e i q x = frameDeriv e i q' x) ∧ defectTerm he q x = defectTerm he q' x := by
  have hev : q =ᶠ[𝓝 x] q' := eventually_of_mem (hK.isOpen_compl.mem_nhds hx) h
  have hd : ∀ i, frameDeriv e i q x = frameDeriv e i q' x := fun i => by
    unfold frameDeriv
    rw [hev.mfderiv_eq]
    rfl
  refine ⟨hd, ?_⟩
  have ht : turnDefect he q x = turnDefect he q' x :=
    ContinuousLinearMap.ext fun v => by simp only [turnDefect_apply, hev.eq_of_nhds, hd]
  simp [defectTerm, ht]

/-- **The parity of a piece is one along a path of fields** which turn the start and are constant
outside a compact set, against a configuration with injective operator. -/
theorem pieceParity_eq_of_fieldPath (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hQ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => Q p.1 p.2)
    (hQ1 : ∀ t x, Q t x ⬝ᵥ Q t x = 1) {K : Set M} (hK : IsCompact K)
    (hQK : ∀ t, ∀ x ∉ K, Q t x = Q 0 x) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i (Q 0) x‖ ≤ B)
    (hD : MemLp (defectTerm he (Q 0)) ∞ (frameVolume e)) {R : ℝ}
    (hR : ∀ x, R < τ x → defectTerm he (Q 0) x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (ht : ∀ t, IsTurnedPiece he u (Q t) ρ)
    (hinj : Function.Injective (boundedLinearization he u f hf)) (a b : ℝ) :
    pieceParity he u (defectTerm he (Q a)) ρ f = pieceParity he u (defectTerm he (Q b)) ρ f := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hQs : ∀ t, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (Q t) := fun t =>
    hQ.comp (contMDiff_const.prodMk contMDiff_id)
  have hoff := fun t x (hx : x ∉ K) =>
    defectTerm_eq_of_eq_off (he := he) (e := e) hK.isClosed (hQK t) hx
  have hc := continuous_defectTerm_family (he := he) hQ
  have hct : ∀ t, Continuous (defectTerm he (Q t)) := fun t =>
    continuous_member (fun t => defectTerm he (Q t)) hc t
  have hDt : ∀ t, MemLp (defectTerm he (Q t)) ∞ (frameVolume e) := fun t =>
    memLp_of_eq_off_compact (hct t) (hct 0) hD hK fun x hx => (hoff t x hx).2
  obtain ⟨R₁, hR₁⟩ := (hK.image h.contMDiff.continuous).bddAbove
  have hRt : ∀ t x, max R R₁ < τ x → defectTerm he (Q t) x = 0 := fun t x hx => by
    have hxK : x ∉ K := fun hmem =>
      not_lt.2 ((hR₁ (mem_image_of_mem _ hmem)).trans (le_max_right _ _)) hx
    rw [(hoff t x hxK).2]
    exact hR x ((le_max_left _ _).trans_lt hx)
  have hbound : ∀ t, ∃ B', ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B' ∧
      ‖frameDeriv e i (Q t) x‖ ≤ B' := fun t => by
    have hc' : ∀ i, Continuous (frameDeriv e i (Q t)) := fun i =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hQs t)).continuous
    choose C hC using fun i => hK.exists_bound_of_continuousOn (hc' i).continuousOn
    refine ⟨max B (max (C 0) (max (C 1) (C 2))),
      fun i x => ⟨(hdn i x).trans (le_max_left _ _), ?_⟩⟩
    by_cases hx : x ∈ K
    · refine (hC i x hx).trans (le_trans ?_ (le_max_right _ _))
      fin_cases i <;> simp
    · rw [(hoff t x hx).1 i]
      exact (hdq i x).trans (le_max_left _ _)
  choose B' hB' using hbound
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun t : ℝ => pieceParity he u (defectTerm he (Q t)) ρ f)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_) a b
  refine eventually_pieceParity_eq_of_equiv h hu (hQs t₀) (hQ1 t₀) (fun i x => (hB' t₀ i x).1)
    (fun i x => (hB' t₀ i x).2) (hDt t₀) (hRt t₀) hσ hρ hf hρl hfl (ht t₀) hinj
    (he' := fun _ : ℝ => he) (u' := fun _ => u) (q' := Q) (ρ' := fun _ => ρ) (f' := fun _ => f)
    (fun _ => h) (fun _ => hu) hQs hQ1 (fun t i x => (hB' t i x).1) (fun t i x => (hB' t i x).2)
    hDt hRt (fun _ => hρ) (fun _ => hf) (fun _ => hρl) (fun _ => hfl) ht
    (fun _ => ContinuousLinearEquiv.refl ℝ _) (fun _ => ContinuousLinearEquiv.refl ℝ _)
    (fun _ F => Filter.EventuallyEq.rfl) (fun _ J => rfl) fun θ hθ => ?_
  set N := ‖tripleIncl he‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  filter_upwards [eventually_forall_norm_sub_le (F := fun t => defectTerm he (Q t)) hc hK
    (y₀ := t₀) (fun t x hx => (hoff t x hx).2.trans (hoff t₀ x hx).2.symm)
    (div_pos hθ hNpos)] with t hdist
  refine ⟨fun F => ⟨?_, ?_⟩, fun J => ⟨?_, ?_⟩⟩
  · simp only [ContinuousLinearEquiv.refl_apply]
    nlinarith [norm_nonneg F]
  · simp only [ContinuousLinearEquiv.refl_apply]
    nlinarith [norm_nonneg F]
  · simp only [ContinuousLinearEquiv.refl_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, add_sub_add_left_eq_sub, ← _root_.sub_apply]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_fieldMulL_sub_le (hDt t) (hDt t₀)
      (div_nonneg hθ.le hNpos.le) (ae_of_all _ hdist)) _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((tripleIncl he).le_opNorm J) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hθ.le
  · simp only [ContinuousLinearEquiv.refl_apply, sub_self, norm_zero]
    positivity

end SeibergWitten.Cylinder

end
