/-
The sign of a zero does not depend on the adapted representative.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationFlow
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.AdaptedConjugation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSign

/-!
# The sign of a zero from any adapted representative

A conjugation between two adapted monopoles carries the segment from the turned configuration to
one into a segment from a turned configuration to the other, since the defect does not act on
spinors.  So both have one sign against an outward field, and the sign of a zero is that of each
adapted representative.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.pieceSign_eq_of_isConjugate`: one sign.
* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign_mk`: the sign of a zero.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal RealInnerProductSpace Matrix
open Set Filter Quaternion Manifold MeasureTheory Module AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A scaled symmetric map is symmetric. -/
private theorem inner_smul_of_symm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W} (h : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (s : ℝ) (v w : W) :
    ⟪(s • A) v, w⟫ = ⟪v, (s • A) w⟫ := by
  simp [inner_smul_left, inner_smul_right, h]

/-- A scaled map which vanishes vanishes. -/
private theorem smul_eq_zero_of_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : W →L[ℝ] W} (h : A = 0) (s : ℝ) : s • A = 0 := by
  rw [h, smul_zero]

/-- A scaled map commutes with what the map commutes with. -/
private theorem smul_comm_of_comm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A U : W →L[ℝ] W} (h : ∀ w, A (U w) = U (A w)) (s : ℝ) (w : W) :
    (s • A) (U w) = U ((s • A) w) := by
  simp [h]

/-- A scaled bounded field is bounded. -/
private theorem memLp_smul {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (s : ℝ) : MemLp (fun x => s • F x) ∞ μ :=
  MemLp.const_smul (F := V →L[ℝ] W) hF s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {q : M → Fin 3 → ℝ} {τ : M → ℝ} {g : M → ℍ[ℝ]}
  {ρ ρ' f f' : M → C₇}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The defect commutes with the multiplication of spinors. -/
theorem defectTerm_tripleRight (q : M → Fin 3 → ℝ) (x : M) (p : ℍ[ℝ]) (w : TripleSpace) :
    defectTerm he q x (tripleRight p w) = tripleRight p (defectTerm he q x w) := by
  obtain ⟨a, rfl⟩ := tripleEquiv.surjective w
  rw [tripleRight_tripleEquiv]
  simp only [defectTerm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, tripleRight_tripleEquiv]
  rw [turnDefect_snd_congr he (v := scaleFunction 2 (a.1 * p, a.2)) (w := scaleFunction 2 a)
    (by simp)]
  congr 1
  exact Prod.ext (by simp) rfl

/-- The gap along a segment from a configuration with defect. -/
private theorem exists_gap_segment (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    {A : M → TripleSpace →L[ℝ] TripleSpace} (hA : MemLp A ∞ (frameVolume e))
    (hsymm : ∀ x p r, ⟪A x p, r⟫ = ⟪p, A x r⟫) {R : ℝ} (hR : ∀ x, R < τ x → A x = 0)
    {σ : ℝ} (hσ : σ ≠ 0) (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0))) :
    ContinuousOn (fun s : ℝ => boundedLinearization he u (fun x => (1 - s) • ρ x + s • f x)
        (memLp_linearizationField_segment hρ hf s) +
      fieldMulL (frameVolume e) (fun x => (1 - s) • A x) (memLp_smul hA (1 - s)) ∘L tripleIncl he)
      (Icc 0 1) ∧
    ∃ d > 0, ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (fun x => (1 - s) • ρ x + s • f x)
          (memLp_linearizationField_segment hρ hf s) +
        fieldMulL (frameVolume e) (fun x => (1 - s) • A x) (memLp_smul hA (1 - s)) ∘L
          tripleIncl he) d := by
  have hc : ContinuousOn (perturbedSegment hρ hf hA) (Icc (0 : ℝ) 1) :=
    lineMap_continuous.continuousOn
  have hc' := hc.congr fun s _ => perturbed_lineMap hρ hf hA s
  refine ⟨hc', exists_forall_gapResolvent_perturbed h hu isCompact_Icc
    (fun s => memLp_linearizationField_segment hρ hf s) (σ := fun _ => σ) (fun _ _ => hσ)
    (fun s _ => ?_) (fun s => memLp_smul hA (1 - s))
    (fun s _ x p r => inner_smul_of_symm (hsymm x) (1 - s) p r)
    (fun s _ => ⟨R, fun x hx => smul_eq_zero_of_eq (hR x hx) (1 - s)⟩) hc'⟩
  have hl := (hρl.const_smul (1 - s)).add (hfl.const_smul s)
  rwa [← add_smul, sub_add_cancel, one_smul] at hl

/-- **Conjugation keeps the parity on a piece**. -/
theorem pieceParity_conjugation (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hconj : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    {B : ℝ} (hB : ∀ j x, ‖frameDeriv e j g x‖ ≤ B)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    {R : ℝ} (hR : ∀ x, R < τ x → defectTerm he q x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hρ' : MemLp (linearizationField he v ρ') ∞ (frameVolume e))
    (hf' : MemLp (linearizationField he v f') ∞ (frameVolume e))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hρρ : ∀ x, ρ' x = ((ρ x).1 * g x, (ρ x).2 + conjugationForm he u g x))
    (hff : ∀ x, f' x = ((f x).1 * g x, (f x).2 + conjugationForm he u g x)) :
    pieceParity he v (defectTerm he q) ρ' f' = pieceParity he u (defectTerm he q) ρ f := by
  obtain ⟨hF, d, hd, hgap⟩ :=
    exists_gap_segment h hu hρ hf hD (inner_defectTerm hq hq1) hR hσ hρl hfl
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hflow := segmentFlow_conjugation hdir
    (fun x => dotProduct_direction_self he u (hu.2 x)) hg hg1 hconj hB
    (c := fun s x => (1 - s) • ρ x + s • f x) (c' := fun s x => (1 - s) • ρ' x + s • f' x)
    (memLp_linearizationField_segment hρ hf) (memLp_linearizationField_segment hρ' hf')
    (fun s _ x => by
      rw [hρρ, hff]
      refine Prod.ext ?_ ?_
      · simp [add_mul]
      · simp only [Prod.snd_add, Prod.smul_snd]
        module)
    (fun s => memLp_smul hD (1 - s)) (fun s => memLp_smul hD (1 - s))
    (fun s _ x w => smul_comm_of_comm (defectTerm_tripleRight q x (g x)) (1 - s) w) hd hF hgap
  rw [pieceParity_eq hρ' hf' hD, pieceParity_eq hρ hf hD]
  exact congrArg Int.negOnePow (((SpectralFlow.segmentFlow_congr _ fun t =>
    (perturbed_lineMap hρ' hf' hD _).symm).trans hflow).trans
    (SpectralFlow.segmentFlow_congr _ fun t => perturbed_lineMap hρ hf hD _))

end SeibergWitten.Cylinder

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

/-- A continuous field of maps which vanishes off a compact set is bounded. -/
private theorem memLp_of_eq_zero {X V W : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [SecondCountableTopologyEither X (V →L[ℝ] W)]
    {F : X → V →L[ℝ] W} (hF : Continuous F) {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∉ K, F x = 0) : MemLp F ∞ μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine memLp_top_of_bound hF.aestronglyMeasurable (max C 0) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [h x hx]
    exact ContinuousLinearMap.opNorm_zero.trans_le (le_max_right _ _)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

namespace PreData

variable (d : P.PreData b) (Q : P.OutwardField)

/-- The direction of the turned field is smooth. -/
theorem contMDiff_direction_turnedField :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction d.isFrame (d.turnedField Q)) :=
  contMDiff_direction d.isFrame _ (d.contMDiff_turnedField Q) (d.turnedField_ne_zero Q)

/-- The defect of the turned field is bounded. -/
theorem memLp_defectTerm_turnedField :
    MemLp (defectTerm d.isFrame (direction d.isFrame (d.turnedField Q))) ∞
      (frameVolume d.frame) := by
  have hc : Continuous (defectTerm d.isFrame (direction d.isFrame (d.turnedField Q))) :=
    continuous_const.clm_comp (continuous_const.clm_comp
      ((continuous_turnDefect d.isFrame (d.contMDiff_direction_turnedField Q)).clm_comp
        continuous_const))
  exact memLp_of_eq_zero (V := TripleSpace) (W := TripleSpace) hc
    (d.isCompact_le (turnDepth Q + 1))
    fun x hx => d.defectTerm_turnedField_eq_zero Q (not_le.1 hx)

/-- **Conjugate adapted monopoles have one sign.** -/
theorem pieceSign_eq_of_isConjugate {u v : P.Field} {f f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u) (hv : IsEndField d.isFrame d.endField v)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hdv : ∀ x, 1 < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    (hfc : Continuous f) (hfc' : Continuous f')
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hf' : Tendsto (fun x => f' x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (h : IsConjugate d.isFrame (u, f) (v, f')) : d.pieceSign Q u f = d.pieceSign Q v f' := by
  obtain ⟨g, hg, hg1, hgc, hgf, ⟨B, hB⟩, hgt, hθ⟩ :=
    d.exists_adapted_conjugation hu hdu hdv hf hf' h
  set s := 2 * Real.sqrt d.strength with hs
  have hs0 : s ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
  set q := direction d.isFrame (d.turnedField Q)
  have hev : ∀ᶠ x in comap d.exhaustion atTop, d.reference x = ((s : ℍ[ℝ]), 0) :=
    ((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono fun x hx => d.reference_eq hx
  have hfl : Tendsto f (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0)) :=
    tendsto_sub_nhds_zero_iff.1 (hf.congr' (hev.mono fun x hx => by rw [hx]))
  have hfl' : Tendsto f' (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0)) :=
    tendsto_sub_nhds_zero_iff.1 (hf'.congr' (hev.mono fun x hx => by rw [hx]))
  set c := d.turnedConfiguration Q with hc
  set c' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) :=
    fun x => ((c x).1 * g x, (c x).2 + conjugationForm d.isFrame u g x) with hc'
  have hcl := d.tendsto_turnedConfiguration Q
  have hcl' : Tendsto c' (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0)) := by
    have h1 := (hcl.fst_nhds.mul hgt).prodMk_nhds (hcl.snd_nhds.add hθ)
    rwa [mul_one, add_zero] at h1
  have hcc' : Continuous c' :=
    (((d.continuous_turnedConfiguration Q).fst).mul hg.continuous).prodMk
      ((d.continuous_turnedConfiguration Q).snd.add (contMDiff_conjugationForm
        (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero) hg).continuous)
  have hm := fun {F : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} (hF : Continuous F)
    (hl : Tendsto F (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0))) =>
      d.memLp_top_linearizationField_of_tendsto hdv hv hF hl
  have hq := d.contMDiff_direction_turnedField Q
  have hq1 : ∀ x, q x ⬝ᵥ q x = 1 := fun x =>
    dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q x)
  have hD := d.memLp_defectTerm_turnedField Q
  have hR : ∀ x, turnDepth Q + 1 - max 1 0 < d.exhaustion x - max 1 0 →
      defectTerm d.isFrame q x = 0 :=
    fun x hx => d.defectTerm_turnedField_eq_zero Q (by linarith)
  have hcomap := d.comap_exhaustion_sub (max 1 0)
  have hturn' : IsTurnedPiece d.isFrame v q c' := fun x => by
    rcases d.isTurnedPiece_turnedConfiguration Q hdu x with h0 | ⟨hqx, hcx⟩
    · exact Or.inl (by simp [hc', hc, h0])
    rcases le_or_gt (d.exhaustion x) (turnDepth Q + 1) with hx | hx
    · refine Or.inl ?_
      simp [hc', hc, turnedConfiguration, Real.smoothTransition.zero_of_nonpos
        (by linarith : d.exhaustion x - turnDepth Q - 1 ≤ 0)]
    have hx1 : 1 < d.exhaustion x := by linarith [turnDepth_pos Q]
    have hvu : direction d.isFrame v x = direction d.isFrame u x := by rw [hdv x hx1, hdu x hx1]
    refine Or.inr ⟨hqx.trans hvu.symm, hcx.mul_left ?_⟩
    have h1 := congrArg (g x * ·) (hgc x)
    rw [hvu, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hg1, Quaternion.coe_one,
      one_mul] at h1
    show g x * imQ (q x) = imQ (q x) * g x
    rw [show q x = direction d.isFrame u x from hqx]
    exact h1
  obtain ⟨B₁, hB₁⟩ := d.exists_bound_frameDeriv_direction_of_eq hdv hv
  obtain ⟨B₂, hB₂⟩ := d.exists_bound_frameDeriv_direction_of_eq
    (fun x hx => d.direction_turnedField Q (show turnDepth Q + 1 < d.exhaustion x from hx))
    (d.isEndField_turnedField Q)
  unfold pieceSign
  rw [← pieceParity_conjugation (d.isCylindricalEnd hdu) ⟨hu.contMDiff, hu.ne_zero⟩ hg hg1 hgc hB
    hq hq1 hD hR hs0
    (d.memLp_top_linearizationField_of_tendsto hdu hu (d.continuous_turnedConfiguration Q) hcl)
    (d.memLp_top_linearizationField_of_tendsto hdu hu hfc hfl) (hm hcc' hcl') (hm hfc' hfl')
    (by rw [hcomap]; exact hcl) (by rw [hcomap]; exact hfl) (fun x => rfl) hgf]
  exact pieceParity_eq_of_turned (d.isCylindricalEnd hdv) ⟨hv.contMDiff, hv.ne_zero⟩ hq hq1
    (B := max B₁ B₂) (fun i x => (hB₁ x i).trans (le_max_left _ _))
    (fun i x => (hB₂ x i).trans (le_max_right _ _)) hD hR hs0 (hm hcc' hcl')
    (hm (d.continuous_turnedConfiguration Q) hcl) (hm hfc' hfl') (by rw [hcomap]; exact hcl')
    (by rw [hcomap]; exact hcl) (by rw [hcomap]; exact hfl') hturn'
    (d.isTurnedPiece_turnedConfiguration Q hdv)

end PreData

/-- **The sign of a zero is that of each adapted representative.** -/
theorem Data.zeroSign_mk (d : P.Data b) (Q : P.OutwardField)
    (p : EndSolution d.isFrame d.endField d.form d.reference)
    (hdir : ∀ x, 1 < d.exhaustion x →
      direction d.isFrame p.1.1 x = direction d.isFrame d.endField x)
    (hlim : Tendsto (fun x => p.1.2 x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    d.zeroSign Q (Quot.mk _ p) = d.pieceSign Q p.1.1 p.1.2 := by
  obtain ⟨r, hr, hrdir, hrlim, hsgn⟩ := d.exists_zeroSign_eq Q (Quot.mk _ p)
  rw [hsgn, d.toPreData.pieceSign_eq_of_isConjugate Q r.2.1 p.2.1 hrdir hdir
    r.2.2.contMDiff.continuous p.2.2.contMDiff.continuous hrlim hlim
    ((endZero_mk_eq_iff _ _).1 hr)]

end SeibergWitten.TorsionSide.TorusManifold

end
