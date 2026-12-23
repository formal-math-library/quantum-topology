/-
Compactly supported smooth triples as jets of class `L²_1`, and their totality in `L²`.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.SeibergWitten.CubeLinearization

/-!
# Smooth triples

On a framed manifold, compact or not, a compactly supported smooth triple is of class `L²_1`,
and a square integrable field orthogonal to all jets of class `L²_1` vanishes.

## Main results

* `SeibergWitten.exists_jet_of_hasCompactSupport`: the jet of a smooth triple.
* `SeibergWitten.eq_zero_of_forall_inner_jet`: the totality.
* `SeibergWitten.injective_tripleIncl`: a triple of class `L²_1` is determined by its value.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A compactly supported smooth triple is of class `L²_1`, with its derivatives along the
frame. -/
theorem exists_jet_of_hasCompactSupport (he : IsLocalFrameOn I E ∞ e univ) {F : M → V₈}
    (hF : ContMDiff I 𝓘(ℝ, V₈) ∞ F) (hFc : HasCompactSupport F) :
    ∃ J : ↥(frameSobolevJets V₈ he),
      ∀ᵐ x ∂frameVolume e, J.1 x = (F x, fun i => frameDeriv e i F x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : Continuous fun x => ((F x, fun i => frameDeriv e i F x) : V₈ × (Fin 3 → V₈)) :=
    hF.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hF.of_le (by simp)) le_rfl)
  have hcs : HasCompactSupport fun x =>
      ((F x, fun i => frameDeriv e i F x) : V₈ × (Fin 3 → V₈)) :=
    HasCompactSupport.intro hFc fun x hx => Prod.ext
      (show F x = 0 from image_eq_zero_of_notMem_tsupport hx)
      (funext fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx)
  exact ⟨sobolevJetOf he _ (hc.memLp_of_hasCompactSupport hcs)
      fun i => isWeakFrameDeriv_frameDeriv he i (hF.of_le (by simp)),
    sobolevJetOf_ae he _ _ _⟩

/-- A square integrable field orthogonal to all jets vanishes. -/
theorem eq_zero_of_forall_inner_jet (he : IsLocalFrameOn I E ∞ e univ)
    {d : Lp TripleSpace 2 (frameVolume e)} (horth : ∀ b, ⟪d, tripleIncl he b⟫ = 0) : d = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine Lp.ext ?_
  have hd0 : ∀ w : TripleSpace, ∀ᵐ x ∂frameVolume e, ⟪d x, w⟫ = 0 := fun w => by
    have hm : LocallyIntegrable (fun x => ⟪d x, w⟫) (frameVolume e) := fun x => by
      obtain ⟨s, hs, hsi⟩ := (Lp.memLp d).locallyIntegrable one_le_two x
      exact ⟨s, hs, Integrable.inner_const hsi w⟩
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hm fun g hg hgc => ?_
    obtain ⟨b, hb⟩ := exists_jet_of_hasCompactSupport he
      (F := fun x => g x • tripleEquiv.symm w) (hg.smul contMDiff_const) hgc.smul_right
    rw [← horth b, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_tripleIncl he b, hb] with x hx hbx
    rw [hx, hbx, map_smul, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_right,
      smul_eq_mul]
  set bs := stdOrthonormalBasis ℝ TripleSpace
  have hall : ∀ᵐ x ∂frameVolume e, ∀ i, ⟪d x, bs i⟫ = 0 := ae_all_iff.2 fun i => hd0 (bs i)
  filter_upwards [hall, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x hx h0
  rw [h0]
  simp only [Pi.zero_apply]
  rw [← bs.sum_repr' (d x)]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_comm, hx i, zero_smul]

/-- The inclusion of triples of class `L²_1` in `L²` is injective. -/
theorem injective_tripleIncl (he : IsLocalFrameOn I E ∞ e univ) :
    Function.Injective (tripleIncl he) := by
  refine (injective_iff_map_eq_zero _).2 fun J hJ =>
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  have h := coeFn_tripleIncl he J
  rw [hJ] at h
  filter_upwards [h, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x hx hx0
  exact tripleEquiv.map_eq_zero_iff.1 (hx.symm.trans hx0)

end SeibergWitten
