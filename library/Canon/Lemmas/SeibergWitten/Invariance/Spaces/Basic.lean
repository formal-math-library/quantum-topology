/-
The co-closed slice of the configurations and its closure in square mean.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.Compactness.ZeroSet
import Canon.Lemmas.SeibergWitten.ImaginaryMap
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The slice of co-closed forms

* `SeibergWitten.coclosedSlice`: the configurations with co-closed one-form.
* `SeibergWitten.exists_jetPhase`: the jet of the spinor multiplied by `i` with vanishing form, for
  the direction field `n`.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The configurations with co-closed one-form. -/
def coclosedSlice (he : IsLocalFrameOn I E ∞ e univ) : Submodule ℝ (Configuration he) where
  carrier := {f | ∀ᵐ x ∂frameVolume e,
    ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f.1 g.1] with x h1 h2 h3
    rw [show ((f + g : Configuration he)).1 x = f.1 x + g.1 x from h3]
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib] at h1 h2 ⊢
    linarith
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2
      (frameVolume e)] with x hx
    rw [show ((0 : Configuration he)).1 x = 0 from hx]
    simp
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f.1] with x h1 h2
    rw [show ((c • f : Configuration he)).1 x = c • f.1 x from h2]
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [← mul_zero c, ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [T2Space M] [CompactSpace M] in
theorem mem_coclosedSlice {he : IsLocalFrameOn I E ∞ e univ} {f : Configuration he} :
    f ∈ coclosedSlice he ↔ ∀ᵐ x ∂frameVolume e,
      ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0 :=
  Iff.rfl

omit [T2Space M] [CompactSpace M] in
theorem isClosed_coclosedSlice (he : IsLocalFrameOn I E ∞ e univ) :
    IsClosed (coclosedSlice he : Set (Configuration he)) :=
  isClosed_setOf_coclosed he

/-- The jet of the spinor multiplied by `i` with vanishing form, for the direction field `n`. -/
theorem exists_jetPhase (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ∃ T : Configuration he →L[ℝ] coclosedSlice he, ∀ c, ∀ᵐ x ∂frameVolume e,
      ((T c).1.1 x).1 = (spinorSMul (n x) Complex.I (c.1 x).1.1, 0) := by
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => -imQ (n x) := (imQCLM.contMDiff.comp hn).neg
  have hNc := hN.continuous
  have hdN : ∀ i, Continuous (frameDeriv e i fun x => -imQ (n x)) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hN).continuous
  let ιs : ℍ[ℝ] →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) := ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)
  let R : ℍ[ℝ] → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  let A : M → ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) →L[ℝ]
      (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) := fun x =>
    (ιs ∘L R (-imQ (n x)) ∘L .fst ℝ _ _ ∘L .fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
      ιs ∘L (R (-imQ (n x)) ∘L .fst ℝ _ _ ∘L .proj i ∘L .snd ℝ _ _
        + R (frameDeriv e i (fun y => -imQ (n y)) x) ∘L .fst ℝ _ _ ∘L .fst ℝ _ _))
  have hA : Continuous A := continuous_toContinuousLinearMap fun J => by
    simp only [A, R, ιs, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_pi', _root_.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.inl_apply]
    fun_prop
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e) hA
  have hmem : ∀ c : Configuration he,
      T c.1 ∈ frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) he := fun c i => by
    have hloc : LocallyIntegrable (fun x => (c.1 x).1.1) (frameVolume e) :=
      have := isLocallyFiniteMeasure_frameVolume he
      ((Lp.memLp c.1).fst.fst).locallyIntegrable one_le_two
    refine (IsWeakFrameDeriv.clm_comp (((c.2 i).clm_comp
      (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))).bilin_left
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hN hloc) ιs).congr ?_ ?_
    all_goals filter_upwards [hT c.1] with x hx
    all_goals rw [hx]
    all_goals simp [A, R, ιs]
  have hco : ∀ c : Configuration he,
      (⟨T c.1, hmem c⟩ : Configuration he) ∈ coclosedSlice he := fun c => by
    refine mem_coclosedSlice.2 ?_
    filter_upwards [hT c.1] with x hx
    rw [hx]
    simp [A, ιs]
  refine ⟨((T.comp (frameSobolevJets _ he).subtypeL).codRestrict _ hmem).codRestrict _ hco,
    fun c => ?_⟩
  filter_upwards [hT c.1] with x hx
  refine (congrArg Prod.fst hx).trans ?_
  simp [A, R, ιs, spinorSMul_I]

end SeibergWitten
