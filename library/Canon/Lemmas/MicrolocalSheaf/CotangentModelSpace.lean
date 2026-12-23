import Canon.Geometry.Manifold.CotangentBundle
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The cotangent bundle of a normed space

The chart of `T*E` at any point is the bijection `(x, ξ) ↦ (x, ξ)` onto `E × E*`. We record how it
turns the manifold notions of smoothness and derivative into those of calculus on `E × E*`.
-/

open Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covector of `T*E` with given base point and given linear form. -/
abbrev ofPair (z : E × (E →L[ℝ] ℝ)) : Manifold.CotangentBundle 𝓘(ℝ, E) E :=
  ⟨z.1, z.2⟩

/-- The base point and linear form of a covector of `T*E`. -/
abbrev toPair (p : Manifold.CotangentBundle 𝓘(ℝ, E) E) : E × (E →L[ℝ] ℝ) :=
  (p.proj, p.2)

/-- Every chart of `T*E` is `(x, ξ) ↦ (x, ξ)`. -/
theorem chartAt_cotangentModel_apply (p q : Manifold.CotangentBundle 𝓘(ℝ, E) E) :
    (chartAt (ModelProd E (E →L[ℝ] ℝ)) p) q = toPair q := by
  rw [FiberBundle.chartedSpace_chartAt, chartAt_self_eq, OpenPartialHomeomorph.refl_prod_refl,
    OpenPartialHomeomorph.trans_refl]
  change trivializationAt _ _ p.proj q = _
  rw [hom_trivializationAt_apply]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)
  simp [ContinuousLinearMap.inCoordinates]
  rfl

/-- The charts of `T*E` are defined everywhere. -/
theorem chartAt_cotangentModel_source (p : Manifold.CotangentBundle 𝓘(ℝ, E) E) :
    (chartAt (ModelProd E (E →L[ℝ] ℝ)) p).source = univ := by
  ext q
  simp [FiberBundle.chartedSpace_chartAt, chartAt_self_eq, mfld_simps]

/-- The charts of `T*E` fill the model space. -/
theorem chartAt_cotangentModel_target (p : Manifold.CotangentBundle 𝓘(ℝ, E) E) :
    (chartAt (ModelProd E (E →L[ℝ] ℝ)) p).target = univ := by
  ext q
  simp [FiberBundle.chartedSpace_chartAt, chartAt_self_eq, mfld_simps]

/-- The inverse of every chart of `T*E`. -/
theorem chartAt_cotangentModel_symm_apply (p : Manifold.CotangentBundle 𝓘(ℝ, E) E)
    (z : E × (E →L[ℝ] ℝ)) :
    (chartAt (ModelProd E (E →L[ℝ] ℝ)) p).symm z = ofPair z := by
  have h : (chartAt (ModelProd E (E →L[ℝ] ℝ)) p) (ofPair z) = z := chartAt_cotangentModel_apply p _
  conv_lhs => rw [← h]
  exact (chartAt (ModelProd E (E →L[ℝ] ℝ)) p).left_inv
    (by rw [chartAt_cotangentModel_source]; trivial)

/-- `(x, ξ) ↦ (x, ξ)` is continuous on `T*E`. -/
theorem continuous_toPair :
    Continuous (toPair : Manifold.CotangentBundle 𝓘(ℝ, E) E → E × (E →L[ℝ] ℝ)) := by
  rcases isEmpty_or_nonempty (Manifold.CotangentBundle 𝓘(ℝ, E) E) with h | ⟨⟨p⟩⟩
  · exact continuous_of_const fun x => isEmptyElim x
  have := (chartAt (ModelProd E (E →L[ℝ] ℝ)) p).continuousOn
  rw [chartAt_cotangentModel_source, continuousOn_univ] at this
  exact this.congr (chartAt_cotangentModel_apply p)

/-- The inverse map `E × E* → T*E` is continuous. -/
theorem continuous_ofPair :
    Continuous (ofPair : E × (E →L[ℝ] ℝ) → Manifold.CotangentBundle 𝓘(ℝ, E) E) := by
  have := (chartAt (ModelProd E (E →L[ℝ] ℝ)) (ofPair (0 : E × (E →L[ℝ] ℝ)))).continuousOn_symm
  rw [chartAt_cotangentModel_target, continuousOn_univ] at this
  exact this.congr (chartAt_cotangentModel_symm_apply _)

/-- A self-map of `T*E`, depending on a real parameter, is smooth when it is given by a smooth map
of `ℝ × E × E*`. -/
theorem contMDiffOn_family_of_contDiffOn {F : ℝ × (E × (E →L[ℝ] ℝ)) → E × (E →L[ℝ] ℝ)}
    {S : Set (ℝ × (E × (E →L[ℝ] ℝ)))} (hF : ContDiffOn ℝ ∞ F S)
    {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) E → Manifold.CotangentBundle 𝓘(ℝ, E) E}
    (hΦ : ∀ t p, Φ t p = ofPair (F (t, toPair p))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) E => Φ z.1 z.2)
      ((fun z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) E => (z.1, toPair z.2)) ⁻¹' S) := by
  intro z hz
  refine contMDiffWithinAt_iff.2 ⟨?_, ?_⟩
  · have h1 : ContinuousWithinAt
        (fun z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) E => F (z.1, toPair z.2))
        ((fun z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) E => (z.1, toPair z.2)) ⁻¹' S) z :=
      ((hF.continuousOn).comp (continuous_fst.prodMk
        (continuous_toPair.comp continuous_snd)).continuousOn (fun _ h => h)) z hz
    exact (continuous_ofPair.continuousAt.comp_continuousWithinAt h1).congr
      (fun y _ => hΦ _ _) (hΦ _ _)
  · simp only [mfld_simps, extChartAt, prodChartedSpace_chartAt, chartAt_self_eq,
      chartAt_cotangentModel_apply, Function.comp_def, hΦ]
    refine ((hF (z.1, toPair z.2) hz).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_) ?_).mono fun y hy => ?_
    · exact congrArg (fun q => toPair (ofPair (F (y.1, toPair q))))
        (chartAt_cotangentModel_symm_apply z.2 y.2)
    · exact congrArg (fun q => toPair (ofPair (F (z.1, toPair q))))
        (chartAt_cotangentModel_symm_apply z.2 (toPair z.2))
    · have h := hy.1
      change (y.1, toPair ((chartAt (ModelProd E (E →L[ℝ] ℝ)) z.2).symm y.2)) ∈ S at h
      rwa [chartAt_cotangentModel_symm_apply] at h

/-- The derivative of a map from `T*E` to `E` is that of its expression on `E × E*`. -/
theorem mfderiv_of_hasFDerivAt {g : Manifold.CotangentBundle 𝓘(ℝ, E) E → E}
    {p : Manifold.CotangentBundle 𝓘(ℝ, E) E} {D : E × (E →L[ℝ] ℝ) →L[ℝ] E}
    (h : HasFDerivAt (fun z => g (ofPair z)) D (toPair p)) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E) g p = D := by
  refine HasMFDerivAt.mfderiv ⟨?_, ?_⟩
  · exact (h.continuousAt.comp continuous_toPair.continuousAt :)
  · simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_apply,
      chartAt_cotangentModel_symm_apply, Function.comp_def, writtenInExtChartAt]
    exact h.hasFDerivWithinAt

/-- A self-map of `T*E` is smooth when it is given by a smooth map of `E × E*`. -/
theorem contMDiffOn_of_contDiffOn {F : E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)}
    {S : Set (E × (E →L[ℝ] ℝ))} (hF : ContDiffOn ℝ ∞ F S) :
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : Manifold.CotangentBundle 𝓘(ℝ, E) E => ofPair (F (toPair p))) (toPair ⁻¹' S) :=
  (contMDiffOn_family_of_contDiffOn (F := fun q => F q.2) (S := univ ×ˢ S)
    (hF.comp contDiff_snd.contDiffOn fun _ h => h.2) (fun _ _ => rfl)).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id).contMDiffOn fun _ h => ⟨trivial, h⟩

/-- A smooth family of self-maps of `T*E` is given by a smooth map of `ℝ × E × E*`. -/
theorem contDiffOn_of_contMDiffOn_family
    {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) E → Manifold.CotangentBundle 𝓘(ℝ, E) E}
    {S : Set (ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) E)}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun z => Φ z.1 z.2) S) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (E × (E →L[ℝ] ℝ)) => toPair (Φ q.1 (ofPair q.2)))
      ((fun q : ℝ × (E × (E →L[ℝ] ℝ)) => (q.1, ofPair q.2)) ⁻¹' S) := by
  intro q hq
  have h' := (contMDiffWithinAt_iff.1 (h (q.1, ofPair q.2) hq)).2
  simp only [mfld_simps, extChartAt, prodChartedSpace_chartAt, chartAt_self_eq,
    chartAt_cotangentModel_apply, Function.comp_def] at h'
  refine (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) ?_).mono
    fun y hy => ⟨?_, ⟨y, rfl⟩⟩
  · exact congrArg (fun p => toPair (Φ y.1 p))
      (chartAt_cotangentModel_symm_apply (ofPair q.2) y.2).symm
  · exact congrArg (fun p => toPair (Φ q.1 p))
      (chartAt_cotangentModel_symm_apply (ofPair q.2) q.2).symm
  · change (y.1, (chartAt (ModelProd E (E →L[ℝ] ℝ)) (ofPair q.2)).symm y.2) ∈ S
    rw [chartAt_cotangentModel_symm_apply]
    exact hy

end MicrolocalSheaf
