/-
The counts of monopoles do not change under orientation preserving diffeomorphisms.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.Manifold.MetricPullback
import Canon.Lemmas.SeibergWitten.Pullback.Linearization
import Canon.Lemmas.SeibergWitten.Reduction.Transport
import Canon.SeibergWitten.Invariant
import Canon.Lemmas.SeibergWitten.Pullback.Core

/-!
# The counts pulled back by a diffeomorphism

A diffeomorphism `F : N → M` pulls a frame, a field and a two-form of `M` back to `N`.
Composition with `F` is then a bijection of configurations which respects monopoles, gauge
equivalence, non-degeneracy and signs, so suitability and counts agree.  If `F` preserves
orientation the pulled back frame is positive, and the counts agree for each Euler structure.

## Main results

* `SeibergWitten.exists_pullback_of_diffeomorph`: the pulled back data.
* `SeibergWitten.exists_configurationEquiv_of_diffeomorph`: the bijection of configurations.
* `SeibergWitten.isSuitable_iff_of_diffeomorph`: suitability.
* `SeibergWitten.isMonopoleCount_iff_of_diffeomorph`: the count.
* `SmoothEulerStructure.exists_pullbackMap`: the pull-back of Euler structures.
* `SeibergWitten.IsCount.of_diffeomorph`: the counts of each Euler structure.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N]
  {F : N ≃ₘ^∞⟮I', I⟯ M}

/-- The pull-back of a relative vector field is one. -/
theorem IsRelativeVectorField.pullback_diffeomorph {u : ∀ y : M, TangentSpace I y}
    (hu : IsRelativeVectorField I u) :
    IsRelativeVectorField I'
      fun x => (mfderiv I I' F.symm (F x) (u (F x)) : TangentSpace I' x) := by
  refine ⟨?_, fun x h => hu.2.1 (F x) ?_, fun x hx => ?_⟩
  · have h : ContinuousOn (fun p : ℝ × M => (⟨p.2, u p.2⟩ : TangentBundle I M)) univ :=
      (hu.1.comp continuous_snd).continuousOn
    have h' := continuousOn_univ.1 (continuousOn_pullback_diffeomorph (F := F)
      (v := fun _ => u) h)
    exact h'.comp (continuous_const (y := (0 : ℝ)) |>.prodMk continuous_id)
  · exact (F.symm.mfderivToContinuousLinearEquiv (by simp) (F x)).injective
      (h.trans (map_zero (F.symm.mfderivToContinuousLinearEquiv (by simp) (F x))).symm)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- **Euler structures pull back** along a diffeomorphism. -/
theorem exists_pullbackMap : ∃ Φ : SmoothEulerStructure I M → SmoothEulerStructure I' N,
    ∀ u (hu : IsRelativeVectorField I u),
      Φ (mk u hu) = mk _ (IsRelativeVectorField.pullback_diffeomorph (F := F) hu) :=
  ⟨Quotient.lift (fun u => mk _ (IsRelativeVectorField.pullback_diffeomorph (F := F) u.2))
    fun _ _ h => Quotient.sound (Homologous.pullback_diffeomorph h), fun _ _ => rfl⟩

end SmoothEulerStructure

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {F : N ≃ₘ^∞⟮I', I⟯ M}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N] in
/-- **A diffeomorphism pulls back a frame, a field and a form.** -/
theorem exists_pullback_of_diffeomorph (he : IsLocalFrameOn I E ∞ e univ) (F : N ≃ₘ^∞⟮I', I⟯ M)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ (e' : Fin 3 → (x : N) → TangentSpace I' x) (_ : IsLocalFrameOn I' E ∞ e' univ)
      (u' : (x : N) → TangentSpace I' x) (η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) ∧
      (∀ x, mfderiv I' I F x (u' x) = u (F x)) ∧
      (∀ x, u' x = mfderiv I I' F.symm (F x) (u (F x))) ∧
      ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)] := by
  have hinv : ∀ (x : N) (w : TangentSpace I (F x)),
      mfderiv I' I F x (mfderiv I I' F.symm (F x) w) = w := fun x w => by
    have h : F ∘ F.symm = id := funext F.apply_symm_apply
    have h' := mfderiv_comp (I' := I') (F x) (F.contMDiff.mdifferentiableAt (by simp))
      (F.symm.contMDiff.mdifferentiableAt (by simp))
    rw [h, mfderiv_id, F.symm_apply_apply] at h'
    exact (congrArg (fun L : TangentSpace I (F x) →L[ℝ] TangentSpace I (F x) => L w) h').symm
  refine ⟨pushFrame F.symm e, isLocalFrameOn_pushFrame F.symm he,
    fun x => mfderiv I I' F.symm (F x) (u (F x)),
    fun x => (η (F x)).compContinuousLinearMap (mfderiv I' I F x), fun x i => hinv x _,
    fun x => hinv x _, fun _ => rfl, fun x i j => ?_⟩
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg (η (F x)) (funext fun m => ?_)
  fin_cases m <;> exact hinv x _

/-- **The bijection of configurations**, which carries monopoles to monopoles and gauge orbits to
gauge orbits and keeps non-degeneracy and signs. -/
theorem exists_configurationEquiv_of_diffeomorph
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) :
    ∃ R : Configuration he ≃ Configuration he',
      (∀ c, ∀ᵐ x ∂frameVolume e', (R c).1 x = c.1 (F x)) ∧
      (∀ c, IsMonopole he u η c ↔ IsMonopole he' u' η' (R c)) ∧
      (∀ c, IsNondegenerate he u η c ↔ IsNondegenerate he' u' η' (R c)) ∧
      (∀ c c', GaugeEquivalent he u c c' ↔ GaugeEquivalent he' u' (R c) (R c')) ∧
      ∀ c, monopoleSign he' u' (R c) = monopoleSign he u c := by
  obtain ⟨R, hR⟩ := exists_sobolevJetsEquiv_of_diffeomorph (he := he) (he' := he')
    (V := ℍ[ℝ] × (Fin 3 → ℝ)) hF
  exact ⟨R.toEquiv, hR, fun c => (isMonopole_iff_of_diffeomorph hF hu hu₀ hη (hR c)).symm,
    fun c => (isNondegenerate_iff_of_diffeomorph hF hu hu₀ hη (hR c)).symm,
    fun c c' => (gaugeEquivalent_iff_of_diffeomorph hF hu (hR c) (hR c')).symm,
    fun c => monopoleSign_eq_of_diffeomorph hF hu hu₀ (hR c)⟩

/-- **Suitability is invariant under diffeomorphisms.** -/
theorem isSuitable_iff_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) (k : ℕ) :
    IsSuitable he u k η ↔ IsSuitable he' u' k η' := by
  obtain ⟨R, -, hm, hn, hg, -⟩ := exists_configurationEquiv_of_diffeomorph (he := he) (he' := he')
    hF hu hu₀ hη
  exact isSuitable_iff_of_equiv R hu₀ ((contMDiff_ne_zero_iff_of_diffeomorph hF hu).2 hu₀)
    (restrictedPerturbations_iff_of_diffeomorph hF hu hu₀ hη).symm hm hn hg

/-- **The count is invariant under diffeomorphisms.** -/
theorem isMonopoleCount_iff_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) (n : ℤ) :
    IsMonopoleCount he u η n ↔ IsMonopoleCount he' u' η' n := by
  obtain ⟨R, -, hm, -, hg, hs⟩ := exists_configurationEquiv_of_diffeomorph (he := he) (he' := he')
    hF hu hu₀ hη
  exact isMonopoleCount_iff_of_equiv R hu₀ ((contMDiff_ne_zero_iff_of_diffeomorph hF hu).2 hu₀)
    hm hg hs n

section Euler

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} {F : N ≃ₘ^∞⟮I', I⟯ M}

/-- **The counts of each Euler structure are invariant under orientation preserving
diffeomorphisms.** -/
theorem IsCount.of_diffeomorph (hF : o'.Preserves o F)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {u : (x : M) → TangentSpace I x}
    {hu : SmoothEulerStructure.IsRelativeVectorField I u} {n : ℤ}
    (h : IsCount o (SmoothEulerStructure.mk u hu) η n) :
    ∃ η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ,
      IsCount o' (SmoothEulerStructure.mk _
        (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := F) hu)) η' n := by
  obtain ⟨g, e, he, v, hv, hg, ho, hvs, hvu, hsuit, hcount⟩ := h
  obtain ⟨e', he', v', η', hFe, hFv, hv', hη⟩ := exists_pullback_of_diffeomorph he F v η
  have hv₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hvs, hv.2.1⟩
  obtain ⟨hv's, -⟩ := (contMDiff_ne_zero_iff_of_diffeomorph hFe hFv).2 hv₀
  obtain rfl : v' = fun x => mfderiv I I' F.symm (F x) (v (F x)) := funext hv'
  refine ⟨η', pullbackMetric F g, e', he', _,
    SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph hv, fun x i j => ?_,
    fun x => ?_, hv's, ?_, fun k => (isSuitable_iff_of_diffeomorph hFe hFv hv₀ hη k).1 (hsuit k),
    (isMonopoleCount_iff_of_diffeomorph hFe hFv hv₀ hη n).1 hcount⟩
  · rw [pullbackMetric_inner, hFe, hFe, hg]
  · obtain ⟨A, hA, hAo⟩ := hF x
    have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have h2 : (fun i => A (he'.toBasisAt (mem_univ x) i)) = he.toBasisAt (mem_univ (F x)) := by
      funext i
      rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, hA, hFe]
    have h3 := (reindex_map_orientation_eq_iff hn hn rfl (he'.toBasisAt (mem_univ x))
      (he.toBasisAt (mem_univ (F x))) A).2 (by rw [h2, Basis.det_self]; exact zero_lt_one)
    rw [ho (F x), ← hAo] at h3
    exact (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A).injective
      ((_root_.Orientation.reindex ℝ (TangentSpace I (F x)) _).injective h3)
  · obtain ⟨Φ, hΦ⟩ := SmoothEulerStructure.exists_pullbackMap (F := F)
    rw [← hΦ v hv, hvu, hΦ]

end Euler

end SeibergWitten
