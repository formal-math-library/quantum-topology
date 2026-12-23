/-
Smooth fundamental cycles of closed manifolds over any model.
-/
import Canon.Lemmas.Manifold.Integral.ProductTransfer
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Manifold.SmoothFundamentalCyclePush

/-!
# Integrals over smooth fundamental cycles

## Main results

* `Manifold.exists_diffeomorph_overEuclidean`: a manifold without boundary over any model is
  diffeomorphic to one over a Euclidean space.
* `Manifold.exists_smoothFundamentalCycle_integral_eq`: a closed oriented manifold over any model
  has a smooth fundamental cycle over which the forms of top degree have the same integrals as over
  the manifold.
-/

open Module AlgebraicTopology Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
  {m : ℕ}

omit [T2Space M] [CompactSpace M] in
variable (I M) in
/-- A manifold without boundary over any model is diffeomorphic to one over a Euclidean space. -/
theorem exists_diffeomorph_overEuclidean {n : ℕ} (hE : finrank ℝ E = n) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M')
      (_ : IsManifold (𝓡 n) ∞ M'), Nonempty (M' ≃ₘ^∞⟮𝓡 n, I⟯ M) := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  let ψ : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n)) :=
    interiorModel I ≫ₕ L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn I (𝓡 n) ∞ ψ ψ.source :=
    L.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_interiorModel I ∞).mono fun x hx => hx.1)
  have hψ' : ContMDiffOn (𝓡 n) I ∞ ψ.symm ψ.target :=
    (contMDiffOn_interiorModel_symm I ∞).comp L.symm.contDiff.contMDiff.contMDiffOn
      fun x hx => hx.2
  have hs : ∀ x : M, chartAt H x x ∈ ψ.source := fun x =>
    ⟨chartAt_mem_source_interiorModel I M x, mem_univ _⟩
  have := ModelChange.isManifold I (𝓡 n) hψ hψ' M hs
  exact ⟨ModelChange ψ M hs, inferInstance, inferInstance, this,
    ⟨(ModelChange.diffeomorph I (𝓡 n) hψ hψ' M hs).symm⟩⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **The integrals of forms of top degree are those over a smooth fundamental cycle**, for a closed
oriented manifold of positive dimension over any model. -/
theorem exists_smoothFundamentalCycle_integral_eq (hE : finrank ℝ E = m + 1)
    [IsManifold I 1 M] (o : Orientation I M) :
    ∃ z : SmoothFundamentalCycle o (m + 1),
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin (m + 1)]→L[ℝ] ℝ, IsSmoothForm I η →
        integral I o η = chainIntegral I η z.chain := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨⟨0, isFundamentalCycle_iff.2 ⟨hE, ?_, fun x => hM.elim x⟩⟩, fun η _ => ?_⟩
    · rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    · rw [map_zero, integral, dif_pos hE.symm]
      exact finsum_eq_zero_of_forall_eq_zero fun c => isEmptyElim c
  obtain ⟨M', _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_overEuclidean I M hE
  have : T2Space M' := Φ.toHomeomorph.symm.t2Space
  have : CompactSpace M' := Φ.toHomeomorph.symm.compactSpace
  have : Nonempty M' := hM.map Φ.symm
  have : IsManifold (𝓡 (m + 1)) 1 M' := IsManifold.of_le (n := ∞) (by decide)
  have hΦ : ContMDiff (𝓡 (m + 1)) I 1 Φ := Φ.contMDiff.of_le (by decide)
  have hΦ' : ∀ x, Function.Bijective (mfderiv (𝓡 (m + 1)) I Φ x) := fun x =>
    (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  obtain ⟨z, -, hz, h⟩ := exists_isFundamentalCycle_integral_eq (o.comap Φ hΦ hΦ')
  have hp := Orientation.preserves_comap o Φ hΦ hΦ'
  have : LocallyConnectedSpace M' :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) M'
  have : LocallyConnectedSpace M :=
    Φ.symm.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  obtain ⟨w, hw⟩ := SmoothFundamentalCycle.exists_push_models hE ⟨z, hz⟩ Φ hp
  refine ⟨w, fun η hη => ?_⟩
  rw [hw, chainIntegral_pushChain, ← h _ (hη.pullback Φ.contMDiff)]
  exact integral_eq_pullback_of_injective Φ.contMDiff Φ.injective hp hη
    fun y hy => absurd (Φ.surjective y) hy

end Manifold
