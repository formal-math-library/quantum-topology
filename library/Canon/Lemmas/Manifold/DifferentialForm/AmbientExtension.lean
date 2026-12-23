/-
Forms on a closed submanifold of a vector space.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Forms on a closed submanifold of a vector space

A smooth form on a manifold that is embedded in a vector space as a closed subset is the restriction
of a smooth form of the vector space.

## Main results

* `Manifold.IsSmoothEmbedding.exists_localLeftInverse`: a smooth left inverse near a point.
* `Manifold.IsSmoothEmbedding.exists_contDiff_pullback_eq`: forms extend.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : S → F}

omit [IsManifold I ∞ S] in
/-- An embedding has a smooth left inverse near each point of the submanifold. -/
theorem IsSmoothEmbedding.exists_localLeftInverse (he : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ e) (z : S) :
    ∃ U ∈ 𝓝 (e z), ∃ r : F → S, ContMDiffOn 𝓘(ℝ, F) I ∞ r U ∧
      ∀ x, e x ∈ U → r (e x) = x := by
  have h := he.isImmersion.isImmersionAt z
  obtain ⟨W, hW, hWd⟩ := he.isEmbedding.isOpen_iff.1 h.domChart.open_source
  let p : F → E := fun y => (h.equiv.symm (h.codChart.extend 𝓘(ℝ, F) y)).1
  have hp : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ p h.codChart.source :=
    (contDiff_fst.comp h.equiv.symm.contDiff).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  have ht : IsOpen (h.domChart.extend I).target := h.domChart.isOpen_extend_target
  have key (x : S) (hx : x ∈ h.domChart.source) : p (e x) = h.domChart.extend I x := by
    have h1 := h.writtenInCharts ((h.domChart.extend I).map_source
      ((h.domChart.extend_source (I := I)).symm ▸ hx))
    simp only [comp_apply] at h1
    rw [h.domChart.extend_left_inv hx] at h1
    show (h.equiv.symm (h.codChart.extend 𝓘(ℝ, F) (e x))).1 = _
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hz := h.mem_domChart_source
  refine ⟨W ∩ (h.codChart.source ∩ p ⁻¹' (h.domChart.extend I).target),
    (hW.inter (hp.continuousOn.isOpen_inter_preimage h.codChart.open_source ht)).mem_nhds
      ⟨hWd.ge hz, h.mem_codChart_source, ?_⟩,
    fun y => (h.domChart.extend I).symm (p y), ?_, fun x hx => ?_⟩
  · rw [mem_preimage, key z hz]
    exact (h.domChart.extend I).map_source ((h.domChart.extend_source (I := I)).symm ▸ hz)
  · refine (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).comp (hp.mono fun y hy => hy.2.1)
      fun y hy => ?_
    rw [← h.domChart.extend_target']
    exact hy.2.2
  · show (h.domChart.extend I).symm (p (e x)) = x
    rw [key x (hWd.le hx.1), h.domChart.extend_left_inv (hWd.le hx.1)]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Every smooth form on a closed submanifold of a vector space is the restriction of a smooth
form of the vector space.** -/
theorem IsSmoothEmbedding.exists_contDiff_pullback_eq [FiniteDimensional ℝ F]
    (he : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ e) (hc : IsClosed (range e))
    {σ : (x : S) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hσ : IsSmoothForm I σ) :
    ∃ η : F → F [⋀^Fin k]→L[ℝ] V, ContDiff ℝ ∞ η ∧ pullback I 𝓘(ℝ, F) e η = σ := by
  let t (y : F) : Set (F [⋀^Fin k]→L[ℝ] V) :=
    {a | ∀ x, e x = y → ∀ v, a (fun i => mfderiv I 𝓘(ℝ, F) e x (v i)) = σ x v}
  have ht (y : F) : Convex ℝ (t y) := fun a ha b hb s s' hs hs' hss x hx v => by
    refine (congrArg₂ (fun u w => s • u + s' • w) (ha x hx v) (hb x hx v)).trans ?_
    rw [← add_smul, hss, one_smul]
  have hloc (y : F) : ∃ U ∈ 𝓝 y, ∃ g : F → F [⋀^Fin k]→L[ℝ] V,
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] V) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨U, hU, r, hr, hre⟩ := he.exists_localLeftInverse z
      have hr' {y : F} (hy : y ∈ interior U) : ContMDiffAt 𝓘(ℝ, F) I ∞ r y :=
        hr.contMDiffAt (mem_interior_iff_mem_nhds.1 hy)
      refine ⟨interior U, interior_mem_nhds.2 hU, pullback 𝓘(ℝ, F) I r σ, fun y hy => ?_, ?_⟩
      · have h1 := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, F)) (f := r) (x := y)
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) fun _ => hr')
          (hσ.contDiffWithinAt (r y))
        rw [formInChart_modelSpace] at h1
        exact (h1.mono (by simp)).contMDiffWithinAt
      · rintro _ hy x rfl v
        have h1 : (fun x => r (e x)) =ᶠ[𝓝 x] id :=
          (he.isEmbedding.continuous.continuousAt.eventually
            (mem_interior_iff_mem_nhds.1 hy)).mono hre
        have h2 := mfderiv_comp x ((hr' hy).mdifferentiableAt (by simp))
          (he.contMDiff.mdifferentiableAt (by simp))
        have h3 := h2.symm.trans (h1.mfderiv_eq.trans mfderiv_id)
        exact congrArg₂ (fun (y : S) (w : Fin k → E) => σ y w) h1.self_of_nhds
          (funext fun i => DFunLike.congr_fun h3 (v i))
    · exact ⟨(range e)ᶜ, hc.isOpen_compl.mem_nhds hy, 0, contMDiffOn_const,
        fun y hy x hx => absurd ⟨x, hx⟩ hy⟩
  obtain ⟨η, hη⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, F) (n := ⊤) ht hloc
  exact ⟨η, η.contMDiff.contDiff, funext fun x => ContinuousAlternatingMap.ext fun v =>
    hη (e x) x rfl v⟩

end Manifold
