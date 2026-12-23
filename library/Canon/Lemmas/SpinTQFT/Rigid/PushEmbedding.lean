/-
The differential of an embedding carries frames by an embedding.
-/
import Canon.Lemmas.SpinTQFT.Rigid.Transport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The frames carried by an embedding

An embedding of manifolds of one dimension, possibly onto a closed part with boundary, with
injective differentials induces embeddings of the tangent bundles and of the oriented frame
bundles: in charts the inverse of the differential depends continuously on the point.  The frames
carried by an orientation-preserving embedding are all frames over its image.

## Main results

* `Manifold.isEmbedding_tangentMap`
* `Manifold.OrientedFrameBundle.isEmbedding_push`
* `Manifold.OrientedFrameBundle.mem_range_push`
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {e : M → M'}

/-- The differential of an embedding with injective differentials is an embedding of the tangent
bundles. -/
theorem isEmbedding_tangentMap [FiniteDimensional ℝ E] (he : IsEmbedding e)
    (hc : ContMDiff I I' 1 e) (hinj : ∀ x, Injective (mfderiv I I' e x)) :
    IsEmbedding (tangentMap I I' e) := by
  refine ⟨isInducing_iff_nhds.2 fun v => le_antisymm
    (map_le_iff_le_comap.1 (hc.continuous_tangentMap le_rfl).continuousAt) ?_,
    fun v w h => ?_⟩
  · have hT : Tendsto (tangentMap I I' e)
        (comap (tangentMap I I' e) (𝓝 (tangentMap I I' e v))) (𝓝 (tangentMap I I' e v)) :=
      tendsto_comap
    obtain ⟨hT1, hT2⟩ := ((trivializationAt E (TangentSpace I') (e v.1)).tendsto_nhds_iff
      (FiberBundle.mem_trivializationAt_proj_source (x := tangentMap I I' e v))).1 hT
    have hproj : Tendsto (fun u : TangentBundle I M => u.1)
        (comap (tangentMap I I' e) (𝓝 (tangentMap I I' e v))) (𝓝 v.1) := by
      rw [he.isInducing.nhds_eq_comap, tendsto_comap_iff]
      exact hT1
    refine tendsto_id'.1 (((trivializationAt E (TangentSpace I) v.1).tendsto_nhds_iff
      (FiberBundle.mem_trivializationAt_proj_source (x := v))).2 ⟨hproj, ?_⟩)
    let L : M → E →L[ℝ] E := inTangentCoordinates I I' id e (mfderiv I I' e) v.1
    have hL : ContinuousAt L v.1 :=
      ((hc v.1).mfderiv_const (m := 0) (by simp)).continuousAt
    have hval : ∀ u : TangentBundle I M, u.1 ∈ (chartAt H v.1).source →
        e u.1 ∈ (chartAt H' (e v.1)).source →
        L u.1 ((trivializationAt E (TangentSpace I) v.1) u).2 =
          ((trivializationAt E (TangentSpace I') (e v.1)) (tangentMap I I' e u)).2 := by
      intro u hu hu'
      show inTangentCoordinates I I' id e (mfderiv I I' e) v.1 u.1 _ = _
      rw [inTangentCoordinates_eq id e (fun x => mfderiv I I' e x) hu hu']
      show tangentCoordChange I' (e u.1) (e v.1) (e u.1) (mfderiv I I' e u.1
        (tangentCoordChange I v.1 u.1 u.1 (tangentCoordChange I u.1 v.1 u.1 u.2))) =
          tangentCoordChange I' (e u.1) (e v.1) (e u.1) (mfderiv I I' e u.1 u.2)
      refine congrArg (fun a : E => tangentCoordChange I' (e u.1) (e v.1) (e u.1)
        (mfderiv I I' e u.1 a)) ?_
      refine (tangentCoordChange_comp (z := u.1) ⟨⟨mem_extChartAt_source _, ?_⟩,
        mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source _))
      rw [extChartAt_source]
      exact hu
    have hL0 : L v.1 = (mfderiv I I' e v.1 : E →L[ℝ] E) := by
      refine ContinuousLinearMap.ext fun w => ?_
      show inTangentCoordinates I I' id e (mfderiv I I' e) v.1 v.1 w = _
      rw [inTangentCoordinates_eq id e (fun x => mfderiv I I' e x) (mem_chart_source H v.1)
        (mem_chart_source H' (e v.1))]
      show tangentCoordChange I' (e v.1) (e v.1) (e v.1) (mfderiv I I' e v.1
        (tangentCoordChange I v.1 v.1 v.1 w)) = mfderiv I I' e v.1 w
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    have hinjL : Injective (L v.1) := by
      rw [hL0]
      exact hinj v.1
    have hbij : Bijective (L v.1) :=
      ⟨hinjL, (L v.1).toLinearMap.surjective_of_injective hinjL⟩
    let A : E ≃L[ℝ] E := (LinearEquiv.ofBijective (L v.1).toLinearMap hbij).toContinuousLinearEquiv
    have hA : (A : E →L[ℝ] E) = L v.1 := ContinuousLinearMap.ext fun _ => rfl
    have hinv : ContinuousAt ContinuousLinearMap.inverse (L v.1) :=
      hA ▸ (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) A).continuousAt
    have hevL : ∀ᶠ x in 𝓝 v.1, (L x).IsInvertible := by
      filter_upwards [hL.eventually ((ContinuousLinearEquiv.isOpen).mem_nhds ⟨A, hA⟩)] with x hx
      exact hx
    have hev : ∀ᶠ u in comap (tangentMap I I' e) (𝓝 (tangentMap I I' e v)),
        ((trivializationAt E (TangentSpace I) v.1) u).2 =
          (L u.1).inverse ((trivializationAt E (TangentSpace I') (e v.1))
            (tangentMap I I' e u)).2 := by
      filter_upwards [hproj.eventually (chart_source_mem_nhds H v.1),
        hproj.eventually (hc.continuous.continuousAt.preimage_mem_nhds
          (chart_source_mem_nhds H' (e v.1))), hproj.eventually hevL] with u hu hu' hLu
      rw [← hval u hu hu', hLu.inverse_apply_self]
    have hlim := (((hinv.comp hL).tendsto.comp hproj).prodMk_nhds hT2)
    have happ : Continuous fun z : (E →L[ℝ] E) × E => z.1 z.2 :=
      isBoundedBilinearMap_apply.continuous
    refine Tendsto.congr' (hev.mono fun u hu => hu.symm) ?_
    convert (happ.tendsto _).comp hlim using 2
    · rfl
    show _ = (L v.1).inverse ((trivializationAt E (TangentSpace I') (e v.1))
      (tangentMap I I' e v)).2
    rw [← hval v (mem_chart_source H v.1) (mem_chart_source H' (e v.1)),
      (show (L v.1).IsInvertible from hA ▸ ContinuousLinearMap.isInvertible_equiv).inverse_apply_self]
  · obtain ⟨x, a⟩ := v
    obtain ⟨y, b⟩ := w
    obtain rfl : x = y := he.injective (congrArg Bundle.TotalSpace.proj h)
    exact congrArg _ (hinj x (eq_of_heq (Bundle.TotalSpace.mk.inj h).2))

namespace OrientedFrameBundle

variable {o : Orientation I M} {o' : Orientation I' M'} (hf : o.Preserves o' e)
  (hc : ContMDiff I I' 1 e)

include hf in
/-- An orientation-preserving map has injective differentials. -/
theorem injective_mfderiv_of_preserves (x : M) : Injective (mfderiv I I' e x) := by
  obtain ⟨A, hA, -⟩ := hf x
  intro a b h
  exact A.injective ((hA a).trans (h.trans (hA b).symm))

/-- An orientation-preserving embedding carries frames by an embedding. -/
theorem isEmbedding_push [FiniteDimensional ℝ E] (he : IsEmbedding e) :
    IsEmbedding (push hf hc) := by
  have hT := isEmbedding_tangentMap he hc (injective_mfderiv_of_preserves hf)
  have hp : IsEmbedding (Prod.map e
      (Pi.map fun _ : Fin (finrank ℝ E) => tangentMap I I' e)) :=
    he.prodMap (IsEmbedding.piMap fun _ => hT)
  exact (hp.comp IsEmbedding.subtypeVal).codRestrict _
    fun p => (push hf hc p).2

/-- Every frame over the image is carried from a frame. -/
theorem mem_range_push (p : OrientedFrameBundle o') (hp : proj p ∈ range e) :
    p ∈ range (push hf hc) := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨⟨⟨x', v⟩, b, hb, hv⟩, rfl⟩ : ∃ p' : OrientedFrameBundle o', p' = p := ⟨p, rfl⟩
  have hxx : e x = x' := hx
  subst hxx
  obtain ⟨A, hA, hAo⟩ := hf x
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := b.map A.symm
  have hAb : b₀.map A = b := Basis.eq_of_apply_eq fun i => by simp [b₀]
  have ho : b₀.orientation = o.toFun x := by
    have h1 : ((b₀.map A).reindex (finCongr A.finrank_eq)).orientation = o'.toFun (e x) := by
      rw [hAb, ← hb]
      congr 1
      exact Basis.eq_of_apply_eq fun i => (Basis.reindex_apply _ _ _).trans (congrArg b (Fin.ext rfl))
    rw [← hAo, Basis.orientation_reindex, Basis.orientation_map] at h1
    exact (Equiv.injective _) ((Equiv.injective _) h1)
  refine ⟨⟨(x, fun i => ⟨x, b₀ i⟩), b₀, ho, fun _ => rfl⟩, Subtype.ext (Prod.ext rfl
    (funext fun i => ?_))⟩
  refine Eq.trans ?_ (hv i).symm
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv I I' e x (b₀ i) = b i
  rw [← hA]
  exact A.apply_symm_apply _

/-- The frames carried by an embedding are the frames over its image. -/
theorem range_push : range (push hf hc) = proj ⁻¹' range e :=
  Subset.antisymm (range_subset_iff.2 fun p => ⟨p.1.1, rfl⟩) fun p hp => mem_range_push hf hc p hp

end OrientedFrameBundle

end Manifold
