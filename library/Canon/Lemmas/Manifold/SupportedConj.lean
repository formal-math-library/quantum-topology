/-
Moving a manifold by a self-map of a parametrised region, fixed off a set with closed image.
-/
import Canon.Lemmas.Manifold.CollarConj
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Conjugated self-maps with closed support

An injective local diffeomorphism `c : P → W` turns a self-map of `P` that is the identity off a
set with closed image in `W` into a self-map of `W`, the identity off that image.  It is smooth
when the map of `P` is.  An open embedding with bijective differentials is such a parametrisation,
whatever the models with corners.

## Main results

* `Manifold.isLocalDiffeomorph_of_isOpenEmbedding`
* `Manifold.contMDiff_collarConj_of_isClosed`
-/

open scoped ContDiff Topology Manifold
open Set Filter Function Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] {c : P → W} {Θ : P → P} {K : Set P}

/-- A smooth open embedding with bijective differential everywhere is a local diffeomorphism,
whatever the models with corners. -/
theorem isLocalDiffeomorph_of_isOpenEmbedding [CompleteSpace E] [CompleteSpace F]
    [IsManifold I ∞ W] [IsManifold J ∞ P] (hc : ContMDiff J I ∞ c) (he : IsOpenEmbedding c)
    (hd : ∀ p, Bijective (mfderiv J I c p)) : IsLocalDiffeomorph J I ∞ c := by
  let U : TopologicalSpace.Opens W := ⟨range c, he.isOpen_range⟩
  let e : P ≃ₜ U := he.isEmbedding.toHomeomorph
  have hval := isLocalDiffeomorph_subtype_val (I := I) (n := ∞) U
  have he' : ContMDiff J I ∞ e := (ContMDiff.subtypeVal_comp_iff U _).1 hc
  let d : P ≃ₘ^∞⟮J, I⟯ U :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := he'
      contMDiff_invFun := contMDiff_homeomorph_symm_of_bijective_mfderiv e he' fun p => by
        have h : Bijective (mfderiv J I (Subtype.val ∘ e) p) := hd p
        rw [mfderiv_comp p ((hval (e p)).contMDiffAt.mdifferentiableAt (by simp))
          ((he' p).mdifferentiableAt (by simp))] at h
        exact (Bijective.of_comp_iff'
          ((hval (e p)).mfderivToContinuousLinearEquiv (by simp)).bijective _).1 h }
  exact fun p => (d.isLocalDiffeomorph p).comp _ _ (hval (d p))

/-- The conjugate of a smooth self-map that fixes the points off a set with closed image is
smooth. -/
theorem contMDiff_collarConj_of_isClosed (hc : IsLocalDiffeomorph J I ∞ c) (hinj : Injective c)
    (hΘ : ContMDiff J J ∞ Θ) (hK : IsClosed (c '' K)) (hfix : ∀ q ∉ K, Θ q = q) :
    ContMDiff I I ∞ (collarConj c Θ) := by
  intro w
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h3 : ContMDiffAt I I ∞ (c ∘ Θ ∘ hq.localInverse) (c q) :=
      hc.contMDiff.contMDiffAt.comp (c q)
        (hΘ.contMDiffAt.comp (c q) hq.localInverse_contMDiffAt)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with r hr
    conv_lhs => rw [← hq.localInverse_right_inv hr]
    rw [collarConj_apply hinj]
    rfl
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨q, _, h⟩ => hw ⟨q, h⟩] with r hr
    by_cases hr' : r ∈ range c
    · obtain ⟨q, rfl⟩ := hr'
      exact collarConj_apply_of_eq hinj (hfix q fun hq => hr ⟨q, hq, rfl⟩)
    · exact collarConj_of_notMem_range hr' _

end Manifold
