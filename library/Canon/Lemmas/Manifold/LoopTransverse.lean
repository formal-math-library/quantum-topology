/-
General position for closed curves.
-/
import Canon.Lemmas.Manifold.IntersectionLoops
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Published5.Coincidence.Generic

/-!
# General position for closed curves

A closed curve off the boundary values of a proper map `g` can be made transverse to `g` by a small
motion through closed curves.

## Main results

* `Manifold.exists_homotopy_transverse_loop`: the motion.
-/

open Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S] [T2Space S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  {c : ℝ → N} {g : S → N} {U : Set N}

/-- **General position for closed curves**: a closed curve in an open set `U` which contains no
boundary value of a proper map `g` moves in `U`, through closed curves, to one transverse to `g`. -/
theorem exists_homotopy_transverse_loop (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hdim : 1 + n = finrank ℝ EN) (hc : ContMDiff 𝓘(ℝ, ℝ) IN ∞ c) (hper : ∀ θ, c (θ + 1) = c θ)
    (hg : ContMDiff (𝓡∂ n) IN ∞ g) (hgp : IsProperMap g) (hU : IsOpen U) (hcU : ∀ θ, c θ ∈ U)
    (hgU : ∀ b ∈ (𝓡∂ n).boundary S, g b ∉ U) :
    ∃ H : ℝ × ℝ → N, ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ H ∧ (∀ θ, H (0, θ) = c θ) ∧
      (∀ t θ, H (t, θ + 1) = H (t, θ) ∧ H (t, θ) ∈ U) ∧
      Transverse 𝓘(ℝ, ℝ) (𝓡∂ n) IN (fun θ => H (1, θ)) g := by
  let U' : TopologicalSpace.Opens N := ⟨U, hU⟩
  let V : TopologicalSpace.Opens S := ⟨g ⁻¹' U, hU.preimage hg.continuous⟩
  have : BoundarylessManifold (𝓡∂ n) V := boundarylessManifold_of_subset_interior n V fun b hb =>
    by_contra fun h => hgU b (((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint b).2 h) hb
  let j := partInclusion n V
  have hj := contMDiff_partInclusion n V
  have hjr : range j = V := range_partInclusion n V
  have hje : Topology.IsEmbedding j := isEmbedding_partInclusion n V
  have hcd : unitDescent c ∘ unitExp = c := unitDescent_comp_unitExp hper
  have hcs : ContMDiff (𝓡 1) IN ∞ (unitDescent c) := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ fun q : ℝ × ℝ => c q.2 := hc.comp contDiff_snd.contMDiff
    exact (contMDiff_unitDescent h fun _ => hper).comp
      (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)
  let f : Circle → U' := fun z => ⟨unitDescent c z, by
    obtain ⟨θ, -, rfl⟩ := bijOn_unitExp.surjOn (mem_univ z)
    exact (congrArg (· ∈ U) (congrFun hcd θ)).mpr (hcU θ)⟩
  have hf : ContMDiff (𝓡 1) IN ∞ f := contMDiff_opens_iff.2 hcs
  let g' : OverEuclidean n V → U' := fun b => ⟨g (j b), hjr.le (mem_range_self b)⟩
  have hg' : ContMDiff (𝓡 n) IN ∞ g' := contMDiff_opens_iff.2 (hg.comp hj)
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IN
  have : LocallyCompactSpace U' := hU.locallyCompactSpace
  have hgp' : IsProperMap g' := isProperMap_iff_isCompact_preimage.2 ⟨hg'.continuous, fun K hK => by
    have h1 := hgp.isCompact_preimage (hK.image continuous_subtype_val)
    have h2 : g' ⁻¹' K = j ⁻¹' (g ⁻¹' (Subtype.val '' K)) := by
      ext b
      refine ⟨fun h => ⟨g' b, h, rfl⟩, fun ⟨x, hx, h⟩ => ?_⟩
      have h3 : x = g' b := Subtype.ext h
      rwa [h3] at hx
    rw [h2]
    refine (hje.isInducing.isCompact_preimage_iff ?_).2 h1
    rw [hjr]
    rintro b ⟨x, -, h⟩
    exact (h ▸ x.2 : g b ∈ U)⟩
  have hfc : IsCompact {p : Circle × OverEuclidean n V | f p.1 = g' p.2} :=
    (isCompact_univ.prod (hgp'.isCompact_preimage
      (isCompact_range hf.continuous))).of_isClosed_subset
      (isClosed_eq (hf.continuous.comp continuous_fst) (hg'.continuous.comp continuous_snd))
      fun p hp => ⟨trivial, p.1, hp⟩
  obtain ⟨ψ, ⟨hψ, hψ0, -⟩, hψt, -⟩ := Published5.exists_isotopy_transverse
    Surface.circleOrientation
    (oS.comap j (hj.of_le (by simp)) (bijective_mfderiv_partInclusion n V))
    (oN.restrictOpens U') (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim])
    hf hg' hf.continuous.isProperMap hgp' hfc
  have hval : ContMDiff IN IN ∞ (Subtype.val : U' → N) := contMDiff_subtype_val
  have hψ1 : ContMDiff IN IN ∞ (ψ 1) := (ψ 1).contMDiff
  refine ⟨fun p => (ψ p.1 (f (unitExp p.2)) : N), hval.comp (hψ.comp (contDiff_fst.contMDiff.prodMk
    (hf.comp (contMDiff_unitExp.comp contDiff_snd.contMDiff)))), fun θ => ?_, fun t θ => ⟨?_,
    (ψ t (f (unitExp θ))).2⟩, fun θ b he y => ?_⟩
  · simp only [hψ0]
    exact congrFun hcd θ
  · have h : unitExp (θ + 1) = unitExp θ :=
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    simp only [h]
  · obtain ⟨b, rfl⟩ : b ∈ range j := hjr.ge (he ▸ (ψ 1 (f (unitExp θ))).2 : g b ∈ U)
    obtain ⟨⟨v, w⟩, hvw⟩ := hψt (unitExp θ) b (Subtype.ext he) y
    obtain ⟨T, hT, -⟩ := preservesAt_unitExp θ
    have hu := contMDiff_unitExp.mdifferentiableAt (by simp) (x := θ)
    have h1 := mfderiv_comp θ ((hψ1.comp hf).mdifferentiableAt (by simp)) hu
    have h2 := mfderiv_comp θ (hval.mdifferentiableAt (by simp))
      (((hψ1.comp hf).comp contMDiff_unitExp).mdifferentiableAt (by simp))
    have h3 := mfderiv_comp b (hval.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp))
    have h4 := mfderiv_comp b (hg.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val] at h2 h3
    refine ⟨(T.symm v, mfderiv (𝓡 n) (𝓡∂ n) j b w), Eq.trans ?_ hvw⟩
    refine congrArg₂ (fun x y : EN => x + y) ?_ ?_
    · refine (DFunLike.congr_fun h2 _).trans ((DFunLike.congr_fun h1 _).trans ?_)
      exact congrArg (mfderiv (𝓡 1) IN (ψ 1 ∘ f) (unitExp θ))
        ((hT _).symm.trans (T.apply_symm_apply v))
    · exact (DFunLike.congr_fun h4 w).symm.trans (DFunLike.congr_fun h3 w)

end Manifold
