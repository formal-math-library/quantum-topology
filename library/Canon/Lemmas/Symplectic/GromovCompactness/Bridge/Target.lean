/-
A compact manifold with a compact embedded submanifold as a target of compactness.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Submanifolds straightened by charts

An embedded submanifold without boundary of a manifold without boundary is, in a suitable chart
near each of its points, a linear subspace all of whose vectors come from tangent vectors of the
submanifold.  In every chart that straightens it, the vectors of the subspace come from tangent
vectors of the submanifold.  A compact manifold with a compact embedded submanifold is therefore
a target for the compactness theory of holomorphic curves.

## Main results

* `Symplectic.GromovCompactness.exists_isStraightened_range`: the straightening charts.
* `Symplectic.GromovCompactness.exists_mfderiv_eq_of_isStraightened`: their tangent vectors.
* `Symplectic.GromovCompactness.exists_isStripTarget`: the target.
-/

open Set Function FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] {i : Y → M}

/-- Near each of its points an embedded submanifold is a subspace in some chart, and there the
vectors of the subspace come from tangent vectors of the submanifold. -/
theorem exists_isStraightened_range (hi : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i)
    (y : Y) :
    ∃ (φ : OpenPartialHomeomorph M E) (L : Submodule ℝ E),
      i y ∈ φ.source ∧ φ (i y) = 0 ∧ IsStraightened φ L (range i) ∧
        ∀ v ∈ L, ∃ w : TangentSpace 𝓘(ℝ, F) y,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i y w) = v := by
  obtain ⟨N, _, _, h⟩ := Manifold.isImmersionAt_of_injective_mfderiv (n := ∞) (by simp)
    Filter.univ_mem hi.contMDiff.contMDiffOn (hi.injective_mfderiv y)
  set δ := h.domChart
  set χ := h.codChart
  set ι : F →L[ℝ] E := (h.equiv : (F × N) →L[ℝ] E).comp (ContinuousLinearMap.inl ℝ F N)
  have hsrc : ∀ a ∈ δ.source, i a ∈ χ.source := fun a ha => h.source_subset_preimage_source ha
  have hw : ∀ u ∈ δ.target, χ (i (δ.symm u)) = ι u := fun u hu => by
    have := h.writtenInCharts (show u ∈ (h.domChart.extend 𝓘(ℝ, F)).target by simpa using hu)
    simpa [ι] using this
  obtain ⟨O, hO, hOi⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 δ.open_source
  set V : Set E := {v | (h.equiv.symm v).1 ∈ δ.target}
  have hV : IsOpen V := δ.open_target.preimage (continuous_fst.comp h.equiv.symm.continuous)
  have hUo : IsOpen (O ∩ (χ.source ∩ χ ⁻¹' V)) := hO.inter (χ.isOpen_inter_preimage hV)
  set φ₀ := χ.restr (O ∩ (χ.source ∩ χ ⁻¹' V))
  set c := χ (i y)
  set φ := φ₀.transHomeomorph (Homeomorph.addRight (-c))
  have hsource : φ.source = χ.source ∩ (O ∩ (χ.source ∩ χ ⁻¹' V)) := by
    simp [φ, φ₀, hUo.interior_eq]
  have hφap : ∀ x, φ x = χ x + -c := fun x => rfl
  have hy := h.mem_domChart_source
  have hc : c = ι (δ y) := by
    rw [← hw _ (δ.map_source hy), δ.left_inv hy]
  have hysrc : i y ∈ φ.source := by
    refine hsource ▸ ⟨hsrc y hy, ?_, hsrc y hy, ?_⟩
    · exact (hOi.symm ▸ hy : y ∈ i ⁻¹' O)
    · show (h.equiv.symm (χ (i y))).1 ∈ δ.target
      rw [show χ (i y) = ι (δ y) from hc]
      simpa [ι] using δ.map_source hy
  have hχ := h.codChart_mem_maximalAtlas
  have hδ := h.domChart_mem_maximalAtlas
  have hφm : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · refine (((contMDiffOn_of_mem_maximalAtlas hχ).add contMDiffOn_const).mono ?_)
      rw [hsource]; exact inter_subset_left
    · have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : E => v + c) φ.target :=
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      refine ((contMDiffOn_symm_of_mem_maximalAtlas hχ).comp h1 fun v hv => ?_).congr fun v hv => ?_
      · have h2 := hsource ▸ φ.map_target hv
        have h3 : v + c = χ (φ.symm v) := by
          have := φ.right_inv hv
          rw [hφap, ← sub_eq_add_neg, sub_eq_iff_eq_add] at this
          exact this.symm
        show v + c ∈ χ.target
        rw [h3]
        exact χ.map_source h2.1
      · simp [φ, φ₀, χ, Homeomorph.addRight]
  refine ⟨φ, LinearMap.range (ι : F →ₗ[ℝ] E), hysrc, by simp [hφap, c], ⟨hφm, fun x hx => ?_⟩,
    fun v hv => ?_⟩
  · rw [hsource] at hx
    constructor
    · rintro ⟨a, rfl⟩
      have ha : a ∈ δ.source := hOi ▸ hx.2.1
      refine ⟨δ a - δ y, ?_⟩
      rw [hφap, hc, ← δ.left_inv ha, hw _ (δ.map_source ha)]
      simp [sub_eq_add_neg, δ.left_inv ha]
    · rintro ⟨u, hu⟩
      rw [ContinuousLinearMap.coe_coe, hφap, hc] at hu
      have hx' : χ x = ι (u + δ y) := by rw [map_add, hu]; abel
      have hmem : u + δ y ∈ δ.target := by
        have := hx.2.2.2
        simp only [V, mem_preimage, mem_ofPred_eq, hx'] at this
        simpa [ι] using this
      refine ⟨δ.symm (u + δ y), χ.injOn (hsrc _ (δ.map_target hmem)) hx.1 ?_⟩
      rw [hw _ hmem, hx']
  · obtain ⟨u, rfl⟩ := hv
    have hd1 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) δ.symm (δ y) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (by simp) hδ) (δ.map_source hy)
    have hd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i y) :=
      (contMDiffAt_of_mem_maximalAtlas hφm hysrc).mdifferentiableAt (by simp)
    refine ⟨mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) δ.symm (δ y) u, ?_⟩
    have hdi : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) i y := hi.contMDiff.mdifferentiableAt (by simp)
    have hcomp : ∀ (z : Y), z = y → ∀ (hz : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) i z),
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (φ ∘ i) z =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i z)).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i z) := by
      rintro z rfl hz
      exact mfderiv_comp z hd2 hz
    have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ((φ ∘ i) ∘ δ.symm) (δ y) = ι := by
      have he : (φ ∘ i) ∘ δ.symm =ᶠ[𝓝 (δ y)] fun a => ι a + -c :=
        (δ.open_target.eventually_mem (δ.map_source hy)).mono fun a ha => by
          simp [hφap, hw a ha]
      rw [he.mfderiv_eq, mfderiv_eq_fderiv]
      exact (ι.hasFDerivAt.add_const _).fderiv
    have h2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) (φ ∘ i) (δ.symm (δ y)) := by
      rw [δ.left_inv hy]; exact hd2.comp y hdi
    rw [mfderiv_comp (δ y) h2 hd1] at h1
    rw [hcomp _ (δ.left_inv hy) (by rw [δ.left_inv hy]; exact hdi)] at h1
    have h3 := congrArg (fun A : F →L[ℝ] E => A u) h1
    revert h3
    rw [δ.left_inv hy]
    exact fun h3 => h3

/-- In a chart that straightens an embedded submanifold, the vectors of the subspace come from
tangent vectors of the submanifold. -/
theorem exists_mfderiv_eq_of_isStraightened
    (hi : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i) {φ : OpenPartialHomeomorph M E}
    {L : Submodule ℝ E} (hφ : IsStraightened φ L (range i)) {y : E} (hy : y ∈ φ.target)
    (hyL : y ∈ L) {v : E} (hv : v ∈ L) :
    ∃ (a : Y) (w : TangentSpace 𝓘(ℝ, F) a), i a = φ.symm y ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i a w := by
  obtain ⟨a, ha⟩ := (hφ.2 _ (φ.map_target hy)).2 (by rw [φ.right_inv hy]; exact hyL)
  obtain ⟨ψ, K, hxψ, -, hψ, hK⟩ := exists_isStraightened_range hi a
  rw [ha] at hxψ
  have hy' : y ∈ chartOverlap φ ψ := ⟨hy, hxψ⟩
  have hmem : fderiv ℝ (ψ ∘ φ.symm) y v ∈ K := by
    have hd : HasFDerivAt (ψ ∘ φ.symm) (fderiv ℝ (ψ ∘ φ.symm) y) y :=
      (((contDiffOn_chartChange hφ.1 hψ.1).contDiffAt
        ((isOpen_chartOverlap φ ψ).mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hsl := hasDerivAt_iff_tendsto_slope.1
      (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
    refine (Submodule.closed_of_finiteDimensional K).mem_of_tendsto hsl ?_
    have hev : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ chartOverlap φ ψ :=
      hline.continuousAt.eventually_mem
        ((isOpen_chartOverlap φ ψ).mem_nhds (by simpa using hy'))
    have hin : ∀ t : ℝ, y + t • v ∈ chartOverlap φ ψ → ψ (φ.symm (y + t • v)) ∈ K :=
      fun t ht => (hψ.2 _ ht.2).1 ((hφ.2 _ (φ.map_target ht.1)).2 (by
        rw [φ.right_inv ht.1]; exact L.add_mem hyL (L.smul_mem _ hv)))
    filter_upwards [nhdsWithin_le_nhds hev] with t ht
    simp only [slope, vsub_eq_sub, Function.comp_apply, zero_smul, add_zero, SetLike.mem_coe]
    exact K.smul_mem _ (K.sub_mem (hin t ht)
      (by simpa using hin 0 (by simpa using hy')))
  obtain ⟨w, hw⟩ := hK _ hmem
  refine ⟨a, w, ha, ?_⟩
  have hms : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
    mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (by simp) hφ.1) hy
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ.symm y) :=
    (contMDiffAt_of_mem_maximalAtlas hψ.1 hxψ).mdifferentiableAt (by simp)
  have h1 : fderiv ℝ (ψ ∘ φ.symm) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y hmd hms]; rfl
  have hinj := (mdifferentiable_of_mem_maximalAtlas hψ.1).mfderiv_injective hxψ
  refine (hinj ?_).symm
  rw [← h1, ← hw, ha]

/-- A compact manifold with a compact embedded submanifold embeds in a Euclidean space as a
target for compactness. -/
theorem exists_isStripTarget [T2Space M] [CompactSpace M] [CompactSpace Y]
    (hi : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i) :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)),
      IsStripTarget (E := E) (range i) (∅ : Set M) e := by
  obtain ⟨N, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := M)
  refine ⟨N, e, he, hemb, hinj, (isCompact_range hi.isEmbedding.continuous).isClosed,
    isClosed_empty, by simp, ?_, fun _ hx => hx.elim, fun _ hx => hx.2.elim⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨φ, L, h1, h2, h3, -⟩ := exists_isStraightened_range hi y
  exact ⟨φ, L, h1, h2, h3⟩

end Symplectic.GromovCompactness
