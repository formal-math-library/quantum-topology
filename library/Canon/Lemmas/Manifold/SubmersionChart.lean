/-
Charts adapted to a map with surjective differential.
-/
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Charts adapted to submersions

For a manifold `M` without boundary, modelled on a finite-dimensional space:

* `Manifold.exists_openPartialHomeomorph_of_bijective_fderiv`: a map to a normed space whose
  derivative in the chart at `p` is bijective is, near `p`, a chart with smooth inverse;
* `Manifold.exists_submersionChart`: near a point where a smooth map `f : M → N` has surjective
  differential, `M` has a chart `q ↦ (P q, ψ (f q))` with values in `ℝᵏ × E`, for the preferred
  chart `ψ` of `N` at `f p`;
* `Manifold.exists_contMDiffAt_section_of_surjective_mfderiv`: such a map has a smooth local
  section through `p`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- A map to a finite-dimensional space that is smooth near `p`, with bijective derivative in the
chart at `p`, agrees near `p` with an open partial homeomorphism that is smooth both ways. -/
theorem exists_openPartialHomeomorph_of_bijective_fderiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : M → V} {p : M} {U : Set M}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContMDiffOn J 𝓘(ℝ, V) ∞ f U)
    (hb : Bijective (fderiv ℝ (f ∘ (extChartAt J p).symm) (extChartAt J p p))) :
    ∃ e : OpenPartialHomeomorph M V, p ∈ e.source ∧ e.source ⊆ U ∩ (extChartAt J p).source ∧
      (∀ y ∈ e.source, e y = f y) ∧ ContMDiffOn J 𝓘(ℝ, V) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, V) J ∞ e.symm e.target := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  set G : F → V := f ∘ (extChartAt J p).symm with hG
  set c : OpenPartialHomeomorph M F :=
    { toPartialEquiv := extChartAt J p
      open_source := isOpen_extChartAt_source p
      open_target := isOpen_extChartAt_target p
      continuousOn_toFun := continuousOn_extChartAt p
      continuousOn_invFun := continuousOn_extChartAt_symm p } with hc
  set W : Set F := c.target ∩ c.symm ⁻¹' U with hW
  have hWo : IsOpen W := c.symm.isOpen_inter_preimage hU
  have hpW : extChartAt J p p ∈ W :=
    ⟨c.map_source (mem_extChartAt_source p),
      by rw [mem_preimage, show c.symm (extChartAt J p p) = p from extChartAt_to_inv p]; exact hp⟩
  have hGW : ContDiffOn ℝ ∞ G W :=
    (hf.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left) fun z hz => hz.2).contDiffOn
  have hGat : ∀ z ∈ W, ContDiffAt ℝ ∞ G z := fun z hz =>
    hGW.contDiffAt (hWo.mem_nhds hz)
  -- where the derivative is invertible
  set W' : Set F := W ∩ fderiv ℝ G ⁻¹' range ((↑) : (F ≃L[ℝ] V) → F →L[ℝ] V) with hW'
  have hW'o : IsOpen W' :=
    (hGW.continuousOn_fderiv_of_isOpen hWo (by simp)).isOpen_inter_preimage hWo
      ContinuousLinearEquiv.isOpen
  obtain ⟨L, hL⟩ : ∃ L : F ≃L[ℝ] V, (L : F →L[ℝ] V) = fderiv ℝ G (extChartAt J p p) :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), by ext v; rfl⟩
  have hd : HasFDerivAt G (L : F →L[ℝ] V) (extChartAt J p p) := by
    rw [hL]; exact ((hGat _ hpW).differentiableAt (by simp)).hasFDerivAt
  set d := ((hGat _ hpW).toOpenPartialHomeomorph G hd (by simp)).restrOpen W' hW'o with hdd
  have hdc : (d : F → V) = G := rfl
  have hdinv : ContDiffOn ℝ ∞ d.symm d.target := by
    intro w hw
    have hmem := d.map_target hw
    obtain ⟨L', hL'⟩ := hmem.2.2
    have hd' : HasFDerivAt (d : F → V) (L' : F →L[ℝ] V) (d.symm w) := by
      rw [hdc, hL']; exact ((hGat _ hmem.2.1).differentiableAt (by simp)).hasFDerivAt
    exact (d.contDiffAt_symm hw hd' (hdc ▸ hGat _ hmem.2.1)).contDiffWithinAt
  refine ⟨c.trans d, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨mem_extChartAt_source p,
      (hGat _ hpW).mem_toOpenPartialHomeomorph_source hd (by simp), hpW, ⟨L, hL⟩⟩
  · rintro y ⟨hy, -, hy', -⟩
    refine ⟨?_, hy⟩
    have h := hy'.2
    exact (congrArg (· ∈ U) (c.left_inv hy)).mp h
  · rintro y ⟨hy, -⟩
    show G (c y) = f y
    exact congrArg f (c.left_inv hy)
  · have h1 : ContMDiffOn J 𝓘(ℝ, F) ∞ c (c.trans d).source :=
      (contMDiffOn_extChartAt (x := p)).mono fun y hy => by
        rw [← extChartAt_source (I := J)]; exact hy.1
    exact (contMDiffOn_iff_contDiffOn.2 (hGW.congr fun z _ => congrFun hdc z)).comp h1
      fun y hy => hy.2.2.1
  · exact ((contMDiffOn_extChartAt_symm p).mono Subset.rfl).comp
      (contMDiffOn_iff_contDiffOn.2 hdinv |>.mono fun w hw => hw.1) fun w hw => hw.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Near a point `p` where a smooth map `f` has surjective differential there is a chart whose
first component is linear in the chart at `p` and whose second component is `f` read in the chart
at `f p`. -/
theorem exists_submersionChart {f : M → N} (hf : ContMDiff J I ∞ f) {p : M}
    (hsurj : Surjective (mfderiv J I f p)) :
    ∃ (P : F →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ E)))
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ E)) × E)),
      p ∈ e.source ∧ e.source ⊆ (extChartAt J p).source ∧
      e.source ⊆ f ⁻¹' (extChartAt I (f p)).source ∧
      (∀ y ∈ e.source, e y = (P (extChartAt J p y), extChartAt I (f p) (f y))) ∧
      ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ E)) × E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ E)) × E) J ∞
        e.symm e.target := by
  have hm : MDifferentiableAt J I f p := (hf p).mdifferentiableAt (by simp)
  set D : F →L[ℝ] E := fderiv ℝ (writtenInExtChartAt J I p f) (extChartAt J p p) with hD
  have hDm : mfderiv J I f p = D := by
    rw [hm.mfderiv, fderivWithin_of_mem_nhds (by simp [J.range_eq_univ])]
  have hDs : Surjective D := fun w => let ⟨v, hv⟩ := hsurj w; ⟨v, hDm ▸ hv⟩
  have hdim : finrank ℝ F = finrank ℝ F - finrank ℝ E + finrank ℝ E :=
    (Nat.sub_add_cancel (LinearMap.finrank_le_finrank_of_surjective
      (f := (D : F →ₗ[ℝ] E)) hDs)).symm
  obtain ⟨P, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective hdim hDs
  set U : Set M := (extChartAt J p).source ∩ f ⁻¹' (extChartAt I (f p)).source with hU
  have hUo : IsOpen U :=
    (isOpen_extChartAt_source p).inter ((isOpen_extChartAt_source (f p)).preimage hf.continuous)
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, mem_extChartAt_source (f p)⟩
  set g : M → EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ E)) × E :=
    fun y => (P (extChartAt J p y), extChartAt I (f p) (f y)) with hg
  have hgU : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ E)) × E) ∞ g U := by
    refine ContMDiffOn.prodMk_space ?_ ?_
    · refine P.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := p)).mono fun y hy => ?_)
      rw [← extChartAt_source (I := J)]; exact hy.1
    · refine (contMDiffOn_extChartAt (x := f p)).comp hf.contMDiffOn fun y hy => ?_
      rw [← extChartAt_source (I := I)]; exact hy.2
  have hgd : fderiv ℝ (g ∘ (extChartAt J p).symm) (extChartAt J p p) = P.prod D := by
    have h1 : (g ∘ (extChartAt J p).symm) =ᶠ[𝓝 (extChartAt J p p)]
        fun z => (P z, writtenInExtChartAt J I p f z) := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with z hz
      simp only [g, comp_apply, writtenInExtChartAt, (extChartAt J p).right_inv hz]
    have h2 : DifferentiableAt ℝ (writtenInExtChartAt J I p f) (extChartAt J p p) :=
      hm.2.differentiableAt (by simp [J.range_eq_univ])
    rw [h1.fderiv_eq]
    exact (P.hasFDerivAt.prodMk h2.hasFDerivAt).fderiv
  obtain ⟨e, hpe, hes, hev, he, hei⟩ :=
    exists_openPartialHomeomorph_of_bijective_fderiv (f := g) hUo hpU hgU
      (by rw [hgd, ← hT]; exact T.bijective)
  exact ⟨P, e, hpe, fun y hy => (hes hy).2, fun y hy => (hes hy).1.2, hev, he, hei⟩

/-- A smooth map with surjective differential at `p` has a smooth local section through `p`. -/
theorem exists_contMDiffAt_section_of_surjective_mfderiv {f : M → N} (hf : ContMDiff J I ∞ f)
    {p : M} (hsurj : Surjective (mfderiv J I f p)) :
    ∃ g : N → M, g (f p) = p ∧ (∀ᶠ y in 𝓝 (f p), ContMDiffAt I J ∞ g y) ∧
      ∀ᶠ y in 𝓝 (f p), f (g y) = y := by
  obtain ⟨P, e, hpe, -, hef, hev, -, hei⟩ := exists_submersionChart hf hsurj
  refine ⟨fun y => e.symm (P (extChartAt J p p), extChartAt I (f p) y), ?_, ?_, ?_⟩
  · show e.symm (P (extChartAt J p p), extChartAt I (f p) (f p)) = p
    rw [← hev p hpe, e.left_inv hpe]
  · set S : Set N := (extChartAt I (f p)).source ∩
      (fun y => (P (extChartAt J p p), extChartAt I (f p) y)) ⁻¹' e.target
    have hSo : IsOpen S := (continuousOn_const.prodMk (continuousOn_extChartAt (f p)))
      |>.isOpen_inter_preimage (isOpen_extChartAt_source _) e.open_target
    have hfS : f p ∈ S := ⟨mem_extChartAt_source _, by
      rw [mem_preimage, ← hev p hpe]; exact e.map_source hpe⟩
    filter_upwards [hSo.mem_nhds hfS] with y hy
    refine (hei.contMDiffAt (e.open_target.mem_nhds hy.2)).comp y
      (contMDiffAt_const.prodMk_space (contMDiffAt_extChartAt' ?_))
    rw [← extChartAt_source (I := I)]; exact hy.1
  · have hc : ContinuousAt (fun y => (P (extChartAt J p p), extChartAt I (f p) y)) (f p) :=
      continuousAt_const.prodMk (continuousAt_extChartAt _)
    have hmem : ∀ᶠ y in 𝓝 (f p), (P (extChartAt J p p), extChartAt I (f p) y) ∈ e.target :=
      hc.preimage_mem_nhds (by rw [← hev p hpe]; exact e.open_target.mem_nhds (e.map_source hpe))
    filter_upwards [hmem, extChartAt_source_mem_nhds (I := I) (f p)] with y hy hys
    have h1 := hev _ (e.map_target hy)
    rw [e.right_inv hy] at h1
    exact (extChartAt I (f p)).injOn (hef (e.map_target hy)) hys (congrArg Prod.snd h1).symm

end Manifold
