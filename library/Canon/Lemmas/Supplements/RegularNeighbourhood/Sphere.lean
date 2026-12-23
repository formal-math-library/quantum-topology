/-
Neighbourhoods in a collar around a subset of the 3-sphere.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.CollarHeight
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Manifold3.WaldhausenSphere
import Canon.FurtherTheorems.SmoothNeighbourhood

/-!
# From the 3-sphere to three-space

A smooth regular neighbourhood of a proper subset of the 3-sphere misses a point, where its function
is largest.  Stereographic projection from the point carries it, and a thin collar around the
subset, to three-space.

## Main results

* `Supplements.RegularNeighbourhood.isSmoothRegularNeighbourhood_preimage`: smooth regular
  neighbourhoods in a chart onto three-space.
* `Supplements.RegularNeighbourhood.isotopic_sphere`: smooth regular neighbourhoods in the
  3-sphere are isotopic to the neighbourhoods in a collar, if this holds in three-space.
-/

noncomputable section

open Filter Function Metric Set Surface Topology
open scoped Manifold ContDiff

namespace Supplements.RegularNeighbourhood

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Collar

variable {M M' S : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace S]
  {X : Set M} {G : S × ℝ → M}

namespace IsCollarAround

/-- A collar around a set that lies in an open part is a collar there. -/
theorem preimage (h : IsCollarAround X G) {j : M' → M} (hj : IsOpenEmbedding j) (hX : X ⊆ range j)
    {G' : S × ℝ → M'} (hG : ∀ z, j (G' z) = G z) : IsCollarAround (j ⁻¹' X) G' where
  isOpenEmbedding := hj.of_comp _ (by convert h.isOpenEmbedding using 1; exact funext hG)
  notMem z hz := h.notMem z (hG z ▸ hz)
  isCompact b := by
    rw [hj.isInducing.isCompact_iff, image_union, image_preimage_eq_of_subset hX, image_image]
    simpa only [hG] using h.isCompact b
  isOpen b := by
    convert (h.isOpen b).preimage hj.continuous using 1
    rw [preimage_union]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hG z).symm⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, hj.injective ((hG z).trans hzy)⟩

omit [TopologicalSpace M] [TopologicalSpace S] in
/-- The parts of a product with the line that lie below a height, as parts over the line. -/
theorem image_below {b : ℝ} {A : Set ℝ} (hA : A ⊆ Iio b) :
    (fun z : S × ℝ => G (z.1, b - Real.exp (-z.2))) '' {z | b - Real.exp (-z.2) ∈ A} =
      G '' {z | z.2 ∈ A} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨⟨s, u⟩, hu, rfl⟩
    have h : b - Real.exp (- -Real.log (b - u)) = u := by
      rw [neg_neg, Real.exp_log (sub_pos.2 (hA hu)), sub_sub_cancel]
    exact ⟨(s, -Real.log (b - u)), (congrArg (· ∈ A) h).mpr hu, congrArg (fun u => G (s, u)) h⟩

omit [TopologicalSpace M] [TopologicalSpace S] in
/-- The part of a collar up to a height, read from the points below a larger height. -/
theorem image_below_le (b a : ℝ) :
    (fun z : S × ℝ => G (z.1, b - Real.exp (-z.2))) '' {z | z.2 ≤ a} =
      G '' {z | z.2 ≤ b - Real.exp (-a)} := by
  have h := image_below (G := G) (b := b) (A := Iic (b - Real.exp (-a)))
    fun u hu => (mem_Iic.1 hu).trans_lt (sub_lt_self b (Real.exp_pos _))
  simpa only [mem_Iic, sub_le_sub_iff_left, Real.exp_le_exp, neg_le_neg_iff] using h

/-- The points of a collar below a height form a collar. -/
theorem below (h : IsCollarAround X G) (b : ℝ) :
    IsCollarAround X fun z : S × ℝ => G (z.1, b - Real.exp (-z.2)) where
  isOpenEmbedding := h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
    ((Homeomorph.subLeft b).isOpenEmbedding.comp
      (Real.isOpenEmbedding_exp.comp (Homeomorph.neg ℝ).isOpenEmbedding)))
  notMem z := h.notMem _
  isCompact a := image_below_le (G := G) b a ▸ h.isCompact _
  isOpen a := by
    have h1 := image_below (G := G) (b := b) (A := Iio (b - Real.exp (-a)))
      fun u hu => (mem_Iio.1 hu).trans (sub_lt_self b (Real.exp_pos _))
    simp only [mem_Iio, sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff] at h1
    exact h1 ▸ h.isOpen _

end IsCollarAround

end Collar

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {e : OpenPartialHomeomorph M E3}

/-- A smooth function that is critical in a chart is critical. -/
theorem mfderiv_eq_zero_of_fderiv_eq_zero (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {r : M → ℝ}
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r) {x : M} (hx : x ∈ e.source)
    (h : fderiv ℝ (r ∘ e.symm) (e x) = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x = 0 := by
  have h1 : r =ᶠ[𝓝 x] (r ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [comp_apply, comp_apply, e.left_inv hy]
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) e x := ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
    (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (r ∘ e.symm) (e x) :=
    (hr.contMDiffAt.comp _ ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx)))).mdifferentiableAt (by simp)
  rw [h1.mfderiv_eq, mfderiv_comp x h3 h2, mfderiv_eq_fderiv, h]
  exact ContinuousLinearMap.zero_comp _

/-- In a chart onto three-space, smooth regular neighbourhoods are smooth regular neighbourhoods. -/
theorem isSmoothRegularNeighbourhood_preimage [IsManifold (𝓡 3) ∞ M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (het : e.target = univ) {X N : Set M}
    (h : IsSmoothRegularNeighbourhood 3 X N) (hN : N ⊆ e.source) :
    IsSmoothRegularNeighbourhood 3 (e.symm ⁻¹' X) (e.symm ⁻¹' N) := by
  obtain ⟨hc, r, ε, hε, hr, hr0, hrX, rfl, hd⟩ := h
  have hsymm : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm := by
    rw [← contMDiffOn_univ, ← het]
    exact contMDiffOn_symm_of_mem_maximalAtlas he
  refine ⟨?_, r ∘ e.symm, ε, hε, hr.comp hsymm, fun _ => hr0 _,
    fun y => hrX _, rfl, fun y hy hyX h => hd _ hy hyX ?_⟩
  · rwa [(e.symm.isOpenEmbedding het).isInducing.isCompact_iff, image_preimage_eq_of_subset]
    rwa [← image_univ, ← het, e.symm_image_target_eq_source]
  · have h' : fderiv ℝ (r ∘ e.symm) y = 0 := by rwa [mfderiv_eq_fderiv] at h
    exact mfderiv_eq_zero_of_fderiv_eq_zero he hr (e.map_target (het ▸ mem_univ y))
      ((e.right_inv (het ▸ mem_univ y)).symm ▸ h')

/-- In a compact manifold, a smooth regular neighbourhood of a proper subset is not everything. -/
theorem ne_univ_of_isSmoothRegularNeighbourhood [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    {X N : Set M} (h : IsSmoothRegularNeighbourhood 3 X N) (hX : X ≠ univ) : N ≠ univ := by
  rintro rfl
  obtain ⟨-, r, ε, hε, hr, hr0, hrX, -, hd⟩ := h
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem X).1 hX
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨y, mem_univ y⟩ hr.continuous.continuousOn
  have hxX : x ∉ X := fun h => hy ((hrX y).1 (((hx (mem_univ y)).trans_eq ((hrX x).2 h)).antisymm
    (hr0 y)))
  refine hd x (mem_univ x) hxX (mfderiv_eq_zero_of_fderiv_eq_zero
    (IsManifold.chart_mem_maximalAtlas x) hr (mem_chart_source E3 x) (IsLocalMax.fderiv_eq_zero ?_))
  refine Eventually.of_forall fun z => ?_
  rw [comp_apply, comp_apply, (chartAt E3 x).left_inv (mem_chart_source E3 x)]
  exact hx (mem_univ _)

end Chart

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The neighbourhoods in the 3-sphere.**  If in three-space the neighbourhoods in collars with
base `S` are isotopic to the smooth regular neighbourhoods, then the same holds in the 3-sphere. -/
theorem isotopic_sphere {S : Type*} [TopologicalSpace S]
    (hS : ∀ (X N : Set E3) (G : S × ℝ → E3), IsCollarAround X G →
      IsSmoothRegularNeighbourhood 3 X N →
        IsotopicWithCompactSupport N (X ∪ G '' {z | z.2 ≤ 0}))
    {X N : Set S3} {G : S × ℝ → S3} (hG : IsCollarAround X G)
    (hN : IsSmoothRegularNeighbourhood 3 X N) (b : ℝ) :
    IsotopicWithCompactSupport N (X ∪ G '' {z | z.2 ≤ b}) := by
  by_cases hX : X = univ
  · obtain ⟨-, r, ε, hε, -, -, hrX, rfl, -⟩ := hN
    have h1 : {x | r x ≤ ε} = univ := eq_univ_of_forall fun x =>
      ((hrX x).2 (hX ▸ mem_univ x)).trans_le hε.le
    rw [h1, hX, univ_union]
    exact IsotopicWithCompactSupport.refl _
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem N).1 (ne_univ_of_isSmoothRegularNeighbourhood hN hX)
  -- a thin part of the collar lies in the neighbourhood
  obtain ⟨c, hc⟩ : ∃ c : ℝ, X ∪ G '' {z | z.2 ≤ c} ⊆ N := by
    obtain ⟨-, r, ε, hε, hr, -, hrX, rfl, -⟩ := hN
    have hmono : ∀ {c c' : ℝ}, c ≤ c' → X ∪ G '' {z | z.2 ≤ c} ⊆ X ∪ G '' {z | z.2 ≤ c'} := fun h =>
      union_subset_union_right X (image_mono fun z hz => le_trans hz h)
    refine exists_subset_nhds_of_isCompact (fun c c' => ⟨min c c', hmono (min_le_left c c'),
      hmono (min_le_right c c')⟩) hG.isCompact fun x hx => ?_
    have hxX : x ∈ X := by
      by_contra hxX
      obtain ⟨z, hz, rfl⟩ := (mem_iInter.1 hx 0).resolve_left hxX
      have h1 := (hG.apply_mem_iff z).1 (mem_iInter.1 hx (z.2 - 1))
      exact absurd h1 (by simp)
    exact mem_of_superset ((isOpen_lt hr.continuous continuous_const).mem_nhds
      (((hrX x).2 hxX).trans_lt hε)) fun y (hy : r y < ε) => hy.le
  -- stereographic projection from a point outside the neighbourhood
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set e : OpenPartialHomeomorph S3 E3 := stereographic' 3 p
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
    IsManifold.subset_maximalAtlas ⟨p, rfl⟩
  have het : e.target = univ := stereographic'_target p
  have hes : N ⊆ e.source := fun x hx => by
    rw [stereographic'_source]
    exact fun h => hp (h ▸ hx)
  have hj : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding het
  have hjr : range e.symm = e.source := by rw [← image_univ, ← het, e.symm_image_target_eq_source]
  have hXN : X ⊆ N := subset_union_left.trans hc
  have hG' : ∀ z : S × ℝ, e.symm (e (G (z.1, c - Real.exp (-z.2)))) =
      G (z.1, c - Real.exp (-z.2)) := fun z =>
    e.left_inv (hes (hc (.inr ⟨_, (sub_lt_self c (Real.exp_pos _)).le, rfl⟩)))
  have h1 := (hS _ _ _ ((hG.below c).preimage hj (hjr ▸ hXN.trans hes) hG')
    (isSmoothRegularNeighbourhood_preimage he het hN hes)).image_of_isOpenEmbedding hj
  rw [image_union, image_preimage_eq_of_subset (hjr ▸ hes),
    image_preimage_eq_of_subset (hjr ▸ hXN.trans hes), image_image] at h1
  simp only [hG'] at h1
  rw [IsCollarAround.image_below_le] at h1
  exact h1.trans (hG.isotopic _ b)

end Supplements.RegularNeighbourhood
