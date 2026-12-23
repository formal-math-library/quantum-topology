/-
Implanting families of diffeomorphisms through a chart at the boundary of a manifold.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Local
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Isotopies inside one chart at the boundary

Let `Θ` be a family of diffeomorphisms of the model vector space of a manifold with boundary
which starts at the identity, is supported in an open set and fixes the frontier of the model (the
boundary of the half-space).  It preserves the model, and read through a chart whose target
contains the part of the open set in the model it gives an ambient isotopy of the manifold which
fixes every point of the boundary.

## Main results

* `Skein.mem_range_of_isSupportedFamily`: the family preserves the model.
* `Skein.isotopyCarriesFixing_of_isSupportedFamily`: moving a set inside one chart with the
  boundary fixed.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {O : Set E}
  {Θ : ℝ → E → E}

/-- A family of diffeomorphisms which starts at the identity and fixes the frontier of the model
of a manifold with boundary preserves the model. -/
theorem mem_range_of_isSupportedFamily (hΘ : Manifold.IsSupportedFamily O Θ)
    (hfix : ∀ t, ∀ y ∈ frontier (range I), Θ t y = y) (t : ℝ) {y : E} (hy : y ∈ range I) :
    Θ t y ∈ range I := by
  by_cases hyf : y ∈ frontier (range I)
  · rwa [hfix t y hyf]
  have hyi : y ∈ interior (range I) := by
    by_contra h
    exact hyf ⟨subset_closure hy, h⟩
  have hc : Continuous fun s => Θ s y :=
    hΘ.1.continuous.comp (continuous_id.prodMk continuous_const)
  have key : {s | Θ s y ∈ interior (range I)} = {s | Θ s y ∈ range I} := by
    refine Subset.antisymm (fun s hs => ?_) fun s hs => ?_
    · show Θ s y ∈ range I
      exact interior_subset hs
    · by_contra h
      have hf : Θ s y ∈ frontier (range I) := ⟨subset_closure hs, h⟩
      have e : Θ s y = y := (hΘ.bijective s).1 (hfix s _ hf)
      exact hyf (e ▸ hf)
  have hcl : IsClopen {s | Θ s y ∈ range I} :=
    ⟨I.isClosed_range.preimage hc, key ▸ isOpen_interior.preimage hc⟩
  have hu := hcl.eq_univ ⟨0, by
    show Θ 0 y ∈ range I
    rwa [hΘ.2.1]⟩
  have ht : t ∈ {s | Θ s y ∈ range I} := by
    rw [hu]
    exact mem_univ t
  exact ht

variable [T2Space M] [IsManifold I ∞ M]

open Classical in
/-- **Implanting a family of diffeomorphisms through a chart at the boundary.** -/
theorem contMDiff_extChartAt_implant (p₀ : M) (hΘ : Manifold.IsSupportedFamily O Θ)
    (hO : O ∩ range I ⊆ (extChartAt I p₀).target)
    (hfix : ∀ t, ∀ y ∈ frontier (range I), Θ t y = y) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M =>
      if z.2 ∈ (extChartAt I p₀).source then
        (extChartAt I p₀).symm (Θ z.1 (extChartAt I p₀ z.2)) else z.2 := by
  obtain ⟨C, hC, hCO, hid⟩ := hΘ.2.2.2
  set κ := extChartAt I p₀ with hκ
  have hmaps : ∀ t, ∀ y ∈ κ.target, Θ t y ∈ κ.target := fun t y hy => by
    by_cases hyO : y ∈ O
    · exact hO ⟨(hΘ.mem_iff t y).2 hyO, mem_range_of_isSupportedFamily hΘ hfix t
        (extChartAt_target_subset_range p₀ hy)⟩
    · rwa [hΘ.eq_of_notMem t hyO]
  have hsrc : IsOpen κ.source := isOpen_extChartAt_source p₀
  have hcl : IsClosed (κ.symm '' (C ∩ range I)) :=
    ((hC.inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm p₀).mono fun y hy => hO ⟨hCO hy.1, hy.2⟩)).isClosed
  intro z
  by_cases hz : z.2 ∈ κ.source
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun z : ℝ × M => κ z.2)
        (univ ×ˢ κ.source) := by
      refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p₀)).comp contMDiff_snd.contMDiffOn
        fun w hw => ?_
      have := hw.2
      rwa [hκ, extChartAt_source] at this
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun z : ℝ × M => (z.1, κ z.2))
        (univ ×ˢ κ.source) := contMDiff_fst.contMDiffOn.prodMk_space h1
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun z : ℝ × M => Θ z.1 (κ z.2))
        (univ ×ˢ κ.source) := hΘ.1.contMDiff.comp_contMDiffOn h2
    have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => κ.symm (Θ z.1 (κ z.2)))
        (univ ×ˢ κ.source) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p₀).comp h3 fun w hw =>
        hmaps _ _ (κ.map_source hw.2)
    have hmem : (univ : Set ℝ) ×ˢ κ.source ∈ 𝓝 z :=
      (isOpen_univ.prod hsrc).mem_nhds ⟨mem_univ _, hz⟩
    refine (h4.contMDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w hw
    rw [if_pos hw.2]
  · have hz' : z.2 ∉ κ.symm '' (C ∩ range I) := by
      rintro ⟨y, hy, e⟩
      exact hz (e ▸ κ.map_target (hO ⟨hCO hy.1, hy.2⟩))
    have hmem : (univ : Set ℝ) ×ˢ (κ.symm '' (C ∩ range I))ᶜ ∈ 𝓝 z :=
      (isOpen_univ.prod hcl.isOpen_compl).mem_nhds ⟨mem_univ _, hz'⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w hw
    split_ifs with hws
    · have hwC : κ w.2 ∉ C := fun h => hw.2 ⟨κ w.2, ⟨h, extChartAt_target_subset_range p₀
        (κ.map_source hws)⟩, κ.left_inv hws⟩
      rw [hid _ _ hwC, κ.left_inv hws]
    · rfl

/-- **Moving a set inside one chart, with the boundary fixed.**  Let `Θ` be a family of
diffeomorphisms of the model space supported in `O`, whose part in the model lies in the chart at
`p₀`, which fixes the frontier of the model.  If for every `a ∈ A` either `f a` lies in the chart
and `f' a` is its image under the diffeomorphism of the time `1` read in the chart, or `f' a = f a`
and that diffeomorphism does not move `f a`, then `f` is carried to `f'` by an isotopy which fixes
the boundary. -/
theorem isotopyCarriesFixing_of_isSupportedFamily {α : Type*} (p₀ : M)
    (hΘ : Manifold.IsSupportedFamily O Θ) (hO : O ∩ range I ⊆ (extChartAt I p₀).target)
    (hfix : ∀ t, ∀ y ∈ frontier (range I), Θ t y = y) {A : Set α} {f f' : α → M}
    (h : ∀ a ∈ A, (f a ∈ (extChartAt I p₀).source →
        f' a = (extChartAt I p₀).symm (Θ 1 (extChartAt I p₀ (f a)))) ∧
      (f a ∉ (extChartAt I p₀).source → f' a = f a)) :
    IsotopyCarriesFixing I (I.boundary M) A f f' := by
  classical
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hfix' : ∀ t, ∀ y ∈ frontier (range I), Θ' t y = y := fun t y hy => by
    have := (hinv t y).1
    rwa [hfix t y hy] at this
  have hs := contMDiff_extChartAt_implant p₀ hΘ hO hfix
  have hs' := contMDiff_extChartAt_implant p₀ hΘ' hO hfix'
  obtain ⟨C, hC, hCO, hid⟩ := hΘ.2.2.2
  set κ := extChartAt I p₀ with hκ
  have hmaps : ∀ {Ξ : ℝ → E → E}, Manifold.IsSupportedFamily O Ξ →
      (∀ t, ∀ y ∈ frontier (range I), Ξ t y = y) → ∀ t, ∀ y ∈ κ.target, Ξ t y ∈ κ.target :=
    fun {Ξ} hΞ hf t y hy => by
      by_cases hyO : y ∈ O
      · exact hO ⟨(hΞ.mem_iff t y).2 hyO, mem_range_of_isSupportedFamily hΞ hf t
          (extChartAt_target_subset_range p₀ hy)⟩
      · rwa [hΞ.eq_of_notMem t hyO]
  -- the implants are inverse to each other
  have hinv2 : ∀ {Ξ Ξ' : ℝ → E → E}, Manifold.IsSupportedFamily O Ξ →
      (∀ t, ∀ y ∈ frontier (range I), Ξ t y = y) → (∀ t y, Ξ' t (Ξ t y) = y) → ∀ (t : ℝ) (x : M),
      (if (if x ∈ κ.source then κ.symm (Ξ t (κ x)) else x) ∈ κ.source then
        κ.symm (Ξ' t (κ (if x ∈ κ.source then κ.symm (Ξ t (κ x)) else x)))
        else (if x ∈ κ.source then κ.symm (Ξ t (κ x)) else x)) = x := by
    intro Ξ Ξ' hΞ hf hl t x
    by_cases hx : x ∈ κ.source
    · have h1 := hmaps hΞ hf t _ (κ.map_source hx)
      rw [if_pos hx, if_pos (κ.map_target h1), κ.right_inv h1, hl, κ.left_inv hx]
    · rw [if_neg hx, if_neg hx]
  refine ⟨
    { toFun := fun z => (z.1, if z.2 ∈ κ.source then κ.symm (Θ z.1 (κ z.2)) else z.2)
      invFun := fun z => (z.1, if z.2 ∈ κ.source then κ.symm (Θ' z.1 (κ z.2)) else z.2)
      left_inv := fun z => Prod.ext rfl (hinv2 hΘ hfix (fun t y => (hinv t y).1) z.1 z.2)
      right_inv := fun z => Prod.ext rfl (hinv2 hΘ' hfix' (fun t y => (hinv t y).2) z.1 z.2)
      contMDiff_toFun := contMDiff_fst.prodMk hs
      contMDiff_invFun := contMDiff_fst.prodMk hs' },
    fun _ => rfl, fun x => Prod.ext rfl ?_, ⟨κ.symm '' (C ∩ range I), ?_, fun t x hx =>
      Prod.ext rfl ?_⟩, fun t x hx => Prod.ext rfl ?_, fun a ha => Prod.ext rfl ?_⟩
  · show (if x ∈ κ.source then κ.symm (Θ 0 (κ x)) else x) = x
    split_ifs with hx
    · rw [hΘ.2.1, κ.left_inv hx]
    · rfl
  · exact (hC.inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm p₀).mono fun y hy => hO ⟨hCO hy.1, hy.2⟩)
  · show (if x ∈ κ.source then κ.symm (Θ t (κ x)) else x) = x
    split_ifs with hxs
    · have hwC : κ x ∉ C := fun h => hx ⟨κ x, ⟨h, extChartAt_target_subset_range p₀
        (κ.map_source hxs)⟩, κ.left_inv hxs⟩
      rw [hid _ _ hwC, κ.left_inv hxs]
    · rfl
  · show (if x ∈ κ.source then κ.symm (Θ t (κ x)) else x) = x
    split_ifs with hxs
    · have hxf : κ x ∈ frontier (range I) := by
        have hsrc : x ∈ (chartAt H p₀).source := by rwa [hκ, extChartAt_source] at hxs
        refine ⟨subset_closure (extChartAt_target_subset_range p₀ (κ.map_source hxs)), fun hi => ?_⟩
        have h1 := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := I) (n := ∞) (by simp)
          (chart_mem_atlas H p₀) hsrc).2
        refine (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (h1 ?_) hx
        show κ x ∈ interior κ.target
        rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hi)]
        exact extChartAt_target_mem_nhdsWithin' hxs
      rw [hfix _ _ hxf, κ.left_inv hxs]
    · rfl
  · show (if f a ∈ κ.source then κ.symm (Θ 1 (κ (f a))) else f a) = f' a
    split_ifs with hfa
    · exact ((h a ha).1 hfa).symm
    · exact ((h a ha).2 hfa).symm

end Skein
