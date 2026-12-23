/-
Tubes about the cone-locus of a chart are glued from basics.
-/
import Canon.Lemmas.Topology.Conical.Generation.Generated

/-!
# Tubes

For a chart `φ`, an open set `O` of the cone-locus and a radius `ε`, the tube `φ (O × {r < ε})` is
glued from basics, as `O` is glued from cells: a cell gives a chart, and a collar of `O` a collar of
the tube, whose slice is the product of the slice with the cone.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.base_shrink_mem_charts`.
* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.tube`.
-/

open Set Filter OpenPartialHomeomorph

noncomputable section

namespace Topology.ConicallySmoothStratifiedSpace

open Conical

variable {X : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts) {m : ℕ}
  {ε : ℝ}

include hφ in
/-- A chart after a diffeomorphism onto an open part of its cone-locus and a bound on the radius is
a chart. -/
theorem base_shrink_mem_charts
    (ρ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin φ.dim)))
    (hs : ρ.source = univ) (hρ : IsSmoothPartialDiffeo ρ) (hε : 0 < ε) :
    (⟨m, φ.link, φ.str, fun z => φ.map (ρ z.1, shrink ε z.2)⟩ :
      BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts := by
  have := X.str.compactSpace_link hφ
  obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_base_shrink ρ hs
    (contDiffOn_univ.1 (hs ▸ hρ.1)) hρ.2 hε
  exact X.str.comp_mem_charts hφ m φ.str (X.str.compactSpace_link hφ) (X.str.rank_lt_of_mem hφ) _
    ((X.str.isStratifiedOpenEmbedding_map hφ).comp hσs) hσ

include hφ in
/-- The tube over an open set of the cone-locus which is glued from cells is glued from basics. -/
theorem IsGluedFromBasics.tube (hε : 0 < ε) {O : Set (EuclideanSpace ℝ (Fin φ.dim))}
    (hO : IsGluedFromCells O) :
    X.IsGluedFromBasics (φ.map '' (O ×ˢ {c | (OpenCone.radius c : ℝ) < ε})) := by
  have := X.str.compactSpace_link hφ
  have hφe := X.str.isOpenEmbedding_map hφ
  induction hO with
  | cell ρ hs hρ =>
    convert IsGluedFromBasics.chart (base_shrink_mem_charts hφ ρ hs hρ hε)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, c⟩, ⟨hp, hc⟩, rfl⟩
      exact ⟨(ρ.symm p, expand ε c), congrArg φ.map (Prod.ext (ρ.right_inv hp) (shrink_expand hc))⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(ρ z.1, shrink ε z.2), ⟨ρ.map_source (hs ▸ mem_univ _), radius_shrink_lt hε z.2⟩, rfl⟩
  | empty =>
    rw [empty_prod, image_empty]
    exact .empty
  | union hd _ _ ih₁ ih₂ =>
    rw [union_prod, image_union]
    exact ih₁.union ih₂ ((disjoint_image_iff hφe.injective).2 (disjoint_prod.2 (.inl hd)))
  | @glue U hU f hf hf' k H hH ρ hρ hs ht hval _ _ _ ih₁ ih₂ ih₃ =>
    have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    let Φ := hφe.toOpenPartialHomeomorph φ.map
    have hΦ : ∀ z, Φ.symm (φ.map z) = z := fun z => Φ.left_inv (mem_univ z)
    let F : X.carrier → ℝ := fun x => f (Φ.symm x).1
    let T : Set (EuclideanSpace ℝ (Fin φ.dim)) → Set X.carrier := fun s =>
      φ.map '' (s ×ˢ {c | (OpenCone.radius c : ℝ) < ε})
    have key : ∀ s : Set ℝ, T U ∩ F ⁻¹' s = T (U ∩ f ⁻¹' s) := fun s => by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩
        refine ⟨z, ⟨⟨hz.1, ?_⟩, hz.2⟩, rfl⟩
        simpa [F, hΦ] using hx
      · rintro ⟨z, ⟨⟨hz, hz'⟩, hc⟩, rfl⟩
        exact ⟨⟨z, ⟨hz, hc⟩, rfl⟩, by simpa [F, hΦ] using hz'⟩
    have hρH : ∀ (t : ℝ) (y : H), (t, y.1) ∈ ρ.source := fun t y => hs ▸ ⟨trivial, y.2⟩
    have hline : IsOpenEmbedding fun w : ℝ × H => ρ (w.1, w.2.1) := by
      refine .of_continuous_injective_isOpenMap (ρ.continuousOn.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun w => hρH w.1 w.2) (fun w w' h => ?_) fun s hs' => ?_
      · have h' := Prod.ext_iff.1 (ρ.injOn (hρH _ _) (hρH _ _) h)
        exact Prod.ext h'.1 (Subtype.ext h'.2)
      · rw [← image_image (g := ρ) (f := fun w : ℝ × H => (w.1, w.2.1))]
        refine ρ.isOpen_image_of_subset_source
          ((IsOpenEmbedding.id.prodMap hH.isOpenEmbedding_subtypeVal).isOpenMap _ hs') ?_
        rintro _ ⟨w, -, rfl⟩
        exact hρH w.1 w.2
    let κ : ℝ × (H × OpenCone φ.link.carrier) → X.carrier :=
      fun w => φ.map (ρ (w.1, w.2.1.1), shrink ε w.2.2)
    have hκ : IsOpenEmbedding κ :=
      hφe.comp ((hline.prodMap (isOpenEmbedding_shrink hε)).comp
        (Homeomorph.prodAssoc ℝ H (OpenCone φ.link.carrier)).symm.isOpenEmbedding)
    have : LocallyCompactSpace H := hH.locallyCompactSpace
    have : ParacompactSpace (H × OpenCone φ.link.carrier) :=
      ConicallySmoothStructure.paracompactSpace_prod_openCone H
    have hcov : ∀ h : H × OpenCone φ.link.carrier, ∃ (n : ℕ) (L : StratifiedSpace.{0})
        (a : ConicallySmoothStructure L)
        (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H × OpenCone φ.link.carrier),
        X.IsSliceChart κ n L a σ ∧ h ∈ range σ := by
      rintro ⟨y, c⟩
      obtain ⟨r, hr, hrH⟩ := Metric.isOpen_iff.1 hH y.1 y.2
      have hmem : ∀ w, univBall y.1 r w ∈ H := fun w =>
        hrH (univBall_target y.1 hr ▸ (univBall y.1 r).map_source
          (univBall_source y.1 r ▸ mem_univ w))
      have hb : IsOpenEmbedding fun w => (⟨univBall y.1 r w, hmem w⟩ : H) :=
        IsOpenEmbedding.of_comp _ hH.isOpenEmbedding_subtypeVal
          ((univBall y.1 r).isOpenEmbedding (univBall_source y.1 r))
      refine ⟨k, φ.link, φ.str, fun z => (⟨univBall y.1 r z.1, hmem z.1⟩, z.2),
        ⟨hb.prodMap IsOpenEmbedding.id, ?_⟩, (0, c), Prod.ext (Subtype.ext (by simp)) rfl⟩
      let ρ' := ((headTail k).toHomeomorph.toOpenPartialHomeomorph.trans
        ((OpenPartialHomeomorph.refl ℝ).prod (univBall y.1 r))).trans ρ
      refine base_shrink_mem_charts hφ ρ' (eq_univ_of_forall fun z => ⟨⟨trivial, trivial, ?_⟩, ?_⟩)
        (((IsSmoothPartialDiffeo.ofEquiv (headTail k)).trans (IsSmoothPartialDiffeo.refl.prod
          ⟨contDiff_univBall.contDiffOn, (univBall_target y.1 hr).symm ▸
            contDiffOn_univBall_symm⟩)).trans hρ) hε
      · exact univBall_source y.1 r ▸ mem_univ _
      · exact hρH _ ⟨_, hmem _⟩
    have hρU : ∀ (t : ℝ) (y : H), ρ (t, y.1) ∈ U ∩ f ⁻¹' Ioo (-1) 1 := fun t y =>
      ht ▸ ρ.map_source (hρH t y)
    refine .glue (hφe.isOpenMap _ (hU.prod (isOpen_lt (NNReal.continuous_coe.comp
      OpenCone.continuous_radius) continuous_const))) F ?_ ?_ (slice hcov hκ) κ
      (isOpenCylinderEmbedding_slice hcov hκ) ?_ (fun t x => ?_) ?_ ?_ ?_
    · refine hf.comp ((continuous_fst.comp_continuousOn Φ.continuousOn_symm).mono ?_) ?_
      · rintro _ ⟨z, -, rfl⟩
        exact Φ.map_source (mem_univ z)
      · rintro _ ⟨z, hz, rfl⟩
        simpa [hΦ] using hz.1
    · rintro _ ⟨z, hz, rfl⟩
      simpa [F, hΦ] using hf' hz.1
    · rw [key]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨(ρ (w.1, w.2.1.1), shrink ε w.2.2), ⟨hρU w.1 w.2.1, radius_shrink_lt hε w.2.2⟩, rfl⟩
      · rintro _ ⟨⟨p, c⟩, ⟨hp, hc⟩, rfl⟩
        have hp' : p ∈ ρ.target := ht ▸ hp
        have hy : ρ.symm p ∈ univ ×ˢ H := hs ▸ ρ.map_target hp'
        exact ⟨((ρ.symm p).1, ⟨(ρ.symm p).2, hy.2⟩, expand ε c),
          congrArg φ.map (Prod.ext (ρ.right_inv hp') (shrink_expand hc))⟩
    · show f (Φ.symm (φ.map _)).1 = _
      rw [hΦ]
      exact hval _ (hρH t x.1)
    · rw [key]; exact ih₁
    · rw [key]; exact ih₂
    · rw [key]; exact ih₃
  | sequential U hU _ ih =>
    rw [iUnion_prod_const, image_iUnion]
    exact .sequential _ (fun i j hij => image_mono (prod_mono_left (hU hij))) ih

end Topology.ConicallySmoothStratifiedSpace
