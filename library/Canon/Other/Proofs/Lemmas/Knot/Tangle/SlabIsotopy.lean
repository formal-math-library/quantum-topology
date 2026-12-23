import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels

/-!
# Isotopies of the slab supported in a chart

A supported diffeotopy of space extends along a chart of the open slab by the identity. The
extension carries slab bands to homotopic bands and a local model in the chart to the model in the
composite chart.

## Main results

* `Canon.IsSlabChart.comp_supported`, `Canon.IsSlabChart.exists_homotopic_push`
* `Canon.IsSlabModel.exists_comp`
-/

noncomputable section

open scoped ContDiff Manifold
open Set Filter Function Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {φ φ' G : E → E} {S : Set E} {K : Set (E × E)}

/-- The image of a framed point under a map of space. -/
def pushFramedPoint (ψ : E → E) (x : E × E) : E × E := (ψ x.1, fderiv ℝ ψ x.1 x.2)

/-- Where a map is locally the identity, framed points stay. -/
lemma pushFramedPoint_eq_self {ψ : E → E} {x : E × E} (h : ψ =ᶠ[𝓝 x.1] id) :
    pushFramedPoint ψ x = x := by
  rw [pushFramedPoint, h.fderiv_eq, h.self_of_nhds, fderiv_id]
  rfl

namespace IsSlabChart

/-- The differentials of a chart are bijective. -/
lemma bijective_fderiv (h : IsSlabChart φ) (q : E) : Bijective (fderiv ℝ φ q) :=
  (LinearMap.equivOfDetNeZero (fderiv ℝ φ q).toLinearMap (h.det_pos q).ne').bijective

/-- Extensions along a chart keep the open slab. -/
lemma extendById_mem_slab (h : IsSlabChart φ) (f : E → E) {x : E} (hx : x 2 ∈ Ioo (0 : ℝ) 1) :
    extendById φ f x 2 ∈ Ioo (0 : ℝ) 1 := by
  by_cases hr : x ∈ range φ
  · obtain ⟨q, rfl⟩ := hr
    rw [extendById_apply h.isOpenEmbedding.injective]
    exact h.mem_slab _
  · rwa [extendById, extend_apply' _ _ _ hr]

/-- The extension of a supported family along a chart is smooth. -/
lemma contDiff_extendById (h : IsSlabChart φ) {g : ℝ → E → E} {C : Set E}
    (hg : ContDiff ℝ ∞ fun p : ℝ × E => g p.1 p.2) (hC : IsCompact C)
    (hgC : ∀ s q, q ∉ C → g s q = q) :
    ContDiff ℝ ∞ fun p : ℝ × E => extendById φ (g p.1) p.2 := by
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact Canon.contMDiff_extendById (contMDiff_iff_contDiff.2 h.contDiff) h.isOpenEmbedding
    (fun q => by rw [mfderiv_eq_fderiv]; exact h.bijective_fderiv q) hg hC hgC

/-- A chart composed with the end of a supported diffeotopy is a chart. -/
lemma comp_supported (h : IsSlabChart φ) (hG : IsSupportedDiffeotopic G) :
    IsSlabChart (φ ∘ G) := by
  obtain ⟨g, C, -, hg, -, hg0, rfl, hgi, hgd⟩ := hG
  have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_const.prodMk contDiff_id)
  have hdet : ∀ q, 0 < (fderiv ℝ (g 1) q).det := fun q => by
    have hcont : Continuous fun s => (fderiv ℝ (g s) q).det :=
      ContinuousLinearMap.continuous_det.comp
        ((hg.fderiv (n := ∞) (m := ∞) contDiff_const (by simp)).continuous)
    by_contra! hle
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, by
        rw [show g 0 = id from funext hg0, fderiv_id, ContinuousLinearMap.det]
        simp⟩)
    exact (LinearMap.bot_lt_ker_of_det_eq_zero hs).ne' (LinearMap.ker_eq_bot.2 (hgd s q))
  have hopen : IsOpenMap (g 1) := isOpenMap_iff_nhds_le.2 fun q => by
    have hd : HasStrictFDerivAt (g 1) (fderiv ℝ (g 1) q) q :=
      (hgs 1).contDiffAt.hasStrictFDerivAt (by simp)
    exact (hd.map_nhds_eq_of_equiv (f' := ((LinearMap.equivOfDetNeZero
      (fderiv ℝ (g 1) q).toLinearMap (hdet q).ne').toContinuousLinearEquiv))).ge
  refine ⟨h.isOpenEmbedding.comp (.of_continuous_injective_isOpenMap (hgs 1).continuous (hgi 1)
    hopen), h.contDiff.comp (hgs 1), fun q => ?_, fun q => h.mem_slab _⟩
  rw [fderiv_comp q (h.contDiff.differentiable (by simp) _) ((hgs 1).differentiable (by simp) _),
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (h.det_pos _) (hdet q)

/-- The extension of the end of a supported diffeotopy carries a band to a homotopic band. -/
theorem exists_homotopic_push (h : IsSlabChart φ) (hG : IsSupportedDiffeotopic G)
    (hb : IsSlabBand e γ W) :
    ∃ γ' W', IsSlabBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
      slabFramedPoints γ' W' = pushFramedPoint (extendById φ G) '' slabFramedPoints γ W := by
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd⟩ := hG
  set Ψ : ℝ → E → E := fun s => extendById φ (g s) with hΨ
  have hΨc : ContDiff ℝ ∞ fun p : ℝ × E => Ψ p.1 p.2 := h.contDiff_extendById hg hC hgC
  have hdΨ : ∀ s, Differentiable ℝ (Ψ s) := fun s =>
    (hΨc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hinj : ∀ s, Injective (Ψ s) := injective_extendById h.isOpenEmbedding hgC hgi
  have himm : ∀ s x, Injective (fderiv ℝ (Ψ s) x) := fun s x => by
    have := injective_mfderiv_extendById (contMDiff_iff_contDiff.2 h.contDiff) h.isOpenEmbedding
      (fun q => by rw [mfderiv_eq_fderiv]; exact h.bijective_fderiv q) hg hC hgC hgd s x
    rwa [mfderiv_eq_fderiv] at this
  have hout : ∀ (s : ℝ) (x : E), x 2 ∉ Ioo (0 : ℝ) 1 → Ψ s =ᶠ[𝓝 x] id := fun s x hx => by
    filter_upwards [(hC.image h.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
      (show x ∈ (φ '' C)ᶜ from fun ⟨q, _, hq⟩ => hx (hq ▸ h.mem_slab q))] with y hy
    exact extendById_of_notMem h.isOpenEmbedding hgC hy
  have hend : ∀ i (b : Fin 2), γ (.inl i) ((b : ℕ) : ℝ) 2 ∉ Ioo (0 : ℝ) 1 := fun i b => by
    rw [hb.end_height i b]
    rcases e (i, b) <;> simp [tangleBoundaryPoint]
  have hfix : ∀ (s : ℝ) i (b : Fin 2), Ψ s (γ (.inl i) ((b : ℕ) : ℝ)) = γ (.inl i) ((b : ℕ) : ℝ) :=
    fun s i b => (hout s _ (hend i b)).self_of_nhds
  have hfix' : ∀ (s : ℝ) i (b : Fin 2) (v : E),
      fderiv ℝ (Ψ s) (γ (.inl i) ((b : ℕ) : ℝ)) v = v := fun s i b v => by
    rw [(hout s _ (hend i b)).fderiv_eq, fderiv_id]
    rfl
  have hder : ∀ (s : ℝ) c, ∀ t ∈ slabTimes c,
      derivWithin (fun r => Ψ s (γ c r)) (slabTimes c) t =
        fderiv ℝ (Ψ s) (γ c t) (derivWithin (γ c) (slabTimes c) t) := fun s c t ht =>
    ((hdΨ s _).hasFDerivAt.comp_hasDerivWithinAt t
      (((hb.smooth c).differentiableOn (by simp)) t ht).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_slabTimes c t ht)
  have hD : ContDiff ℝ ∞ fun p : (ℝ × E) × E => fderiv ℝ (Ψ p.1.1) p.1.2 p.2 :=
    ((hΨc.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)).fderiv
      (m := ∞) (contDiff_snd.comp contDiff_fst) (by simp)).clm_apply contDiff_snd
  have hband : ∀ s, IsSlabBand e (fun c t => Ψ s (γ c t))
      fun c t => fderiv ℝ (Ψ s) (γ c t) (W c t) := fun s =>
    { smooth := fun c => (hΨc.comp (contDiff_const.prodMk contDiff_id)).comp_contDiffOn
        (hb.smooth c)
      smooth_field := fun c =>
        hD.comp_contDiffOn ((contDiffOn_const.prodMk (hb.smooth c)).prodMk (hb.smooth_field c))
      periodic := fun i t => by simp only [hb.periodic i t]
      periodic_field := fun i t => by simp only [hb.periodic i t, hb.periodic_field i t]
      independent := fun c t ht => by
        rw [hder s c t ht]
        exact LinearIndependent.pair_iff.2 fun x y hxy =>
          LinearIndependent.pair_iff.1 (hb.independent c t ht) x y
            (himm s (γ c t) (by simpa only [map_add, map_smul, map_zero] using hxy))
      eq_imp := fun c d u hu t ht he => hb.eq_imp c d u hu t ht (hinj s he)
      arc_mem_slab := fun i t ht => h.extendById_mem_slab _ (hb.arc_mem_slab i t ht)
      circle_mem_slab := fun i t => h.extendById_mem_slab _ (hb.circle_mem_slab i t)
      end_height := fun i b => by simp only [hfix]; exact hb.end_height i b
      bottom_strictMono := fun j k hjk => by simp only [hfix]; exact hb.bottom_strictMono hjk
      top_strictMono := fun j k hjk => by simp only [hfix]; exact hb.top_strictMono hjk
      transverse := fun i b => by
        have hmem : ((b : ℕ) : ℝ) ∈ slabTimes (.inl i : Fin a ⊕ Fin l) := by
          fin_cases b <;> simp [slabTimes]
        have := hder s (.inl i) _ hmem
        rw [hfix'] at this
        rw [show Icc (0 : ℝ) 1 = slabTimes (.inl i : Fin a ⊕ Fin l) from rfl, this]
        exact hb.transverse i b
      end_field := fun i b => by simp only [hfix']; exact hb.end_field i b }
  have h0 : Ψ 0 = id := funext fun x => by
    by_cases hx : x ∈ range φ
    · obtain ⟨q, rfl⟩ := hx
      simp [Ψ, extendById_apply h.isOpenEmbedding.injective, hg0]
    · exact extend_apply' _ _ _ hx
  refine ⟨_, _, hband 1, ⟨fun c p => Ψ p.1 (γ c p.2),
    fun c p => fderiv ℝ (Ψ p.1) (γ c p.2) (W c p.2), ⟨fun c => ?_, fun c => ?_, hband⟩,
    fun c t _ => ⟨?_, rfl, rfl⟩⟩, ?_⟩
  · exact hΨc.comp_contDiffOn (contDiffOn_fst.prodMk
      ((hb.smooth c).comp contDiff_snd.contDiffOn fun x hx => hx.2))
  · exact hD.comp_contDiffOn ((contDiffOn_fst.prodMk
      ((hb.smooth c).comp contDiff_snd.contDiffOn fun x hx => hx.2)).prodMk
      ((hb.smooth_field c).comp contDiff_snd.contDiffOn fun x hx => hx.2))
  · simp [h0]
  · rw [slabFramedPoints, slabFramedPoints, image_iUnion]
    exact iUnion_congr fun c => by rw [image_image]; rfl

end IsSlabChart

/-- Charts that agree on the box of the models carry the same models. -/
lemma IsSlabModel.congr (h : IsSlabModel φ S K γ W) (he : EqOn φ φ' Skein.modelBox) :
    IsSlabModel φ' S K γ W := by
  refine ⟨h.framedPoints_eq.trans (congrArg (K ∪ ·) (image_congr fun q hq => ?_)),
    he.image_eq ▸ h.disjoint⟩
  rw [he hq.2, (he.eventuallyEq_of_mem
    (Skein.isOpen_modelBox.mem_nhds hq.2)).fderiv_eq]

/-- The extension of the end of a supported diffeotopy carries a model to the model in the composite
chart. -/
theorem IsSlabModel.exists_comp (hm : IsSlabModel φ' S K γ W) (hφ' : Differentiable ℝ φ')
    (h : IsSlabChart φ) (hG : IsSupportedDiffeotopic G) (hb : IsSlabBand e γ W) :
    ∃ γ' W', IsSlabBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
      IsSlabModel (extendById φ G ∘ φ') S (pushFramedPoint (extendById φ G) '' K) γ' W' := by
  obtain ⟨γ', W', hb', hh, hpts⟩ := h.exists_homotopic_push hG hb
  obtain ⟨g, C, hC, hg, hgC, -, rfl, hgi, -⟩ := hG
  have hd : Differentiable ℝ (extendById φ (g 1)) :=
    ((h.contDiff_extendById hg hC hgC).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  refine ⟨γ', W', hb', hh, ?_, ?_⟩
  · rw [hpts, hm.framedPoints_eq, image_union, image_image]
    refine congrArg₂ (· ∪ ·) rfl (image_congr fun q _ => ?_)
    rw [pushFramedPoint, fderiv_comp q (hd _) (hφ' q)]
    rfl
  · rw [image_comp, show Prod.fst '' (pushFramedPoint (extendById φ (g 1)) '' K) =
      extendById φ (g 1) '' (Prod.fst '' K) by simp only [image_image, pushFramedPoint],
      disjoint_image_iff (injective_extendById h.isOpenEmbedding hgC hgi 1)]
    exact hm.disjoint

end Canon
