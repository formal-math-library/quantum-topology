/-
Deformations of stable curves compose; the neighbourhoods of a curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# The neighbourhoods of a stable curve

An isomorphism is a deformation of dilatation zero, and deformations compose: a curve within
`(K', δ)` of a curve `D` within `(K, ε)` of `C` is within `(K, (ε + δ) / (1 - ε δ))` of `C`, for
`K'` the image of `K` in `D`.  So being within `(K, ε)` depends only on the classes, and the
classes of the curves strictly within `(K, ε)` of `C` form an open set: these sets are the
neighbourhoods of `C` in the moduli space.

## Main results

* `isDeformationWithin_of_isNodalIso`, `exists_isDeformationWithin_comp`,
  `isDeformationWithin_of_mk_eq`.
* `isOpen_setOf_isDeformationWithin`, `nhds_hasBasis`: the neighbourhoods.
* `tendsto_mk_iff`: convergence to a class.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C D E : StableNodalCurve g n}

/-- An isomorphism carries the branches onto the branches. -/
theorem IsNodalIso.mem_branchSet_iff {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (h : IsNodalIso C D e) {x : C.carrier} : e.toEquiv x ∈ D.branchSet ↔ x ∈ C.branchSet := by
  rw [Moduli.mem_branchSet_iff, Moduli.mem_branchSet_iff, ← h.1]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hx
    exact ⟨z, hz, e.toEquiv.injective hyx ▸ hy⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨_, mem_image_of_mem _ hz, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- **An isomorphism is a deformation of dilatation zero.** -/
theorem isDeformationWithin_of_isNodalIso {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (h : IsNodalIso C D e) (K : Set C.carrier) {ε : ℝ} (hε : 0 ≤ ε) :
    C.IsDeformationWithin K ε D := by
  let F : C(D.carrier, C.Glued) :=
    ⟨fun y => C.toGlued (e.toEquiv.symm y),
      (continuous_toGlued C).comp e.mdifferentiable_invFun.continuous⟩
  have hF : ∀ k, F (D.node k).1 = F (D.node k).2 := fun k => by
    refine toGlued_eq_of_mem_nodePairs ?_
    obtain ⟨z, hz, hzk⟩ := h.1.ge ⟨k, rfl⟩
    have := congrArg (Sym2.map e.toEquiv.symm) hzk
    rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id] at this
    exact (this.trans (Sym2.map_mk _ _ _)) ▸ hz
  have key : ∀ y, D.toGlued y ∈ D.nodeSet ↔ C.toGlued (e.toEquiv.symm y) ∈ C.nodeSet :=
    fun y => by
    rw [toGlued_mem_nodeSet_iff, toGlued_mem_nodeSet_iff]
    simpa using h.mem_branchSet_iff (x := e.toEquiv.symm y)
  have hinj : Injective (liftGlued D F hF) := fun p q hpq => by
    obtain ⟨a, rfl⟩ := surjective_toGlued D p
    obtain ⟨b, rfl⟩ := surjective_toGlued D q
    rcases toGlued_eq_iff.1 hpq with h' | h'
    · rw [e.toEquiv.symm.injective h']
    · refine toGlued_eq_of_mem_nodePairs ?_
      simpa [h.1] using mem_image_of_mem (Sym2.map e.toEquiv) h'
  refine ⟨liftGlued D F hF, fun p => ?_, fun i => ?_, fun q hq => ?_, hinj.injOn, fun p hp => ?_,
    univ, e.toEquiv, isOpen_univ, subset_univ _,
    (contMDiff_real_of_mdifferentiable e.mdifferentiable_toFun).contMDiffOn,
    fun x _ => congrArg C.toGlued (e.toEquiv.symm_apply_apply x),
    hasDilatationLE_of_isOpenEmbedding e.mdifferentiable_toFun
      (biholHomeomorph e).isOpenEmbedding K hε⟩
  · obtain ⟨x, rfl⟩ := surjective_toGlued C p
    exact ⟨D.toGlued (e.toEquiv x), congrArg C.toGlued (e.toEquiv.symm_apply_apply x)⟩
  · rw [liftGlued_toGlued, h.2 i]
    exact congrArg C.toGlued (e.toEquiv.symm_apply_apply _)
  · obtain ⟨y, rfl⟩ := surjective_toGlued D q
    exact (key y).1 hq
  · obtain ⟨x, rfl⟩ := surjective_toGlued C p
    have hx : liftGlued D F hF (D.toGlued (e.toEquiv x)) = C.toGlued x :=
      congrArg C.toGlued (e.toEquiv.symm_apply_apply x)
    refine Or.inl ⟨D.toGlued (e.toEquiv x), (key _).2 (by simpa using hp), ?_⟩
    rw [← hx]
    exact Subset.antisymm (fun q hq => hinj hq) (fun q hq => congrArg _ (mem_singleton_iff.1 hq))

/-- **Deformations compose.** -/
theorem exists_isDeformationWithin_comp {K : Set C.carrier} {ε : ℝ}
    (hD : C.IsDeformationWithin K ε D) (hK : IsCompact K) (hd : Disjoint K C.branchSet) :
    ∃ K' : Set D.carrier, IsCompact K' ∧ Disjoint K' D.branchSet ∧ ∀ δ E,
      D.IsDeformationWithin K' δ E → ε * δ < 1 →
        C.IsDeformationWithin K ((ε + δ) / (1 - ε * δ)) E := by
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅, U, h, hU, hKU, hh, hfh, hdil⟩ := hD
  refine ⟨h '' K, hK.image_of_continuousOn (hh.continuousOn.mono hKU), ?_, fun δ E hE hεδ => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    have := hf₃ (toGlued_mem_nodeSet_iff.2 hb)
    rw [hfh x (hKU hx), toGlued_mem_nodeSet_iff] at this
    exact disjoint_left.1 hd hx this
  obtain ⟨f', hf₁', hf₂', hf₃', hf₄', hf₅', U', h', hU', hKU', hh', hfh', hdil'⟩ := hE
  have := compactSpace_glued E
  have := t2Space_glued D
  refine ⟨f.comp f', hf₁.comp hf₁', fun i => ?_, hf₃.comp hf₃', ?_, fun p hp => ?_,
    U ∩ h ⁻¹' U', h' ∘ h, hh.continuousOn.isOpen_inter_preimage hU hU',
    fun x hx => ⟨hKU hx, hKU' (mem_image_of_mem h hx)⟩,
    hh'.comp (hh.mono inter_subset_left) fun x hx => hx.2, fun x hx => ?_, ?_⟩
  · rw [ContinuousMap.comp_apply, hf₂', hf₂]
  · intro a ha b hb hab
    have hab' : f' a = f' b := hf₄ ha hb hab
    exact hf₄' (fun hn => ha (hf₃ hn)) (fun hn => hb (hf₃ hn)) hab'
  · rcases hf₅ p hp with ⟨q, hq, hfq⟩ | ⟨c, hc, hcd, hfc⟩
    · simpa [preimage_comp, hfq] using hf₅' q hq
    · refine Or.inr ?_
      have hsm : ∀ t, c t ∈ D.nodeSetᶜ := fun t => disjoint_left.1 hcd (mem_range_self t)
      choose l hl using fun t => hf₁' (c t)
      have hrange : f' ⁻¹' range c = range l := Subset.antisymm
        (fun a ⟨t, ht⟩ => ⟨t, hf₄' (show f' (l t) ∈ _ from (hl t).symm ▸ hsm t)
          (show f' a ∈ _ from ht ▸ hsm t) ((hl t).trans ht)⟩)
        (range_subset_iff.2 fun t => ⟨t, (hl t).symm⟩)
      have hlc : Continuous l := by
        refine continuous_iff_isClosed.2 fun F hF => ?_
        have : l ⁻¹' F = c ⁻¹' (f' '' (F ∩ f' ⁻¹' range c)) := by
          ext t
          refine ⟨fun ht => ⟨l t, ⟨ht, t, (hl t).symm⟩, hl t⟩, ?_⟩
          rintro ⟨a, ⟨haF, hac⟩, hat⟩
          obtain ⟨s, rfl⟩ := hrange ▸ hac
          rwa [hc ((hl s).symm.trans hat)] at haF
        rw [this]
        exact (((hF.inter
          ((isCompact_range c.continuous).isClosed.preimage f'.continuous)).isCompact
          |>.image f'.continuous).isClosed).preimage c.continuous
      refine ⟨⟨l, hlc⟩, fun s t hst => hc ?_, ?_, ?_⟩
      · rw [← hl s, ← hl t]
        exact congrArg f' hst
      · rw [disjoint_left]
        rintro _ ⟨t, rfl⟩ hn
        exact hsm t (hl t ▸ hf₃' hn)
      · simpa [preimage_comp, hfc] using hrange
  · change f (f' (E.toGlued (h' (h x)))) = C.toGlued x
    rw [hfh' _ hx.2, hfh x hx.1]
  · exact HasDilatationLE.comp hdil' hdil
      (fun x hx => (hh.contMDiffAt (hU.mem_nhds (hKU hx))).mdifferentiableAt one_ne_zero)
      (fun x hx => (hh'.contMDiffAt (hU'.mem_nhds (hKU' (mem_image_of_mem h hx)))).mdifferentiableAt
        one_ne_zero) hεδ

/-- Being within `(K, ε)` depends only on the class of the deformed curve. -/
theorem isDeformationWithin_of_mk_eq {K : Set C.carrier} {ε : ℝ}
    (hD : C.IsDeformationWithin K ε D) (hK : IsCompact K) (hd : Disjoint K C.branchSet)
    (hE : StableNodalCurve.Moduli.mk D = StableNodalCurve.Moduli.mk E) :
    C.IsDeformationWithin K ε E := by
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 hE
  obtain ⟨K', -, -, h⟩ := exists_isDeformationWithin_comp hD hK hd
  simpa using h 0 E (isDeformationWithin_of_isNodalIso he K' le_rfl) (by simp)

/-- **The classes of the curves strictly within `(K, ε)` of a curve form an open set.** -/
theorem isOpen_setOf_isDeformationWithin (C : StableNodalCurve g n) {K : Set C.carrier}
    (hK : IsCompact K) (hd : Disjoint K C.branchSet) {ε : ℝ} :
    IsOpen {x | ∃ D, StableNodalCurve.Moduli.mk D = x ∧
      ∃ ε', ε' < ε ∧ C.IsDeformationWithin K ε' D} := by
  rintro D ⟨D', hD', ε', hε', hw⟩
  obtain ⟨K', hK', hd', h⟩ :=
    exists_isDeformationWithin_comp (isDeformationWithin_of_mk_eq hw hK hd hD') hK hd
  have hlim : Tendsto (fun δ : ℝ => (ε' + δ) / (1 - ε' * δ)) (𝓝 0) (𝓝 ε') := by
    simpa [Pi.div_def] using (tendsto_const_nhds.add tendsto_id).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id))
      (show (1 : ℝ) - ε' * 0 ≠ 0 by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hlim.eventually_lt_const hε')
    ((continuous_const.mul continuous_id).tendsto' 0 (ε' * 0) rfl |>.eventually_lt_const
      (show ε' * 0 < (1 : ℝ) by simp)))
  refine ⟨K', hK', hd', δ / 2, half_pos hδ, fun E hE => ?_⟩
  have hm := hball (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  exact ⟨E, rfl, _, hm.1, h _ E hE hm.2⟩

/-- **The sets of classes of curves within `(K, ε)` form a basis of the neighbourhoods.** -/
theorem nhds_hasBasis (C : StableNodalCurve g n) :
    (𝓝 (StableNodalCurve.Moduli.mk C)).HasBasis
      (fun p : Set C.carrier × ℝ => IsCompact p.1 ∧ Disjoint p.1 C.branchSet ∧ 0 < p.2)
      fun p => StableNodalCurve.Moduli.mk '' {D | C.IsDeformationWithin p.1 p.2 D} := by
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨⟨K, ε⟩, ⟨hK, hd, hε⟩, hsub⟩ => ?_⟩⟩
  · obtain ⟨O, hOS, hO, hCO⟩ := mem_nhds_iff.1 hS
    obtain ⟨K, hK, hd, ε, hε, hw⟩ := hO C hCO
    exact ⟨⟨K, ε⟩, ⟨hK, hd, hε⟩, image_subset_iff.2 fun D hD => hOS (hw D hD)⟩
  · refine mem_of_superset ((isOpen_setOf_isDeformationWithin C hK hd (ε := ε)).mem_nhds
      ⟨C, rfl, 0, hε, isDeformationWithin_of_isNodalIso (isNodalIso_refl C) K le_rfl⟩) ?_
    rintro _ ⟨D, rfl, ε', hε', hw⟩
    exact hsub ⟨D, hw.mono subset_rfl hε'.le, rfl⟩

/-- Classes tend to a class exactly when the curves are eventually within every `(K, ε)`. -/
theorem tendsto_mk_iff {α : Type*} {l : Filter α} {D : α → StableNodalCurve g n} :
    Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l (𝓝 (StableNodalCurve.Moduli.mk C)) ↔
      ∀ (K : Set C.carrier) (ε : ℝ), IsCompact K → Disjoint K C.branchSet → 0 < ε →
        ∀ᶠ a in l, C.IsDeformationWithin K ε (D a) := by
  rw [(nhds_hasBasis C).tendsto_right_iff]
  refine ⟨fun h K ε hK hd hε => (h (K, ε) ⟨hK, hd, hε⟩).mono fun a ⟨E, hE, hEa⟩ =>
    isDeformationWithin_of_mk_eq hE hK hd hEa, fun h p hp => ?_⟩
  exact (h p.1 p.2 hp.1 hp.2.1 hp.2.2).mono fun a ha => mem_image_of_mem _ ha

end StableMappingClass.Moduli
