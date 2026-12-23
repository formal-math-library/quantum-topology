/-
Branched coverings of the 3-sphere as closed 3-manifolds with circles over the link.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FurtherNotions.BranchedCover.ClosedManifold
import Canon.Lemmas.FurtherNotions.BranchedCover.Compactification
import Canon.Lemmas.Topology.ClosedLift

/-!
# Circles over a link

A branched covering of the 3-sphere over a tame link is a closed 3-manifold, and the points over the
link form circles that cover the link.  Conversely, let a covering of the complement of the link be
dense in a closed 3-manifold, with finitely many points over each point of the link.  Then the
manifold is the branched covering.  Invariance of domain shows this: the canonical compactification
of the covering maps to the manifold, without folds at the points over the link.

## Main results

* `Supplements.AddedCircles.isCoveringMap_of_isTame`: the points over the link cover the link.
* `Supplements.AddedCircles.isBranchedCoveringOverLink_of_manifold`: the closed 3-manifolds over
  the 3-sphere that are coverings off the link.
-/

open Set Topology Metric FurtherNotions

namespace Supplements.AddedCircles

/-- A map over `S` from a dense subset extends, if its target has finite fibres over `S` and small
neighbourhoods in the domain meet the subset in connected sets. -/
theorem exists_continuous_extension {X M S : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace S] [T3Space X] [CompactSpace M] [T2Space M] [T2Space S] {A : Set X}
    (hA : Dense A) (hAc : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ N ∧ IsPreconnected (V ∩ A)) {p : M → S}
    (hp : Continuous p) (hfin : ∀ y, (p ⁻¹' {y}).Finite) {f : X → S} (hf : Continuous f)
    {φ : A → M} (hφ : Continuous φ) (h : ∀ a, p (φ a) = f a) :
    ∃ Φ : X → M, Continuous Φ ∧ ∀ a : A, Φ a = φ a := by
  let Γ : Set (X × M) := closure (range fun a : A => ((a : X), φ a))
  have hΓ : ∀ w ∈ Γ, p w.2 = f w.1 := fun w hw => by
    refine closure_minimal ?_ (isClosed_eq (hp.comp continuous_snd) (hf.comp continuous_fst)) hw
    rintro _ ⟨a, rfl⟩
    exact h a
  have hu : ∀ w ∈ Γ, ∀ hw : w.1 ∈ A, w.2 = φ ⟨w.1, hw⟩ := fun w hw hwA => by
    have hi : IsInducing (Prod.map Subtype.val id : A × M → X × M) :=
      IsInducing.subtypeVal.prodMap .id
    have h1 : (⟨w.1, hwA⟩, w.2) ∈ closure (range fun a : A => (a, φ a)) := by
      rw [hi.closure_eq_preimage_closure_image, ← range_comp]
      exact hw
    refine closure_minimal ?_ (isClosed_eq continuous_snd (hφ.comp continuous_fst)) h1
    rintro _ ⟨a, rfl⟩
    rfl
  have hcl : IsClosedMap fun w : Γ => w.1.1 :=
    isClosedMap_fst_of_compactSpace.comp isClosed_closure.isClosedMap_subtype_val
  have hinj : InjOn (fun w : Γ => w.1.1) {w | w.1.1 ∈ A} := fun v hv w hw hvw => by
    refine Subtype.ext (Prod.ext hvw ?_)
    rw [hu v v.2 hv, hu w w.2 hw]
    exact congrArg φ (Subtype.ext hvw)
  obtain ⟨G, hG, hGf⟩ := hcl.exists_continuous_lift (ψ := id)
    (fun x => (((finite_singleton x).prod (hfin (f x))).preimage Subtype.val_injective.injOn).subset
      fun w hw => ⟨hw, (hΓ w w.2).trans (congrArg f hw)⟩)
    hinj (Subset.antisymm (fun w ⟨v, hv, (hvw : v.1.1 = w.1.1)⟩ => show w.1.1 ∈ A from hvw ▸ hv)
      fun w hw => ⟨w, hw, rfl⟩)
    continuous_id hA hAc fun a ha => ⟨⟨(a, φ ⟨a, ha⟩), subset_closure ⟨⟨a, ha⟩, rfl⟩⟩, ha, rfl⟩
  exact ⟨fun x => (G x).1.2, by fun_prop, fun a =>
    (hu _ (G a).2 (by rw [hGf]; exact a.2)).trans (congrArg φ (Subtype.ext (hGf a)))⟩

variable {n : ℕ} {K : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {M : Type*} [TopologicalSpace M] {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The axis of a chart of a pair is a chart of the subset. -/
theorem isOpenEmbedding_axis {X : Type*} [TopologicalSpace X] {B : Set X} {c : ℂ × ℝ → X}
    (hc : IsOpenEmbedding c) (hB : ∀ q, c q ∈ B ↔ q.1 = 0) :
    IsOpenEmbedding fun s : ℝ => (⟨c (0, s), (hB _).2 rfl⟩ : B) := by
  refine ⟨.of_comp ((hc.continuous.comp (by fun_prop)).subtype_mk _) continuous_subtype_val
    (hc.isEmbedding.comp (isEmbedding_prodMkRight (0 : ℂ))), ?_⟩
  have hr : range (fun s : ℝ => (⟨c (0, s), (hB _).2 rfl⟩ : B)) = Subtype.val ⁻¹' range c := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨w, s⟩, hw⟩
      obtain rfl : w = 0 := (hB (w, s)).1 (hw ▸ y.2)
      exact ⟨s, Subtype.ext hw⟩
  exact hr ▸ hc.isOpen_range.preimage continuous_subtype_val

/-- The points over a tame link of a branched covering cover the link. -/
theorem isCoveringMap_of_isTame (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hp : IsBranchedCoveringOverLink (⋃ i, K i) p) :
    IsCoveringMap ((⋃ i, K i).restrictPreimage p) := by
  have := hp.compactSpace
  have := hp.t2Space
  have : CompactSpace ↥(p ⁻¹' ⋃ i, K i) := isCompact_iff_compactSpace.1
    ((TameLink.isClosed_iUnion ht).preimage hp.continuous).isCompact
  refine fun y => .of_openPartialHomeomorph hp.continuous.restrictPreimage fun ⟨x, hx⟩ _ => ?_
  obtain ⟨c, hc, hL, m, hm, G, hG, hpG, ⟨z, t⟩, hzt⟩ := exists_powerChart_of_isTame hd ht hp hx
  have hGL : ∀ q, G q ∈ p ⁻¹' ⋃ i, K i ↔ q.1 = 0 := fun q => by
    rw [mem_preimage, hpG, hL, pow_eq_zero_iff hm.ne']
  obtain rfl : z = 0 := (hGL (z, t)).1 (hzt ▸ hx)
  have h1 := isOpenEmbedding_axis hG hGL
  have h2 := isOpenEmbedding_axis hc hL
  have h3 : (⋃ i, K i).restrictPreimage p ∘
      (fun s : ℝ => (⟨G (0, s), (hGL _).2 rfl⟩ : ↥(p ⁻¹' ⋃ i, K i))) =
      fun s : ℝ => (⟨c (0, s), (hL _).2 rfl⟩ : ↥(⋃ i, K i)) := by
    funext s
    refine Subtype.ext ((hpG _).trans ?_)
    simp [hm.ne']
  obtain ⟨φ, hφ, h⟩ := (IsLocalHomeomorphOn.of_comp_right (s := univ)
    (h3 ▸ h2.isLocalHomeomorph.isLocalHomeomorphOn) h1.isLocalHomeomorph.isLocalHomeomorphOn)
      ⟨x, hx⟩ ⟨t, trivial, Subtype.ext hzt⟩
  exact ⟨φ, hφ, h.symm⟩

/-- **The closed 3-manifolds over a link.**  A closed 3-manifold with a map to the 3-sphere is a
branched covering over a link if the map has finite fibres and is a covering off the link, and the
points off the link are dense. -/
theorem isBranchedCoveringOverLink_of_manifold (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hK : IsClassicalLink (⋃ i, K i)) [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hp : Continuous p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) (hcov : IsCoveringMapOn p (⋃ i, K i)ᶜ)
    (hdense : Dense (p ⁻¹' (⋃ i, K i)ᶜ)) : IsBranchedCoveringOverLink (⋃ i, K i) p := by
  set L := ⋃ i, K i with hL
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨hK, hp, inferInstance, inferInstance, hcov, hdense, fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩
  have hps : Function.Surjective p :=
    TameLink.surjective_of_isCoveringMapOn hp.isClosedMap hcov
      (TameLink.isConnected_compl hd ht).isPreconnected (TameLink.dense_compl hd ht) hdense.nonempty
  obtain ⟨M', _, p', hp', e, he⟩ := exists_isBranchedCoveringOverLink hd ht hK
    hcov.isCoveringMap_restrictPreimage (fun y => by
      obtain ⟨x, hx⟩ := hps y
      exact ⟨⟨x, by rw [mem_preimage, hx]; exact y.2⟩, Subtype.ext hx⟩) fun y =>
    ((hfin y).preimage Subtype.val_injective.injOn).subset fun x hx => congrArg Subtype.val hx
  have := hp'.compactSpace
  have := hp'.t2Space
  obtain ⟨hM'⟩ := nonempty_chartedSpace_of_isTame hd ht hp'
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M'
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hLc : IsClosed L := TameLink.isClosed_iUnion ht
  -- the map from the compactification
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_continuous_extension hp'.dense_preimage_compl (fun x N hN => by
      by_cases hx : p' x ∈ L
      · obtain ⟨V, ⟨hV, hxV, hVc⟩, hVN⟩ := (hp'.hasBasis_nhds x hx).mem_iff.1 hN
        exact ⟨V, hV.mem_nhds hxV, hVN, hVc.isPreconnected⟩
      · obtain ⟨V, hVN, hV, hxV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
          ‹LocallyConnectedSpace M'› x _ (Filter.inter_mem hN
            ((hLc.isOpen_compl.preimage hp'.continuous).mem_nhds hx))
        refine ⟨V, hV.mem_nhds hxV, fun y hy => (hVN hy).1, ?_⟩
        rw [inter_eq_left.2 fun y hy => (hVN hy).2]
        exact hVc.isPreconnected) hp hfin hp'.continuous
    (continuous_subtype_val.comp e.symm.continuous) fun a => by
      rw [Function.comp_apply]
      exact (he (e.symm a)).symm.trans (by rw [e.apply_symm_apply])
  have hpΦ : ∀ x, p (Φ x) = p' x := congrFun <| (hp.comp hΦ).ext_on hp'.dense_preimage_compl
    hp'.continuous fun a ha => by
      rw [Function.comp_apply, hΦe ⟨a, ha⟩]
      exact (he (e.symm ⟨a, ha⟩)).symm.trans (by rw [e.apply_symm_apply])
  have hinj : InjOn Φ (p' ⁻¹' Lᶜ) := fun a ha b hb hab => by
    rw [hΦe ⟨a, ha⟩, hΦe ⟨b, hb⟩] at hab
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hab))
  have hsurj : Function.Surjective Φ := by
    refine range_eq_univ.1 (univ_subset_iff.1 (hdense.closure_eq.symm.subset.trans
      (closure_minimal (fun x hx => ?_) hΦ.isClosedMap.isClosed_range)))
    exact ⟨e ⟨x, hx⟩, (hΦe (e ⟨x, hx⟩)).trans (by simp)⟩
  -- by invariance of domain it is open near the points over the link
  have hopen : ∀ a, p' a ∈ L → ∀ N ∈ 𝓝 a, Φ '' N ∈ 𝓝 (Φ a) := fun a ha N hN => by
    obtain ⟨c, hc, hcL, m, hm, G, hG, hpG, q, rfl⟩ := exists_powerChart_of_isTame hd ht hp' ha
    have hGL : ∀ w : ℂ × ℝ, w.1 ≠ 0 → G w ∈ p' ⁻¹' Lᶜ := fun w hw h =>
      hw ((pow_eq_zero_iff hm.ne').1 ((hcL _).1 (hpG w ▸ h)))
    have hGi : Function.Injective (Φ ∘ G) := fun u v huv => by
      have h1 : c (u.1 ^ m, u.2) = c (v.1 ^ m, v.2) := by
        rw [← hpG, ← hpG, ← hpΦ, ← hpΦ]
        exact congrArg p huv
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hc.injective h1)
      by_cases hu : u.1 = 0
      · simp only [hu, zero_pow hm.ne'] at h2
        exact Prod.ext (hu.trans ((pow_eq_zero_iff hm.ne').1 h2.symm).symm) h3
      · refine hG.injective (hinj (hGL u hu) (hGL v fun hv => hu ?_) huv)
        simpa [hv, hm.ne'] using h2
    refine Filter.mem_of_superset ((Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ × ℝ)
      (F := EuclideanSpace ℝ (Fin 3)) (by simp [Complex.finrank_real_complex]) continuous_id
      Function.injective_id (fun _ => ⟨.refl _, trivial⟩)
      (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) (hΦ.comp hG.continuous) hGi).image_mem_nhds
        (hG.continuous.continuousAt.preimage_mem_nhds hN)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hw, rfl⟩
  have hΦi : Function.Injective Φ := fun a b hab => by
    have hpab : p' a = p' b := by rw [← hpΦ, ← hpΦ, hab]
    by_cases ha : p' a ∈ L
    · by_contra hne
      obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := t2_separation hne
      have h1 := hopen a ha A (hA.mem_nhds haA)
      rw [hab] at h1
      obtain ⟨b', ⟨⟨a', ha', hab'⟩, hb'⟩, hbL⟩ := mem_closure_iff_nhds.1
        (hp'.dense_preimage_compl b) _
          (Filter.inter_mem (hΦ.continuousAt.preimage_mem_nhds h1) (hB.mem_nhds hbB))
      obtain rfl : a' = b' := hinj (by rwa [mem_preimage, ← hpΦ, hab', hpΦ]) hbL hab'
      exact disjoint_left.1 hAB ha' hb'
    · exact hinj ha (by rwa [mem_preimage, ← hpab]) hab
  let E : M' ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := .ofBijective Φ ⟨hΦi, hsurj⟩) hΦ
  have hE : ∀ x, p' (E.symm x) = p x := fun x =>
    (hpΦ _).symm.trans (congrArg p (E.apply_symm_apply x))
  have hEL : E.symm ⁻¹' (p' ⁻¹' Lᶜ) = p ⁻¹' Lᶜ := by
    ext x
    simp only [mem_preimage, hE]
  exact BranchedCover.isBranchedCoveringOverLink_of_finite hK hp hps hfin hcov
    fun x hx => hEL ▸ BranchedCover.hasBasis_nhds_preimage E.symm
      (hp'.hasBasis_nhds _ (by rwa [mem_preimage, hE]))

/-- If the points over a tame link in a 3-manifold cover the link, the other points are dense. -/
theorem dense_preimage_compl (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hp : Continuous p)
    (hcov : IsCoveringMap ((⋃ i, K i).restrictPreimage p)) : Dense (p ⁻¹' (⋃ i, K i)ᶜ) := by
  refine fun x => mem_closure_iff_nhds.2 fun N hN => by_contra fun h => ?_
  have hNL : N ⊆ p ⁻¹' ⋃ i, K i := fun y hy => by_contra fun hy' => h ⟨y, hy, hy'⟩
  obtain ⟨e, hxe, he⟩ := hcov.isLocalHomeomorph ⟨x, hNL (mem_of_mem_nhds hN)⟩
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_source
  have hxO : x ∈ O := hOe.ge hxe
  -- the map is one-to-one on an open set, whose image in the link is open
  let U : TopologicalSpace.Opens M := ⟨interior N ∩ O, isOpen_interior.inter hO⟩
  have hU : ∀ y : U, (y : M) ∈ p ⁻¹' ⋃ i, K i := fun y => hNL (interior_subset y.2.1)
  have hinj : Function.Injective fun y : U => p y := fun y z hyz => by
    have h1 : (⟨y, hU y⟩ : ↥(p ⁻¹' ⋃ i, K i)) = ⟨z, hU z⟩ :=
      e.injOn (hOe.le y.2.2) (hOe.le z.2.2) (he ▸ Subtype.ext hyz)
    exact Subtype.val_injective (Subtype.mk_eq_mk.1 h1)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hopen := Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id Function.injective_id
    (fun y : U => ⟨chartAt _ y, mem_chart_source _ y⟩)
    (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩)
    (hp.comp continuous_subtype_val) hinj
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (TameLink.dense_compl hd ht).inter_open_nonempty _ hopen.isOpen_range
    ⟨_, ⟨x, mem_interior_iff_mem_nhds.2 hN, hxO⟩, rfl⟩
  exact hy (hU y)

/-- A discrete fibre of a continuous map from a compact space is finite. -/
theorem finite_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T1Space Y] {f : X → Y} (hf : Continuous f) {y : Y} (h : DiscreteTopology ↥(f ⁻¹' {y})) :
    (f ⁻¹' {y}).Finite := by
  have : CompactSpace ↥(f ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hf).isCompact
  exact finite_of_compact_of_discrete

/-- **The branched coverings over a link are the closed 3-manifolds in which circles that cover the
link are added to a covering of its complement.** -/
theorem isBranchedCoveringOverLink_iff (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hK : IsClassicalLink (⋃ i, K i)) :
    IsBranchedCoveringOverLink (⋃ i, K i) p ↔
      CompactSpace M ∧ T2Space M ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) ∧
        Continuous p ∧ IsCoveringMapOn p (⋃ i, K i)ᶜ ∧
          IsCoveringMap ((⋃ i, K i).restrictPreimage p) := by
  refine ⟨fun h => ⟨h.compactSpace, h.t2Space, nonempty_chartedSpace_of_isTame hd ht h,
    h.continuous, h.isCoveringMapOn, isCoveringMap_of_isTame hd ht h⟩,
    fun ⟨_, _, ⟨_⟩, hp, hcov, hL⟩ => isBranchedCoveringOverLink_of_manifold hd ht hK hp
      (fun y => ?_) hcov (dense_preimage_compl hd ht hp hL)⟩
  by_cases hy : y ∈ ⋃ i, K i
  · have : CompactSpace ↥(p ⁻¹' ⋃ i, K i) :=
      isCompact_iff_compactSpace.1 ((TameLink.isClosed_iUnion ht).preimage hp).isCompact
    refine ((finite_preimage hL.continuous (hL ⟨y, hy⟩).discreteTopology_fiber).image
      Subtype.val).subset fun x hx => ⟨⟨x, ?_⟩, Subtype.ext hx, rfl⟩
    rwa [mem_preimage, show p x = y from hx]
  · exact finite_preimage hp (hcov y hy).discreteTopology_fiber

end Supplements.AddedCircles
