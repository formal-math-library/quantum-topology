import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique

/-!
# The region cut open along a band is a solid torus

Pushed inward along a collar, the region cut open becomes a side of a bicollared torus of
`S¹ × ℂ` in which the meridian is null-homotopic, hence a solid torus; by the uniqueness of
fillings its parametrisation extends that of the boundary, so it is a square times the circle.
Handles are assumed to straighten.

## Main results

* `Canon.CompanionTorus.IsTorusBand.exists_homeomorph_cutRegion`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped unitInterval Real

namespace Canon

namespace CompanionTorus

variable {X : Set (Circle × ℂ)} {b : C((Circle × I) × ℝ, X)} {o i : C(Torus, X)}

namespace IsTorusBand

/-- An open part of the region cut open off its boundary is open in `S¹ × ℂ`. -/
theorem isOpen_image_of_subset_compl (h : IsTorusBand b o i) {W : Set (cutRegion b)}
    (hW : IsOpen W) (hWb : W ⊆ (cutBoundary b o i)ᶜ) :
    IsOpen ((fun y : cutRegion b => ((y : X) : Circle × ℂ)) '' W) := by
  obtain ⟨Ω, hΩ, rfl⟩ :=
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.isOpen_iff).1 hW
  convert h.isOpen_image_cutRegion_diff.inter hΩ using 1
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hWb hw, rfl⟩, hw⟩
  · rintro ⟨⟨w, -, rfl⟩, hw⟩
    exact ⟨w, hw, rfl⟩

/-- The region cut open is connected, as it has connected boundary and no bounded component is
open in `S¹ × ℂ`. -/
theorem preconnectedSpace_cutRegion (h : IsTorusBand b o i)
    (hc : IsPreconnected (cutBoundary b o i)) : PreconnectedSpace (cutRegion b) := by
  have := h.compactSpace_cutRegion
  obtain ⟨hY, -⟩ := h.isTopologicalManifoldWithBoundary_cutRegion
  have := hY.locallyPathConnectedSpace
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let ι : cutRegion b → Circle × ℂ := fun y => ((y : X) : Circle × ℂ)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  -- each component reaches the boundary
  have hmeet : ∀ y : cutRegion b, (connectedComponent y ∩ cutBoundary b o i).Nonempty := fun y => by
    by_contra he
    have hsub : connectedComponent y ⊆ (cutBoundary b o i)ᶜ := fun w hw hw' => he ⟨w, hw, hw'⟩
    have ho : IsOpen (ι '' connectedComponent y) :=
      h.isOpen_image_of_subset_compl isOpen_connectedComponent hsub
    have hk : IsCompact (ι '' connectedComponent y) :=
      isClosed_connectedComponent.isCompact.image hι.continuous
    rcases isClopen_iff.1 (⟨hk.isClosed, ho⟩ : IsClopen (ι '' connectedComponent y)) with hE | hE
    · exact (image_nonempty.2 ⟨y, mem_connectedComponent⟩).ne_empty hE
    · exact noncompact_univ (Circle × ℂ) (hE ▸ hk)
  refine ⟨isPreconnected_of_forall_pair fun x _ y _ => ?_⟩
  obtain ⟨x', hx, hx'⟩ := hmeet x
  obtain ⟨y', hy, hy'⟩ := hmeet y
  refine ⟨connectedComponent x, subset_univ _, mem_connectedComponent, ?_,
    isPreconnected_connectedComponent⟩
  rw [connectedComponent_eq hx, connectedComponent_eq (hc.subset_connectedComponent hx' hy'),
    ← connectedComponent_eq hy]
  exact mem_connectedComponent

/-- The solid torus filling the region cut open, extending a parametrisation of its boundary whose
meridian is null-homotopic. -/
theorem exists_homeomorph_solidTorus (H : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    (h : IsTorusBand b o i) (B : C(Torus, cutRegion b)) (hBi : Injective B)
    (hBr : range B = cutBoundary b o i)
    (hnull : (⟨fun z => B (1, z), by fun_prop⟩ : C(Circle, cutRegion b)).Nullhomotopic) :
    ∃ F : SolidTorus ≃ₜ cutRegion b, ∀ t, F (SolidTorus.boundaryMap t) = B t := by
  classical
  have := h.compactSpace_cutRegion
  obtain ⟨hY, hYb⟩ := h.isTopologicalManifoldWithBoundary_cutRegion
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have := h.preconnectedSpace_cutRegion (hBr ▸ isPreconnected_range B.continuous)
  -- a collar and the push along it
  obtain ⟨U, c, hU, hUall, hc, hc0, hcb, -⟩ := hY.exists_collar isCompact_univ
  obtain rfl : U = univ := eq_univ_of_forall fun x => hUall x trivial
  have hcpt : CompactSpace (manifoldBoundary 3 (cutRegion b)) := isCompact_iff_compactSpace.1
    (hYb ▸ hBr ▸ isCompact_range B.continuous)
  have : CompactSpace (univ : Set (manifoldBoundary 3 (cutRegion b))) :=
    isCompact_iff_compactSpace.1 isCompact_univ
  let E := hc.isEmbedding.toHomeomorph
  let ψt : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun t => ⟨max (t : ℝ) (1 / 2 + t / 3),
    le_max_of_le_left t.2.1, max_lt t.2.2 (by linarith [t.2.2])⟩
  have hψt : ∀ t, 1 / 2 ≤ (ψt t : ℝ) := fun t =>
    (show (1 / 2 : ℝ) ≤ 1 / 2 + t / 3 by linarith [t.2.1]).trans (le_max_right _ _)
  have hψm : StrictMono ψt := fun s t hst => show max (s : ℝ) _ < max (t : ℝ) _ from
    max_lt_max hst (by linarith [show (s : ℝ) < t from hst])
  have hψid : ∀ t : Ico (0 : ℝ) 1, 3 / 4 ≤ (t : ℝ) → ψt t = t := fun t ht =>
    Subtype.ext (max_eq_left (by linarith))
  let ψ : cutRegion b → cutRegion b := fun y =>
    if hy : y ∈ range c then c ((E.symm ⟨y, hy⟩).1, ψt (E.symm ⟨y, hy⟩).2) else y
  have hψc : ∀ q, ψ (c q) = c (q.1, ψt q.2) := fun q => by
    simp only [ψ, dif_pos (mem_range_self q)]
    rw [show E.symm ⟨c q, mem_range_self q⟩ = q from E.symm_apply_apply q]
  have hψo : ∀ y ∉ range c, ψ y = y := fun y hy => dif_neg hy
  have hlow : ∀ r < (1 : ℝ), IsClosed (c '' {q | (q.2 : ℝ) ≤ r}) := fun r hr => by
    refine (IsCompact.image ?_ hc.continuous).isClosed
    have hk : IsCompact {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ r} := by
      rw [IsInducing.subtypeVal.isCompact_iff]
      convert isCompact_Icc (a := (0 : ℝ)) (b := r) using 1
      ext t
      exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨s.2.1, hs⟩,
        fun ht => ⟨⟨t, ht.1, ht.2.trans_lt hr⟩, ht.2, rfl⟩⟩
    convert (isCompact_univ
      (X := (univ : Set (manifoldBoundary 3 (cutRegion b))))).prod hk using 1
    ext q
    simp
  have hψcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range c
    · refine ContinuousOn.continuousAt ?_ (hc.isOpen_range.mem_nhds hy)
      rw [continuousOn_iff_continuous_domRestrict]
      convert hc.continuous.comp (E.symm.continuous.fst.prodMk
        ((by fun_prop : Continuous ψt).comp E.symm.continuous.snd)) using 1
      funext w
      simp only [Set.domRestrict_apply, ψ, comp_apply]
      rw [dif_pos w.2]
    · refine ContinuousAt.congr (f := id) continuousAt_id ?_
      filter_upwards [((hlow (3 / 4) (by norm_num)).isOpen_compl).mem_nhds
        fun hy' => hy (image_subset_range _ _ hy')] with w hw
      by_cases hwc : w ∈ range c
      · obtain ⟨q, rfl⟩ := hwc
        rw [hψc, hψid q.2 (not_lt.1 fun hlt => hw ⟨q, hlt.le, rfl⟩), id]
      · rw [hψo w hwc, id]
  have hψi : Injective ψ := fun y y' hyy' => by
    by_cases hy : y ∈ range c <;> by_cases hy' : y' ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨q', rfl⟩ := hy'
      rw [hψc, hψc] at hyy'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective hyy')
      rw [Prod.ext (show q.1 = q'.1 from h1) (hψm.injective h2)]
    · obtain ⟨q, rfl⟩ := hy
      rw [hψc, hψo y' hy'] at hyy'
      exact absurd ⟨_, hyy'⟩ hy'
    · obtain ⟨q', rfl⟩ := hy'
      rw [hψo y hy, hψc] at hyy'
      exact absurd ⟨_, hyy'.symm⟩ hy
    · rwa [hψo y hy, hψo y' hy'] at hyy'
  have hψr : range ψ = (c '' {q | (q.2 : ℝ) < 1 / 2})ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 fun y => ?_) fun y hy => ?_
    · rintro ⟨q, (hq : (q.2 : ℝ) < 1 / 2), hqy⟩
      by_cases hyc : y ∈ range c
      · obtain ⟨q', rfl⟩ := hyc
        rw [hψc] at hqy
        rw [hc.injective hqy] at hq
        exact absurd (hψt q'.2) (not_le.2 hq)
      · rw [hψo y hyc] at hqy
        exact hyc ⟨q, hqy⟩
    · by_cases hyc : y ∈ range c
      · obtain ⟨⟨x, t⟩, rfl⟩ := hyc
        have ht : 1 / 2 ≤ (t : ℝ) := not_lt.1 fun hlt => hy ⟨_, hlt, rfl⟩
        rcases le_total (3 / 4) (t : ℝ) with h' | h'
        · exact ⟨c (x, t), by rw [hψc, hψid t h']⟩
        · refine ⟨c (x, ⟨3 * (t - 1 / 2), by linarith, by linarith⟩), ?_⟩
          rw [hψc]
          refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
          show max (3 * ((t : ℝ) - 1 / 2)) (1 / 2 + 3 * ((t : ℝ) - 1 / 2) / 3) = t
          rw [max_eq_right (by linarith)]
          ring
      · exact ⟨y, hψo y hyc⟩
  -- the bicollared torus and its side
  let ι : cutRegion b → Circle × ℂ := fun y => ((y : X) : Circle × ℂ)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hopen : ∀ W : Set (cutRegion b), IsOpen W → W ⊆ (cutBoundary b o i)ᶜ → IsOpen (ι '' W) :=
    fun _ hW hWb => h.isOpen_image_of_subset_compl hW hWb
  have hBmem : ∀ x, B x ∈ manifoldBoundary 3 (cutRegion b) := fun x =>
    hYb ▸ hBr ▸ mem_range_self x
  let Bh : Torus ≃ₜ (univ : Set (manifoldBoundary 3 (cutRegion b))) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun x => ⟨⟨B x, hBmem x⟩, mem_univ _⟩)
      ⟨fun x y hxy => hBi (congrArg (fun z => z.1.1) hxy), fun z => by
        obtain ⟨x, hx⟩ : z.1.1 ∈ range B := hBr ▸ hYb ▸ z.1.2
        exact ⟨x, Subtype.ext (Subtype.ext hx)⟩⟩)
      ((B.continuous.subtype_mk _).subtype_mk _)
  have hBh : ∀ x, c (Bh x, ⟨0, by simp⟩) = B x := fun x => hc0 (Bh x)
  let ρ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hρ0 : (ρ 0 : ℝ) = 0 := by simp [ρ, orderIsoIooNegOneOne, Set.codRestrict]
  have hρm : ∀ t, 0 ≤ (ρ t : ℝ) ↔ 0 ≤ t := fun t => by
    refine Iff.trans ?_ ((orderIsoIooNegOneOne ℝ).le_iff_le (x := 0) (y := t))
    show _ ↔ (ρ 0 : ℝ) ≤ ρ t
    rw [hρ0]
  let g : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨(1 + ρ t) / 2, by linarith [(ρ t).2.1],
    by linarith [(ρ t).2.2]⟩
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop) (fun s t hst => ?_)
      fun W hW => ?_
    · refine ρ.injective (Subtype.ext ?_)
      have := congrArg Subtype.val hst
      simp only [g] at this
      linarith
    · have h1 : IsOpen ((fun s : ℝ => (1 + s) / 2) '' (Subtype.val '' (ρ '' W))) :=
        (((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num))
          ).isOpenMap _ (isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap _ (ρ.isOpenMap _ hW)))
      convert h1.preimage continuous_subtype_val using 1
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, hst⟩
        exact ⟨s, hs, Subtype.ext hst⟩
  have hg0 : (g 0 : ℝ) = 1 / 2 := by simp [g, hρ0]
  have hgpos : ∀ t, 0 < (g t : ℝ) := fun t =>
    show 0 < (1 + (ρ t : ℝ)) / 2 by linarith [(ρ t).2.1]
  have hgh : ∀ t, 1 / 2 ≤ (g t : ℝ) ↔ 0 ≤ t := fun t => by
    rw [← hρm]
    simp only [g]
    constructor <;> intro <;> linarith
  let θ : Torus × ℝ → Circle × ℂ := fun p => ι (c (Bh p.1, g p.2))
  have hcg : IsOpenEmbedding fun p : Torus × ℝ => c (Bh p.1, g p.2) :=
    hc.comp (Bh.isOpenEmbedding.prodMap hg)
  have hθ : IsOpenEmbedding θ := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hι.continuous.comp hcg.continuous) (hι.injective.comp hcg.injective) fun W hW => by
      rw [show θ '' W = ι '' ((fun p : Torus × ℝ => c (Bh p.1, g p.2)) '' W) from image_comp ι _ W]
      refine hopen _ (hcg.isOpenMap _ hW) ?_
      rintro _ ⟨p, -, rfl⟩ hb
      rw [← hYb] at hb
      exact (hgpos p.2).ne' (hcb _ hb)
  let V : Set (Circle × ℂ) := ι '' range ψ
  have hside : ∀ p, θ p ∈ V ↔ 0 ≤ p.2 := fun p => by
    rw [hι.injective.mem_set_image, hψr, mem_compl_iff, hc.injective.mem_set_image,
      mem_ofPred_eq, not_lt, hgh]
  have hVk : IsCompact V := (isCompact_range hψcont).image hι.continuous
  have hfr : frontier V = range fun x => θ (x, 0) := by
    have hint : ι '' (c '' {q | (q.2 : ℝ) ≤ 1 / 2})ᶜ ⊆ interior V := by
      refine interior_maximal (image_mono ?_) (hopen _ (hlow _ (by norm_num)).isOpen_compl
        fun y hy hb => ?_)
      · rw [hψr]
        exact compl_subset_compl.2 (image_mono fun q (hq : (q.2 : ℝ) < 1 / 2) =>
          (hq.le : (q.2 : ℝ) ≤ 1 / 2))
      · refine hy ⟨(⟨⟨y, hYb.symm ▸ hb⟩, mem_univ _⟩, ⟨0, by simp⟩),
          (by norm_num : (0 : ℝ) ≤ 1 / 2), ?_⟩
        exact hc0 _
    ext p
    rw [hVk.isClosed.frontier_eq]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hpi⟩
      have hy2 : y ∈ c '' {q | (q.2 : ℝ) ≤ 1 / 2} := by
        by_contra hy2
        exact hpi (hint ⟨y, hy2, rfl⟩)
      obtain ⟨⟨x, t⟩, ht, rfl⟩ := hy2
      rw [hψr] at hy
      have ht' : (t : ℝ) = 1 / 2 := le_antisymm ht (not_lt.1 fun hlt => hy ⟨_, hlt, rfl⟩)
      refine ⟨Bh.symm x, ?_⟩
      show ι (c (Bh (Bh.symm x), g 0)) = _
      rw [Bh.apply_symm_apply, show g 0 = t from Subtype.ext (hg0.trans ht'.symm)]
    · rintro ⟨x, rfl⟩
      refine ⟨(hside _).2 le_rfl, fun hi => ?_⟩
      have hct : Continuous fun t : ℝ => θ (x, t) := hθ.continuous.comp (by fun_prop)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hct) 0 hi
      have := (hside _).1 (interior_subset (hball (show -(δ / 2) ∈ ball (0 : ℝ) δ by
        rw [mem_ball_zero_iff, norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        linarith)))
      linarith
  let ψ' : C(cutRegion b, V) := ⟨fun y => ⟨ι (ψ y), mem_image_of_mem ι (mem_range_self y)⟩,
    (hι.continuous.comp hψcont).subtype_mk _⟩
  have hψB : ∀ x, ι (ψ (B x)) = θ (x, 0) := fun x => by
    rw [← hBh, hψc]
    refine congrArg (fun t => ι (c (Bh x, t))) (Subtype.ext ?_)
    rw [hg0]
    show max (0 : ℝ) (1 / 2 + 0 / 3) = 1 / 2
    norm_num
  obtain ⟨f, hf, hfr', φ, hφ, hφs⟩ := exists_solidTorus_of_null_slope (p := 1) (q := 0) H
    (IsOpenEmbedding.id (X := Circle × ℂ)) hθ hVk
    ((isPreconnected_range hψcont).image ι hι.continuous.continuousOn) (by simp) hside hfr
    isCoprime_one_left
    (ψ'.comp ⟨fun z => B (1, z), by fun_prop⟩)
    (fun z => by
      show ι (ψ (B (1, z))) = _
      rw [hψB]
      simp [torusCurve])
    (hnull.comp_right ψ')
  -- back along the push, and the correction on the boundary
  let P : cutRegion b ≃ₜ V := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ'
    ⟨fun y y' hyy' => hψi (hι.injective (a₁ := ψ y) (a₂ := ψ y')
      (congrArg (fun v : V => (v : Circle × ℂ)) hyy')), fun ⟨p, y, ⟨w, hw⟩, hp⟩ =>
      ⟨w, Subtype.ext ((congrArg ι hw).trans hp)⟩⟩) ψ'.continuous
  let F₀ : SolidTorus ≃ₜ V :=
    hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfr')
  have hm : (Slope.ofCoprime 1 0 isCoprime_one_left).IsRepresentedBy
      (Homeomorph.refl Torus '' SolidTorus.meridian) := by
    show (Slope.ofCoprime 1 0 isCoprime_one_left).IsRepresentedBy (id '' SolidTorus.meridian)
    rw [image_id,
      show SolidTorus.meridian = range (torusCurve 1 0) from ext fun p =>
        ⟨fun hp => ⟨p.2, Prod.ext ((zpow_zero p.2).trans hp.symm) (zpow_one p.2)⟩,
          fun ⟨z, hz⟩ => hz ▸ (zpow_zero z : (torusCurve 1 0 z).1 = 1)⟩]
    exact ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := exists_extension_of_isRepresentedBy hm hφs
  refine ⟨(Ψ.trans F₀).trans P.symm, fun t => ?_⟩
  show P.symm (F₀ (Ψ (SolidTorus.boundaryMap t))) = B t
  rw [P.symm_apply_eq, hΨ]
  refine Subtype.ext ?_
  show f (SolidTorus.boundaryMap (φ.symm t)) = ι (ψ (B t))
  rw [hφ, φ.apply_symm_apply, hψB]

/-- **The region cut open is a square times the circle**, compatibly with the two tori and the
faces of the cut. -/
theorem exists_homeomorph_cutRegion (H : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    (h : IsTorusBand b o i) :
    ∃ G : (I × I) × Circle ≃ₜ cutRegion b,
      (∀ a ζ, (G ((a, 0), ζ) : X) = o (Circle.exp (π / 2 + π * a), ζ)) ∧
      (∀ a ζ, (G ((a, 1), ζ) : X) ∈ range i) ∧
      (∀ r ζ, (G ((0, r), ζ) : X) = b ((ζ, r), 1 / 4)) ∧
      ∀ r ζ, (G ((1, r), ζ) : X) = b ((ζ, r), -(1 / 4)) := by
  obtain ⟨D, B, hD, hBi, hBr, h0, h1, hl, hr, hnull⟩ := h.exists_boundaryParam
  obtain ⟨F, hF⟩ := exists_homeomorph_solidTorus H h B hBi hBr hnull
  let G : (I × I) × Circle ≃ₜ cutRegion b :=
    ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl Circle).prodCongr D.symm)).trans F
  have key : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1) → ∀ ζ,
      ∃ z, D (SolidTorus.boundaryMap (ζ, z)).2 = p ∧ G (p, ζ) = B (ζ, z) := fun p hp ζ => by
    have hn : ‖(D.symm p : ℂ)‖ = 1 := by rw [hD, D.apply_symm_apply]; exact hp
    refine ⟨⟨(D.symm p : ℂ), mem_sphere_zero_iff_norm.2 hn⟩, ?_, ?_⟩
    · exact D.apply_symm_apply p
    · show F (ζ, D.symm p) = _
      rw [← hF]
      rfl
  refine ⟨G, fun a ζ => ?_, fun a ζ => ?_, fun r ζ => ?_, fun r ζ => ?_⟩
  · obtain ⟨z, hz, hG⟩ := key (a, 0) (.inr (.inl rfl)) ζ
    rw [hG, h0 ζ z (by rw [hz]), hz]
  · obtain ⟨z, hz, hG⟩ := key (a, 1) (.inr (.inr rfl)) ζ
    rw [hG]
    exact h1 ζ z (by rw [hz])
  · obtain ⟨z, hz, hG⟩ := key (0, r) (.inl (.inl rfl)) ζ
    rw [hG, hl ζ z (by rw [hz]), hz]
  · obtain ⟨z, hz, hG⟩ := key (1, r) (.inl (.inr rfl)) ζ
    rw [hG, hr ζ z (by rw [hz]), hz]

end IsTorusBand

end CompanionTorus

end Canon

end
