/-
Capping off a connected open Riemann surface around a compact set.
-/
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.Surface.CapOff.Double
import Canon.Lemmas.Surface.CapOff.OpenPart
import Canon.Lemmas.Surface.ConnectedSublevel
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Capping off a connected open Riemann surface

A connected, non-compact Riemann surface has, around every compact set, an open part with compact
closure that lies holomorphically in a compact connected Riemann surface, with connected
complement that has interior points.  It is a sublevel set of a proper function inside the double
of a slightly larger regular sublevel set: every component of the shell between the two levels
reaches the edge, so the complement is the lower sheet with collars on it.

## Main results

* `Surface.CapOff.exists_capOff_of_connectedSpace`: the capped surface.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Surface.CapOff

/-- An open part of `S` lies holomorphically in `Y` by `ι`, around `K` and with compact closure,
and the rest of `Y` is connected and has interior points. -/
structure IsCapOff {S Y : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (K : Set S) (ι : OpenPartialHomeomorph S Y) : Prop where
  /-- The open part holds `K`. -/
  subset_source : K ⊆ ι.source
  /-- The open part has compact closure. -/
  isCompact_closure : IsCompact (closure ι.source)
  /-- The map is holomorphic. -/
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ι ι.source
  /-- Its inverse is holomorphic. -/
  mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ι.symm ι.target
  /-- The complement is connected. -/
  isConnected_compl : IsConnected ι.targetᶜ
  /-- The complement has interior points. -/
  interior_compl_nonempty : (interior ι.targetᶜ).Nonempty

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A component of the complement of a compact set in the open part that leaves this part is
joined to the cap. -/
theorem IsCapOff.subset_connectedComponentIn {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] {K T : Set S} {ι : OpenPartialHomeomorph S Y} (hι : IsCapOff K ι)
    (hT : IsCompact T) (hTι : T ⊆ ι.source) {p : S} (hp : p ∈ ι.source) (hpT : p ∉ T)
    (hR : ¬ connectedComponentIn Tᶜ p ⊆ ι.source) :
    ι.targetᶜ ⊆ connectedComponentIn (ι '' T)ᶜ (ι p) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
  have hTY : IsCompact (ι '' T) := hT.image_of_continuousOn (ι.continuousOn.mono hTι)
  have hp' : ι p ∈ (ι '' T)ᶜ := fun ⟨q, hq, hqp⟩ => hpT (ι.injOn (hTι hq) hp hqp ▸ hq)
  have hsub : ι.targetᶜ ⊆ (ι '' T)ᶜ :=
    compl_subset_compl.2 (image_subset_iff.2 fun q hq => ι.map_source (hTι hq))
  set A := connectedComponentIn (ι '' T)ᶜ (ι p)
  have hAo : IsOpen A := hTY.isClosed.isOpen_compl.connectedComponentIn
  suffices hne : (A ∩ ι.targetᶜ).Nonempty by
    obtain ⟨y, hyA, hy⟩ := hne
    rw [show A = connectedComponentIn (ι '' T)ᶜ y from connectedComponentIn_eq hyA]
    exact hι.isConnected_compl.isPreconnected.subset_connectedComponentIn hy hsub
  by_contra! hempty
  have hAt : A ⊆ ι.target := fun y hy => by
    by_contra h
    exact (hempty.subset ⟨hy, h⟩ : y ∈ (∅ : Set Y))
  have hcl : closure A ⊆ A ∪ ι '' T := by
    intro y hy
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy (connectedComponentIn (ι '' T)ᶜ y)
      hTY.isClosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hnot.2)
    exact hnot.1 (by
      rw [show A = connectedComponentIn (ι '' T)ᶜ z from connectedComponentIn_eq hz2,
        ← connectedComponentIn_eq hz1]
      exact mem_connectedComponentIn hnot.2)
  have hB : IsOpen (ι.symm '' A) := ι.symm.isOpen_image_of_subset_source hAo hAt
  apply hR
  refine fun q hq => ?_
  have hsplit : connectedComponentIn Tᶜ p ⊆ ι.symm '' A := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hB
      ⟨p, mem_connectedComponentIn hpT, ι p, mem_connectedComponentIn hp', ι.left_inv hp⟩ ?_
    rintro x ⟨hx, hxR⟩
    have hsub' : A ∪ ι '' T ⊆ ι.target :=
      union_subset hAt (image_subset_iff.2 fun r hr => ι.map_source (hTι hr))
    have hcl' : IsClosed (ι.symm '' closure A) := (isClosed_closure.isCompact.image_of_continuousOn
      (ι.continuousOn_symm.mono (hcl.trans hsub'))).isClosed
    obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure) hcl' hx
    rcases hcl hy with hyA | ⟨r, hr, rfl⟩
    · exact ⟨y, hyA, rfl⟩
    · rw [ι.left_inv (hTι hr)] at hxR
      exact absurd hr (connectedComponentIn_subset _ _ hxR)
  obtain ⟨y, hy, rfl⟩ := hsplit hq
  exact ι.map_target (hAt hy)

variable {h : S → ℝ}

omit [RiemannSurface S] in
/-- A point with differential not zero is regular. -/
theorem isRegularPoint_of_mfderiv_ne_zero (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) {p : S}
    (hp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h p ≠ 0) : IsRegularPoint h p := by
  have hd := (hh p).mdifferentiableAt (by simp)
  intro h0
  apply hp
  simp only [mfderiv, hd, writtenInExtChartAt]
  simp only [extChartAt, OpenPartialHomeomorph.extend, mfld_simps, chartAt_self_eq]
  rw [fderivWithin_univ]
  exact h0

/-- **Capping off a connected open Riemann surface around a compact set.** -/
theorem exists_capOff_of_connectedSpace [ConnectedSpace S] [NoncompactSpace S]
    [SigmaCompactSpace S] {K : Set S} (hK : IsCompact K) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (ι : OpenPartialHomeomorph S Y),
      IsCapOff K ι := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨h, hh, hproper, hreg₀⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓘(ℝ, ℂ)) (F := S)
      fun x => BoundarylessManifold.isInteriorPoint' x
  obtain ⟨p₁⟩ : Nonempty S := inferInstance
  obtain ⟨K', hK', hKK', b, hb⟩ :=
    (hK.insert p₁).exists_isConnected_superset_bddAbove hh.continuous
  have hbK : ∀ p ∈ K', h p ≤ b := fun p hp => hb (mem_image_of_mem h hp)
  obtain ⟨c, hbc, hc⟩ := hreg₀ b
  have hregc : ∀ p, h p = c → IsRegularPoint h p := fun p hp =>
    isRegularPoint_of_mfderiv_ne_zero hh (hc p hp)
  -- a level below, with only regular values in between
  obtain ⟨a, hba, hac, hrega⟩ :
      ∃ a, b < a ∧ a < c ∧ ∀ p, a ≤ h p → h p ≤ c → IsRegularPoint h p := by
    have hN : IsOpen {p | IsRegularPoint h p} := isOpen_iff_mem_nhds.2 fun p hp =>
      eventually_isRegularPoint hh hp
    have hC : IsCompact (h ⁻¹' Iic c \ {p | IsRegularPoint h p}) := (hproper c).diff hN
    rcases (h ⁻¹' Iic c \ {p | IsRegularPoint h p}).eq_empty_or_nonempty with he | hne
    · refine ⟨(b + c) / 2, by linarith, by linarith, fun p _ hp => ?_⟩
      by_contra hn
      have hmem : p ∈ h ⁻¹' Iic c \ {p | IsRegularPoint h p} := ⟨hp, hn⟩
      rw [he] at hmem
      exact hmem
    · obtain ⟨q, hq, hmax⟩ := hC.exists_isMaxOn hne hh.continuous.continuousOn
      have hqc : h q < c := lt_of_le_of_ne hq.1 fun he => hq.2 (hregc q he)
      refine ⟨(max b (h q) + c) / 2, ?_, ?_, fun p hap hp => ?_⟩
      · linarith [le_max_left b (h q)]
      · linarith [max_lt hbc hqc]
      · by_contra hn
        have h1 : h p ≤ h q := hmax ⟨hp, hn⟩
        linarith [le_max_right b (h q), max_lt hbc hqc]
  -- the double
  obtain ⟨hcX, csX, hRX, ι, hsrc, htgt, hιeq, hιd, hιd'⟩ := exists_double hac hh hregc (hproper c)
    (p₀ := p₁) ((hbK p₁ (hKK' (mem_insert _ _))).trans hbc.le)
  have : LocallyConnectedSpace (Double h c) := ChartedSpace.locallyConnectedSpace ℂ _
  have hK'src : K' ⊆ ι.source := fun p hp => by
    rw [hsrc]
    exact lt_of_le_of_lt (hbK p hp) hba
  set x₁ := ι p₁
  have hp₁ : p₁ ∈ K' := hKK' (mem_insert _ _)
  set Q : Opens (Double h c) := ⟨connectedComponent x₁, isOpen_connectedComponent⟩ with hQ
  have hQc : IsClosed (Q : Set (Double h c)) := isClosed_connectedComponent
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc.isCompact
  have : ConnectedSpace Q := Subtype.connectedSpace isConnected_connectedComponent
  have hQne : Nonempty Q := ⟨⟨x₁, mem_connectedComponent⟩⟩
  -- the two sheets
  let mirror : Double h c → Double h c := fun x =>
    ⟨(x.1.1, -x.1.2), by rw [neg_sq]; exact x.2⟩
  have hmirror : Continuous mirror :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _
  let π : Double h c → S := fun x => x.1.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  -- the component reaches the edge
  obtain ⟨e, heQ, he0⟩ : ∃ e ∈ (Q : Set (Double h c)), e.1.2 = 0 := by
    by_contra! hne
    have hpos : ∀ x ∈ (Q : Set (Double h c)), 0 < x.1.2 := by
      intro x hx
      rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
      · exfalso
        have h1 : (0 : ℝ) < x₁.1.2 := by
          rw [hιeq p₁ (hK'src hp₁)]
          exact Real.sqrt_pos.2 (sub_pos.2 (lt_of_le_of_lt (hbK p₁ hp₁) hbc))
        obtain ⟨y, hy, hy0⟩ := isPreconnected_connectedComponent.intermediate_value
          (show x ∈ connectedComponent x₁ from hx) mem_connectedComponent
          (continuous_snd.comp continuous_subtype_val).continuousOn
          (show (0 : ℝ) ∈ Icc x.1.2 x₁.1.2 from ⟨hlt.le, h1.le⟩)
        exact hne y hy hy0
      · exact hgt
    -- then its projection is clopen and compact
    have hlt : ∀ x ∈ (Q : Set (Double h c)), h (π x) < c := fun x hx => by
      have := x.2
      nlinarith [mul_self_pos.2 (hne x hx)]
    let sec : ↥(h ⁻¹' Iio c) → Double h c := fun p =>
      ⟨(p.1, √(c - h p.1)), Real.sq_sqrt (sub_nonneg.2 (le_of_lt p.2))⟩
    have hsec : Continuous sec := (continuous_subtype_val.prodMk
      (continuous_const.sub (hh.continuous.comp continuous_subtype_val)).sqrt).subtype_mk _
    have himg : π '' (Q : Set (Double h c)) = Subtype.val '' (sec ⁻¹' (Q : Set (Double h c))) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨π x, hlt x hx⟩, ?_, rfl⟩
        have hxe : sec ⟨π x, hlt x hx⟩ = x := Subtype.ext <| Prod.ext rfl <| by
          show √(c - h x.1.1) = x.1.2
          rw [← x.2, Real.sqrt_sq (hpos x hx).le]
        rw [mem_preimage, hxe]
        exact hx
      · rintro ⟨p', hp', rfl⟩
        exact ⟨sec p', hp', rfl⟩
    have hopen : IsOpen (π '' (Q : Set (Double h c))) := by
      rw [himg]
      exact (isOpen_Iio.preimage hh.continuous).isOpenMap_subtype_val _ (Q.2.preimage hsec)
    have hcl : IsClopen (π '' (Q : Set (Double h c))) :=
      ⟨(hQc.isCompact.image hπ).isClosed, hopen⟩
    rcases isClopen_iff.1 hcl with he | hu
    · exact absurd (mem_image_of_mem π (mem_connectedComponent (x := x₁))) (by
        rw [show π '' connectedComponent x₁ = ∅ from he]; exact notMem_empty _)
    · exact NoncompactSpace.noncompact_univ (hu ▸ hQc.isCompact.image hπ)
  have heq : mirror e = e := Subtype.ext (Prod.ext rfl (by simp [mirror, he0]))
  have hmQ : MapsTo mirror (Q : Set (Double h c)) (Q : Set (Double h c)) := by
    intro x hx
    have h1 : IsPreconnected (mirror '' connectedComponent x₁) :=
      isPreconnected_connectedComponent.image _ hmirror.continuousOn
    have h2 : mirror '' connectedComponent x₁ ⊆ connectedComponent e :=
      h1.subset_connectedComponent ⟨e, heQ, heq⟩
    have h3 : connectedComponent e = connectedComponent x₁ := (connectedComponent_eq heQ).symm
    show mirror x ∈ connectedComponent x₁
    rw [← h3]
    exact h2 (mem_image_of_mem _ hx)
  -- the lower sheet over the component
  set P : Set S := π '' (Q : Set (Double h c))
  have hPc : ∀ p ∈ P, h p ≤ c := by
    rintro _ ⟨x, _, rfl⟩
    have := x.2
    nlinarith
  set low : ↥(h ⁻¹' Iic c) → Double h c := fun p =>
    ⟨(p.1, -√(c - h p.1)), by rw [neg_sq]; exact Real.sq_sqrt (sub_nonneg.2 p.2)⟩
  have hlow : Continuous low := (continuous_subtype_val.prodMk
    (continuous_const.sub (hh.continuous.comp continuous_subtype_val)).sqrt.neg).subtype_mk _
  have hlowQ : ∀ p : ↥(h ⁻¹' Iic c), p.1 ∈ P → low p ∈ (Q : Set (Double h c)) := by
    rintro p ⟨x, hx, hxp⟩
    have hsq : √(c - h p.1) = |x.1.2| := by
      rw [← hxp, ← x.2, Real.sqrt_sq_eq_abs]
    rcases le_total x.1.2 0 with hle | hle
    · have : low p = x := Subtype.ext (Prod.ext hxp.symm (by
        show -√(c - h p.1) = x.1.2
        rw [hsq, abs_of_nonpos hle, neg_neg]))
      rw [this]; exact hx
    · have : low p = mirror x := Subtype.ext (Prod.ext hxp.symm (by
        show -√(c - h p.1) = -x.1.2
        rw [hsq, abs_of_nonneg hle]))
      rw [this]; exact hmQ hx
  set L : Set (Double h c) := low '' (Subtype.val ⁻¹' P)
  have hLconn : IsPreconnected L := by
    refine IsPreconnected.image ?_ _ hlow.continuousOn
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.2 (show P ⊆ h ⁻¹' Iic c from fun p hp => hPc p hp)]
    exact isPreconnected_connectedComponent.image _ hπ.continuousOn
  have hLmem : ∀ x ∈ (Q : Set (Double h c)), x.1.2 ≤ 0 → x ∈ L := by
    intro x hx ht
    refine ⟨⟨π x, hPc _ ⟨x, hx, rfl⟩⟩, ⟨x, hx, rfl⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    show -√(c - h x.1.1) = x.1.2
    rw [← x.2, Real.sqrt_sq_eq_abs, abs_of_nonpos ht, neg_neg]
  have hLsub : L ⊆ (Q : Set (Double h c)) \ ι.target := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hlowQ p hp, ?_⟩
    rw [htgt]
    rintro ⟨-, h2⟩
    exact absurd h2 (not_lt.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
  -- the complement is connected
  have hconn : IsConnected ((Q : Set (Double h c)) \ ι.target) := by
    have heL : e ∈ L := hLmem e heQ he0.le
    refine ⟨⟨e, hLsub heL⟩, ?_⟩
    refine isPreconnected_of_forall e fun x hx => ?_
    rcases le_or_gt x.1.2 0 with ht | ht
    · exact ⟨L, hLsub, heL, hLmem x hx.1 ht, hLconn⟩
    have hxa : a ≤ h x.1.1 := by
      by_contra! hlt
      exact hx.2 (by rw [htgt]; exact ⟨hlt, ht⟩)
    have hxc : h x.1.1 ≤ c := hPc _ ⟨x, hx.1, rfl⟩
    set sh : Set S := h ⁻¹' Icc a c with hsh
    set C := connectedComponentIn sh x.1.1
    have hxs : x.1.1 ∈ sh := ⟨hxa, hxc⟩
    have hCsub : C ⊆ sh := connectedComponentIn_subset _ _
    have hshc : IsClosed sh := isClosed_Icc.preimage hh.continuous
    have hshk : IsCompact sh := (hproper c).of_isClosed_subset hshc fun p hp => hp.2
    have hCcl : IsClosed C := closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hxs))
        (closure_minimal hCsub hshc))
    obtain ⟨q, hq, hmax⟩ := (hshk.of_isClosed_subset hCcl hCsub).exists_isMaxOn
      ⟨_, mem_connectedComponentIn hxs⟩ hh.continuous.continuousOn
    have hqc : h q = c := by
      by_contra hne
      have hqlt : h q < c := lt_of_le_of_ne (hCsub hq).2 hne
      -- a short segment along which `h` grows stays in the component
      set φ := chartAt ℂ q
      have hqφ : q ∈ φ.source := mem_chart_source ℂ q
      set D := fderiv ℝ (h ∘ φ.symm) (φ q)
      obtain ⟨v, hv⟩ : ∃ v, 0 < D v := by
        by_contra! hall
        refine hrega q (hCsub hq).1 (hCsub hq).2 (ContinuousLinearMap.ext fun v => ?_)
        refine le_antisymm (hall v) ?_
        show (0 : ℝ) ≤ D v
        linarith [hall (-v), map_neg D v]
      set g : ℝ → ℝ := fun s => h (φ.symm (φ q + s • v))
      have hg0 : g 0 = h q := by simp [g, φ.left_inv hqφ]
      have hline : HasDerivAt (fun s : ℝ => φ q + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ q)
      have hd : HasDerivAt g (D v) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (l := h ∘ φ.symm) (f := fun s : ℝ => φ q + s • v) 0 ?_
          hline
        simp only [zero_smul, add_zero]
        exact (((contDiffOn_comp_symm hh (chart_mem_atlas ℂ q)).contDiffAt
          (φ.open_target.mem_nhds (φ.map_source hqφ))).differentiableAt (by simp)).hasFDerivAt
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), g 0 < g s := by
        filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).eventually_const_lt hv).filter_mono
          (nhdsWithin_mono _ fun s hs => ne_of_gt (show (0 : ℝ) < s from hs)),
          self_mem_nhdsWithin] with s hs hpos
        rw [slope_def_field, sub_zero] at hs
        have := mul_pos hs (show (0 : ℝ) < s from hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt (show (0 : ℝ) < s from hpos))] at this
        linarith
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), φ q + s • v ∈ φ.target ∧ g s < c := by
        refine Filter.Eventually.and (hline.continuousAt.eventually_mem
          (φ.open_target.mem_nhds (by simpa using φ.map_source hqφ))) ?_
        exact hd.continuousAt.eventually_lt_const (by rw [hg0]; exact hqlt)
      obtain ⟨δ, hδ, hsub⟩ :=
        (mem_nhdsGT_iff_exists_Ioc_subset).1 (h1.and (h2.filter_mono nhdsWithin_le_nhds))
      have hall : ∀ s ∈ Icc (0 : ℝ) δ, φ q + s • v ∈ φ.target ∧ g 0 ≤ g s ∧ g s ≤ c := by
        intro s hs
        rcases hs.1.eq_or_lt with rfl | hpos
        · exact ⟨h2.self_of_nhds.1, le_rfl, h2.self_of_nhds.2.le⟩
        · obtain ⟨k1, k2, k3⟩ := hsub ⟨hpos, hs.2⟩
          exact ⟨k2, k1.le, k3.le⟩
      have hseg : (fun s : ℝ => φ.symm (φ q + s • v)) '' Icc 0 δ ⊆ C := by
        have hpre : IsPreconnected ((fun s : ℝ => φ.symm (φ q + s • v)) '' Icc 0 δ) :=
          isPreconnected_Icc.image _ (φ.continuousOn_symm.comp
            (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
            fun s hs => (hall s hs).1)
        have h0 : q ∈ (fun s : ℝ => φ.symm (φ q + s • v)) '' Icc 0 δ :=
          ⟨0, left_mem_Icc.2 hδ.le, by simp [φ.left_inv hqφ]⟩
        have hin : (fun s : ℝ => φ.symm (φ q + s • v)) '' Icc 0 δ ⊆ sh := by
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨(hCsub hq).1.trans (hg0 ▸ (hall s hs).2.1), (hall s hs).2.2⟩
        have hCq : C = connectedComponentIn sh q := connectedComponentIn_eq hq
        rw [hCq]
        exact hpre.subset_connectedComponentIn h0 hin
      have h3 : g δ ≤ h q := hmax (hseg ⟨δ, right_mem_Icc.2 hδ.le, rfl⟩)
      obtain ⟨k1, -, -⟩ := hsub ⟨hδ, le_rfl⟩
      linarith [hg0]
    -- the lift of the component joins `x` to the edge
    let upc : ↥(h ⁻¹' Iic c) → Double h c := fun p =>
      ⟨(p.1, √(c - h p.1)), Real.sq_sqrt (sub_nonneg.2 p.2)⟩
    have hupc : Continuous upc := (continuous_subtype_val.prodMk
      (continuous_const.sub (hh.continuous.comp continuous_subtype_val)).sqrt).subtype_mk _
    set C' : Set (Double h c) := upc '' (Subtype.val ⁻¹' C)
    have hC' : IsPreconnected C' := by
      refine IsPreconnected.image ?_ _ hupc.continuousOn
      refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rw [image_preimage_eq_inter_range, Subtype.range_val,
        inter_eq_left.2 (show C ⊆ h ⁻¹' Iic c from fun p hp => (hCsub hp).2)]
      exact isPreconnected_connectedComponentIn
    have hxC' : x ∈ C' := ⟨⟨x.1.1, hxc⟩, mem_connectedComponentIn hxs,
      Subtype.ext (Prod.ext rfl (by
        show √(c - h x.1.1) = x.1.2
        rw [← x.2, Real.sqrt_sq ht.le]))⟩
    have hC'Q : C' ⊆ (Q : Set (Double h c)) \ ι.target := by
      rintro y ⟨p, hp, rfl⟩
      refine ⟨?_, ?_⟩
      · have h3 : connectedComponent x = connectedComponent x₁ := (connectedComponent_eq hx.1).symm
        show upc p ∈ connectedComponent x₁
        rw [← h3]
        exact hC'.subset_connectedComponent hxC' ⟨p, hp, rfl⟩
      · rw [htgt]
        rintro ⟨h1, -⟩
        exact absurd (hCsub hp).1 (not_le.2 h1)
    have hqL : upc ⟨q, (hCsub hq).2⟩ ∈ L :=
      hLmem _ (hC'Q ⟨_, hq, rfl⟩).1 (by simp [upc, hqc])
    exact ⟨L ∪ C', union_subset hLsub hC'Q, Or.inl heL, Or.inr hxC',
      IsPreconnected.union _ hqL ⟨_, hq, rfl⟩ hLconn hC'⟩
  -- the map into the component
  set e₀ := Q.openPartialHomeomorphSubtypeCoe hQne
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ι ≫ₕ e₀.symm, ?_⟩
  have hval : ∀ p ∈ (ι ≫ₕ e₀.symm).source, ((ι ≫ₕ e₀.symm) p).1 = ι p := fun p hp =>
    e₀.right_inv hp.2
  have htgtQ : (ι ≫ₕ e₀.symm).target = Subtype.val ⁻¹' ι.target := by
    rw [OpenPartialHomeomorph.trans_target]
    simp [e₀]
  refine ⟨fun p hp => ?_, ?_, fun p hp => ?_, fun y hy => ?_, ?_, ?_⟩
  · have hp' : p ∈ K' := hKK' (mem_insert_of_mem _ hp)
    refine ⟨hK'src hp', ?_⟩
    show ι p ∈ e₀.target
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (hK'.isPreconnected.image ι (ι.continuousOn.mono hK'src)).subset_connectedComponent
      (mem_image_of_mem _ hp₁) (mem_image_of_mem _ hp')
  · refine (hproper a).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_Iic.preimage hh.continuous))
    intro p hp
    have h1 : p ∈ ι.source := hp.1
    rw [hsrc] at h1
    exact le_of_lt (show h p < a from h1)
  · refine (mdifferentiableAt_of_comp_val ?_).mdifferentiableWithinAt
    refine ((hιd p hp.1).mdifferentiableAt (ι.open_source.mem_nhds hp.1)).congr_of_eventuallyEq ?_
    filter_upwards [(ι ≫ₕ e₀.symm).open_source.mem_nhds hp] with u hu
    exact hval u hu
  · rw [htgtQ] at hy
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    exact (((hιd' y.1 hy).mdifferentiableAt (ι.open_target.mem_nhds hy)).comp y
      ((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω) y).mdifferentiableAt (by simp)) :)
  · rw [htgtQ, ← preimage_compl]
    refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_ |> fun h => ⟨?_, h⟩)
    · change IsPreconnected
        ((Subtype.val : ↥(Q : Set (Double h c)) → Double h c) '' (Subtype.val ⁻¹' ι.targetᶜ))
      rw [Subtype.image_preimage_coe, ← sdiff_eq]
      exact hconn.isPreconnected
    · obtain ⟨y, hy⟩ := hconn.nonempty
      exact ⟨⟨y, hy.1⟩, hy.2⟩
  · have hpP : p₁ ∈ P := ⟨x₁, mem_connectedComponent, by
      rw [show π x₁ = (ι p₁).1.1 from rfl, hιeq p₁ (hK'src hp₁)]⟩
    set y₁ := low ⟨p₁, hPc _ hpP⟩
    have hneg : y₁.1.2 < 0 :=
      neg_neg_of_pos (Real.sqrt_pos.2 (sub_pos.2 (lt_of_le_of_lt (hbK p₁ hp₁) hbc)))
    refine ⟨⟨y₁, hlowQ _ hpP⟩, mem_interior.2
      ⟨{y : Q | y.1.1.2 < 0}, fun y hy => ?_, ?_, hneg⟩⟩
    · rw [htgtQ, mem_compl_iff, mem_preimage, htgt]
      exact fun h2 => absurd h2.2 (not_lt.2 (le_of_lt hy))
    · exact isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
        continuous_const

end Surface.CapOff
