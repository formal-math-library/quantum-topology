/-
Discs at the rims of a band and their copies in the cut manifold.
-/
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CutSides
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.DiscRims

/-!
# Discs at the rims of a band

No disc of the boundary, off a band or in it, has a rim of the band as rim when the boundary off
the band has no disc piece.  Points off the surface move out of the band, so a disc that meets the
surface in its rim gives one in the cut manifold whose rim is on a side of the band.

## Main results

* `NormalSurfaces.Haken.Hierarchy.false_of_disc_outside`, `false_of_disc_band`.
* `NormalSurfaces.Haken.Hierarchy.exists_disc_in_cut`.
-/

open Set Function Topology Metric

namespace NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M]

/-- A point of the collar lies over the levels of its height. -/
theorem collar_mem_levels_iff (C : Canon.TwoSidedCut M) {J : Set ℝ} (s : C.surface)
    (t : ℝ) : C.collar (s, t) ∈ C.collar '' (univ ×ˢ J) ↔ t ∈ J := by
  simp [C.isOpenEmbedding.injective.mem_set_image]

/-- No disc in the boundary off the band has a rim of the band as rim. -/
theorem false_of_disc_outside [CompactSpace M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (C : Canon.TwoSidedCut M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hdisc : ∀ y : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)),
      IsEmpty (connectedComponent y ≃ₜ closedBall (0 : ℂ) 1))
    {f : closedBall (0 : ℂ) 1 → M} (hf : IsEmbedding f)
    (hP : ∀ z, f z ∈ Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1))
    (b : Canon.manifoldBoundary 2 C.surface) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hrim : f '' {z | ‖(z : ℂ)‖ = 1} =
      (fun x : Canon.manifoldBoundary 2 C.surface => C.collar (x.1, τ)) '' connectedComponent b) :
    False := by
  have := hM.1
  have := hM.secondCountable
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hS2 := (hS.isTopologicalManifold (.ofOther hM)).toOther
  set Y := Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)
  let P := Canon.manifoldBoundary 3 M
  let fY : closedBall (0 : ℂ) 1 → Y := fun z => ⟨f z, hP z⟩
  have hfY : IsEmbedding fY := hf.codRestrict Y hP
  let fP : closedBall (0 : ℂ) 1 → P := fun z => ⟨f z, (hP z).1⟩
  have hop : IsOpen (fY '' {z | ‖(z : ℂ)‖ < 1}) := by
    have hPm := hM.isClosedTopologicalManifold_boundary (m := 1)
    have hPw :=
      Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hPm.interior_eq_univ
    have ho := (isOpen_image_inner hPw (f := fP) (hf.continuous.subtype_mk _)
      fun a b h => hf.injective (congrArg Subtype.val h)).1
    have hi : Continuous fun y : Y => (⟨y, y.2.1⟩ : P) := by fun_prop
    convert ho.preimage hi using 1
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, Subtype.ext (congrArg (fun u : Y => (u : M)) e)⟩,
      fun ⟨z, hz, e⟩ => ⟨z, hz, Subtype.ext (congrArg (fun u : P => (u : M)) e)⟩⟩
  obtain ⟨W, hW, hWA⟩ := isOpen_induced_iff.1 ((hS2.boundary_circles.2 b).1.2)
  let k : Canon.manifoldBoundary 2 C.surface × ℝ → M := fun p => C.collar (p.1.1, τ * p.2)
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  let N : Set Y := Subtype.val ⁻¹' (k '' (connectedComponent b ×ˢ Ici 1))
  have hN : IsOpen N := by
    convert (C.isOpenEmbedding.isOpenMap (W ×ˢ {t : ℝ | 0 < τ * t})
      (hW.prod (isOpen_lt continuous_const (by fun_prop)))).preimage
      (continuous_subtype_val (p := (· ∈ Y))) using 1
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, hy⟩
      refine ⟨(x.1, τ * t), ⟨hWA.ge hx, ?_⟩, hy⟩
      show 0 < τ * (τ * t)
      rw [← mul_assoc, hττ, one_mul]
      exact one_pos.trans_le ht
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, hy⟩
      have hsb : s ∈ Canon.manifoldBoundary 2 C.surface :=
        (collar_mem_boundary_iff C hS s t).1 (hy ▸ y.2.1)
      refine ⟨(⟨s, hsb⟩, τ * t), ⟨hWA.le hs, ?_⟩, ?_⟩
      · show 1 ≤ τ * t
        by_contra hlt
        refine y.2.2 (hy ▸ (collar_mem_levels_iff C s t).2 ?_)
        simp only [mem_ofPred_eq] at ht
        rcases hτ with rfl | rfl <;> constructor <;> linarith
      · show C.collar (s, τ * (τ * t)) = y
        rw [← mul_assoc, hττ, one_mul, hy]
  have hmem : ∀ p : Canon.manifoldBoundary 2 C.surface × ℝ, 1 ≤ p.2 → k p ∈ Y := fun p hp =>
    ⟨(collar_mem_boundary_iff C hS _ _).2 p.1.2, fun h => by
      have := (collar_mem_levels_iff C _ _).1 h
      rcases hτ with rfl | rfl <;> linarith [this.1, this.2]⟩
  have hk : Continuous k := C.isOpenEmbedding.continuous.comp (by fun_prop)
  have hki : Injective k := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
    exact Prod.ext (Subtype.ext h1) (mul_left_cancel₀ (by rintro rfl; simp at hττ) h2)
  have hrim' : Subtype.val '' (fY '' {z | ‖(z : ℂ)‖ = 1}) = k '' (connectedComponent b ×ˢ {1}) := by
    rw [← image_comp, show Subtype.val ∘ fY = f from rfl, hrim]
    ext y
    simp [k]
  have hconn : IsPreconnected (N \ fY '' {z | ‖(z : ℂ)‖ = 1}) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, image_sdiff Subtype.val_injective, hrim',
      image_preimage_eq_of_subset (by
        rintro _ ⟨p, hp, rfl⟩
        exact Subtype.range_coe.symm ▸ hmem p hp.2),
      ← image_sdiff hki, prod_sdiff_prod, Set.sdiff_self, empty_prod, union_empty, Ici_sdiff_left]
    exact (isPreconnected_connectedComponent.prod isPreconnected_Ioi).image _ hk.continuousOn
  have hopen := isOpen_range_of_rim hfY hop hN (fun y hy => by
    have : (y : M) ∈ k '' (connectedComponent b ×ˢ {1}) := hrim' ▸ mem_image_of_mem _ hy
    exact image_mono (prod_mono_right (singleton_subset_iff.2 (le_refl (1 : ℝ)))) this) hconn
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hpre : IsPreconnected (range fY) := by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    exact isPreconnected_range hfY.continuous
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  have hcomp : connectedComponent (fY z₀) = range fY :=
    (IsClopen.connectedComponent_subset ⟨(isCompact_range hfY.continuous).isClosed, hopen⟩
      (mem_range_self z₀)).antisymm (hpre.subset_connectedComponent (mem_range_self z₀))
  exact (hdisc (fY z₀)).false ((Homeomorph.setCongr hcomp).trans hfY.toHomeomorph.symm)

/-- No disc in the band part of the boundary has one of its circles as rim. -/
theorem false_of_disc_band
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (C : Canon.TwoSidedCut M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    {f : closedBall (0 : ℂ) 1 → M} (hf : IsEmbedding f)
    (hP : ∀ z, f z ∈ Canon.manifoldBoundary 3 M) {J : Set ℝ}
    (hband : ∀ z, f z ∈ C.collar '' (univ ×ˢ J))
    (b : Canon.manifoldBoundary 2 C.surface) {t : ℝ}
    (hrim : f '' {z | ‖(z : ℂ)‖ = 1} =
      (fun x : Canon.manifoldBoundary 2 C.surface => C.collar (x.1, t)) '' connectedComponent b) :
    False := by
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hS2 := (hS.isTopologicalManifold (.ofOther hM)).toOther
  choose q hq using fun z => (image_subset_range C.collar _ (hband z) : f z ∈ range C.collar)
  have hqc : Continuous q := C.isOpenEmbedding.isInducing.continuous_iff.2 <| by
    rw [show C.collar ∘ q = f from funext hq]
    exact hf.continuous
  let g : C(closedBall (0 : ℂ) 1, Canon.manifoldBoundary 2 C.surface) :=
    ⟨fun z => ⟨(q z).1, (collar_mem_boundary_iff C hS (q z).1 (q z).2).1 (hq z ▸ hP z)⟩,
      (continuous_fst.comp hqc).subtype_mk _⟩
  have hon : ∀ u, ∃ x ∈ connectedComponent b, C.collar ((x : C.surface), t) = f (discRim u) :=
    fun u => hrim.subset ⟨discRim u, u.norm_coe, rfl⟩
  choose x hx hxe using hon
  have hgx : ∀ u, (g (discRim u) : C.surface) = (x u : C.surface) := fun u =>
    congrArg Prod.fst (C.isOpenEmbedding.injective ((hq _).trans (hxe u).symm))
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hsub : range g ⊆ connectedComponent b :=
    connectedComponent_eq (show g (discRim 1) ∈ connectedComponent b from
      (Subtype.ext (hgx 1) : g (discRim 1) = x 1) ▸ hx 1) ▸
      (isPreconnected_range g.continuous).subset_connectedComponent (mem_range_self _)
  obtain ⟨ψ⟩ := (hS2.boundary_circles.2 b).2
  let g' : C(closedBall (0 : ℂ) 1, connectedComponent b) :=
    ⟨fun z => ⟨g z, hsub (mem_range_self z)⟩, g.continuous.subtype_mk _⟩
  refine not_nullhomotopic_of_injective ψ (j := g'.comp discRim) (fun u v h => ?_)
    (nullhomotopic_of_factor g' discRim)
  refine injective_discRim (hf.injective ?_)
  have h' : (g (discRim u) : C.surface) = g (discRim v) :=
    congrArg (fun w : connectedComponent b => (w.1 : C.surface)) h
  rw [← hxe u, ← hxe v, ← hgx, ← hgx, h']

/-- A disc in a surface with a boundary circle as rim is the whole of a connected surface. -/
theorem nonempty_homeomorph_disc_of_rim {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] (hS : Canon.IsTopologicalManifoldWithBoundary 2 S)
    {g : closedBall (0 : ℂ) 1 → S} (hg : IsEmbedding g) (b : Canon.manifoldBoundary 2 S)
    (hrim : g '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' connectedComponent b) :
    Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  have := hS.t2Space
  obtain ⟨P⟩ := hS.nonempty_collarPush
  let N : Set S := P.collar '' (connectedComponent b ×ˢ univ)
  have hN : IsOpen N :=
    P.isOpenEmbedding.isOpenMap _ ((hS.boundary_circles.2 b).1.2.prod isOpen_univ)
  have hL : g '' {z | ‖(z : ℂ)‖ = 1} = P.collar '' (connectedComponent b ×ˢ {⟨0, by simp⟩}) := by
    rw [hrim, prod_singleton, image_image]
    exact image_congr fun a _ => (P.collar_zero a).symm
  have hconn : IsPreconnected (N \ g '' {z | ‖(z : ℂ)‖ = 1}) := by
    rw [hL, ← image_sdiff P.isOpenEmbedding.injective, prod_sdiff_prod, Set.sdiff_self, empty_prod,
      union_empty]
    refine (isPreconnected_connectedComponent.prod ?_).image _
      P.isOpenEmbedding.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_Ioo (a := (0 : ℝ)) (b := 1) using 1
    ext t
    constructor
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      exact ⟨u.2.1.lt_of_ne fun h => hu (Subtype.ext h.symm), u.2.2⟩
    · exact fun ht => ⟨⟨t, ht.1.le, ht.2⟩,
        ⟨mem_univ _, fun h => ht.1.ne' (congrArg Subtype.val h)⟩, rfl⟩
  have hopen := isOpen_range_of_rim hg (isOpen_image_inner hS hg.continuous hg.injective).1 hN
    (hL ▸ image_mono (prod_mono_right (subset_univ _))) hconn
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have huniv : range g = univ :=
    IsClopen.eq_univ ⟨(isCompact_range hg.continuous).isClosed, hopen⟩
      ⟨g ⟨0, by simp⟩, mem_range_self _⟩
  exact ⟨((Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr huniv.symm)).trans
    hg.toHomeomorph.symm⟩

/-- An embedded loop of a compact surface is homotopic to one in its interior. -/
theorem exists_pushed_loop {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (hS : Canon.IsTopologicalManifoldWithBoundary 2 S) (γ : C(Circle, S)) (hγ : Injective γ) :
    ∃ γ' : C(Circle, S), Injective γ' ∧ γ.Homotopic γ' ∧
      ∀ u, γ' u ∉ Canon.manifoldBoundary 2 S := by
  obtain ⟨P⟩ := hS.nonempty_collarPush
  refine ⟨⟨fun u => P.push (1 / 4) (γ u),
    P.continuous_push.comp ((continuous_const (y := (1 / 4 : ℝ))).prodMk γ.continuous)⟩,
    (P.injective_push _).comp hγ, ⟨{
      toFun := fun q => P.push ((q.1 : ℝ) / 4) (γ q.2)
      continuous_toFun := P.continuous_push.comp
        (by fun_prop : Continuous fun q : unitInterval × Circle => ((q.1 : ℝ) / 4, γ q.2))
      map_zero_left := fun u => by simp [P.push_zero]
      map_one_left := fun u => by simp }⟩,
    fun u => P.push_notMem_boundary (by norm_num) (by norm_num) _⟩

/-- An open set holding the rim of the disc holds an annulus at the rim. -/
theorem exists_annulus_subset {U : Set (closedBall (0 : ℂ) 1)} (hU : IsOpen U)
    (hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ U) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z : closedBall (0 : ℂ) 1, r < ‖(z : ℂ)‖ → z ∈ U := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  rcases Uᶜ.eq_empty_or_nonempty with h | h
  · exact ⟨0, le_rfl, one_pos, fun z _ => by_contra fun hz => (h ▸ hz : z ∈ (∅ : Set _)).elim⟩
  obtain ⟨m, hm, hmax⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn h
    (continuous_subtype_val.norm).continuousOn
  exact ⟨‖(m : ℂ)‖, norm_nonneg _,
    (mem_closedBall_zero_iff.1 m.2).lt_of_ne fun h1 => hm (hrim m h1),
    fun z hz => by_contra fun hzU => (hmax hzU).not_gt hz⟩

/-- The open annulus at the rim of the disc is preconnected. -/
theorem isPreconnected_annulus {r : ℝ} (hr0 : 0 ≤ r) :
    IsPreconnected {z : closedBall (0 : ℂ) 1 | r < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert (isPreconnected_Ioo (a := r) (b := 1)).prod (isPreconnected_univ (α := Circle))
    |>.image (fun p => p.1 • (p.2 : ℂ)) (by fun_prop) using 1
  · ext z
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      have h0 : ‖(w : ℂ)‖ ≠ 0 := (hr0.trans_lt h1).ne'
      exact ⟨(‖(w : ℂ)‖, ⟨‖(w : ℂ)‖⁻¹ • (w : ℂ), by
        simp [Submonoid.unitSphere, inv_mul_cancel₀ h0]⟩),
        ⟨⟨h1, h2⟩, mem_univ _⟩, smul_inv_smul₀ h0 _⟩
    · rintro ⟨⟨a, u⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hn : ‖a • (u : ℂ)‖ = a := by
        rw [norm_smul, u.norm_coe, mul_one, Real.norm_of_nonneg (hr0.trans_lt h1).le]
      exact ⟨⟨a • (u : ℂ), mem_closedBall_zero_iff.2 (hn.trans_le h2.le)⟩,
        ⟨hn.symm ▸ h1, hn.symm ▸ h2⟩, rfl⟩

/-- Points off the surface are moved out of the band, the levels `t` past `±1` being kept. -/
theorem exists_band_push [T2Space M] (C : Canon.TwoSidedCut M) :
    ∃ φ : M → M, (∀ x ∉ C.surface, ContinuousAt φ x) ∧
      (∀ x, φ x ∉ C.collar '' (univ ×ˢ Ioo (-1) 1)) ∧
      ∀ s τ, (τ = 1 ∨ τ = -1) → ∀ t : ℝ, 0 < τ * t → |t| ≤ 1 →
        φ (C.collar (s, t)) = C.collar (s, τ) := by
  classical
  let clamp : ℝ → ℝ := fun t => if 0 < t then max t 1 else min t (-1)
  let φ : M → M := extend C.collar (fun p => C.collar (p.1, clamp p.2)) id
  have hφc : ∀ p, φ (C.collar p) = C.collar (p.1, clamp p.2) := fun p =>
    C.isOpenEmbedding.injective.extend_apply _ _ p
  have hout : ∀ x ∉ C.collar '' (univ ×ˢ Icc (-1) 1), φ x = x := fun x hx => by
    by_cases hxr : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxr
      have ht : t ∉ Icc (-1 : ℝ) 1 := fun h => hx ((collar_mem_levels_iff C s t).2 h)
      rw [hφc]
      simp only [clamp]
      split_ifs with h0
      · rw [max_eq_left (le_of_not_gt fun h => ht ⟨by linarith, h.le⟩)]
      · rw [min_eq_left (le_of_not_gt fun h => ht ⟨h.le, by linarith [not_lt.1 h0]⟩)]
    · exact extend_apply' _ _ x hxr
  have hφ : ∀ x ∉ C.surface, ContinuousAt φ x := fun x hx => by
    by_cases hxr : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxr
      rw [← C.isOpenEmbedding.continuousAt_iff, show φ ∘ C.collar =
        fun p => C.collar (p.1, clamp p.2) from funext hφc]
      refine C.isOpenEmbedding.continuous.continuousAt.comp
        (continuous_fst.continuousAt.prodMk
          (ContinuousAt.comp (g := clamp) (f := Prod.snd) ?_ continuous_snd.continuousAt))
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact (continuous_id.min continuous_const).continuousAt.congr
          (Filter.eventually_of_mem (Iio_mem_nhds h) fun u hu =>
            (if_neg (not_lt.2 (le_of_lt hu))).symm)
      · exact absurd ((C.collar_zero s).symm ▸ s.2) hx
      · exact (continuous_id.max continuous_const).continuousAt.congr
          (Filter.eventually_of_mem (Ioi_mem_nhds h) fun u hu => (if_pos hu).symm)
    · have hx' : x ∉ C.collar '' (univ ×ˢ Icc (-1) 1) := fun h =>
        hxr (image_subset_range _ _ h)
      exact continuousAt_id.congr (Filter.eventually_of_mem
        ((isClosed_collar_image C isCompact_Icc).isOpen_compl.mem_nhds hx') fun y hy =>
          (hout y hy).symm)
  have hband : ∀ x, φ x ∉ C.collar '' (univ ×ˢ Ioo (-1) 1) := fun x => by
    by_cases hxr : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxr
      rw [hφc, collar_mem_levels_iff]
      simp only [clamp]
      split_ifs with h0
      · exact fun h => (le_max_right t 1).not_gt h.2
      · exact fun h => (min_le_right t (-1)).not_gt h.1
    · rw [show φ x = x from extend_apply' _ _ x hxr]
      exact fun h => hxr (image_subset_range _ _ h)
  refine ⟨φ, hφ, hband, fun s τ hτ t h0 ht => ?_⟩
  rw [hφc]
  congr 2
  rw [abs_le] at ht
  rcases hτ with rfl | rfl
  · simp [clamp, show 0 < t by linarith, ht.2]
  · simp [clamp, show ¬ 0 < t by linarith, ht.1]

open scoped Classical in
/-- A disc meeting the surface in its rim gives one in the cut manifold whose rim is on a side. -/
theorem exists_disc_in_cut (C : Canon.TwoSidedCut M) [Nonempty C.surface] [T2Space M]
    {d : closedBall (0 : ℂ) 1 → M} (hd : Continuous d)
    (hdS : d ⁻¹' C.surface = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    ∃ (τ : ℝ) (G : C(closedBall (0 : ℂ) 1, M)), (τ = 1 ∨ τ = -1) ∧
      (∀ z, G z ∉ C.collar '' (univ ×ˢ Ioo (-1) 1)) ∧
      ∀ u (h : d (discRim u) ∈ C.surface),
        G (discRim u) = C.collar (⟨d (discRim u), h⟩, τ) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have : Nonempty (C.surface × ℝ) := inferInstance
  let e := C.isOpenEmbedding.toOpenPartialHomeomorph C.collar
  have he : ∀ p, e.symm (C.collar p) = p := fun p =>
    C.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  -- the collar holds an annulus at the rim
  set U := d ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1)) with hU
  have hUo : IsOpen U :=
    (C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage hd
  have hrimU : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ U := fun z hz =>
    have hz' : d z ∈ C.surface := hdS.ge hz
    ⟨(⟨d z, hz'⟩, 0), ⟨mem_univ _, by norm_num⟩, C.collar_zero ⟨d z, hz'⟩⟩
  obtain ⟨r, hr0, hr, hann⟩ := exists_annulus_subset hUo hrimU
  set A : Set (closedBall (0 : ℂ) 1) := {z | r < ‖(z : ℂ)‖} with hA
  let q : closedBall (0 : ℂ) 1 → C.surface × ℝ := fun z => e.symm (d z)
  have hq : ∀ z ∈ A, C.collar (q z) = d z ∧ |(q z).2| < 1 := fun z hz => by
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := hann z hz
    rw [show q z = (s, t) by simp only [q, ← hst, he]]
    exact ⟨hst, abs_lt.2 ht⟩
  have hqc : ContinuousOn q A := e.continuousOn_symm.comp hd.continuousOn fun z hz => by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact image_subset_range _ _ (hann z hz)
  have hq0 : ∀ z ∈ A, ((q z).2 = 0 ↔ ‖(z : ℂ)‖ = 1) := fun z hz => by
    rw [show (‖(z : ℂ)‖ = 1) = (d z ∈ C.surface) from propext (Set.ext_iff.1 hdS z).symm,
      ← (hq z hz).1]
    obtain ⟨s, t⟩ := q z
    refine ⟨fun (h : t = 0) => h ▸ (C.collar_zero s).symm ▸ s.2, fun h => ?_⟩
    exact congrArg Prod.snd (C.isOpenEmbedding.injective
      ((C.collar_zero ⟨_, h⟩).trans rfl : C.collar (⟨_, h⟩, 0) = C.collar (s, t))).symm
  -- it comes from one side
  obtain ⟨τ, hτ, hside⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ z : closedBall (0 : ℂ) 1, r < ‖(z : ℂ)‖ → ‖(z : ℂ)‖ < 1 → 0 < τ * (q z).2 := by
    have hne : ∀ z ∈ {z : closedBall (0 : ℂ) 1 | r < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1},
        (q z).2 ∈ Iio (0 : ℝ) ∪ Ioi 0 := fun z hz =>
      (lt_or_gt_of_ne fun h => hz.2.ne ((hq0 z hz.1).1 h)).imp id id
    rcases ((isPreconnected_annulus hr0).image (fun z => (q z).2)
      ((continuous_snd.comp_continuousOn hqc).mono fun z hz => hz.1)).subset_or_subset isOpen_Iio
      isOpen_Ioi
      (disjoint_left.2 fun x (h1 : x < 0) (h2 : 0 < x) => lt_asymm h1 h2)
      (image_subset_iff.2 hne) with h | h
    · exact ⟨-1, .inr rfl, fun z h1 h2 => by
        have : (q z).2 < 0 := h ⟨z, ⟨h1, h2⟩, rfl⟩
        linarith⟩
    · exact ⟨1, .inl rfl, fun z h1 h2 => by
        have : 0 < (q z).2 := h ⟨z, ⟨h1, h2⟩, rfl⟩
        linarith⟩
  obtain ⟨φ, hφ, hband, hφτ⟩ := exists_band_push C
  let G : closedBall (0 : ℂ) 1 → M := fun z =>
    if ‖(z : ℂ)‖ < 1 then φ (d z) else C.collar ((q z).1, τ)
  have hGA : ∀ z ∈ A, G z = C.collar ((q z).1, τ) := fun z hz => by
    by_cases h : ‖(z : ℂ)‖ < 1
    · obtain ⟨hqz, ht⟩ := hq z hz
      simp only [G, if_pos h, ← hqz]
      exact hφτ _ τ hτ _ (hside z hz h) ht.le
    · simp [G, h]
  have hG : Continuous G := continuous_iff_continuousAt.2 fun z => by
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · have hzS : d z ∉ C.surface := fun hz => h.ne ((Set.ext_iff.1 hdS z).1 hz)
      exact ((hφ _ hzS).comp hd.continuousAt).congr (Filter.eventually_of_mem
        ((isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds h)
          fun w hw => (if_pos hw).symm)
    · have hzA : A ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_subtype_val.norm).mem_nhds
          (show r < ‖(z : ℂ)‖ by rw [h]; exact hr)
      exact (C.isOpenEmbedding.continuous.continuousAt.comp
        (((continuous_fst.comp_continuousOn hqc).continuousAt hzA).prodMk
          continuousAt_const)).congr (Filter.eventually_of_mem hzA fun w hw => (hGA w hw).symm)
  refine ⟨τ, ⟨G, hG⟩, hτ, fun z => ?_, fun u h => ?_⟩
  · show G z ∉ _
    by_cases h : ‖(z : ℂ)‖ < 1
    · simpa [G, if_pos h] using hband (d z)
    · simp only [G, if_neg h, collar_mem_levels_iff]
      rcases hτ with rfl | rfl <;> simp
  · show G (discRim u) = _
    rw [hGA _ (show r < ‖((discRim u : closedBall (0 : ℂ) 1) : ℂ)‖ from u.norm_coe.symm ▸ hr)]
    congr 2
    have : q (discRim u) = (⟨d (discRim u), h⟩, 0) := by
      exact (congrArg e.symm (C.collar_zero ⟨d (discRim u), h⟩).symm).trans (he _)
    rw [this]

end NormalSurfaces.Haken.Hierarchy
