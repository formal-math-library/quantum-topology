import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySeparation
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.HakenBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.LevelSlide
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ParallelRegion

/-!
# Surfaces that miss each other and have the same group are isotopic

In a closed orientable irreducible 3-manifold without second homotopy let two connected
π₁-injective surfaces, no spheres, miss each other, and let a piece of each have the same
stabiliser. The closure of the region between them is then the product of the first with the
interval. The product extends into the collars, and sliding along its lines carries the second
surface onto the first.

Route: the product comes from the peripheral rigidity of the side model of the region.

## Main results

* `Canon.IsFlatSide.exists_isIsotopicToIdRel_of_homeomorph_prod`
* `Canon.TwoSidedCut.exists_isIsotopicToIdRel_of_parallel`
-/

noncomputable section

open Set Function Topology MulAction
open scoped unitInterval Manifold Topology.Homotopy
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Product

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E3 M]
  [SecondCountableTopology M]

omit [T2Space M] [CompactSpace M] [ChartedSpace E3 M] [SecondCountableTopology M] in
/-- A collared component of the frontier of a flat side has a half collar outside the side. -/
private theorem IsFlatSide.exists_outer_collar {U : Set M} (hU : IsFlatSide U) (C : TwoSidedCut M)
    [ConnectedSpace C.surface] (hCU : C.surface ⊆ frontier U)
    (hfr : range C.collar ∩ frontier U ⊆ C.surface) :
    ∃ b : C.surface × ℝ → M, IsOpenEmbedding b ∧ range b ⊆ range C.collar ∧
      (∀ s, b (s, 0) = s) ∧ ∀ s t, t < 0 → b (s, t) ∉ closure U := by
  have hcont := C.isOpenEmbedding.continuous
  have hoff : ∀ s t, t ≠ 0 → C.collar (s, t) ∉ frontier U := fun s t ht h => by
    have h' := congrArg Prod.snd (C.isOpenEmbedding.injective
      (C.collar_zero ⟨_, hfr ⟨mem_range_self _, h⟩⟩))
    exact ht h'.symm
  have hside : ∀ {J : Set ℝ}, IsPreconnected J → (∀ t ∈ J, t ≠ 0) →
      C.collar '' (univ ×ˢ J) ⊆ U ∨ C.collar '' (univ ×ˢ J) ⊆ (closure U)ᶜ := fun {J} hJ h0 => by
    refine ((isPreconnected_univ.prod hJ).image _ hcont.continuousOn).subset_or_subset hU.1
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    by_cases h : C.collar (s, t) ∈ closure U
    · exact .inl (not_not.1 fun hn => hoff s t (h0 t ht) (hU.1.frontier_eq ▸ ⟨h, hn⟩))
    · exact .inr h
  rcases hside (isPreconnected_Iio (a := (0 : ℝ))) (fun t ht => ne_of_lt ht) with hn | hn
  · rcases hside (isPreconnected_Ioi (a := (0 : ℝ))) (fun t ht => ne_of_gt ht) with hp | hp
    · obtain ⟨s⟩ := (inferInstance : Nonempty C.surface)
      obtain ⟨e, he, hiff⟩ := hU.2 s (hCU s.2)
      have hsub : range C.collar ∩ e.source ⊆ closure U := by
        rintro _ ⟨⟨⟨z, t⟩, rfl⟩, -⟩
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact subset_closure (hn (mem_image_of_mem _ ⟨trivial, ht⟩))
        · rw [C.collar_zero]
          exact frontier_subset_closure (hCU z.2)
        · exact subset_closure (hp (mem_image_of_mem _ ⟨trivial, ht⟩))
      have hs : (s : M) ∈ range C.collar ∩ e.source := ⟨⟨(s, 0), C.collar_zero s⟩, he⟩
      have hU' := hU.1.frontier_eq ▸ hCU s.2
      have hnhds : range C.collar ∩ e.source ∈ 𝓝 (s : M) :=
        (C.isOpenEmbedding.isOpen_range.inter e.open_source).mem_nhds hs
      have h0 : e s 0 ≤ 0 := not_lt.1 fun h => hU'.2 ((hiff _ he).2 h)
      have hmem : e '' (range C.collar ∩ e.source) ∈ 𝓝 (e s) :=
        e.map_nhds_eq he ▸ Filter.image_mem_map hnhds
      have ht : Filter.Tendsto
          (fun r : ℝ => e s - r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (𝓝[>] 0) (𝓝 (e s)) :=
        Filter.Tendsto.mono_left (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
          nhdsWithin_le_nhds
      obtain ⟨r, ⟨y, hy, hyr⟩, hr⟩ :=
        ((ht.eventually hmem).and self_mem_nhdsWithin).exists
      have := (IsFlatSide.mem_closure_iff hiff hy.2).1 (hsub hy)
      rw [hyr] at this
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
        mul_one] at this
      linarith [show (0 : ℝ) < r from hr]
    · exact ⟨fun z => C.collar (z.1, -z.2),
        C.isOpenEmbedding.comp ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding,
        range_comp_subset_range (fun z : C.surface × ℝ => (z.1, -z.2)) C.collar,
        fun s => by simp [C.collar_zero],
        fun s t ht => hp (mem_image_of_mem _ ⟨trivial, neg_pos.2 ht⟩)⟩
  · exact ⟨C.collar, C.isOpenEmbedding, subset_rfl, C.collar_zero,
      fun s t ht => hn (mem_image_of_mem _ ⟨trivial, ht⟩)⟩

/-- If the closure of a flat side with two collared surfaces as frontier is the product of the
first with the interval, an isotopy carries the second surface onto the first. -/
theorem IsFlatSide.exists_isIsotopicToIdRel_of_homeomorph_prod {U : Set M} (hU : IsFlatSide U)
    (C D : TwoSidedCut M) [ConnectedSpace C.surface] [ConnectedSpace D.surface]
    (hCD : Disjoint C.surface D.surface) (hC : manifoldInterior 2 C.surface = univ)
    (hfr : frontier U = C.surface ∪ D.surface) (Φ : closure U ≃ₜ C.surface × I) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧ φ '' D.surface = C.surface := by
  classical
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have : CompactSpace D.surface := isCompact_iff_compactSpace.1 D.isCompact
  have hM : manifoldInterior 3 M = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hCK : C.surface ⊆ closure U := fun x hx => frontier_subset_closure (hfr ▸ .inl hx)
  have hDK : D.surface ⊆ closure U := fun x hx => frontier_subset_closure (hfr ▸ .inr hx)
  -- the frontier goes to the ends
  have hend : ∀ z : closure U, (z : M) ∈ C.surface ∪ D.surface ↔ (Φ z).2 = 0 ∨ (Φ z).2 = 1 :=
    fun z => by
      rw [← mem_manifoldBoundary_prod_interval_iff hC, ← image_manifoldBoundary Φ,
        Φ.injective.mem_set_image, hU.manifoldBoundary_eq, mem_preimage, hfr]
  have hconst : ∀ {L : Set M}, L ⊆ C.surface ∪ D.surface → ConnectedSpace L →
      ∀ h : L ⊆ closure U, ∃ k : I, (k = 0 ∨ k = 1) ∧ ∀ s : L, (Φ (inclusion h s)).2 = k :=
    fun {L} hL hc h => by
      let q : L → ℝ := fun s => (Φ (inclusion h s)).2
      have hq : ∀ s, q s = 0 ∨ q s = 1 := fun s =>
        ((hend (inclusion h s)).1 (hL s.2)).imp (fun e => by simp [q, e]) fun e => by simp [q, e]
      obtain ⟨s₀⟩ := (inferInstance : Nonempty L)
      refine ⟨_, (hend (inclusion h s₀)).1 (hL s₀.2), fun s => Subtype.ext ?_⟩
      show q s = q s₀
      by_contra hne
      have hqc : Continuous q := continuous_subtype_val.comp
        (continuous_snd.comp (Φ.continuous.comp (continuous_inclusion h)))
      have hmem : (2⁻¹ : ℝ) ∈ range q := by
        rcases hq s with hs | hs <;> rcases hq s₀ with hs₀ | hs₀
        · exact absurd (hs.trans hs₀.symm) hne
        · exact mem_range_of_exists_le_of_exists_ge hqc ⟨s, by rw [hs]; norm_num⟩
            ⟨s₀, by rw [hs₀]; norm_num⟩
        · exact mem_range_of_exists_le_of_exists_ge hqc ⟨s₀, by rw [hs₀]; norm_num⟩
            ⟨s, by rw [hs]; norm_num⟩
        · exact absurd (hs.trans hs₀.symm) hne
      obtain ⟨z, hz⟩ := hmem
      rcases hq z with h | h <;> rw [hz] at h <;> norm_num at h
  obtain ⟨kC, hkC01, hkC⟩ := hconst subset_union_left ‹_› hCK
  obtain ⟨kD, hkD01, hkD⟩ := hconst subset_union_right ‹_› hDK
  wlog hk : kC = 0 generalizing Φ kC kD
  · refine this (Φ.trans ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph))
      (fun z => (hend z).trans ?_) (fun {L} hL hc h => ?_) (unitInterval.symm kC)
      (.inl (by rw [hkC01.resolve_left hk, unitInterval.symm_one]))
      (fun s => congrArg unitInterval.symm (hkC s))
      (unitInterval.symm kD) (hkD01.symm.imp (fun e => by rw [e, unitInterval.symm_one])
        fun e => by rw [e, unitInterval.symm_zero])
      (fun s => congrArg unitInterval.symm (hkD s))
      (by rw [hkC01.resolve_left hk, unitInterval.symm_one])
    · exact or_comm.trans (or_congr unitInterval.symm_eq_zero.symm unitInterval.symm_eq_one.symm)
    · obtain ⟨k, hk, hks⟩ := hconst hL hc h
      exact ⟨unitInterval.symm k, hk.symm.imp (fun e => by rw [e, unitInterval.symm_one])
        fun e => by rw [e, unitInterval.symm_zero], fun s => congrArg unitInterval.symm (hks s)⟩
  subst hk
  have hkD1 : kD = 1 := hkD01.resolve_left fun h => by
    obtain ⟨c⟩ := (inferInstance : Nonempty C.surface)
    rcases (hend (Φ.symm (c, 1))).2 (.inr (by simp)) with hz | hz
    · simpa using hkC ⟨_, hz⟩
    · simpa [h] using hkD ⟨_, hz⟩
  -- the product from the first surface
  let g : C.surface → C.surface := fun s => (Φ (inclusion hCK s)).1
  have hgc : Continuous g := continuous_fst.comp (Φ.continuous.comp (continuous_inclusion hCK))
  have hg : ∀ s, Φ (inclusion hCK s) = (g s, 0) := fun s => Prod.ext rfl (hkC s)
  have hgb : Bijective g := ⟨fun a b h => Subtype.ext (congrArg Subtype.val
    (Φ.injective ((hg a).trans ((congrArg (·, 0) h).trans (hg b).symm))) :), fun x => by
    rcases (hend (Φ.symm (x, 0))).2 (.inl (by simp)) with hz | hz
    · exact ⟨⟨_, hz⟩, congrArg Prod.fst (Φ.apply_symm_apply (x, 0))⟩
    · simpa [hkD1] using hkD ⟨_, hz⟩⟩
  let T : C.surface × I → M := fun p => Φ.symm (g p.1, p.2)
  have hTc : Continuous T := continuous_subtype_val.comp
    (Φ.symm.continuous.comp ((hgc.comp continuous_fst).prodMk continuous_snd))
  have hTi : Injective T := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Φ.symm.injective (Subtype.ext h))
    exact Prod.ext (hgb.1 h1) h2
  have hT0 : ∀ s, T (s, 0) = s := fun s =>
    congrArg Subtype.val (Φ.symm_apply_eq.2 (hg s).symm)
  have hTK : ∀ p, T p ∈ closure U := fun p => (Φ.symm _).2
  have hT1 : ∀ s, T (s, 1) ∈ D.surface := fun s => by
    rcases (hend (Φ.symm (g s, 1))).2 (.inr (by simp)) with hz | hz
    · simpa using hkC ⟨_, hz⟩
    · exact hz
  have hTD : ∀ d ∈ D.surface, ∃ s, T (s, 1) = d := fun d hd => by
    obtain ⟨s, hs⟩ := hgb.2 (Φ (inclusion hDK ⟨d, hd⟩)).1
    refine ⟨s, congrArg Subtype.val
      (Φ.symm_apply_eq.2 ?_ : Φ.symm (g s, 1) = inclusion hDK ⟨d, hd⟩)⟩
    exact Prod.ext hs ((hkD ⟨d, hd⟩).trans hkD1).symm
  -- the outer halves of small collars
  obtain ⟨O, O', hO, hO', hCO, hDO', hOO'⟩ :=
    SeparatedNhds.of_isCompact_isCompact C.isCompact D.isCompact hCD
  obtain ⟨C', hC', hC'O⟩ := C.exists_range_collar_subset hO hCO
  obtain ⟨D', hD', hD'O⟩ := D.exists_range_collar_subset hO' hDO'
  have : ConnectedSpace C'.surface := hC' ▸ ‹ConnectedSpace C.surface›
  have : ConnectedSpace D'.surface := hD' ▸ ‹ConnectedSpace D.surface›
  obtain ⟨bC, hbC, hbCr, hbC0, hbCout⟩ := hU.exists_outer_collar C'
    (hC'.trans_subset (hfr ▸ subset_union_left)) (by
      rintro x ⟨hx, hxf⟩
      rw [hfr] at hxf
      exact hC'.symm ▸ hxf.resolve_right fun h => hOO'.ne_of_mem (hC'O hx) (hDO' h) rfl)
  obtain ⟨bD, hbD, hbDr, hbD0, hbDout⟩ := hU.exists_outer_collar D'
    (hD'.trans_subset (hfr ▸ subset_union_right)) (by
      rintro x ⟨hx, hxf⟩
      rw [hfr] at hxf
      exact hD'.symm ▸ hxf.resolve_left fun h => hOO'.ne_of_mem (hCO h) (hD'O hx) rfl)
  let ι : C.surface → C'.surface := inclusion hC'.symm.subset
  let h : C.surface → D'.surface := fun s => ⟨T (s, 1), hD'.symm.subset (hT1 s)⟩
  have hh : Injective h := fun a b e =>
    congrArg Prod.fst (@hTi (a, 1) (b, 1) (congrArg (fun x : D'.surface => (x : M)) e))
  let E : C.surface × ℝ → M := fun p =>
    if p.2 ≤ 0 then bC (ι p.1, p.2)
    else if p.2 ≤ 1 then T (p.1, projIcc 0 1 zero_le_one p.2) else bD (h p.1, 1 - p.2)
  have hhc : Continuous h :=
    (hTc.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hEc : Continuous E := by
    refine Continuous.if_le (hbC.continuous.comp
      (((continuous_inclusion hC'.symm.subset).comp continuous_fst).prodMk continuous_snd))
      (Continuous.if_le (hTc.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
        (hbD.continuous.comp ((hhc.comp continuous_fst).prodMk
          (continuous_const.sub continuous_snd))) continuous_snd continuous_const ?_)
      continuous_snd continuous_const ?_
    · rintro ⟨s, t⟩ (rfl : t = 1)
      simp only [sub_self, hbD0, projIcc_right]
      rfl
    · rintro ⟨s, t⟩ (rfl : t = 0)
      simp only [zero_le_one, if_true, hbC0, projIcc_left]
      exact (hT0 s).symm
  have hcase : ∀ p : C.surface × ℝ, (p.2 < 0 ∧ E p = bC (ι p.1, p.2) ∧ E p ∉ closure U) ∨
      (∃ t : I, (t : ℝ) = p.2 ∧ E p = T (p.1, t)) ∨
      (1 < p.2 ∧ E p = bD (h p.1, 1 - p.2) ∧ E p ∉ closure U) := fun p => by
    rcases lt_or_ge p.2 0 with h0 | h0
    · have : E p = bC (ι p.1, p.2) := if_pos h0.le
      exact .inl ⟨h0, this, this ▸ hbCout _ _ h0⟩
    · rcases lt_or_ge 1 p.2 with h1 | h1
      · have : E p = bD (h p.1, 1 - p.2) := by
          show ite _ _ _ = _
          rw [if_neg (by linarith), if_neg (by linarith)]
        exact .inr (.inr ⟨h1, this, this ▸ hbDout _ _ (by linarith)⟩)
      · refine .inr (.inl ⟨⟨p.2, h0, h1⟩, rfl, ?_⟩)
        show ite _ _ _ = _
        rcases h0.eq_or_lt with h | h
        · rw [if_pos h.ge, show (⟨p.2, h0, h1⟩ : I) = 0 from Subtype.ext h.symm, ← h, hbC0]
          exact (hT0 p.1).symm
        · rw [if_neg h.not_ge, if_pos h1, projIcc_of_mem _ (⟨h0, h1⟩ : p.2 ∈ Icc (0 : ℝ) 1)]
  have hsep : ∀ a b, bC a ≠ bD b := fun a b e =>
    hOO'.ne_of_mem (hC'O (hbCr (mem_range_self a))) (hD'O (hbDr (mem_range_self b))) e
  have hEi : Injective E := fun p q e => by
    rcases hcase p with ⟨-, ep, hp⟩ | ⟨t, htp, ep⟩ | ⟨-, ep, hp⟩ <;>
      rcases hcase q with ⟨-, eq, hq⟩ | ⟨t', htq, eq⟩ | ⟨-, eq, hq⟩ <;>
      rw [ep, eq] at e <;> (try rw [ep] at hp) <;> (try rw [eq] at hq)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbC.injective e)
      exact Prod.ext (inclusion_injective hC'.symm.subset h1) h2
    · exact absurd (hTK _) (e ▸ hp)
    · exact absurd e (hsep _ _)
    · exact absurd (hTK _) (e.symm ▸ hq)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hTi e)
      exact Prod.ext h1 (htp ▸ htq ▸ congrArg Subtype.val h2)
    · exact absurd (hTK _) (e.symm ▸ hq)
    · exact absurd e.symm (hsep _ _)
    · exact absurd (hTK _) (e ▸ hp)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbD.injective e)
      exact Prod.ext (hh h1) (sub_right_inj.1 h2)
  have hint : ∀ p : C.surface × ℝ, p ∈ manifoldInterior 3 (C.surface × ℝ) := fun p => by
    have : Nonempty (C.surface × ℝ) := ⟨p⟩
    refine (OpenPartialHomeomorph.mem_manifoldInterior_iff
      (C.isOpenEmbedding.toOpenPartialHomeomorph C.collar) (mem_univ p)).2 ?_
    rw [hM]
    exact mem_univ _
  have hE : IsOpenEmbedding E := .of_continuous_injective_isOpenMap hEc hEi
    (isOpenMap_of_injective_interior hint (fun y => hM ▸ mem_univ y) hEc hEi)
  obtain ⟨φ, hφ, hφE⟩ := exists_isIsotopicToIdRel_level hE
  have hE1 : ∀ s, E (s, 1) = T (s, 1) := fun s => by simp [E]
  have hE0 : ∀ s, E (s, 0) = (s : M) := fun s => by
    show ite _ _ _ = _
    rw [if_pos le_rfl, hbC0]
  refine ⟨φ, hφ, Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨s, rfl⟩ := hTD d hd
    rw [← hE1, hφE, hE0]
    exact s.2
  · exact ⟨T (⟨x, hx⟩, 1), hT1 _, by rw [← hE1, hφE, hE0]⟩

end Product

namespace TwoSidedCut

/-- In a closed orientable irreducible manifold without second homotopy, an isotopy carries a
connected π₁-injective surface, no sphere, onto another that misses it if a piece of each has the
same stabiliser. -/
theorem exists_isIsotopicToIdRel_of_parallel {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E3 M] [SecondCountableTopology M]
    (hor : IsOrientableManifold 3 M) (hirr : IsIrreducible M)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) (C D : TwoSidedCut M)
    (hCD : Disjoint C.surface D.surface) [ConnectedSpace C.surface] [ConnectedSpace D.surface]
    (hC : manifoldInterior 2 C.surface = univ) (hD : manifoldInterior 2 D.surface = univ)
    (hCi : IsPi1Injective C.surface) (hDi : IsPi1Injective D.surface)
    (hCs : IsEmpty (C.surface ≃ₜ Metric.sphere (0 : E3) 1))
    (hDs : IsEmpty (D.surface ≃ₜ Metric.sphere (0 : E3) 1))
    {x₀ : M} {e : Piece x₀ C.surface} {e' : Piece x₀ D.surface}
    (he : stabilizer (FundamentalGroup M x₀) e = stabilizer (FundamentalGroup M x₀) e') :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧ φ '' D.surface = C.surface := by
  have hCinf := C.infinite_fundamentalGroup hor hC hCs
  have hDinf := D.infinite_fundamentalGroup hor hD hDs
  obtain ⟨U, hU, hfr, hpc, -, hbC, hbD⟩ :=
    exists_regionBetween hπ₂ C D hCD hC hD hCi hDi hCinf hDinf he
  have hCK : C.surface ⊆ closure U := fun x hx => frontier_subset_closure (hfr ▸ .inl hx)
  have hDK : D.surface ⊆ closure U := fun x hx => frontier_subset_closure (hfr ▸ .inr hx)
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
  obtain ⟨d₀⟩ := (inferInstance : Nonempty D.surface)
  have hne : U.Nonempty := closure_nonempty_iff.1 ⟨s₀, hCK s₀.2⟩
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have : PathConnectedSpace (closure U) := isPathConnected_iff_pathConnectedSpace.1 hpc
  have horK := hU.isOrientableManifold hne hor
  -- no ball holds either surface
  have hnot : ∀ {L : Set M}, IsPi1Injective L → (∀ s : L, Infinite (FundamentalGroup L s)) →
      L.Nonempty → ∀ f : Metric.closedBall (0 : E3) 1 → M, IsEmbedding f → ¬ L ⊆ range f :=
    fun {L} hLi hLinf ⟨x, hx⟩ f hf hsub => by
      have := (convex_closedBall (0 : E3) 1).contractibleSpace ⟨0, by simp⟩
      have : ContractibleSpace (range f) := hf.toHomeomorph.symm.contractibleSpace
      have := hLinf ⟨x, hx⟩
      have : Injective (FundamentalGroup.map
          (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(L, range f)) ⟨x, hx⟩) :=
        fundamentalGroup_map_injective_of_comp
          (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(range f, M))) (hLi _)
      exact not_finite_iff_infinite.2 ‹_› (Finite.of_injective _ this)
  have hirrK : IsIrreducible (closure U) := by
    refine hU.isIrreducible isOpen_univ (hirr.of_homeomorph (Homeomorph.Set.univ M).symm)
      (subset_univ U) fun y hy f hf _ hsub => ?_
    have key : ∀ {L : Set M}, IsPreconnected L → L ⊆ frontier U → y ∈ L → L ⊆ range f :=
      fun {L} hL hLF hyL => (hL.subset_connectedComponentIn hyL hLF).trans hsub
    rcases hfr.subset hy with h | h
    · exact hnot hCi hCinf ⟨y, h⟩ f hf (key
        (isConnected_iff_connectedSpace.2 ‹_›).isPreconnected (hfr ▸ subset_union_left) h)
    · exact hnot hDi hDinf ⟨y, h⟩ f hf (key
        (isConnected_iff_connectedSpace.2 ‹_›).isPreconnected (hfr ▸ subset_union_right) h)
  -- the boundary of the region
  have hbd : ∀ z : closure U,
      z ∈ manifoldBoundary 3 (closure U) ↔ (z : M) ∈ C.surface ∪ D.surface := fun z => by
    rw [hU.manifoldBoundary_eq, mem_preimage, hfr]
  let jC : C(C.surface, manifoldBoundary 3 (closure U)) :=
    ⟨fun s => ⟨inclusion hCK s, (hbd _).2 (.inl s.2)⟩, by fun_prop⟩
  let jD : C(D.surface, manifoldBoundary 3 (closure U)) :=
    ⟨fun s => ⟨inclusion hDK s, (hbd _).2 (.inr s.2)⟩, by fun_prop⟩
  let ι : C(manifoldBoundary 3 (closure U), closure U) := ⟨Subtype.val, continuous_subtype_val⟩
  have hinjB : ∀ {L L' : Set M} (h : L ⊆ closure U) (j : C(L, manifoldBoundary 3 (closure U))),
      ι.comp j = ⟨inclusion h, continuous_inclusion h⟩ → IsClosed L → IsClosed L' →
      Disjoint L L' → C.surface ∪ D.surface ⊆ L ∪ L' →
      (∀ s, Bijective (FundamentalGroup.map (⟨inclusion h, continuous_inclusion h⟩ :
        C(L, closure U)) s)) → ∀ s, Injective (FundamentalGroup.map ι (j s)) :=
    fun {L L'} h j hj hL hL' hd hsub hb s => by
      have hsurj : Surjective (FundamentalGroup.map j s) := fun γ => by
        induction γ using Path.Homotopic.Quotient.ind with | mk η => ?_
        have hval : ∀ z, (((j z : manifoldBoundary 3 (closure U)) : closure U) : M) = z :=
          fun z => congrArg Subtype.val (DFunLike.congr_fun hj z)
        have hm : ∀ w, ((η w : closure U) : M) ∈ L :=
          Piece.forall_mem_left hL hL' hd
            (η.map (continuous_subtype_val.comp continuous_subtype_val))
            (fun w => hsub ((hbd _).1 (η w).2))
            (show (((j s : manifoldBoundary 3 (closure U)) : closure U) : M) ∈ L by
              rw [hval]; exact s.2)
        let l : Path s s :=
          { toFun := fun w => ⟨_, hm w⟩
            continuous_toFun := by fun_prop
            source' := Subtype.ext (by simp [hval])
            target' := Subtype.ext (by simp [hval]) }
        refine ⟨FundamentalGroup.fromPath (qmk l), congrArg (fun p =>
          FundamentalGroup.fromPath (qmk p)) (Path.ext (funext fun w => ?_))⟩
        exact Subtype.ext (Subtype.ext (hval (l w)))
      intro a b hab
      obtain ⟨a, rfl⟩ := hsurj a
      obtain ⟨b, rfl⟩ := hsurj b
      refine congrArg _ ((hj ▸ hb s).1 ?_)
      rw [fundamentalGroup_map_comp_apply, fundamentalGroup_map_comp_apply]
      exact hab
  have hCc := C.isCompact.isClosed
  have hDc := D.isCompact.isClosed
  have hM₀ : IsPi1Injective (manifoldBoundary 3 (closure U)) := fun z => by
    rcases (hbd z.1).1 z.2 with hz | hz
    · obtain ⟨s, rfl⟩ : ∃ s, jC s = z := ⟨⟨_, hz⟩, rfl⟩
      exact hinjB hCK jC rfl hCc hDc hCD subset_rfl (hbC hCK) _
    · obtain ⟨s, rfl⟩ : ∃ s, jD s = z := ⟨⟨_, hz⟩, rfl⟩
      exact hinjB hDK jD rfl hDc hCc hCD.symm (union_comm _ _).subset (hbD hDK) _
  -- the component of the first surface
  have hcc : connectedComponent (jC s₀) = range jC := by
    refine Subset.antisymm ?_ ((isConnected_range jC.continuous).subset_connectedComponent
      (mem_range_self s₀))
    have hval : Continuous fun z : manifoldBoundary 3 (closure U) => ((z : closure U) : M) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hcl : IsClopen {z : manifoldBoundary 3 (closure U) | ((z : closure U) : M) ∈ C.surface} :=
      ⟨hCc.preimage hval, (ext fun z => ⟨fun h h' => hCD.ne_of_mem h h' rfl,
        fun h => ((hbd _).1 z.2).resolve_right h⟩ :
          {z : manifoldBoundary 3 (closure U) | ((z : closure U) : M) ∈ C.surface} =
            {z : manifoldBoundary 3 (closure U) | ((z : closure U) : M) ∈ D.surface}ᶜ) ▸
          (hDc.preimage hval).isOpen_compl⟩
    exact (hcl.connectedComponent_subset s₀.2).trans fun z hz => ⟨⟨_, hz⟩, rfl⟩
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  let κ : C.surface ≃ₜ connectedComponent (jC s₀) :=
    (jC.continuous.isClosedEmbedding fun a b e => Subtype.ext
      (congrArg (fun z : manifoldBoundary 3 (closure U) => ((z : closure U) : M)) e)
      ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hcc.symm)
  have hac : jD d₀ ∉ connectedComponent (jC s₀) := by
    rw [hcc]
    rintro ⟨s, hs⟩
    exact hCD.ne_of_mem s.2 d₀.2
      (congrArg (fun z : manifoldBoundary 3 (closure U) => ((z : closure U) : M)) hs)
  let γ : Quotient (ι (jC s₀)) (ι (jD d₀)) := qmk (PathConnectedSpace.somePath _ _)
  have hle : ∀ β : Quotient (jD d₀) (jD d₀), ∃ α : Quotient (jC s₀) (jC s₀),
      (α.map ι).trans γ = γ.trans (β.map ι) := fun β => by
    obtain ⟨α, hα⟩ :=
      (hbC hCK s₀).2 (FundamentalGroup.fromPath (γ.trans ((β.map ι).trans γ.symm)))
    induction α using Path.Homotopic.Quotient.ind with | mk l => ?_
    have h : (qmk (l.map jC.continuous)).map ι = γ.trans ((β.map ι).trans γ.symm) := hα
    refine ⟨qmk (l.map jC.continuous), ?_⟩
    rw [h]
    simp [Path.Homotopic.Quotient.trans_assoc]
  have hge : ∀ α : Quotient (jC s₀) (jC s₀), ∃ β : Quotient (jD d₀) (jD d₀),
      (α.map ι).trans γ = γ.trans (β.map ι) := fun α => by
    obtain ⟨β, hβ⟩ :=
      (hbD hDK d₀).2 (FundamentalGroup.fromPath (γ.symm.trans ((α.map ι).trans γ)))
    induction β using Path.Homotopic.Quotient.ind with | mk l => ?_
    have h : (qmk (l.map jD.continuous)).map ι = γ.symm.trans ((α.map ι).trans γ) := hβ
    refine ⟨qmk (l.map jD.continuous), ?_⟩
    rw [h]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  -- the region is the product
  have hbdne : (manifoldBoundary 3 (closure U)).Nonempty := ⟨_, (jC s₀).2⟩
  obtain ⟨P, _, _, _, _, _, _, o, g, hg, hgb, hP, hr, hgne, ψ, hψ⟩ :=
    hirrK.exists_sideModel horK hbdne
  obtain ⟨Φ⟩ := hg.nonempty_homeomorph_prod_of_boundary_groups hgb hgne
    (Chartwise.isPeripherallyRigid_of_chains o o (Chartwise.not_forall_isStageChain_univ hP) hg hgb
      (subset_univ _) hr hgne) ψ hψ horK
    (hirrK.subsingleton_piTwo_of_manifoldBoundary_nonempty horK hbdne) hM₀
    ⟨fun h => hCs.false (κ.trans h)⟩ hac γ hle hge
  exact hU.exists_isIsotopicToIdRel_of_homeomorph_prod C D hCD hC hfr
    (Φ.trans (κ.symm.prodCongr (Homeomorph.refl I)))

end TwoSidedCut

end Canon

end
