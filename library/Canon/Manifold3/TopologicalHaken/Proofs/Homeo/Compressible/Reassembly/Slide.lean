/-
Sliding the ends of bands over other bands.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintParts
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintStars
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndMove
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.SlideSystem

/-!
# Slides

A built manifold is built with one pair reversed, by reading the band the other way.  It is built
with one end of a pair at a linked label: in the core of the band of the pair the other bands join
the two labels, so the disc of the end moves there, and the other bands are pulled back by that
move.

## Main results

* `LowDimensionalTopology.Blueprint.IsBuilt.reverse`, `LowDimensionalTopology.Blueprint.IsBuilt.move`.
* `LowDimensionalTopology.Blueprint.slides`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Function AlgebraicTopology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- The index of one of the values of a family, and the family with another value there. -/
theorem exists_index_of_map_eq_cons {α γ : Type*} [Fintype α] [DecidableEq α] {g : α → γ} {a : γ}
    {G : Multiset γ} (h : a ::ₘ G = (Finset.univ : Finset α).val.map g) :
    ∃ i, g i = a ∧ (∀ e ∈ G, ∃ k, k ≠ i ∧ g k = e) ∧
      ∀ b, (Finset.univ : Finset α).val.map (update g i b) = b ::ₘ G := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (h ▸ Multiset.mem_cons_self a G)
  have hs : (Finset.univ : Finset α).val = i ::ₘ (Finset.univ.erase i).val := by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val i)]
  rw [hs, Multiset.map_cons, hi, Multiset.cons_inj_right] at h
  refine ⟨i, hi, fun e he => ?_, fun b => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 (h ▸ he)
    exact ⟨k, Finset.ne_of_mem_erase hk, rfl⟩
  · rw [hs, Multiset.map_cons, update_self, h]
    exact congrArg _ (Multiset.map_congr rfl fun k hk =>
      update_of_ne (Finset.ne_of_mem_erase hk) _ _)

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X)

/-- The interior of the core in the interior of the core of one band. -/
def interiorInSingle (hX : IsTopologicalManifoldWithBoundary 3 X) (i : Fin D.num) :
    C(manifoldInterior 3 D.core, manifoldInterior 3 (D.single i).core) where
  toFun x := ⟨⟨x.1.1, D.core_subset_single_core i x.1.2⟩, not_not.1 fun h => by
    rcases ((D.single i).mem_manifoldBoundary_core_iff hX).1 h with hb | ⟨q, hq, e⟩
    · exact (D.mem_manifoldBoundary_core_iff hX).2 (Or.inl hb) x.2
    · exact (D.mem_manifoldBoundary_core_iff hX).2 (Or.inr ⟨(i, q.2), hq, e⟩) x.2⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

end DiscSystem

namespace Blueprint

open EdgeSlides (Linked)

variable {X K V ι : Type} [TopologicalSpace X] [TopologicalSpace K]
  {P : Blueprint K V ι} {hX : IsTopologicalManifoldWithBoundary 3 X}
  {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}

/-- **A band read the other way.** -/
theorem IsBuilt.reverse (hb : P.IsBuilt hX O col) {u v : V} {G : Multiset (V × V)}
    (hedges : P.edges = (u, v) ::ₘ G) :
    ({ P with edges := (v, u) ::ₘ G } : Blueprint K V ι).IsBuilt hX O col := by
  classical
  obtain ⟨D, φ, g, hsign, hcol, hg, hends⟩ := hb
  obtain ⟨i₀, hi, -, hmap⟩ := exists_index_of_map_eq_cons (hedges.symm.trans hg)
  let flip : Fin D.num → ℝ → ℝ := fun k t => if k = i₀ then -t else t
  have hflip : ∀ k t, flip k (flip k t) = t := fun k t => by simp only [flip]; split_ifs <;> simp
  have hflipc : Continuous fun p : Fin D.num × Disc × ℝ => flip p.1 p.2.2 := by
    refine continuous_prod_of_discrete_left.2 fun k => ?_
    by_cases hk : k = i₀ <;> simp only [flip, hk, if_true, if_false] <;> fun_prop
  have habs : ∀ k t, |flip k t| = |t| := fun k t => by
    simp only [flip]
    split_ifs <;> simp
  let σ : Fin D.num × Disc × ℝ ≃ₜ Fin D.num × Disc × ℝ :=
    { toFun := fun p => (p.1, p.2.1, flip p.1 p.2.2)
      invFun := fun p => (p.1, p.2.1, flip p.1 p.2.2)
      left_inv := fun p => by simp [hflip]
      right_inv := fun p => by simp [hflip]
      continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hflipc)
      continuous_invFun :=
        continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hflipc) }
  let E : DiscSystem X := ⟨D.num, D.band ∘ σ, D.isOpenEmbedding.comp σ.isOpenEmbedding,
    fun p => D.band_mem_boundary (σ p)⟩
  have hcore : D.core = E.core := congrArg compl (by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨σ.symm p, (habs _ _).trans_lt hp, congrArg D.band (σ.apply_symm_apply p)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨σ p, (habs _ _).trans_lt hp, rfl⟩)
  refine ⟨E, φ.trans (Homeomorph.setCongr hcore), update g i₀ (v, u), ?_, fun w => ?_,
    (hmap _).symm, fun i z s => ?_⟩
  · convert hsign using 1
    exact ContinuousMap.ext fun x => Subtype.ext rfl
  · rintro _ ⟨x, hx, rfl⟩
    rcases hcol w (mem_image_of_mem φ hx) with h | ⟨p, hp, hbase, e⟩
    · exact Or.inl h
    refine Or.inr ⟨σ.symm p, (habs _ _).trans hp, ?_, ?_⟩
    · show D.band (p.1, DiscSystem.rimPoint, flip p.1 0) ∈ col _
      rw [show flip p.1 0 = 0 by simp [flip]]
      exact hbase
    · exact (congrArg D.band (σ.apply_symm_apply p)).trans e
  · by_cases hk : i = i₀
    · obtain ⟨x, hx, e⟩ := hends i z (!s)
      refine ⟨x, ?_, e.trans (congrArg D.band ?_)⟩
      · rw [hk, hi] at hx
        rw [hk, update_self]
        cases s <;> simpa using hx
      · cases s <;> simp [σ, flip, hk]
    · obtain ⟨x, hx, e⟩ := hends i z s
      refine ⟨x, ?_, e.trans (congrArg D.band ?_)⟩
      · rwa [update_of_ne hk]
      · simp [σ, flip, hk]

/-- **One end of a band moves to a linked label.** -/
theorem IsBuilt.move [CompactSpace X] [Finite V] [Finite ι] (hO : IsOrientation O)
    (hc : IsBoundaryColouring col) (hP : P.IsProper) (hb : P.IsBuilt hX O col) {u v u' : V}
    {G : Multiset (V × V)} (hedges : P.edges = (u, v) ::ₘ G) (hu : Linked G u u') :
    ({ P with edges := (u', v) ::ₘ G } : Blueprint K V ι).IsBuilt hX O col := by
  classical
  have := hX.t2Space
  obtain ⟨D, φ, g, hsign, hcol, hg, hends⟩ := hb
  obtain ⟨i₀, hi, hG, hmap⟩ := exists_index_of_map_eq_cons (hedges.symm.trans hg)
  have hends' : ∀ (k : D.Side) (z : Disc), ∃ x ∈ P.vert (if k.2 then (g k.1).1 else (g k.1).2),
      (φ x : X) = D.band (k.1, z, DiscSystem.height k.2) := fun k z => hends k.1 z k.2
  have hW := D.isTopologicalManifoldWithBoundary_single_core hX
    (hP.isManifold.of_isOpenEmbedding φ.symm.isOpenEmbedding) i₀
  have : CompactSpace (D.single i₀).core :=
    isCompact_iff_compactSpace.1 (D.single i₀).isClosed_core.isCompact
  have := locallyConnectedSpace_manifoldBoundary hW
  have hOW : IsOrientation (pullbackOrientation ((D.single i₀).coreInteriorMap hX) O) :=
    hO.pullback ((D.single i₀).isOpenEmbedding_coreInteriorMap hX).isLocalHomeomorph
  let inX : manifoldBoundary 3 (D.single i₀).core → X := fun p => ((p : (D.single i₀).core) : X)
  have hinX : Continuous inX := continuous_subtype_val.comp continuous_subtype_val
  -- the two ends and the target
  let p : Bool → ℂ → manifoldBoundary 3 (D.single i₀).core :=
    (D.single i₀).endPlane hX (0 : Fin 1)
  have hpe : ∀ b, IsOpenEmbedding (p b) := (D.single i₀).isOpenEmbedding_endPlane hX (0 : Fin 1)
  have hpdisc : ∀ b (z : Disc), inX (p b z) = D.band (i₀, z, DiscSystem.height b) := fun b z =>
    (D.single i₀).endPlane_apply_of_norm_le hX (0 : Fin 1) b (mem_closedBall_zero_iff.1 z.2)
  have hy₀ : inX (p true 5) ∈ labelPart P D φ u := by
    refine ⟨⟨_, ?_, congrArg Subtype.val (D.apply_corePlane hX φ (i₀, true) 5)⟩, ?_⟩
    · have h := hP.range_corePlane_subset D hX φ (hends' (i₀, true)) ⟨5, rfl⟩
      simpa [hi] using h
    · rintro ⟨q, hq, e⟩
      change D.band q = D.band (D.endCoord i₀ true 5) at e
      rw [D.isOpenEmbedding.injective e] at hq
      norm_num [DiscSystem.endCoord, DiscSystem.height] at hq
  obtain ⟨y', hy', hyB⟩ := exists_point_off_bands hX hP hends' u'
  obtain ⟨hy1, hy2⟩ := labelPart_subset_single hX hP i₀ u' y' hy'
  let y : manifoldBoundary 3 (D.single i₀).core := ⟨⟨y', hy1⟩, hy2⟩
  set C := connectedComponent y
  have hC : connectedComponent (p true 5) = C :=
    mem_connectedComponentIn_of_linked hX hP hends' hG hu hy₀ (y' := y) hy'
  obtain ⟨q, hqe, hq0, hqO⟩ := exists_isOpenEmbedding_complex
    ((isOpen_connectedComponent (x := y)).inter
      ((D.isClosed_band_image univ 2).isOpen_compl.preimage hinX))
    (x := y) ⟨mem_connectedComponent, fun ⟨a, ha, e⟩ => hyB ⟨a, ha.2, e⟩⟩
    (isPlanarAt_manifoldBoundary hW y)
  have hdisj : ∀ {b b' w w'}, p b w = p b' w' → b = b' := fun {b b' w w'} h =>
    (Prod.ext_iff.1 ((D.single i₀).eq_of_endPlane_eq hX (k := ((0 : Fin 1), b))
      (l := ((0 : Fin 1), b')) h)).2
  set U : Set (manifoldBoundary 3 (D.single i₀).core) := C \ p false '' closedBall 0 1
  have hUo : IsOpen U := isOpen_connectedComponent.sdiff
    ((isCompact_closedBall 0 1).image (hpe false).continuous).isClosed
  have hUc : IsPreconnected U := by
    by_cases h : (range (p false) ∩ C).Nonempty
    · obtain ⟨x, hx, hxC⟩ := h
      refine isPreconnected_diff_disc isPreconnected_connectedComponent (hpe false) ?_
      exact connectedComponent_eq hxC ▸
        (isPreconnected_range (hpe false).continuous).subset_connectedComponent hx
    · rw [show U = C from sdiff_eq_left.2 ((disjoint_iff_inter_eq_empty.2
        (not_nonempty_iff_eq_empty.1 h)).symm.mono_right (image_subset_range _ _))]
      exact isPreconnected_connectedComponent
  have hpU : range (p true) ⊆ U := fun x hx => by
    refine ⟨hC ▸ (isPreconnected_range (hpe true).continuous).subset_connectedComponent
      ⟨5, rfl⟩ hx, ?_⟩
    rintro ⟨w, -, e⟩
    obtain ⟨w', rfl⟩ := hx
    exact Bool.false_ne_true (hdisj e)
  have hqU : range q ⊆ U := fun x hx => by
    refine ⟨(hqO hx).1, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact (hqO hx).2 ⟨(i₀, ⟨w, hw⟩, DiscSystem.height false),
      ⟨trivial, by rw [DiscSystem.abs_height]; norm_num⟩, (hpdisc false ⟨w, hw⟩).symm⟩
  obtain ⟨ψ, r, -, hψ, hfix, hkeep, hψs⟩ :=
    exists_homeomorph_disc_move hW hOW hUo hUc (hpe true) hqe hpU hqU
  have hlow : ∀ z : Disc, ψ (p false z : (D.single i₀).core) = p false z := fun z =>
    hfix _ fun h => h.2 ⟨z, z.2, rfl⟩
  have hend : ∀ (z : Disc) (t : ℝ), |t| = 1 → ∀ x : (D.single i₀).core,
      (x : X) = D.band (i₀, z, t) → ∃ b, t = DiscSystem.height b ∧ x = p b z := by
    intro z t ht x hx
    obtain ⟨b, rfl⟩ : ∃ b, t = DiscSystem.height b := by
      rcases (abs_eq zero_le_one).1 ht with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    exact ⟨b, rfl, Subtype.ext (hx.trans (hpdisc b z).symm)⟩
  -- the pulled back system
  obtain ⟨E, π, χ, hχ, hπ₀, hπ₁, hEcol⟩ := D.exists_pullbackSystem hX i₀ ψ (by
    rintro k hk z t ht ⟨⟨m, w, s⟩, hs, e⟩
    obtain ⟨b, -, hbw⟩ := hend w s hs _ e.symm
    have hk' : ψ (p b w : (D.single i₀).core) = ⟨D.band (k, z, t),
        D.band_mem_single_core hk z t⟩ := by rw [← hbw, ψ.apply_symm_apply]
    cases b
    · rw [hlow w] at hk'
      exact hk (congrArg Prod.fst (D.isOpenEmbedding.injective
        ((congrArg Subtype.val hk').symm.trans (hpdisc false w))))
    · rw [hψ w (mem_closedBall_zero_iff.1 w.2)] at hk'
      exact (hqO (mem_range_self (r w))).2
        ⟨(k, z, t), ⟨trivial, ht⟩, (congrArg Subtype.val hk').symm⟩)
  have hχs : ∀ a : D.core, ∃ h : (a : X) ∈ (D.single i₀).core,
      (χ.symm a : X) = ψ.symm ⟨a, h⟩ := fun a => by
    obtain ⟨h, he⟩ := hχ (χ.symm a)
    rw [χ.apply_symm_apply] at he
    refine ⟨D.core_subset_single_core i₀ a.2, ?_⟩
    rw [show (⟨(a : X), D.core_subset_single_core i₀ a.2⟩ : (D.single i₀).core) =
      ψ ⟨χ.symm a, h⟩ from Subtype.ext he, ψ.symm_apply_apply]
  refine ⟨E, φ.trans χ.symm, update g i₀ (u', v) ∘ π, ?_, fun w => ?_, ?_, fun i z s => ?_⟩
  · -- the orientation
    let j := D.interiorInSingle hX i₀
    have hj : MapsOrientation (j.comp (interiorMap φ)) P.orient
        (pullbackOrientation ((D.single i₀).coreInteriorMap hX) O) := by
      refine mapsOrientation_pullback ((D.single i₀).coreInteriorMap_injective hX) ?_
      convert hasOrientationSign_one_iff.1 hsign using 1
      exact ContinuousMap.ext fun x => Subtype.ext rfl
    have hinv := mapsOrientation_of_inverse hOW hOW (f := interiorMap ψ)
      (g := interiorMap ψ.symm) (fun _ => Subtype.ext (ψ.symm_apply_apply _))
      (fun _ => Subtype.ext (ψ.apply_symm_apply _)) (hasOrientationSign_one_iff.1 hψs)
    have h := ((hasOrientationSign_one_iff.2 hj).comp (hasOrientationSign_one_iff.2 hinv)).comp
      (hasOrientationSign_one_iff.2 (mapsOrientation_pullbackOrientation_self hO
        ((D.single i₀).coreInteriorMap_injective hX)))
    rw [one_mul, one_mul] at h
    convert h using 1
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    obtain ⟨_, he⟩ := hχs (φ x)
    exact he
  · -- the colours
    obtain ⟨_, ⟨⟨x, hx, rfl⟩, hne⟩, -⟩ := exists_point_off_bands hX hP hends' w
    have hxj : (φ x : X) ∈ col (P.colour w) := (hcol w (mem_image_of_mem φ hx)).resolve_right
      fun ⟨a, ha, _, e⟩ => hne ⟨a, ha, e⟩
    have hEc := E.isBoundaryColouring_coreColour hX hc
    refine hEc.subset_of_isPreconnected ((hP.isConnected w).isPreconnected.image _
      (φ.trans χ.symm).continuous.continuousOn) ?_ (mem_image_of_mem _ hx) ?_
    · rw [← Canon.image_manifoldBoundary (φ.trans χ.symm)]
      exact image_mono fun a ha => hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨w, ha⟩)
    obtain ⟨hW', he⟩ := hχs (φ x)
    refine hEcol ι col _ _ (show ((φ.trans χ.symm) x : X) ∈ _ from he ▸ (ψ.symm _).2) ?_
    rw [show (⟨((φ.trans χ.symm) x : X), _⟩ : (D.single i₀).core) = ψ.symm ⟨φ x, hW'⟩ from
      Subtype.ext he]
    -- the move keeps each component of the boundary
    have hxb : (⟨φ x, hW'⟩ : (D.single i₀).core) ∈ manifoldBoundary 3 (D.single i₀).core :=
      ((D.single i₀).mem_manifoldBoundary_core_iff hX).2
        (Or.inl (hc.iUnion_eq.le (mem_iUnion.2 ⟨_, hxj⟩)))
    let a : manifoldBoundary 3 (D.single i₀).core := (boundaryMap ψ).symm ⟨_, hxb⟩
    have haψ : ψ (a : (D.single i₀).core) = ⟨φ x, hW'⟩ := ψ.apply_symm_apply _
    obtain ⟨S, hS, haS, hxS⟩ : ∃ S : Set (manifoldBoundary 3 (D.single i₀).core),
        IsPreconnected S ∧ a ∈ S ∧ ⟨_, hxb⟩ ∈ S := by
      by_cases ha : a ∈ U
      · obtain ⟨b, hbU, hb⟩ := hkeep a ha
        exact ⟨U, hUc, ha, (show b = ⟨_, hxb⟩ from Subtype.ext (hb.symm.trans haψ)) ▸ hbU⟩
      · exact ⟨{a}, isPreconnected_singleton, rfl, Subtype.ext (haψ.symm.trans (hfix a ha))⟩
    exact ((D.single i₀).isBoundaryColouring_coreColour hX hc).subset_of_isPreconnected
      (hS.image _ continuous_subtype_val.continuousOn)
      (image_subset_iff.2 fun b _ => b.2) (mem_image_of_mem _ hxS) (Or.inl hxj)
      (mem_image_of_mem _ haS)
  · show (u', v) ::ₘ G = _
    rw [← hmap, ← Multiset.map_map]
    exact congrArg _ (congrArg Finset.val (Finset.map_univ_equiv π)).symm
  · have hmem : E.band (i, z, DiscSystem.height s) ∈ E.core :=
      E.ends_subset_core ⟨_, DiscSystem.abs_height s, rfl⟩
    refine ⟨φ.symm (χ ⟨_, hmem⟩), ?_, by simp; rfl⟩
    by_cases hk : π i = i₀
    swap
    · obtain ⟨x, hx, e⟩ := hends (π i) z s
      rw [show χ ⟨_, hmem⟩ = φ x from Subtype.ext
        ((hπ₁ i z _ ⟨_, hmem⟩ (DiscSystem.abs_height s) hk rfl).trans e.symm),
        φ.symm_apply_apply, comp_apply, update_of_ne hk]
      exact hx
    obtain ⟨h, he⟩ := hχ ⟨_, hmem⟩
    have hval : E.band (i, z, DiscSystem.height s) = inX (p s z) := by
      rw [hπ₀ i z _ (DiscSystem.abs_height s) hk, hk, hpdisc]
    rw [show (⟨_, h⟩ : (D.single i₀).core) = p s z from Subtype.ext hval] at he
    simp only [comp_apply, hk, update_self]
    cases s
    · rw [hlow z] at he
      obtain ⟨x, hx, e⟩ := hends i₀ z false
      rw [show χ ⟨_, hmem⟩ = φ x from Subtype.ext (he.trans ((hpdisc false z).trans e.symm)),
        φ.symm_apply_apply]
      simpa [hi] using hx
    · rw [hψ z (mem_closedBall_zero_iff.1 z.2)] at he
      -- the target plane is in the linked label
      have hqD : ∀ w, inX (q w) ∈ D.core := fun w ⟨a, ha, e⟩ =>
        (hqO (mem_range_self w)).2
          ⟨a, ⟨trivial, (show |a.2.2| < 1 from ha).le.trans one_le_two⟩, e⟩
      let Q : ℂ → K := fun w => φ.symm ⟨inX (q w), hqD w⟩
      have hQb : range Q ⊆ manifoldBoundary 3 K := by
        rintro _ ⟨w, rfl⟩
        have hw : (⟨inX (q w), hqD w⟩ : D.core) ∈ manifoldBoundary 3 D.core := by
          refine (D.mem_manifoldBoundary_core_iff hX).2 (Or.inl
            ((((D.single i₀).mem_manifoldBoundary_core_iff hX).1 (q w).2).resolve_right ?_))
          rintro ⟨a, ha, e⟩
          exact (hqO (mem_range_self w)).2
            ⟨(i₀, a.2), ⟨trivial, (show |a.2.2| = 1 from ha).trans_le one_le_two⟩, e⟩
        rw [← Canon.image_manifoldBoundary φ] at hw
        obtain ⟨x, hx, e⟩ := hw
        show φ.symm _ ∈ _
        rwa [← e, φ.symm_apply_apply]
      obtain ⟨⟨x, hx, hxy⟩, -⟩ := hy'
      have hQ0 : Q 0 = x := φ.symm_apply_eq.2 (Subtype.ext (by
        show inX (q 0) = _
        rw [hq0]
        exact hxy.symm))
      rw [show χ ⟨_, hmem⟩ = (⟨inX (q (r z)), hqD _⟩ : D.core) from Subtype.ext he]
      exact hP.isColouring.subset_of_isPreconnected (isPreconnected_range (φ.symm.continuous.comp
        ((hinX.comp hqe.continuous).subtype_mk hqD))) hQb ⟨0, rfl⟩
        (show Q 0 ∈ P.vert u' by rw [hQ0]; exact hx) ⟨r z, rfl⟩

/-- **Bands slide.** -/
theorem slides [CompactSpace X] [Finite ι] (hO : IsOrientation O) (hc : IsBoundaryColouring col) :
    Slides hX O col := by
  intro K V _ _ P G' hP hb hstep
  have hprop := hP.withEdges (hstep.isColoured hP.colour_eq)
  obtain ⟨u, v, G, he, hcase⟩ : ∃ u v G, P.edges = (u, v) ::ₘ G ∧
      (G' = (v, u) ::ₘ G ∨
        ∃ u' v', G' = (u', v') ::ₘ G ∧ Linked G u u' ∧ Linked G v v') := by
    generalize P.edges = E at hstep
    rcases hstep with ⟨u, v, G⟩ | ⟨u, v, u', v', G, hu, hv⟩
    exacts [⟨u, v, G, rfl, Or.inl rfl⟩, ⟨u, v, G, rfl, Or.inr ⟨u', v', rfl, hu, hv⟩⟩]
  rcases hcase with rfl | ⟨u', v', rfl, hu, hv⟩
  · exact hb.reverse he
  have h1 := hb.move hO hc hP he hu
  have hs1 : EdgeSlides.Step P.edges ((u', v) ::ₘ G) := he ▸ .slide u v u' v G hu (.refl v)
  have hP1 := hP.withEdges (hs1.isColoured hP.colour_eq)
  have h2 := h1.reverse (u := u') (v := v) rfl
  have hP2 := hP1.withEdges ((EdgeSlides.Step.reverse u' v G).isColoured hP1.colour_eq)
  exact (h2.move hO hc hP2 (u := v) (v := u') rfl hv).reverse (u := v') (v := u') rfl

end Blueprint

end LowDimensionalTopology

end
