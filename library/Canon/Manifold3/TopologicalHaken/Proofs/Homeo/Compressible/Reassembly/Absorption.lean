/-
A ball with one band is absorbed.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintAbsorb
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.DropBand
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Absorbing a ball with one band

When a label of a blueprint bounds a ball and lies in one pair only, a manifold built from the
blueprint is built from the rest: the band of the pair is dropped, and the homeomorphism of the
rest of the core onto the new core fixes a point of each component of the interior and of each
label, so it keeps the orientation and the colours.

## Main results

* `LowDimensionalTopology.Blueprint.IsProper.restrict`.
* `LowDimensionalTopology.Blueprint.absorbs`: the absorption.
-/

open AlgebraicTopology Set Metric Topology Function
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

namespace Blueprint

variable {X K V ι : Type} [TopologicalSpace X] [TopologicalSpace K] {P : Blueprint K V ι}

/-- The boundary of an open and closed part. -/
theorem mem_manifoldBoundary_part {S : Set K} (hS : IsOpen S) (x : S) :
    x ∈ manifoldBoundary 3 S ↔ (x : K) ∈ manifoldBoundary 3 K := by
  have : Nonempty S := ⟨x⟩
  exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
    (hS.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) (mem_univ x)

/-- **A part with the labels of its boundary is proper.** -/
theorem IsProper.restrict (hP : P.IsProper) {S : Set K} (hS : IsClopen S) {p : V → Prop}
    (hin : ∀ v, p v → P.vert v ⊆ S) (hout : ∀ v, ¬ p v → Disjoint (P.vert v) S)
    {G : Multiset ({v // p v} × {v // p v})}
    (hG : ∀ e ∈ G, P.colour e.1 = P.colour e.2) :
    (P.restrict hS.isOpen p G).IsProper where
  compactSpace := by
    have := hP.compactSpace
    exact isCompact_iff_compactSpace.1 hS.isClosed.isCompact
  isManifold := hP.isManifold.of_isOpenEmbedding hS.isOpen.isOpenEmbedding_subtypeVal
  isOrientation := by
    have := hP.isManifold.t2Space
    exact hP.isOrientation.pullback (isOpenEmbedding_subInteriorMap hS.isOpen).isLocalHomeomorph
  isColouring := by
    refine ⟨fun v => (hP.isColouring.isClosed _).preimage continuous_subtype_val,
      fun v w hvw => (hP.isColouring.disjoint fun h => hvw (Subtype.ext h)).preimage _, ?_⟩
    ext x
    rw [mem_manifoldBoundary_part hS.isOpen, ← hP.isColouring.iUnion_eq]
    simp only [mem_iUnion, Subtype.exists, Blueprint.restrict, mem_preimage]
    refine ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, ?_, h⟩⟩
    by_contra hv
    exact disjoint_left.1 (hout v hv) h x.2
  isConnected v := (hP.isConnected v.1).preimage_of_isOpenMap Subtype.val_injective
    hS.isOpen.isOpenMap_subtype_val (by rw [Subtype.range_coe]; exact hin _ v.2)
  colour_eq := hG

variable {hX : IsTopologicalManifoldWithBoundary 3 X}
  {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}

/-- **A ball with one band is absorbed.** -/
theorem absorbs [CompactSpace X] [Finite ι] (hO : IsOrientation O)
    (hc : IsBoundaryColouring col) : Absorbs hX O col := by
  classical
  intro K V _ _ P h b B hB G hP hbuilt hhb hball hedges
  obtain ⟨⟨eB⟩, hBv⟩ := hball.2, hball.3
  have := hX.t2Space
  have := hP.isManifold.t2Space
  -- which labels are in the ball
  have hvb : ∀ v ≠ b, P.vert v ⊆ Bᶜ := fun v hv x hx hxB =>
    disjoint_left.1 (hP.isColouring.disjoint hv) hx
      (hBv.le ⟨hxB, hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨v, hx⟩)⟩)
  have hbB : P.vert b ⊆ B := hBv.ge.trans inter_subset_left
  have hproper : (P.restrict hB.compl.isOpen (· ≠ b) G).IsProper :=
    hP.restrict hB.compl hvb
      (fun v hv => by
        obtain rfl : v = b := not_not.1 hv
        exact disjoint_compl_right.mono_left hbB)
      fun e he => hP.colour_eq (Prod.map Subtype.val Subtype.val e)
        (hedges ▸ Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he))
  refine ⟨hproper, ?_⟩
  obtain ⟨D, φ, g, hsign, hcol, hg, hends⟩ := hbuilt
  -- the band of the pair and the others
  obtain ⟨d, -, hd⟩ := Multiset.mem_map.1
    (show (h, b) ∈ (Finset.univ : Finset (Fin D.num)).val.map g by
      rw [← hg, hedges]
      exact Multiset.mem_cons_self _ _)
  let f : Fin ((Finset.univ.erase d).card) → Fin D.num := Finset.orderEmbOfFin _ rfl
  have hf : Injective f := (Finset.orderEmbOfFin _ rfl).injective
  have hfd : range f = {d}ᶜ := by
    rw [show range f = _ from Finset.range_orderEmbOfFin _ rfl]
    ext i
    simp
  have hrest : G.map (Prod.map Subtype.val Subtype.val) =
      (Finset.univ : Finset (Fin _)).val.map fun i => g (f i) := by
    have h1 : (Finset.univ : Finset (Fin D.num)).val =
        d ::ₘ (Finset.univ : Finset (Fin _)).val.map f := by
      rw [show (Finset.univ : Finset (Fin _)).val.map f = (Finset.univ.erase d).val from
        congrArg Finset.val (Finset.map_orderEmbOfFin_univ _ rfl), Finset.erase_val,
        Multiset.cons_erase (Finset.mem_univ_val d)]
    rw [hedges, h1, Multiset.map_cons, hd, Multiset.cons_inj_right, Multiset.map_map] at hg
    exact hg
  have hne : ∀ i, (g (f i)).1 ≠ b ∧ (g (f i)).2 ≠ b := fun i => by
    have hm : g (f i) ∈ G.map (Prod.map Subtype.val Subtype.val) :=
      hrest ▸ Multiset.mem_map_of_mem (fun i => g (f i)) (Finset.mem_univ_val i)
    obtain ⟨e, -, he⟩ := Multiset.mem_map.1 hm
    exact he ▸ ⟨e.1.2, e.2.2⟩
  let g' : Fin ((Finset.univ.erase d).card) → {v // v ≠ b} × {v // v ≠ b} :=
    fun i => (⟨_, (hne i).1⟩, ⟨_, (hne i).2⟩)
  have hG : G = (Finset.univ : Finset (Fin _)).val.map g' := by
    refine Multiset.map_injective (Subtype.val_injective.prodMap Subtype.val_injective) ?_
    rw [hrest, Multiset.map_map]
    rfl
  -- the rest of the core
  let R : Set D.core := φ.symm ⁻¹' Bᶜ
  have hR : IsClopen R := hB.compl.preimage φ.symm.continuous
  let φR : ↥Bᶜ ≃ₜ R := φ.subtype fun x => by simp [R]
  have hballR : Nonempty (↥Rᶜ ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(φ.symm.subtype (q := (· ∈ B)) fun y => by simp [R]).trans eB⟩
  have hup : (⟨D.band (d, DiscSystem.centre, 1),
      D.band_mem_core_iff.2 (le_of_eq abs_one.symm)⟩ : D.core) ∈ R := by
    obtain ⟨x, hx, e⟩ := hends d DiscSystem.centre true
    simp only [hd, if_true] at hx e
    have hy : φ x = ⟨_, D.band_mem_core_iff.2 (le_of_eq abs_one.symm)⟩ := Subtype.ext e
    show φ.symm _ ∈ Bᶜ
    rw [← hy, φ.symm_apply_apply]
    exact hvb h hhb hx
  have hlow : ∀ (z : Disc) (y : D.core), (y : X) = D.band (d, z, -1) → y ∉ R := fun z y hy => by
    obtain ⟨x, hx, e⟩ := hends d z false
    simp only [hd, Bool.false_eq_true, if_false] at hx e
    obtain rfl : φ x = y := Subtype.ext (e.trans hy.symm)
    show φ.symm (φ x) ∉ Bᶜ
    rw [φ.symm_apply_apply]
    exact not_not.2 (hbB hx)
  obtain ⟨ψ, hψ⟩ := D.exists_homeomorph_drop hX hf hfd hR hballR hup (hlow _ _ rfl)
  let φ' : ↥Bᶜ ≃ₜ (D.restrict f hf).core := φR.trans ψ
  set Q : Set X := D.band '' {p | p.1 = d ∧ p.2.2 ∈ Icc (1 : ℝ) 3}
  have hfix : ∀ x : ↥Bᶜ, (φ x : X) ∉ Q → (φ' x : X) = φ x := fun x hx => hψ (φR x) hx
  have hQ : ∀ (i : Fin ((Finset.univ.erase d).card)) (z : Disc) (t : ℝ),
      D.band (f i, z, t) ∉ Q := fun i z t ⟨p, ⟨hp, _⟩, e⟩ => hfd.le (mem_range_self i)
    (((congrArg Prod.fst (D.isOpenEmbedding.injective e)).symm.trans hp))
  have hbd : ∀ x : K, φ x ∈ manifoldBoundary 3 D.core ↔ x ∈ manifoldBoundary 3 K := fun x => by
    rw [← Canon.image_manifoldBoundary φ, φ.injective.mem_set_image]
  refine ⟨D.restrict f hf, φ', g', ?_, fun v => ?_, hG, fun i z s => ?_⟩
  · -- the orientation
    have hcQ : IsClosed Q := by
      refine (IsCompact.image ?_ D.isOpenEmbedding.continuous).isClosed
      rw [show {p : Fin D.num × Disc × ℝ | p.1 = d ∧ p.2.2 ∈ Icc (1 : ℝ) 3} =
        {d} ×ˢ (univ ×ˢ Icc 1 3) by ext; simp]
      exact isCompact_singleton.prod (isCompact_univ.prod isCompact_Icc)
    let j := subInteriorMap hB.compl.isOpen
    have hj : MapsOrientation j (pullbackOrientation j P.orient) P.orient :=
      mapsOrientation_pullbackOrientation_self hP.isOrientation
        (isOpenEmbedding_subInteriorMap _).injective
    have hmap := hasOrientationSign_one_iff.1
      (one_mul (1 : ℤˣ) ▸ (hasOrientationSign_one_iff.2 hj).comp hsign)
    refine hasOrientationSign_one_iff.2 (mapsOrientation_of_agree hproper.isOrientation hO
      three_ne_zero (((D.restrict f hf).isOpenEmbedding_coreInteriorMap hX).comp
        (isOpenEmbedding_interiorMap φ')) hmap fun x => ?_)
    have hnear : ∀ y : manifoldInterior 3 ↥Bᶜ, (φ y.1.1 : X) ∉ Q →
        ⇑(((D.restrict f hf).coreInteriorMap hX).comp (interiorMap φ')) =ᶠ[𝓝 y]
          ⇑(((D.coreInteriorMap hX).comp (interiorMap φ)).comp j) := fun y hy => by
      filter_upwards [(hcQ.isOpen_compl.preimage (by fun_prop :
        Continuous fun a : manifoldInterior 3 ↥Bᶜ => (φ a.1.1 : X))).mem_nhds hy] with a ha
      exact Subtype.ext (hfix a.1 ha)
    by_cases hx : (φ x.1.1 : X) ∈ Q
    · obtain ⟨⟨d', z, t⟩, ⟨hd', ht⟩, e⟩ := hx
      simp only at hd' ht e
      subst hd'
      have hint : φ x.1.1 ∉ manifoldBoundary 3 D.core := fun h =>
        (mem_manifoldBoundary_part hB.compl.isOpen x.1).2 ((hbd _).1 h) x.2
      rw [D.mem_manifoldBoundary_core_iff hX, ← e, D.band_mem_boundary, not_or] at hint
      have ht1 : 1 < t := lt_of_le_of_ne ht.1 fun h =>
        hint.2 ⟨_, show |t| = 1 by rw [← h, abs_one], rfl⟩
      -- the ray beyond
      have hin : ∀ s : Icc t 4, φ.symm ⟨D.band (d', z, (s : ℝ)), D.band_mem_core_iff.2
          (le_trans (ht1.le.trans s.2.1) (le_abs_self _))⟩ ∈ Bᶜ := fun s =>
        DiscSystem.band_mem_of_one_le hR hup (ht1.le.trans s.2.1) rfl
      have hin' : ∀ s, (⟨_, hin s⟩ : ↥Bᶜ) ∈ manifoldInterior 3 ↥Bᶜ :=
        fun s => not_not.1 fun h => by
        have h' := (hbd _).2 ((mem_manifoldBoundary_part hB.compl.isOpen _).1 h)
        rw [φ.apply_symm_apply, D.mem_manifoldBoundary_core_iff hX] at h'
        rcases h' with h' | ⟨p, hp, e'⟩
        · exact hint.1 ((D.band_mem_boundary (d', z, (s : ℝ))).1 h')
        · rw [D.isOpenEmbedding.injective e'] at hp
          exact (ht1.trans_le s.2.1).ne' ((abs_of_pos (by linarith [s.2.1])).symm.trans hp)
      let ray : C(Icc t 4, manifoldInterior 3 ↥Bᶜ) := ⟨fun s => ⟨_, hin' s⟩,
        ((φ.symm.continuous.comp ((D.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk
          _)).subtype_mk _).subtype_mk _⟩
      have : PreconnectedSpace (Icc t 4) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
      have hx0 : ray ⟨t, le_rfl, by linarith [ht.2]⟩ = x :=
        Subtype.ext (Subtype.ext (φ.symm_apply_eq.2 (Subtype.ext e)))
      refine ⟨ray ⟨4, by linarith [ht.2], le_rfl⟩, (isPreconnected_range ray.continuous)
        |>.subset_connectedComponent (hx0 ▸ mem_range_self _) (mem_range_self _),
        hnear _ fun hq => ?_⟩
      obtain ⟨p, ⟨-, -, hp⟩, e'⟩ := hq
      have e4 := D.isOpenEmbedding.injective (e'.trans (congrArg Subtype.val
        (φ.apply_symm_apply _)))
      rw [e4] at hp
      norm_num at hp
    · exact ⟨x, mem_connectedComponent, hnear x hx⟩
  · -- the colours
    have hcd := (D.restrict f hf).isBoundaryColouring_coreColour hX hc
    obtain ⟨x, hx, hxQ⟩ : ∃ x ∈ P.vert v.1, (φ x : X) ∉ Q := by
      by_contra! hall
      obtain ⟨x, hx⟩ := (hP.isConnected v.1).nonempty
      obtain ⟨⟨d', z, t⟩, ⟨hd', ht⟩, e⟩ := hall x hx
      simp only at hd' ht e
      subst hd'
      have hxp : φ x ∈ manifoldBoundary 3 D.core :=
        (hbd x).2 (hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨_, hx⟩))
      obtain ⟨w, hw⟩ : (⟨φ x, hxp⟩ : manifoldBoundary 3 D.core) ∈
          range (D.endPlane hX d' true) := by
        rw [D.range_endPlane hX]
        exact ⟨_, ⟨rfl, show (0 : ℝ) < DiscSystem.height true * t by
          simp [DiscSystem.height]; linarith [ht.1]⟩, e⟩
      let pl : ℂ → K := fun w => φ.symm (D.endPlane hX d' true w).1
      have hpl : range pl ⊆ manifoldBoundary 3 K := by
        rintro _ ⟨w, rfl⟩
        exact (hbd _).1 (by rw [φ.apply_symm_apply]; exact (D.endPlane hX d' true w).2)
      have h4 := hall _ (hP.isColouring.subset_of_isPreconnected (isPreconnected_range
        (φ.symm.continuous.comp (continuous_subtype_val.comp (D.continuous_endPlane hX d' true))))
        hpl ⟨w, show φ.symm (D.endPlane hX d' true w).1 = x by
          rw [hw, φ.symm_apply_apply]⟩ hx ⟨4, rfl⟩)
      obtain ⟨p, ⟨-, -, hp⟩, e'⟩ := h4
      simp only [φ.apply_symm_apply, comp_apply] at e'
      rw [D.isOpenEmbedding.injective e'] at hp
      norm_num [DiscSystem.endCoord, DiscSystem.height] at hp
    have hxB : x ∈ Bᶜ := hvb _ v.2 hx
    refine hcd.subset_of_isPreconnected
      ((hproper.isConnected v).isPreconnected.image _ φ'.continuous.continuousOn) ?_
      (mem_image_of_mem φ' (show (⟨x, hxB⟩ : ↥Bᶜ) ∈ (P.restrict hB.compl.isOpen (· ≠ b) G).vert v
        from hx)) ?_
    · rw [← Canon.image_manifoldBoundary φ']
      exact image_mono fun y hy => hproper.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨_, hy⟩)
    · rcases hcol _ (mem_image_of_mem φ hx) with hc' | ⟨⟨i, z, t⟩, ht, hbase, e⟩
      · exact Or.inl ((hfix ⟨x, hxB⟩ hxQ).symm ▸ hc')
      · simp only at ht hbase e
        have hid : i ≠ d := by
          rintro rfl
          rcases (abs_eq zero_le_one).1 ht with rfl | rfl
          · exact hxQ ⟨_, ⟨rfl, le_rfl, by norm_num⟩, e⟩
          · exact hlow z (φ x) e.symm (by simpa [R] using hxB)
        obtain ⟨i, rfl⟩ := hfd.ge hid
        exact Or.inr ⟨(i, z, t), ht, hbase, e.trans (hfix ⟨x, hxB⟩ hxQ).symm⟩
  · obtain ⟨x, hx, e⟩ := hends (f i) z s
    cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at hx e ⊢
    · exact ⟨⟨x, hvb _ (hne i).2 hx⟩, hx, (hfix _ (e ▸ hQ i _ _)).trans e⟩
    · exact ⟨⟨x, hvb _ (hne i).1 hx⟩, hx, (hfix _ (e ▸ hQ i _ _)).trans e⟩

end Blueprint

end LowDimensionalTopology

end
