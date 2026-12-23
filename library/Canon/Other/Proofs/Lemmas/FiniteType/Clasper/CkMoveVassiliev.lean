import Canon.Other.Proofs.FiniteType.Clasper.KnotMove
import Canon.Other.Proofs.FiniteType.Goussarov.NEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StrandSlide
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TamingUnique

/-!
# Simple C_k-moves and Vassiliev invariants

A simple `C_(k+1)`-move keeps the invariants of order at most `k`. At all leaves of the tree but
one, the root, the strands of the knot can be slid off. The tree is tamed from the root by a map
that fixes the places to which they slide, so sliding carries the moved knot, by crossing changes
in `k + 1` parameters, to knots from which the tree has come off: these have the type of the knot
before the move, and the alternating sum over the corners is the change made by the move.

## Main results

* `Canon.GraphClasper.IsTree.card_diskLeaves`
* `Canon.IsSimpleCkMove.apply_eq`, `Canon.IsSimpleCkMove.isNEquivalent`
* `Canon.isNEquivalent_of_reflTransGen`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

namespace Clasper

/-- The places to which the strand over `a` is slid, with their ends. -/
def slideTrack (a : ℝ × ℝ) : Set V :=
  (fun p : ℝ × ℝ => slideLine a p.1 1 p.2) '' (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1)

theorem isCompact_slideTrack (a : ℝ × ℝ) : IsCompact (slideTrack a) :=
  (isCompact_Icc.prod isCompact_Icc).image (by
    have := contDiff_slideProfile.continuous
    unfold slideLine
    fun_prop)

theorem slideEnd_subset_slideTrack (a : ℝ × ℝ) : slideEnd a ⊆ slideTrack a :=
  image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)

/-- The places to which a strand is slid are in the box, off the joint and off the disc. -/
theorem slideTrack_props {a : ℝ × ℝ} (ha : a.1 ∈ Ioo (-1 / 2 : ℝ) 4)
    (ha' : a.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) {p : V} (hp : p ∈ slideTrack a) :
    p ∈ slab ∧ p 0 < 4 ∧ p ∉ hairpinBox := by
  obtain ⟨⟨β, z⟩, ⟨⟨hβ, hβ'⟩, hz, hz'⟩, rfl⟩ := hp
  refine ⟨openSlab_subset_slab (slideLine_mem_openSlab ha ha'
    (abs_le.2 ⟨by linarith, hβ'⟩) (right_mem_Icc.2 zero_le_one)
    (by linarith [abs_le.2 ⟨hz, hz'⟩])), ?_, fun h => ?_⟩
  · simp only [(slideLine_coord _ _ _ _).1, one_mul]
    nlinarith [(slideProfile_mem z).1, ha.1, ha.2]
  · obtain rfl : z = 0 := (slideLine_coord a β 1 z).2.2 ▸ h.1
    have := h.2.1.1
    simp only [(slideLine_coord _ _ _ _).1, slideProfile_zero, one_mul, mul_one] at this
    linarith

end Clasper

namespace GraphClasper

variable {o : ManifoldOrientation (𝓡 3) V} {G : GraphClasper o}

/-- In a strict tree the disk-leaves outnumber the nodes by two. -/
theorem IsTree.card_diskLeaves (ht : G.IsTree) (hs : G.IsStrict) :
    (Finset.univ.filter fun v => G.kind v = .diskLeaf).card = G.numNodes + 2 := by
  classical
  have h1 := Fintype.card_congr G.endEquiv
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h1
  have h2 : ∑ v, (G.kind v).numEnds = ∑ v, ((if G.kind v = .diskLeaf then 1 else 0) +
      3 * if G.kind v = .node then 1 else 0) :=
    Finset.sum_congr rfl fun v _ => by
      have := hs.2 v
      cases hv : G.kind v <;> simp_all [Constituent.numEnds]
  have hn : G.numNodes = (Finset.univ.filter fun v => G.kind v = .node).card := by
    rw [numNodes, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hall : (Finset.univ.filter fun v => G.kind v = .diskLeaf).card +
      (Finset.univ.filter fun v => G.kind v = .node).card = G.numConstituents := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun v _ => ?_).trans
      (by simp : ∑ _v : Fin G.numConstituents, 1 = _)
    have := hs.2 v
    cases hv : G.kind v <;> simp_all
  rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter]
    at h1
  have := ht.2
  omega

/-- The discs of the hairpins miss the part of a disk-leaf off its disc and its joint. -/
theorem notMem_halfEdgeImage_hairpinBox (hs : G.IsStrict) {v : Fin G.numConstituents}
    (hv : G.kind v = .diskLeaf) {p : V} (hp : p ∈ slab) (hp0 : p 0 < 4) (hpb : p ∉ hairpinBox)
    (i : Fin G.numEdges × Bool) :
    G.constituentChart v p ∉ G.halfEdgeImage i hairpinBox := by
  have hinj : Injective (G.constituentChart v) := fun x y e => by
    have := (G.constituentChart_isPositiveEmbeddingOn v).injOn
    rw [hv] at this
    exact this (mem_univ x) (mem_univ y) e
  have hpv : G.constituentChart v p ∈ G.constituentChart v '' (G.kind v).region :=
    mem_image_of_mem _ (by rw [hv]; exact hp)
  rintro (⟨_, ⟨q, hq, rfl⟩, e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩)
  · have hreg : (G.kind (G.attach i).1).turn (G.attach i).2 q ∈ (G.kind (G.attach i).1).region :=
      (Constituent.turn_mem' _ (G.attach i).2 (hairpinBox_subset_slab hq)
        fun h => absurd h (hs.2 _)).1
    obtain rfl : (G.attach i).1 = v := by
      by_contra hne
      exact disjoint_left.1 (G.constituents_disjoint hne) ⟨_, hreg, e⟩ hpv
    have := hinj e
    change (G.kind (G.attach i).1).turn (G.attach i).2 q = p at this
    rw [ClasperModels.turn_eq_self (hv.trans_ne (by decide))] at this
    exact hpb (this ▸ hq)
  · obtain ⟨j, -, _, ⟨r, hr, rfl⟩, e'⟩ := by
      simpa only [mem_iUnion] using
        G.inter_subset v i.1 ⟨hpv, ⟨_, mem_iUnion.2 ⟨i.2, q, hairpinBox_subset_slab hq, rfl⟩, e⟩⟩
    have := hinj e'
    rw [ClasperModels.turn_eq_self (hv.trans_ne (by decide))] at this
    linarith [this ▸ hr.1.1]

/-- A link meets the discs at a node or a disk-leaf, crossed once, in the middle of that crossing
at most. -/
theorem eq_center_of_mem_hairpinBox (hs : G.IsStrict) {γ : Set V} (hγ : G.IsFor γ)
    {v : Fin G.numConstituents} (hv : G.kind v = .diskLeaf) {a : ℝ × ℝ}
    (ha : G.DiskLeafMeets γ v {a}) {i : Fin G.numEdges × Bool}
    (hi : (G.attach i).1 = v ∨ G.kind (G.attach i).1 = .node) {x : V} (hx : x ∈ γ)
    (hxi : x ∈ G.halfEdgeImage i hairpinBox) :
    x = G.constituentChart v !₂[a.1, a.2, 0] := by
  rcases hxi with ⟨_, ⟨q, hq, rfl⟩, e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩
  · rcases hi with rfl | hn
    · have htq := ClasperModels.turn_eq_self (k := G.kind (G.attach i).1) (by rw [hv]; decide)
        (G.attach i).2 q
      change G.constituentChart (G.attach i).1 ((G.kind _).turn (G.attach i).2 q) = x at e
      rw [htq] at e
      have hm := Finset.mem_singleton.1 ((ha.2 q (hairpinBox_subset_slab hq)).1 (e ▸ hx))
      rw [← e]
      congr 1
      ext k
      fin_cases k <;> simp [← hm, hq.1]
    · exact absurd hx (disjoint_left.1 ((hγ.2 _).2 (by rw [hn]; decide)) ⟨_,
        (Constituent.turn_mem' _ (G.attach i).2 (hairpinBox_subset_slab hq)
          fun h => absurd h (hs.2 _)).1, e⟩)
  · exact absurd hx (disjoint_left.1 (hγ.1 i.1)
      ⟨_, mem_iUnion.2 ⟨i.2, q, hairpinBox_subset_slab hq, rfl⟩, e⟩)

end GraphClasper

/-- A simple `C_(k+1)`-move changes no invariant of order at most `k`. -/
theorem IsSimpleCkMove.apply_eq {A : Type*} [AddCommGroup A] {v : KnotType → A} {k : ℕ}
    (hv : IsVassiliev k v) {k₁ k₂ : KnotType} (h : IsSimpleCkMove (k + 1) k₁ k₂) :
    v k₁ = v k₂ := by
  classical
  obtain ⟨K, K', G, rfl, rfl, ht, hs, hdeg, ⟨hfor, hmeet⟩, ψ, hψ, hK'⟩ := h
  -- the leaves, the root apart
  have hplace : ∀ w, ∃ a : ℝ × ℝ,
      G.kind w = .diskLeaf → G.DiskLeafMeets (range K.curve) w {a} := fun w => by
    by_cases hw : G.kind w = .diskLeaf
    · obtain ⟨P, hP, hc⟩ := hmeet w hw
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
      exact ⟨a, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose a ha using hplace
  have hcard := ht.card_diskLeaves hs
  rw [G.treeDegree_eq ht.1] at hdeg
  obtain ⟨r, hr⟩ : (Finset.univ.filter fun w => G.kind w = .diskLeaf).Nonempty :=
    Finset.card_pos.1 (by omega)
  let L := (Finset.univ.filter fun w => G.kind w = .diskLeaf).erase r
  have hL : L.card = k + 1 := by rw [Finset.card_erase_of_mem hr]; omega
  let e : Fin (k + 1) → Fin G.numConstituents := fun l => ((Finset.equivFinOfCardEq hL).symm l).1
  have hel : ∀ l, G.kind (e l) = .diskLeaf ∧ e l ≠ r := fun l => by
    have h := Finset.mem_erase.1 ((Finset.equivFinOfCardEq hL).symm l).2
    exact ⟨(Finset.mem_filter.1 h.2).2, h.1⟩
  have he : Injective e := fun l l' h => (Finset.equivFinOfCardEq hL).symm.injective (Subtype.ext h)
  replace hr : G.kind r = .diskLeaf := (Finset.mem_filter.1 hr).2
  let g := G.constituentChart
  have hg : ∀ {w}, G.kind w = .diskLeaf →
      IsPositiveEmbeddingOn (standardOrientation 3) univ (g w) := fun {w} hw => by
    have := G.constituentChart_isPositiveEmbeddingOn w
    rw [hw] at this
    exact this
  have hbds : ∀ {w}, G.kind w = .diskLeaf → (a w).1 ∈ Ioo (-1 / 2 : ℝ) 4 ∧
      (a w).2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    fun {w} hw => (ha w hw).1 _ (Finset.mem_singleton_self _)
  have hdisj : ∀ {w w'}, G.kind w = .diskLeaf → G.kind w' = .diskLeaf → w ≠ w' →
      Disjoint (g w '' slab) (g w' '' slab) := fun {w w'} hw hw' hne => by
    have : Disjoint (G.constituentChart w '' (G.kind w).region)
        (G.constituentChart w' '' (G.kind w').region) := G.constituents_disjoint hne
    rw [hw, hw'] at this
    exact this
  -- a taming map from the root that fixes the places to which the strands slide
  let track : Fin (k + 1) → Set V := fun l => g (e l) '' slideTrack (a (e l))
  have htrack : ∀ l i, ∀ x ∈ track l, x ∉ G.halfEdgeImage i hairpinBox := by
    rintro l i _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := slideTrack_props (hbds (hel l).1).1 (hbds (hel l).1).2 hp
    exact GraphClasper.notMem_halfEdgeImage_hairpinBox hs (hel l).1 h1 h2 h3 i
  have hbox : ∀ i, G.halfEdgeImage i hairpin ⊆ G.halfEdgeImage i hairpinBox := fun i =>
    union_subset_union (image_mono (image_mono fun q hq => (hairpin_bounds hq).1))
      (image_mono (image_mono fun q hq => (hairpin_bounds hq).1))
  have hcore : ∀ i, ∀ x ∈ G.halfEdgeImage i hairpin, x ∉ range K.curve ∧ ∀ l, x ∉ track l :=
    fun i x hx => ⟨GraphClasper.notMem_halfEdgeImage_hairpin hfor i hx,
      fun l hl => htrack l i x hl (hbox i hx)⟩
  let A₀ : Set V := (range K.curve \ g r '' openSlab) ∪ ⋃ l, track l
  have hA₀ : IsClosed A₀ :=
    ((K.periodic_curve.compact_of_continuous one_ne_zero K.contDiff_curve.continuous).isClosed.sdiff
      (((hg hr).1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding).isOpenMap _
        isOpen_openSlab)).union <| isClosed_iUnion_of_finite fun l =>
          ((isCompact_slideTrack _).image_of_continuousOn (by
            have := (hg (hel l).1).2.1.continuousOn
            exact this.mono (subset_univ _))).isClosed
  obtain ⟨ψr, hψr, hfix⟩ := GraphClasper.exists_isTamingMap_eqOn ht hr hA₀
    (fun i => disjoint_left.2 fun x hx hm => hm.elim (fun h => (hcore i x hx).1 h.1)
      fun h => let ⟨l, hl⟩ := mem_iUnion.1 h; (hcore i x hx).2 l hl)
    (fun i hi => disjoint_left.2 fun x hx hm => hm.elim
      (fun h => h.2 ⟨!₂[(a r).1, (a r).2, 0], by
          obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hbds hr
          exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
            by simp⟩,
        (GraphClasper.eq_center_of_mem_hairpinBox hs hfor hr (ha r hr) hi h.1 hx).symm⟩)
      fun h => let ⟨l, hl⟩ := mem_iUnion.1 h; htrack l i x hl hx)
  obtain ⟨α, hα⟩ := G.exists_knot_curve_eq_comp hψr K hfor
  -- the boxes
  have hKA : ∀ l t, K.curve t ∈ g (e l) '' slab → α.curve t = K.curve t := fun l t ht' => by
    rw [hα, comp_apply]
    exact hfix (.inl ⟨mem_range_self t, fun h => disjoint_left.1
      (hdisj (hel l).1 hr (hel l).2) ht' (image_mono openSlab_subset_slab h)⟩)
  have havoid : ∀ l t, K.curve t ∉ g (e l) '' slideEnd (a (e l)) := by
    rintro l t ⟨_, ⟨⟨β, z⟩, ⟨⟨hβ, hβ'⟩, hz⟩, rfl⟩, ht'⟩
    have := congrArg Prod.fst (Finset.mem_singleton.1 (((ha _ (hel l).1).2 _
      (openSlab_subset_slab (slideLine_mem_openSlab (hbds (hel l).1).1 (hbds (hel l).1).2
        (abs_le.2 ⟨by linarith, hβ'⟩) (right_mem_Icc.2 zero_le_one)
        (by linarith [abs_lt.2 hz])))).1 ⟨t, ht'.symm⟩))
    simp only [(slideLine_coord _ _ _ _).1, one_mul] at this
    nlinarith [slideProfile_pos (abs_lt.2 hz), (hbds (hel l).1).1.1]
  obtain ⟨τ, σψ, hτ, hgl, -⟩ := id hψr
  let X : K.StrandBoxes α (k + 1) :=
    { chart := fun l => g (e l)
      place := fun l => a (e l)
      isPositiveEmbeddingOn := fun l => hg (hel l).1
      place_mem := fun l => hbds (hel l).1
      disjoint := fun l l' hne => hdisj (hel l).1 (hel l').1 (he.ne hne)
      mem_iff := fun l q hq => ((ha _ (hel l).1).2 q hq).trans Finset.mem_singleton
      agree := hKA
      avoid := fun l t hm => by
        rw [hα, comp_apply] at hm
        obtain ⟨p, hp, hpx⟩ := hm
        have hx : g (e l) p ∈ track l := mem_image_of_mem _ (slideEnd_subset_slideTrack _ hp)
        have e₀ : ψr (g (e l) p) = g (e l) p := hfix (.inr (mem_iUnion.2 ⟨l, hx⟩))
        refine havoid l t ⟨p, hp, hgl.injOn (fun hm => ?_) (fun hm => ?_) (e₀.trans hpx)⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          exact (hcore i _ ((hτ.2 i).2.1 ▸ hi)).2 l hx
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          exact (hcore i _ ((hτ.2 i).2.1 ▸ hi)).1 (mem_range_self t) }
  let X₀ : K.StrandBoxes K (k + 1) := { X with agree := fun _ _ _ => rfl, avoid := havoid }
  obtain ⟨β, hβ, E, hE, ⟨C⟩⟩ := X.exists_crossingEvents
  let s : (Fin (k + 1) → ℤˣ) → Fin (k + 1) → ℝ := fun σ l => if σ l = 1 then 1 else 0
  have hs01 : ∀ σ l, s σ l = 1 ∨ s σ l = 0 := fun σ l => ite_eq_or_eq _ _ _
  have hsQ : ∀ σ, s σ ∈ univ.pi fun _ => Icc (0 : ℝ) 1 := fun σ l _ => by
    rcases hs01 σ l with h | h <;> simp [h]
  choose J hJ using fun σ => C.exists_knot (X.contDiff_slid β) (X.slid_periodic β)
    (fun u _ => X.deriv_slid_ne_zero β u) (hsQ σ) fun c => by
      obtain ⟨h0, h1⟩ := C.value_mem c
      rcases hs01 σ (C.coord c) with h | h <;> rw [h]
      exacts [h1.ne', h0.ne]
  choose J₀ hJ₀ using fun σ => X₀.exists_knot_slid β hβ (hsQ σ)
  -- a slid knot is on the tracks or on the part of the old knot that was not slid
  have hpoint : ∀ σ t, (∃ l, X₀.slid β (s σ) t ∈ track l) ∨
      X₀.slid β (s σ) t = K.curve t ∧ ∀ l, s σ l = 1 → t ∉ X₀.moving l := fun σ t => by
    rcases X₀.moving_cases t with ⟨l, z, hz, hK⟩ | hst
    · rw [X₀.slid_of_moving β _ hz hK]
      rcases hs01 σ l with h | h
      · refine .inl ⟨l, mem_image_of_mem _ ?_⟩
        rw [h]
        exact ⟨(β l, z), ⟨⟨by linarith [(abs_le.1 (hβ l)).1], (abs_le.1 (hβ l)).2⟩,
          abs_le.1 hz.le⟩, rfl⟩
      · refine .inr ⟨by rw [slideLine_of_eq_zero _ (.inl h), hK], fun l' hl' hm => ?_⟩
        rw [X₀.moving_unique hm ⟨z, hz, hK⟩, h] at hl'
        exact zero_ne_one hl'
    · exact .inr ⟨X₀.slid_of_static β _ hst, fun l _ => hst l⟩
  have hcomp : ∀ σ, (J σ).curve = ψr ∘ (J₀ σ).curve := fun σ => funext fun t => by
    rw [hJ, hJ₀, comp_apply]
    rcases X₀.moving_cases t with ⟨l, z, hz, hK⟩ | hst
    · rw [X.slid_of_moving β _ hz hK, X₀.slid_of_moving β _ hz hK]
      refine (hfix ?_).symm
      rcases hs01 σ l with h | h <;> rw [h]
      · exact .inr (mem_iUnion.2 ⟨l, mem_image_of_mem _ ⟨(β l, z),
          ⟨⟨by linarith [(abs_le.1 (hβ l)).1], (abs_le.1 (hβ l)).2⟩, abs_le.1 hz.le⟩, rfl⟩⟩)
      · rw [slideLine_of_eq_zero _ (.inl rfl)]
        have hin : g (e l) !₂[(a (e l)).1, (a (e l)).2, z] ∈ g (e l) '' slab :=
          mem_image_of_mem _ (X.line_mem_slab l (by linarith))
        exact .inl ⟨⟨t, hK.symm⟩, fun h => disjoint_left.1 (hdisj (hel l).1 hr (hel l).2) hin
          (image_mono openSlab_subset_slab h)⟩
    · rw [X.slid_of_static β _ hst, X₀.slid_of_static β _ hst, hα, comp_apply]
  have hmiss : ∀ σ i, Disjoint (G.halfEdgeImage i hairpin) (range (J₀ σ).curve) := fun σ i =>
    disjoint_left.2 fun x hx ⟨t, htx⟩ => by
      rw [hJ₀] at htx
      rcases hpoint σ t with ⟨l, hl⟩ | ⟨hK, -⟩
      · exact (hcore i x hx).2 l (htx ▸ hl)
      · exact (hcore i x hx).1 (htx ▸ hK ▸ mem_range_self t)
  -- a knot with a strand slid has the old type
  have hold : ∀ σ l, σ l = 1 → v (J σ).type = v K.type := fun σ l hl => by
    have hs1 : s σ l = 1 := if_pos hl
    obtain ⟨ψl, hψl, hfixl⟩ := GraphClasper.exists_isTamingMap_eqOn ht (hel l).1
      ((J₀ σ).periodic_curve.compact_of_continuous one_ne_zero
        (J₀ σ).contDiff_curve.continuous).isClosed (hmiss σ)
      fun i hi => disjoint_left.2 fun x hx ⟨t, htx⟩ => by
        rw [hJ₀] at htx
        rcases hpoint σ t with ⟨l', hl'⟩ | ⟨hK, hnm⟩
        · exact htrack l' i x (htx ▸ hl') hx
        · exact hnm l hs1 ⟨0, by norm_num, ((hK.symm.trans htx).trans
            (GraphClasper.eq_center_of_mem_hairpinBox hs hfor (hel l).1 (ha _ (hel l).1) hi
              ⟨t, hK.symm.trans htx⟩ hx)).symm⟩
    refine congrArg v ((hψr.knot_type_eq hψl (hmiss σ) (hcomp σ) (K₂ := J₀ σ)
      (funext fun t => (hfixl (mem_range_self t)).symm)).trans ?_)
    refine (Knot.type_eq_of_family (H := fun u => X₀.slid β (u • s σ)) (a := 0) (b := 1)
      ((X₀.contDiff_slid β).comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd))
      (fun u hu => X₀.exists_knot_slid β hβ fun l _ => ?_) ?_ (by rw [one_smul, hJ₀])).symm
    · rw [uIcc_of_le zero_le_one] at hu
      rcases hs01 σ l with h | h <;> simp [h, hu.1, hu.2]
    · funext t
      rcases X₀.moving_cases t with ⟨l, z, hz, hK⟩ | hst
      · rw [X₀.slid_of_moving β _ hz hK, zero_smul, Pi.zero_apply,
          slideLine_of_eq_zero _ (.inl rfl), hK]
      · rw [X₀.slid_of_static β _ hst]
  -- the alternating sum is the change made by the move
  let σ₀ : Fin (k + 1) → ℤˣ := fun _ => -1
  have hnew : v (J σ₀).type = v K'.type := by
    refine congrArg v (hψr.knot_type_eq hψ
      (fun i => disjoint_left.2 fun x hx => (hcore i x hx).1) ?_ hK')
    rw [hcomp σ₀, hJ₀]
    congr 1
    funext t
    rcases X₀.moving_cases t with ⟨l, z, hz, hK⟩ | hst
    · rw [X₀.slid_of_moving β _ hz hK, slideLine_of_eq_zero _ (.inl (by simp [s, σ₀])), hK]
    · rw [X₀.slid_of_static β _ hst]
  have hsum := hv.sum_corners_eq_zero (Nat.lt_succ_self k) (X.contDiff_slid β) (X.slid_periodic β)
    (fun u _ => X.deriv_slid_ne_zero β u) C J hJ
  have hconst := sum_signs_eq_zero (fun _ : Fin (k + 1) → ℤˣ => v K.type) 0 fun _ _ => rfl
  have hdiff : ∑ σ : Fin (k + 1) → ℤˣ, ((∏ l, σ l : ℤˣ) : ℤ) • (v (J σ).type - v K.type) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hsum, hconst, sub_zero]
  rw [Finset.sum_eq_single σ₀ (fun σ _ hne => ?_) fun h => absurd (Finset.mem_univ σ₀) h, hnew]
    at hdiff
  · rw [← Units.smul_def, smul_eq_zero_iff_eq, sub_eq_zero] at hdiff
    exact hdiff.symm
  · obtain ⟨l, hl⟩ : ∃ l, σ l = 1 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun l => (Int.units_eq_one_or (σ l)).resolve_left (hall l))
    rw [hold σ l hl, sub_self, smul_zero]

/-- A simple `C_(k+1)`-move gives `k`-equivalent knots. -/
theorem IsSimpleCkMove.isNEquivalent {k : ℕ} {K K' : Knot}
    (h : IsSimpleCkMove (k + 1) K.type K'.type) : IsNEquivalent k K K' :=
  fun _ _ _ hv => h.apply_eq hv

/-- Knots joined by simple `C_(k+1)`-moves are `k`-equivalent. -/
theorem isNEquivalent_of_reflTransGen {k : ℕ} {K K' : Knot}
    (h : Relation.ReflTransGen (IsSimpleCkMove (k + 1)) K.type K'.type) :
    IsNEquivalent k K K' := fun _ _ v hv => by
  generalize K'.type = t at h ⊢
  induction h with
  | refl => rfl
  | tail _ hlast ih => exact ih.trans (hlast.apply_eq hv)

end Canon
