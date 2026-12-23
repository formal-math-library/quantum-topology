import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChartGluing
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Grow
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree

/-!
# Surgery on a grown clasper

Surgery on the four new halves of edges of a grown clasper, by a map which fixes the old link,
followed by a taming map of the old clasper tames the grown one. Such a surgery may be given in
space, in the coordinates of the star. A link that the old clasper is for, changed only where the
new pieces are, is one for the grown clasper when it crosses the new disk-leaves straight.

## Main definitions

* `Canon.Clasper.growPieces`

## Main results

* `Canon.GraphClasper.IsTamingMap.grow`
* `Canon.GraphClasper.exists_isTamingMap_grow`
* `Canon.GraphClasper.IsFor.grow`, `Canon.GraphClasper.exists_diskLeafMeets_grow`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

open Clasper ClasperModels
open UnknotTube (V)

namespace Clasper

/-- The new pieces of a grown clasper, in the coordinates of the star. -/
def growPieces : Set V :=
  Constituent.node.region ∪
    ⋃ j : Fin 2, starChart j.succ.succ '' slab ∪ starEdge j.succ '' edgeRegion

end Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : GraphClasper o} {v : Fin G.numConstituents} {δ : ℝ}

/-- The regions of the constituents other than `v` keep their places. -/
theorem grow_constituentChart_of_ne (h : G.GrowRoom v δ) {w : Fin G.numConstituents}
    (hw : w ≠ v) :
    (grow h).kind (w.castAdd 2) = G.kind w ∧
      (grow h).constituentChart (w.castAdd 2) = G.constituentChart w :=
  ⟨by show G.growKind v _ = _; simp [hw],
    by show G.growConstituentChart v δ _ = _; simp [growConstituentChart, hw]⟩

/-- The old region is part of the grown one. -/
theorem region_subset_grow (h : G.GrowRoom v δ) : G.region ⊆ (grow h).region := by
  rintro x (hx | hx) <;> obtain ⟨w, hw⟩ := mem_iUnion.1 hx
  · refine .inl (mem_iUnion.2 ⟨w.castAdd 2, ?_⟩)
    show x ∈ G.growConstituentChart v δ (w.castAdd 2) '' (G.growKind v (w.castAdd 2)).region
    by_cases hwv : w = v
    · subst hwv
      obtain ⟨p, hp, rfl⟩ := hw
      rw [h.kind_eq] at hp
      rw [GrowRoom.image_node]
      exact ⟨p, mem_iUnion.2 ⟨0, p, hp, nodeTurn_zero p⟩, h.growChart_eq hp⟩
    · simpa [growConstituentChart, hwv] using hw
  · refine .inr (mem_iUnion.2 ⟨w.castAdd 2, ?_⟩)
    show x ∈ G.growEdgeChart v δ (w.castAdd 2) '' edgeRegion
    simpa [growEdgeChart] using hw

/-- The new pieces lie in the grown region. -/
theorem image_growPieces_subset (h : G.GrowRoom v δ) :
    G.growChart v δ '' growPieces ⊆ (grow h).region := by
  rintro _ ⟨p, hp, rfl⟩
  rcases hp with hp | hp
  · exact .inl (mem_iUnion.2 ⟨v.castAdd 2,
      (GrowRoom.image_node (G := G) (v := v) (δ := δ)).superset ⟨p, hp, rfl⟩⟩)
  obtain ⟨j, hp | hp⟩ := mem_iUnion.1 hp
  · exact .inl (mem_iUnion.2 ⟨Fin.natAdd _ j,
      (GrowRoom.image_newLeaf (G := G) (v := v) (δ := δ) j).superset ⟨p, hp, rfl⟩⟩)
  · exact .inr (mem_iUnion.2 ⟨Fin.natAdd _ j,
      (GrowRoom.image_newEdge (G := G) (v := v) (δ := δ) j).superset ⟨p, hp, rfl⟩⟩)

/-- A half of a new edge is that of the star, in the grown chart. -/
theorem halfEdgeImage_grow_new (h : G.GrowRoom v δ) (j : Fin 2) (b : Bool) (S : Set V) :
    (grow h).halfEdgeImage (Fin.natAdd _ j, b) S = G.growChart v δ ''
      (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage (j.succ, b) S := by
  cases b
  · let a : Fin ((grow h).kind (v.castAdd 2)).numEnds :=
      ⟨(j : ℕ) + 1, by
        show _ < (G.growKind v (v.castAdd 2)).numEnds
        rw [GrowRoom.numEnds_castAdd, if_pos rfl]
        omega⟩
    have hend : (grow h).endEquiv ⟨v.castAdd 2, a⟩ = (Fin.natAdd _ j, false) := by
      show G.growEnd (v.castAdd 2) ((j : ℕ) + 1) = _
      have h1 : (G.kind v).numEnds = 1 := by rw [h.kind_eq]; rfl
      fin_cases j <;> simp [growEnd, h1]
    refine (halfEdgeImage_of_endEquiv hend S).trans ?_
    rw [halfEdgeImage_of_endEquiv (H := starClasper (fun _ => .diskLeaf) fun _ => by decide)
      (x := ⟨(0 : Fin 4), (j.succ : Fin 3)⟩) (k := (j.succ, false)) rfl S, image_union]
    have ha : (Fin.castLE ((grow h).kind (v.castAdd 2)).numEnds_le a : Fin 3) = j.succ :=
      Fin.ext rfl
    rw [Constituent.turn_eq, Constituent.turn_eq, ha]
    congr 1
    · show G.growConstituentChart v δ (v.castAdd 2) '' _ = _
      simp only [growConstituentChart, Fin.addCases_left, if_true, image_image]
      refine image_congr fun p _ => ?_
      show _ = G.growChart v δ (starChart 0 _)
      rw [starChart_zero]
      rfl
    · show G.growEdgeChart v δ (Fin.natAdd _ j) '' _ = _
      simp [growEdgeChart, image_comp, starClasper]
  · let a : Fin ((grow h).kind (Fin.natAdd _ j)).numEnds :=
      ⟨0, by show _ < (G.growKind v _).numEnds; simp [Constituent.numEnds]⟩
    have hend : (grow h).endEquiv ⟨Fin.natAdd _ j, a⟩ = (Fin.natAdd _ j, true) := by
      show G.growEnd (Fin.natAdd _ j) 0 = _
      simp [growEnd]
    refine (halfEdgeImage_of_endEquiv hend S).trans ?_
    rw [halfEdgeImage_of_endEquiv (H := starClasper (fun _ => .diskLeaf) fun _ => by decide)
      (x := ⟨j.succ.succ, ⟨0, by simp [starClasper, starKind, Constituent.numEnds]⟩⟩)
      (k := (j.succ, true)) rfl S, image_union]
    congr 1
    · show G.growConstituentChart v δ (Fin.natAdd _ j) '' _ = _
      simp only [growConstituentChart, Fin.addCases_right, image_image, comp_apply]
      refine image_congr fun p _ => ?_
      rw [turn_eq_self (show (grow h).kind (Fin.natAdd _ j) ≠ .node by
        show G.growKind v _ ≠ _; simp), turn_eq_self (by simp [starClasper, starKind])]
      rfl
    · show G.growEdgeChart v δ (Fin.natAdd _ j) '' _ = _
      simp [growEdgeChart, image_comp, starClasper]

/-- A set of the new pieces near the box, off the hairpin, misses the old link. -/
theorem disjoint_halfEdgeImage_growChart (h : G.GrowRoom v δ) {B : Set V}
    (hB : ∀ p ∈ B, p 0 ≤ 2) (hd : Disjoint hairpin B) (i : Fin G.numEdges × Bool) :
    Disjoint (G.halfEdgeImage i hairpin) (G.growChart v δ '' B) := by
  refine disjoint_left.2 ?_
  rintro x hx ⟨p, hp, rfl⟩
  have harm := h.growChart_mem (hB p hp)
  rcases hx with ⟨_, ⟨q, hq, rfl⟩, e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩
  · obtain ⟨hqb, hqr⟩ := hairpin_bounds hq
    by_cases hu : (G.attach i).1 = v
    · change G.constituentChart (G.attach i).1 ((G.kind _).turn (G.attach i).2 q) = _ at e
      rw [turn_eq_self (by rw [hu, h.kind_eq]; decide), hu] at e
      rw [← h.growChart_eq (hairpinBox_subset_slab hqb)] at e
      exact disjoint_left.1 hd hq (h.growChart_injective e ▸ hp)
    · refine disjoint_left.1 (h.disjoint_constituent _ hu) harm ⟨_, ?_, e⟩
      exact (Constituent.turn_mem' _ (G.attach i).2 (hairpinBox_subset_slab hqb)
        fun _ => hqr.le).1
  · exact disjoint_left.1 (h.disjoint_edge _) harm
      ⟨_, mem_iUnion.2 ⟨i.2, q, hairpinBox_subset_slab (hairpin_bounds hq).1, rfl⟩, e⟩

variable [T2Space M] {ψ χ : M → M}

/-- Surgery on the new halves of edges, by a map which fixes the old link, followed by a taming map
of the old clasper is a taming map of the grown clasper. -/
theorem IsTamingMap.grow (hψ : G.IsTamingMap ψ) (h : G.GrowRoom v δ)
    {τ σ : Fin 2 × Bool → Circle × ℂ → M} (g : IsFramedSurgeryGluing o o τ σ χ) {K : Set M}
    (hK : IsClosed K) (hKr : K ⊆ interior (grow h).region)
    (hKC : ∀ i, Disjoint (G.halfEdgeImage i hairpin) K) (hfix : ∀ p ∉ K, χ p = p)
    (hτ : ∀ x, range (τ x) ⊆ K ∧
      coreCircle (τ x) = (GraphClasper.grow h).halfEdgeImage (Fin.natAdd _ x.1, x.2) hairpin ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1,
        τ x (z, (t : ℂ)) ∈
          (GraphClasper.grow h).halfEdgeImage (Fin.natAdd _ x.1, x.2) framingPlane) :
    (GraphClasper.grow h).IsTamingMap (ψ ∘ χ) := by
  obtain ⟨τ₀, σ₀, ⟨hl₀, hτ₀⟩, g₀, hout⟩ := hψ
  -- thin the old tubes off `K`, inside the unit bundle
  let W : Fin G.numEdges × Bool → Set M := fun i =>
    Kᶜ ∩ τ₀ i '' {q : Circle × ℂ | ‖q.2‖ < 1}
  obtain ⟨τ₁, σ₁, g₁, hr₁, hc₁, hp₁⟩ := g₀.exists_thin (W := W)
    (fun i => hK.isOpen_compl.inter ((hl₀.tube i).isOpenEmbedding.isOpenMap _
      (isOpen_lt continuous_snd.norm continuous_const)))
    fun i x hx => ⟨fun hxK => disjoint_left.1 (hKC i) ((hτ₀ i).2.1 ▸ hx) hxK, by
      obtain ⟨z, rfl⟩ := hx
      exact mem_image_of_mem _ (show ‖((z, (0 : ℂ)) : Circle × ℂ).2‖ < 1 by simp)⟩
  have hin : ∀ i q, τ₁ i q ∉ K := fun i q => (hr₁ i (mem_range_self q)).1.1
  obtain ⟨σ', g'⟩ := g.combine_of_fixed g₁ (fun x i => disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hin i q (hq ▸ (hτ x).1 (mem_range_self p))))
    fun i q => hfix _ (hin i q)
  let F : Fin (G.numEdges + 2) × Bool ≃ (Fin 2 × Bool) ⊕ (Fin G.numEdges × Bool) :=
    ((finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).prodCongr (Equiv.refl Bool)).trans
      (Equiv.sumProdDistrib _ _ _)
  have hold : ∀ {S : Set V}, S ⊆ slab → ∀ i : Fin G.numEdges × Bool,
      (GraphClasper.grow h).halfEdgeImage (i.1.castAdd 2, i.2) S = G.halfEdgeImage i S :=
    fun hS i => halfEdgeImage_grow h hS i
  have gF := g'.reindex F
  refine ⟨_, _, ⟨gF.link, ?_⟩, gF, fun x hx => ?_⟩
  · show ∀ i : Fin (G.numEdges + 2) × Bool, _
    rintro ⟨e, b⟩
    induction e using Fin.addCases with
    | left e =>
      simp only [comp_apply, show F (e.castAdd 2, b) = .inr (e, b) by simp [F],
        Sum.elim_inr]
      refine ⟨fun y hy => interior_mono (region_subset_grow h)
        ((hτ₀ (e, b)).1 (hr₁ (e, b) hy).2), ?_, fun z t _ => ?_⟩
      · rw [hc₁, (hτ₀ (e, b)).2.1]
        exact (hold (S := hairpin)
          (fun p hp => hairpinBox_subset_slab (hairpin_bounds hp).1) (e, b)).symm
      · obtain ⟨s, hs⟩ := hp₁ (e, b) z t
        obtain ⟨q, hq, hqs⟩ := (hr₁ (e, b) ⟨_, rfl⟩).1.2
        have := (hl₀.tube (e, b)).isOpenEmbedding.injective (hqs.trans hs)
        subst this
        rw [hs]
        have hplane := (hτ₀ (e, b)).2.2 z s (by
          simpa [abs_le] using (abs_lt.1 (by simpa using hq : |s| < 1)).imp le_of_lt le_of_lt)
        exact (hold (S := framingPlane) (fun p hp => hp.1) (e, b)).symm ▸ hplane
    | right j =>
      simp only [comp_apply, show F (Fin.natAdd _ j, b) = .inl (j, b) by simp [F],
        Sum.elim_inl]
      exact ⟨(hτ (j, b)).1.trans hKr, (hτ (j, b)).2.1, (hτ (j, b)).2.2⟩
  · have h1 : x ∉ K := fun hm => hx (interior_subset (hKr hm))
    rw [comp_apply, hfix x h1, hout x fun hm => hx (region_subset_grow h hm)]

/-- A surgery in space on the four new halves of edges of the star, whose support is in the new
pieces and off the old hairpin, gives a taming map of the grown clasper after each taming map of
the old one. -/
theorem exists_isTamingMap_grow (hψ : G.IsTamingMap ψ) (h : G.GrowRoom v δ)
    {τ σ : Fin 2 × Bool → Circle × ℂ → V} {φ : V → V}
    (g : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    {B : Set V} (hB : IsCompact B) (hBi : B ⊆ interior growPieces) (hB2 : ∀ p ∈ B, p 0 ≤ 2)
    (hBd : Disjoint hairpin B) (hfix : ∀ p ∉ B, φ p = p)
    (hτ : ∀ x, range (τ x) ⊆ B ∧
      coreCircle (τ x) = (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
        (x.1.succ, x.2) hairpin ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, τ x (z, (t : ℂ)) ∈
        (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
          (x.1.succ, x.2) framingPlane) :
    ∃ χ : M → M, (∀ p, χ (G.growChart v δ p) = G.growChart v δ (φ p)) ∧
      (∀ x ∉ G.growChart v δ '' B, χ x = x) ∧ (GraphClasper.grow h).IsTamingMap (ψ ∘ χ) := by
  have hg := h.growChart_positive
  obtain ⟨χ, gχ, hχg, hχout⟩ := hg.exists_gluing g hB (fun x => (hτ x).1) hfix
  refine ⟨χ, hχg, hχout,
    hψ.grow h gχ (hB.image (continuousOn_univ.1 hg.2.1.continuousOn)).isClosed
    ?_ (disjoint_halfEdgeImage_growChart h hB2 hBd) hχout fun x => ⟨?_, ?_, fun z t ht => ?_⟩⟩
  · refine (image_mono hBi).trans (interior_maximal
      ((image_mono interior_subset).trans (image_growPieces_subset h)) ?_)
    exact (hg.1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding).isOpenMap _ isOpen_interior
  · exact (range_comp _ _).trans_subset (image_mono (hτ x).1)
  · rw [halfEdgeImage_grow_new, ← (hτ x).2.1]
    exact range_comp (G.growChart v δ) fun z : Circle => τ x (z, 0)
  · rw [halfEdgeImage_grow_new]
    exact mem_image_of_mem _ ((hτ x).2.2 z t ht)

omit [T2Space M]

/-- An old disk-leaf other than `v` is crossed as before. -/
theorem DiskLeafMeets.grow (h : G.GrowRoom v δ) {w : Fin G.numConstituents} (hw : w ≠ v)
    (hk : G.kind w = .diskLeaf) {γ γ₀ : Set M} {P : Finset (ℝ × ℝ)}
    (heq : ∀ x ∈ G.region, x ∉ G.constituentChart v '' slab → (x ∈ γ ↔ x ∈ γ₀))
    (hm : G.DiskLeafMeets γ₀ w P) : (GraphClasper.grow h).DiskLeafMeets γ (w.castAdd 2) P := by
  refine ⟨hm.1, fun p hp => ?_⟩
  rw [(grow_constituentChart_of_ne h hw).2, ← hm.2 p hp]
  have hp' : G.constituentChart w p ∈ G.constituentChart w '' (G.kind w).region :=
    mem_image_of_mem _ (by rw [hk]; exact hp)
  refine heq _ (.inl (mem_iUnion.2 ⟨w, hp'⟩)) fun hm' => ?_
  refine disjoint_left.1 (G.constituents_disjoint hw) hp' ?_
  rw [h.kind_eq]
  exact hm'

/-- A link that agrees outside the box of `v` with one that the old clasper is for, misses the new
node and edges and crosses the new disk-leaves straight is one for the grown clasper. -/
theorem IsFor.grow (h : G.GrowRoom v δ) {γ γ₀ : Set M} (hG : G.IsFor γ₀)
    (heq : ∀ x ∈ G.region, x ∉ G.constituentChart v '' slab → (x ∈ γ ↔ x ∈ γ₀))
    (hnode : Disjoint (G.growChart v δ '' Constituent.node.region) γ)
    (hedge : ∀ j : Fin 2, Disjoint (G.growChart v δ '' (starEdge j.succ '' edgeRegion)) γ)
    (hleaf : ∀ j : Fin 2, ∃ P, (GraphClasper.grow h).DiskLeafMeets γ (Fin.natAdd _ j) P) :
    (GraphClasper.grow h).IsFor γ := by
  have hslab : ∀ x ∈ G.constituentChart v '' slab, x ∉ γ := by
    rintro _ ⟨p, hp, rfl⟩
    exact disjoint_left.1 hnode ⟨p, mem_iUnion.2 ⟨0, p, hp, nodeTurn_zero p⟩, h.growChart_eq hp⟩
  refine ⟨?_, ?_⟩
  · show ∀ e : Fin (G.numEdges + 2), Disjoint (G.growEdgeChart v δ e '' edgeRegion) γ
    intro e
    induction e using Fin.addCases with
    | left e =>
      simp only [growEdgeChart, Fin.addCases_left]
      refine disjoint_left.2 fun x hx hxγ => disjoint_left.1 (hG.1 e) hx ?_
      exact (heq x (.inr (mem_iUnion.2 ⟨e, hx⟩)) fun hm => hslab x hm hxγ).1 hxγ
    | right j => rw [GrowRoom.image_newEdge]; exact hedge j
  · show ∀ w : Fin (G.numConstituents + 2), _
    intro w
    induction w using Fin.addCases with
    | left u =>
      by_cases hu : u = v
      · subst hu
        refine ⟨fun hk => absurd hk (by show G.growKind u _ ≠ _; simp), fun _ => ?_⟩
        show Disjoint (G.growConstituentChart u δ _ '' (G.growKind u _).region) γ
        rw [GrowRoom.image_node]
        exact hnode
      · obtain ⟨hk', hc'⟩ := grow_constituentChart_of_ne h hu
        refine ⟨fun hk => ?_, fun hk => ?_⟩
        · rw [hk'] at hk
          obtain ⟨P, hP⟩ := (hG.2 u).1 hk
          exact ⟨P, hP.grow h hu hk heq⟩
        · rw [hk'] at hk ⊢
          rw [hc']
          refine disjoint_left.2 fun x hx hxγ => disjoint_left.1 ((hG.2 u).2 hk) hx ?_
          exact (heq x (.inl (mem_iUnion.2 ⟨u, hx⟩)) fun hm => hslab x hm hxγ).1 hxγ
    | right j =>
      exact ⟨fun _ => hleaf j, fun hk => absurd (show G.growKind v _ = _ from growKind_natAdd j) hk⟩

/-- Off the new disk-leaves a simply crossed clasper stays simply crossed. -/
theorem exists_diskLeafMeets_grow (h : G.GrowRoom v δ) {γ γ₀ : Set M}
    (heq : ∀ x ∈ G.region, x ∉ G.constituentChart v '' slab → (x ∈ γ ↔ x ∈ γ₀))
    (hone : ∀ w ≠ v, G.kind w = .diskLeaf → ∃ P, G.DiskLeafMeets γ₀ w P ∧ P.card = 1)
    {w : Fin (GraphClasper.grow h).numConstituents}
    (hw : (GraphClasper.grow h).kind w = .diskLeaf) :
    (∃ j : Fin 2, w = Fin.natAdd G.numConstituents j) ∨
      ∃ P, (GraphClasper.grow h).DiskLeafMeets γ w P ∧ P.card = 1 := by
  revert w
  show ∀ {w : Fin (G.numConstituents + 2)}, G.growKind v w = _ → _
  intro w hw
  induction w using Fin.addCases with
  | left u =>
    rw [growKind_castAdd] at hw
    split_ifs at hw with hu
    obtain ⟨P, hP, hc⟩ := hone u hu hw
    exact .inr ⟨P, hP.grow h hu hw heq, hc⟩
  | right j => exact .inl ⟨j, rfl⟩

end GraphClasper

end Canon
