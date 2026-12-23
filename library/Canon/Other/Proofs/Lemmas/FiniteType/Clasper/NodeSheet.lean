import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.DiscGauge

/-!
# The disc of an oval at a node of any clasper

The glued chart of a half of an edge that ends at a node carries the plane of its oval into the
region of the clasper, so the component of that half bounds the disc of the oval there. The disc
meets no component of another edge, except that of the half at the end before it at the same
node. So of two components at a node one has a disc that the other misses.

## Main results

* `Canon.GraphClasper.disjoint_plate_or`
* `Canon.GraphClasper.exists_contraction_component`
* `Canon.GraphClasper.exists_contraction_pushOff`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)
open PoincareStar (planeSide ovalSq mem_oval_iff continuous_planeSide ovalSq_of_le ovalSq_mirror
  ovalSq_of_le_neg_one ovalSq_of_eleven_le half_le_ovalSq)

namespace Clasper

/-- The part of the plane of an oval that the two charts at its ends cover. -/
def ovalSheet : Set V := {p | p 2 = 0 ∧ p 0 ∈ Icc (-3 : ℝ) 13 ∧ p 1 ∈ Icc (-2 : ℝ) 2}

theorem ovalPlate_subset_ovalSheet : ovalPlate ⊆ ovalSheet := fun p hp => by
  obtain ⟨h₁, h₂, h₃⟩ := ovalPlate_bounds hp
  rw [abs_le] at h₃
  exact ⟨hp.1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem isCompact_ovalSheet : IsCompact ovalSheet := by
  have e : ovalSheet = (fun p : V => fun i => p i) ⁻¹'
      (Icc ![(-3 : ℝ), -2, 0] ![13, 2, 0]) := by
    ext p
    simp [ovalSheet, Pi.le_def, Fin.forall_fin_succ]
    constructor
    · rintro ⟨h2, ⟨a, a'⟩, b, b'⟩; exact ⟨⟨a, b, h2.ge⟩, a', b', h2.le⟩
    · rintro ⟨⟨a, b, c⟩, a', b', c'⟩; exact ⟨le_antisymm c' c, ⟨a, a'⟩, b, b'⟩
  rw [e]
  exact (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isCompact_preimage.2 isCompact_Icc

/-- Inside the two tips the oval has positive height. -/
theorem ovalSq_pos {x : ℝ} (h₁ : -3 / 2 < x) (h₂ : x < 23 / 2) : 0 < ovalSq x := by
  rcases le_or_gt x (-1) with h | h
  · rw [ovalSq_of_le_neg_one h]; linarith
  rcases le_or_gt 11 x with h' | h'
  · rw [ovalSq_of_eleven_le h']; linarith
  · linarith [half_le_ovalSq h.le h'.le]

/-- The disc reaches from tip to tip. -/
theorem mem_Icc_of_ovalSq_nonneg {x : ℝ} (h : 0 ≤ ovalSq x) : x ∈ Icc (-3 / 2 : ℝ) (23 / 2) := by
  refine ⟨le_of_not_gt fun hx => ?_, le_of_not_gt fun hx => ?_⟩
  · rw [ovalSq_of_le_neg_one (by linarith)] at h; linarith
  · rw [ovalSq_of_eleven_le (by linarith)] at h; linarith

/-- A loop in the disc of the oval shrinks there to the middle, inside if it starts inside. -/
theorem exists_plateContraction (u : C(Circle, V)) (hu : ∀ z, u z ∈ ovalPlate) :
    ∃ H : C(Circle × ℝ, V), (∀ z, H (z, 0) = u z) ∧ (∀ z, H (z, 1) = !₂[5, 0, 0]) ∧
      (∀ q, H q ∈ ovalPlate) ∧ ((∀ z, 0 < planeSide (u z)) → ∀ q, 0 < planeSide (H q)) := by
  let a : ℝ → ℝ := fun r => max 0 (min 1 (2 * r))
  let b : ℝ → ℝ := fun r => max 0 (min 1 (2 * r - 1))
  have ha : ∀ r, 0 ≤ a r ∧ a r ≤ 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hb : ∀ r, 0 ≤ b r ∧ b r ≤ 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hab : ∀ r, b r ≠ 0 → a r = 1 := fun r hr => by
    have h1 : 0 < 2 * r - 1 := by
      by_contra hle
      exact hr (max_eq_left ((min_le_right _ _).trans (not_lt.1 hle)))
    exact (max_eq_right (le_min zero_le_one (by linarith))).trans (min_eq_left (by linarith))
  let H : C(Circle × ℝ, V) :=
    ⟨fun q => !₂[u q.1 0 + (5 - u q.1 0) * b q.2, (1 - a q.2) * u q.1 1, 0],
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp [a, b] <;> fun_prop)⟩
  have hside : ∀ q, 0 ≤ planeSide (H q) ∧ (0 < planeSide (u q.1) → 0 < planeSide (H q)) := by
    intro q
    have hq : 0 ≤ ovalSq (u q.1 0) - u q.1 1 ^ 2 := (hu q.1).2
    rcases eq_or_ne (b q.2) 0 with h0 | h0
    · have e : planeSide (H q) = ovalSq (u q.1 0) - (1 - a q.2) ^ 2 * u q.1 1 ^ 2 := by
        simp [H, planeSide, h0, mul_pow]
      have h1 : (1 - a q.2) ^ 2 * u q.1 1 ^ 2 ≤ u q.1 1 ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (by linarith [(ha q.2).2]) (by linarith [(ha q.2).1]))
      rw [e]
      exact ⟨by linarith, fun h => by rw [planeSide] at h; linarith⟩
    · obtain ⟨l, r⟩ := mem_Icc_of_ovalSq_nonneg
        (show 0 ≤ ovalSq (u q.1 0) by linarith [sq_nonneg (u q.1 1)])
      have hbp : 0 < b q.2 := lt_of_le_of_ne (hb q.2).1 (Ne.symm h0)
      have e : planeSide (H q) = ovalSq (u q.1 0 + (5 - u q.1 0) * b q.2) := by
        simp [H, planeSide, hab _ h0]
      have hpos : 0 < planeSide (H q) := by
        rw [e]
        refine ovalSq_pos ?_ ?_ <;>
          nlinarith [(hb q.2).2, mul_nonneg (sub_nonneg.2 (hb q.2).2)
            (show (0 : ℝ) ≤ u q.1 0 + 3 / 2 by linarith),
            mul_nonneg (sub_nonneg.2 (hb q.2).2) (show (0 : ℝ) ≤ 23 / 2 - u q.1 0 by linarith)]
      exact ⟨hpos.le, fun _ => hpos⟩
  refine ⟨H, fun z => ?_, fun z => ?_, fun q => ⟨by simp [H], (hside q).1⟩,
    fun h q => (hside q).2 (h q.1)⟩
  · ext i
    fin_cases i <;> simp [H, a, b, (hu z).1]
  · ext i
    fin_cases i <;> norm_num [H, a, b]

end Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : GraphClasper o} {i : Fin G.numEdges × Bool}

/-- The place at its constituent of the end of a half of an edge. -/
def endSlot (G : GraphClasper o) (i : Fin G.numEdges × Bool) : Fin 3 :=
  Fin.castLE (G.kind (G.attach i).1).numEnds_le (G.attach i).2

theorem nearChart_eq_endSlot (k : Fin G.numEdges × Bool) (p : V) :
    G.nearChart k p = G.constituentChart (G.attach k).1 (nodeTurn (G.endSlot k) p) := rfl

/-- A joint does not meet the turned plane at another place. -/
theorem nodeTurn_joint_ne {j l : Fin 3} (hjl : l ≠ j) {r p : V} (hr : r ∈ joint)
    (hp1 : p 1 < 4) (hp2 : p 2 < 4) : nodeTurn l r ≠ nodeTurn j p := fun e => by
  have e' := congrArg (fun x : V => x l) e
  simp only [nodeTurn, sub_self] at e'
  rcases (by decide : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2) (l - j) with hd | hd | hd
  · exact hjl (sub_eq_zero.1 hd)
  all_goals rw [hd] at e'; linarith [hr.1.1]

theorem mem_slab_of_sheet {p : V} (hp : p ∈ ovalSheet) (h : p 0 ≤ 6) : p ∈ slab :=
  ⟨⟨hp.2.1.1, h⟩, hp.2.2, by simp [hp.1]⟩

theorem mirror_mem_slab_of_sheet (s : Bool) {p : V} (hp : p ∈ ovalSheet) (h : 4 ≤ p 0) :
    joinMap s p ∈ slab := by
  obtain ⟨h2, ⟨a, a'⟩, b, b'⟩ := hp
  cases s <;> simp [slab, joinMap, h2] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable (hv : G.kind (G.attach i).1 = .node)

/-- On the sheet the glued chart is the chart at the node up to the end of the joint. -/
theorem halfChart_eq_nearChart_of_mem_ovalSheet {p : V} (hp : p ∈ ovalSheet) (h : p 0 ≤ 6) :
    G.halfChart i p = G.nearChart i p := by
  unfold halfChart
  split_ifs with h5
  · rfl
  · exact (G.nearChart_eq_farChart i ⟨⟨by linarith, h⟩, hp.2.2, by simp [hp.1]⟩).symm

/-- On the sheet the glued chart is the chart of the edge from the start of the joint. -/
theorem halfChart_eq_farChart {p : V} (hp : p ∈ ovalSheet) (h : 4 ≤ p 0) :
    G.halfChart i p = G.farChart i p := by
  unfold halfChart
  split_ifs with h5
  · exact G.nearChart_eq_farChart i ⟨⟨h, by linarith⟩, hp.2.2, by simp [hp.1]⟩
  · rfl

theorem farChart_mem_edge {p : V} (hp : p ∈ ovalSheet) (h : 4 ≤ p 0) :
    G.farChart i p ∈ G.edgeChart i.1 '' edgeRegion :=
  mem_image_of_mem _ (mem_iUnion.2 ⟨i.2, mem_image_of_mem _ (mirror_mem_slab_of_sheet _ hp h)⟩)

include hv

theorem nearChart_mem_node {p : V} (hp : p ∈ ovalSheet) (h : p 0 ≤ 6) :
    G.nearChart i p ∈
      G.constituentChart (G.attach i).1 '' (G.kind (G.attach i).1).region :=
  mem_image_of_mem _ ((G.kind (G.attach i).1).turn_mem' (G.attach i).2 (mem_slab_of_sheet hp h)
    fun e => Constituent.noConfusion (hv.symm.trans e)).1

theorem injective_nodeChart : Injective (G.constituentChart (G.attach i).1) := fun _ _ e =>
  (G.constituentChart_isPositiveEmbeddingOn _).injOn (by rw [hv]; exact mem_univ _)
    (by rw [hv]; exact mem_univ _) e

/-- The glued chart is continuous on the sheet. -/
theorem continuousOn_halfChart_sheet : ContinuousOn (G.halfChart i) ovalSheet := by
  have h0 : Continuous fun p : V => p 0 := (UnknotTube.contDiff_coord 0).continuous
  have hs := isCompact_ovalSheet.isClosed
  have e : ovalSheet = (ovalSheet ∩ {p | p 0 ≤ 6}) ∪ (ovalSheet ∩ {p | 4 ≤ p 0}) := by
    ext p
    refine ⟨fun hp => ?_, fun hp => hp.elim (·.1) (·.1)⟩
    rcases le_total (p 0) 5 with h | h
    exacts [.inl ⟨hp, by show p 0 ≤ 6; linarith⟩, .inr ⟨hp, by show 4 ≤ p 0; linarith⟩]
  rw [e]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (hs.inter (isClosed_le h0 continuous_const)) (hs.inter (isClosed_le continuous_const h0))
  · have hc : Continuous (G.constituentChart (G.attach i).1) := continuousOn_univ.1 (by
      have := (G.constituentChart_isPositiveEmbeddingOn (G.attach i).1).2.1.continuousOn
      rwa [hv] at this)
    obtain ⟨L, hL, -⟩ := exists_nodeTurn_linear (G.endSlot i)
    refine (hc.comp (hL ▸ L.continuous : Continuous (nodeTurn (G.endSlot i)))).continuousOn.congr
      fun p hp => ?_
    exact (halfChart_eq_nearChart_of_mem_ovalSheet hp.1 hp.2).trans (nearChart_eq_endSlot i p)
  · obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear i.2
    refine ((continuousOn_univ.1 (G.edgeChart_isPositiveEmbeddingOn i.1).2.1.continuousOn).comp
      ((hL ▸ L.continuous : Continuous (edgeTurn i.2)).comp
        (continuous_joinMap (G.reversal i)))).continuousOn.congr fun p hp => ?_
    exact halfChart_eq_farChart hp.1 hp.2

/-- The glued chart is injective on the sheet. -/
theorem injOn_halfChart_sheet : InjOn (G.halfChart i) ovalSheet := by
  have mixed : ∀ {p q : V}, p ∈ ovalSheet → q ∈ ovalSheet → p 0 < 4 → 4 ≤ q 0 →
      G.halfChart i p ≠ G.halfChart i q := by
    intro p q hp hq hp4 hq4 e
    rw [halfChart_eq_nearChart_of_mem_ovalSheet hp (by linarith), halfChart_eq_farChart hq hq4] at e
    obtain ⟨k, -, _, ⟨r, hr, rfl⟩, e'⟩ := by
      simpa only [mem_iUnion] using G.inter_subset _ _
        ⟨nearChart_mem_node hv hp (by linarith), e ▸ farChart_mem_edge hq hq4⟩
    have e'' := injective_nodeChart hv e'
    by_cases hk : Fin.castLE (G.kind (G.attach i).1).numEnds_le k = G.endSlot i
    · rw [Constituent.turn_eq, hk] at e''
      exact absurd hr.1.1 (by rw [nodeTurn_injective _ e'']; linarith)
    · exact nodeTurn_joint_ne hk hr (by linarith [hp.2.2.2]) (by simp [hp.1]) e''
  intro p hp q hq e
  rcases lt_or_ge (p 0) 4 with hp4 | hp4 <;> rcases lt_or_ge (q 0) 4 with hq4 | hq4
  · rw [halfChart_eq_nearChart_of_mem_ovalSheet hp (by linarith),
      halfChart_eq_nearChart_of_mem_ovalSheet hq (by linarith)] at e
    exact nodeTurn_injective _ (injective_nodeChart hv e)
  · exact absurd e (mixed hp hq hp4 hq4)
  · exact absurd e.symm (mixed hq hp hq4 hp4)
  · rw [halfChart_eq_farChart hp hp4, halfChart_eq_farChart hq hq4] at e
    have := congrArg (joinMap (G.reversal i)) (edgeTurn_injective i.2
      ((G.edgeChart_isPositiveEmbeddingOn i.1).injOn (mem_univ _) (mem_univ _) e))
    rwa [joinMap_joinMap, joinMap_joinMap] at this

/-- The sheet lies in the region. -/
theorem halfChart_sheet_mem_region {p : V} (hp : p ∈ ovalSheet) :
    G.halfChart i p ∈ G.region := by
  rcases le_total (p 0) 5 with h | h
  · rw [halfChart_eq_nearChart_of_mem_ovalSheet hp (by linarith)]
    exact .inl (mem_iUnion.2 ⟨_, nearChart_mem_node hv hp (by linarith)⟩)
  · rw [halfChart_eq_farChart hp (by linarith)]
    exact .inr (mem_iUnion.2 ⟨_, farChart_mem_edge hp (by linarith)⟩)

omit hv in
/-- The plane of a half lies in the sheet. -/
theorem halfEdgeImage_framingPlane_subset :
    G.halfEdgeImage i framingPlane ⊆ G.halfChart i '' ovalSheet := by
  rintro _ (⟨_, ⟨q, ⟨⟨⟨a, a'⟩, b, -⟩, c, -⟩, rfl⟩, rfl⟩ |
    ⟨_, ⟨q, ⟨⟨⟨a, a'⟩, ⟨b, b'⟩, -⟩, c, -⟩, rfl⟩, rfl⟩)
  · have hq : q ∈ ovalSheet := ⟨c, ⟨a, by linarith⟩, b⟩
    exact ⟨q, hq, halfChart_eq_nearChart_of_mem_ovalSheet hq a'⟩
  · set s := G.reversal i
    have hp : joinMap s q ∈ ovalSheet := by
      cases s <;> simp [ovalSheet, joinMap, c] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    refine ⟨_, hp, (halfChart_eq_farChart hp (by simp [joinMap]; linarith)).trans ?_⟩
    rw [farChart, joinMap_joinMap]

/-- The disc of a half at a node meets of the components of other edges only that at the end
before it at the node. -/
theorem mem_plate_component {k : Fin G.numEdges × Bool} (hk : k.1 ≠ i.1) {x : M}
    (hx : x ∈ G.halfChart i '' ovalPlate) (hxk : x ∈ G.halfEdgeImage k hairpin) :
    (G.attach k).1 = (G.attach i).1 ∧ G.endSlot k = G.endSlot i + 2 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hs := ovalPlate_subset_ovalSheet hp
  obtain ⟨-, -, hp1⟩ := ovalPlate_bounds hp
  rw [abs_le] at hp1
  have hslab : ∀ q ∈ hairpin, q ∈ slab := fun q hq => (hairpin_subset_leafRegion hq).1
  have hend : ∀ {l : Fin G.numEdges × Bool} {j : Fin (G.kind (G.attach l).1).numEnds},
      Fin.castLE (G.kind (G.attach l).1).numEnds_le j = G.endSlot l →
        G.endEquiv ⟨(G.attach l).1, j⟩ = l := fun {l j} e => by
    rw [show j = (G.attach l).2 from Fin.castLE_injective _ e]
    exact endEquiv_attach
  rcases le_or_gt (p 0) 5 with h5 | h5
  · rw [halfChart_eq_nearChart_of_mem_ovalSheet hs (by linarith)] at hxk
    rcases hxk with ⟨_, ⟨q, hq, rfl⟩, e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩
    · suffices ∀ (y : Σ v, Fin (G.kind v).numEnds),
          G.constituentChart y.1 ((G.kind y.1).turn y.2 q) = G.nearChart i p →
          (G.kind y.1).turn y.2 q ∈ (G.kind y.1).region → y ≠ G.attach i →
          y.1 = (G.attach i).1 ∧
            Fin.castLE (G.kind y.1).numEnds_le y.2 = G.endSlot i + 2 from
        this (G.attach k) e
          (Constituent.turn_mem _ _ (hslab q hq) (hairpin_subset_leafRegion hq).2).1
          fun e' => hk (congrArg Prod.fst (G.endEquiv.symm.injective e'))
      rintro ⟨w, l⟩ e hmem hne
      obtain rfl : w = (G.attach i).1 := by
        by_contra hw
        exact disjoint_left.1 (G.constituents_disjoint hw) (mem_image_of_mem _ hmem)
          (e ▸ nearChart_mem_node hv hs (by linarith))
      refine ⟨rfl, ?_⟩
      have hlj : Fin.castLE (G.kind (G.attach i).1).numEnds_le l ≠ G.endSlot i := fun e' =>
        hne (Sigma.ext rfl (heq_of_eq (Fin.castLE_injective _ e')))
      have e' : nodeTurn (Fin.castLE (G.kind (G.attach i).1).numEnds_le l) q =
          nodeTurn (G.endSlot i) p := injective_nodeChart hv e
      revert hlj e'
      generalize G.endSlot i = j
      generalize Fin.castLE (G.kind (G.attach i).1).numEnds_le l = l'
      intro hlj e'
      rcases (by decide : ∀ j l : Fin 3, l ≠ j → l = j + 1 ∨ l = j + 2) j l' hlj with rfl | rfl
      · exfalso
        have e₁ := congrArg (fun x : V => x (j + 1)) e'
        have e₂ := congrArg (fun x : V => x (j + 2)) e'
        simp only [nodeTurn, sub_self, add_sub_cancel_left, add_sub_add_left_eq_sub,
          show (2 : Fin 3) - 1 = 1 from rfl] at e₁ e₂
        rw [hp.1] at e₂
        have := eq_of_mem_of_height_eq_zero hq e₂
        linarith [hp1.1]
      · rfl
    · exfalso
      obtain ⟨j, hj, _, ⟨r, hr, rfl⟩, e'⟩ := by
        simpa only [mem_iUnion] using G.inter_subset (G.attach i).1 k.1
          ⟨nearChart_mem_node hv hs (by linarith), e ▸ mem_image_of_mem _
            (mem_iUnion.2 ⟨k.2, mem_image_of_mem _ (hslab q hq)⟩)⟩
      exact nodeTurn_joint_ne (fun e'' => hk (by rw [← hj, hend e''])) hr (by linarith)
        (by simp [hp.1]) (injective_nodeChart hv e')
  · exfalso
    rw [halfChart_eq_farChart hs (by linarith)] at hxk
    have hedge := farChart_mem_edge (i := i) hs (show 4 ≤ p 0 by linarith)
    rcases hxk with ⟨_, ⟨q, hq, rfl⟩, e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩
    · have hmem := Constituent.turn_mem (G.kind (G.attach k).1) (G.attach k).2 (hslab q hq)
        (hairpin_subset_leafRegion hq).2
      obtain ⟨j, hj, _, ⟨r, hr, rfl⟩, e'⟩ := by
        simpa only [mem_iUnion] using
          G.inter_subset (G.attach k).1 i.1 ⟨⟨_, hmem.1, e⟩, hedge⟩
      have e'' := (G.constituentChart_isPositiveEmbeddingOn (G.attach k).1).injOn
        (Constituent.turn_mem _ _ ⟨⟨by linarith [hr.1.1], hr.1.2⟩, hr.2⟩
          (by nlinarith [hr.1.1, sq_nonneg (r 1)])).2 hmem.2 (e'.trans e.symm)
      obtain ⟨⟨h2, -, h1⟩, -⟩ := hairpin_bounds hq
      exact nodeTurn_joint_ne (fun e''' => hk (by rw [← hj, hend e'''])) hr
        (by linarith [(abs_le.1 h1).2]) (by simp [h2]) e''
    · exact disjoint_left.1 (G.edges_disjoint hk)
        (mem_image_of_mem _ (mem_iUnion.2 ⟨k.2, mem_image_of_mem _ (hslab q hq)⟩)) (e ▸ hedge)

/-- Of the components of two edges at a node one has a disc that the other misses, and the disc
of a component at a node misses all components of other edges not at the node. -/
theorem disjoint_plate_or {k : Fin G.numEdges × Bool} (hk : k.1 ≠ i.1) :
    Disjoint (G.halfChart i '' ovalPlate) (G.halfEdgeImage k hairpin) ∨
      G.kind (G.attach k).1 = .node ∧
        Disjoint (G.halfChart k '' ovalPlate) (G.halfEdgeImage i hairpin) := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨x, hx, hxk⟩ := Set.not_disjoint_iff.1 hn
  obtain ⟨e, e'⟩ := mem_plate_component hv hk hx hxk
  have hvk : G.kind (G.attach k).1 = .node := (congrArg G.kind e).trans hv
  refine ⟨hvk, disjoint_left.2 fun y hy hyi => ?_⟩
  obtain ⟨-, e''⟩ := mem_plate_component hvk (Ne.symm hk) hy hyi
  rw [e'] at e''
  revert e''
  generalize G.endSlot i = j
  revert j
  decide

variable [T2Space M]

/-- A loop in the image of the sheet comes from a loop in the sheet. -/
theorem exists_sheet_lift (f : C(Circle, M)) (hf : ∀ z, f z ∈ G.halfChart i '' ovalSheet) :
    ∃ u : C(Circle, V), ∀ z, u z ∈ ovalSheet ∧ G.halfChart i (u z) = f z := by
  choose u hu he using hf
  have : CompactSpace ↥ovalSheet := isCompact_iff_compactSpace.1 isCompact_ovalSheet
  have hemb : IsEmbedding (ovalSheet.domRestrict (G.halfChart i)) :=
    ((continuousOn_halfChart_sheet hv).domRestrict.isClosedEmbedding fun a b e =>
      Subtype.ext (injOn_halfChart_sheet hv a.2 b.2 e)).isEmbedding
  have hc : Continuous fun z => (⟨u z, hu z⟩ : ovalSheet) :=
    hemb.isInducing.continuous_iff.2 (f.continuous.congr fun z => (he z).symm)
  exact ⟨⟨u, continuous_subtype_val.comp hc⟩, fun z => ⟨hu z, he z⟩⟩

/-- A loop in the component of a half at a node shrinks to a point in the disc. -/
theorem exists_contraction_component (f : C(Circle, M))
    (hf : ∀ z, f z ∈ G.halfEdgeImage i hairpin) :
    ∃ (H : C(Circle × ℝ, M)) (x : M), (∀ z, H (z, 0) = f z) ∧ (∀ z, H (z, 1) = x) ∧
      ∀ q, H q ∈ G.halfChart i '' ovalPlate := by
  have hoval : widen '' roundOval ⊆ ovalSheet := fun p hp =>
    ovalPlate_subset_ovalSheet ⟨(mem_oval_iff.1 hp).1, (mem_oval_iff.1 hp).2.ge⟩
  obtain ⟨u, hu⟩ := exists_sheet_lift hv f fun z =>
    image_mono hoval (G.halfEdgeImage_eq_image_oval i ▸ hf z)
  have hplate : ∀ z, u z ∈ ovalPlate := fun z => by
    obtain ⟨p, hp, e⟩ := (G.halfEdgeImage_eq_image_oval i).subset (hf z)
    rw [injOn_halfChart_sheet hv (hu z).1 (hoval hp) ((hu z).2.trans e.symm)]
    exact ⟨(mem_oval_iff.1 hp).1, (mem_oval_iff.1 hp).2.ge⟩
  obtain ⟨H, h0, h1, hH, -⟩ := exists_plateContraction u hplate
  refine ⟨⟨fun q => G.halfChart i (H q), (continuousOn_halfChart_sheet hv).comp_continuous
      H.continuous fun q => ovalPlate_subset_ovalSheet (hH q)⟩, G.halfChart i !₂[5, 0, 0],
    fun z => ?_, fun z => congrArg (G.halfChart i) (h1 z), fun q => mem_image_of_mem _ (hH q)⟩
  show G.halfChart i (H (z, 0)) = f z
  rw [h0, (hu z).2]

/-- A loop in the plane of a half at a node off its component stays off the disc or shrinks to a
point inside it. -/
theorem exists_contraction_pushOff (f : C(Circle, M))
    (hf : ∀ z, f z ∈ G.halfEdgeImage i framingPlane)
    (hoff : ∀ z, f z ∉ G.halfEdgeImage i hairpin) :
    (∀ z, f z ∉ G.halfChart i '' ovalPlate) ∨
      ∃ (H : C(Circle × ℝ, M)) (x : M), (∀ z, H (z, 0) = f z) ∧ (∀ z, H (z, 1) = x) ∧
        ∀ q, H q ∉ G.halfEdgeImage i hairpin := by
  obtain ⟨u, hu⟩ := exists_sheet_lift hv f fun z => halfEdgeImage_framingPlane_subset (hf z)
  have hmem : ∀ {p : V}, p ∈ ovalSheet → G.halfChart i p ∈ G.halfEdgeImage i hairpin →
      planeSide p = 0 := fun {p} hp hm => by
    obtain ⟨q, hq, e⟩ := (G.halfEdgeImage_eq_image_oval i).subset hm
    have hq' := mem_oval_iff.1 hq
    rw [← injOn_halfChart_sheet hv (ovalPlate_subset_ovalSheet ⟨hq'.1, hq'.2.ge⟩) hp e]
    exact hq'.2
  have hne : ∀ z, planeSide (u z) ≠ 0 := fun z h0 => hoff z (by
    rw [← (hu z).2, G.halfEdgeImage_eq_image_oval]
    exact mem_image_of_mem _ (mem_oval_iff.2 ⟨(hu z).1.1, h0⟩))
  by_cases hin : ∃ z, 0 < planeSide (u z)
  swap
  · push Not at hin
    refine .inl fun z ⟨p, hp, e⟩ => ?_
    rw [injOn_halfChart_sheet hv (ovalPlate_subset_ovalSheet hp) (hu z).1
      (e.trans (hu z).2.symm)] at hp
    exact hne z (le_antisymm (hin z) hp.2)
  obtain ⟨z₀, hz₀⟩ := hin
  have hpos : ∀ z, 0 < planeSide (u z) := fun z => by
    by_contra hz
    obtain ⟨w, hw⟩ := intermediate_value_univ z z₀ (continuous_planeSide.comp u.continuous)
      (show (0 : ℝ) ∈ Icc (planeSide (u z)) (planeSide (u z₀)) from ⟨not_lt.1 hz, hz₀.le⟩)
    exact hne w hw
  obtain ⟨H, h0, h1, hH, hs⟩ := exists_plateContraction u fun z => ⟨(hu z).1.1, (hpos z).le⟩
  refine .inr ⟨⟨fun q => G.halfChart i (H q), (continuousOn_halfChart_sheet hv).comp_continuous
      H.continuous fun q => ovalPlate_subset_ovalSheet (hH q)⟩, G.halfChart i !₂[5, 0, 0],
    fun z => ?_, fun z => congrArg (G.halfChart i) (h1 z),
    fun q hm => (hs hpos q).ne' (hmem (ovalPlate_subset_ovalSheet (hH q)) hm)⟩
  show G.halfChart i (H (z, 0)) = f z
  rw [h0, (hu z).2]

end GraphClasper

end Canon

end
