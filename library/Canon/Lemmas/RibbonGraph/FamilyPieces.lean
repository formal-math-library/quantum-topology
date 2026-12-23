/-
The pieces of the diagrams of a smooth family of ribbon diagrams.
-/
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# The pieces of the diagrams of a smooth family

A piece of a ribbon diagram is the set of points of one of its ribbons or of one of its coupons.
The colours of the figure of a diagram are those of its ribbons, and two pieces meet as the
ribbon graph prescribes.  So along a smooth family of diagrams the colours, the pairs of pieces
that meet and the free ends stay the same.

## Main results

* `RibbonGraphB.Diagram.colours_figure`: the colours of the figure of a diagram.
* `RibbonGraphB.Diagram.Family.piece_inter_nonempty`: two pieces which meet at one time of a
  family meet at every time.
* `RibbonGraphB.mem_connectedComponentIn_iUnion_iff`: the components of a finite union of closed
  connected sets are given by which of the sets meet.
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- In the union of finitely many closed connected sets two points lie in one connected
component exactly when a chain of sets, each meeting the next, joins a set through the first
point to a set through the second. -/
theorem mem_connectedComponentIn_iUnion_iff {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {S : ι → Set α} (hS : ∀ i, IsPreconnected (S i)) (hc : ∀ i, IsClosed (S i)) {x y : α}
    {i j : ι} (hx : x ∈ S i) (hy : y ∈ S j) :
    y ∈ connectedComponentIn (⋃ i, S i) x ↔
      Relation.ReflTransGen (fun a b => (S a ∩ S b).Nonempty) i j := by
  set R : ι → ι → Prop := fun a b => (S a ∩ S b).Nonempty with hR
  constructor
  · intro h
    set J : Set ι := {a | Relation.ReflTransGen R i a} with hJ
    have hU : IsClosed (⋃ a ∈ J, S a) := J.toFinite.isClosed_biUnion fun a _ => hc a
    have hW : IsClosed (⋃ a ∈ Jᶜ, S a) := Jᶜ.toFinite.isClosed_biUnion fun a _ => hc a
    have hsub : connectedComponentIn (⋃ a, S a) x ⊆
        (⋃ a ∈ J, S a) ∪ ⋃ a ∈ Jᶜ, S a := by
      rw [← biUnion_union, union_compl_self, biUnion_univ]
      exact connectedComponentIn_subset _ _
    by_contra hij
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      _ _ hU hW hsub ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩),
        mem_biUnion (show i ∈ J from Relation.ReflTransGen.refl) hx⟩
      ⟨y, h, mem_biUnion (show j ∈ Jᶜ from hij) hy⟩
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz1
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz2
    exact hb (Relation.ReflTransGen.tail ha ⟨z, hza, hzb⟩)
  · intro h
    suffices hsub : ∀ a, Relation.ReflTransGen R i a → S a ⊆ connectedComponentIn (⋃ i, S i) x
      from hsub j h hy
    intro a ha
    induction ha with
    | refl => exact (hS i).subset_connectedComponentIn hx (subset_iUnion S i)
    | @tail b c _ hbc ih =>
      obtain ⟨z, hzb, hzc⟩ := hbc
      rw [connectedComponentIn_eq (ih hzb)]
      exact (hS c).subset_connectedComponentIn hzc (subset_iUnion S c)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The colours of the figure of a diagram are the colours of its ribbons. -/
theorem colours_figure (D : Diagram A B) : D.figure.colours = range D.colouring.ribbon := by
  ext X
  constructor
  · rintro ⟨_, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, ⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The colours of the squares of the figure of a diagram are those of its coupons. -/
theorem couponColours_figure (D : Diagram A B) :
    {a | ∃ w ∈ D.figure.2, w.2 = a} = range fun c => Arrow.mk (D.colouring.coupon c) := by
  ext a
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, rfl⟩

/-- A piece of a diagram: the points of a ribbon or of a coupon. -/
def piece (D : Diagram A B) : Fin D.graph.ribbons ⊕ Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) :=
  Sum.elim (fun r => D.strand r '' Icc 0 1) fun c => D.plaque c '' unitSquare

/-- The points of a diagram are the points of its pieces. -/
theorem iUnion_piece (D : Diagram A B) : ⋃ i, D.piece i = D.support := by
  rw [iUnion_sum]
  rfl

/-- A piece of a diagram is not empty. -/
theorem piece_nonempty (D : Diagram A B) (i : Fin D.graph.ribbons ⊕ Fin D.graph.coupons) :
    (D.piece i).Nonempty := by
  cases i with
  | inl r => exact (nonempty_Icc.2 zero_le_one).image _
  | inr c => exact ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 zero_le_one)).image _

/-- A piece of a diagram is compact. -/
theorem isCompact_piece (D : Diagram A B) (i : Fin D.graph.ribbons ⊕ Fin D.graph.coupons) :
    IsCompact (D.piece i) := by
  cases i with
  | inl r => exact isCompact_Icc.image (D.strand_contDiff r).continuous
  | inr c => exact (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous

/-- A piece of a diagram is connected. -/
theorem isPreconnected_piece (D : Diagram A B) (i : Fin D.graph.ribbons ⊕ Fin D.graph.coupons) :
    IsPreconnected (D.piece i) := by
  cases i with
  | inl r => exact isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn
  | inr c =>
    exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
      (D.plaque_contDiff c).continuous.continuousOn

namespace Family

variable {I : Set ℝ} (F : Family A B I)

/-- At two times of a family a ribbon and a coupon meet together. -/
theorem strand_inter_plaque_nonempty {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I)
    (r : Fin F.graph.ribbons) (c : Fin F.graph.coupons)
    (h : ((F.diagram t ht).piece (Sum.inl r) ∩ (F.diagram t ht).piece (Sum.inr c)).Nonempty) :
    ((F.diagram t' ht').piece (Sum.inl r) ∩ (F.diagram t' ht').piece (Sum.inr c)).Nonempty := by
  obtain ⟨_, ⟨s, hs, rfl⟩, q, hq, heq⟩ := h
  obtain ⟨e, top, hleg, -, -⟩ :=
    (F.diagram t ht).strand_plaque r c s q hs hq heq.symm
  obtain ⟨xs, -, hxs, hatt⟩ := (F.diagram t' ht').legs_attached c top
  obtain ⟨n, hn, hnb⟩ := List.getElem_of_mem hleg
  have hn' : n < xs.length := by
    rw [← hatt.length_eq]
    exact hn
  have h2 := hatt.get (i := n) hn hn'
  simp only [List.get_eq_getElem] at h2
  refine ⟨_, mem_image_of_mem _ (level_mem_Icc e), (xs[n], level top),
    ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem hn')), level_mem_Icc top⟩, ?_⟩
  rw [h2.1.symm]
  exact congrArg (fun b => F.strand b.1 (t', level b.2)) hnb

/-- Two pieces which meet at one time of a family meet at every time. -/
theorem piece_inter_nonempty {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I)
    (i j : Fin F.graph.ribbons ⊕ Fin F.graph.coupons)
    (h : ((F.diagram t ht).piece i ∩ (F.diagram t ht).piece j).Nonempty) :
    ((F.diagram t' ht').piece i ∩ (F.diagram t' ht').piece j).Nonempty := by
  rcases i with r | c <;> rcases j with r' | c'
  · obtain ⟨_, ⟨s, hs, rfl⟩, s', hs', heq⟩ := h
    obtain ⟨rfl, -⟩ := (F.diagram t ht).strand_injective r' r s' s hs' hs heq
    rw [inter_self]
    exact piece_nonempty _ _
  · exact F.strand_inter_plaque_nonempty ht ht' r c' h
  · rw [inter_comm] at h ⊢
    exact F.strand_inter_plaque_nonempty ht ht' r' c h
  · obtain ⟨_, ⟨q, hq, rfl⟩, q', hq', heq⟩ := h
    obtain ⟨rfl, -⟩ := (F.diagram t ht).plaque_injective c' c q' q hq' hq heq
    rw [inter_self]
    exact piece_nonempty _ _

end Family

end Diagram

end RibbonGraphB

end
